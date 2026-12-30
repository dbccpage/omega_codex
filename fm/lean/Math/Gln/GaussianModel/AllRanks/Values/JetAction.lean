import Gln.GaussianModel.AllRanks.Values.ChangeOfBasis
import Gln.GaussianModel.AllRanks.Units.CrossRatios

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {T : Frame Ω G P} {E E' : Divisor G P}

theorem Full.rk_K (t : Full C 2 T) (e : E.mass = 1) : rk (T.K E) = 2⁻¹ := by norm_num [T.rk_K, t.unit, t.width, e]

theorem Full.isCompl (t : Full C 2 T) (e : E.mass = 1) (e' : E'.mass = 1) (d : Disjoint E E') : IsCompl (T.K E) (T.K E') := by
  have z : rk (T.K E ⊓ T.K E') = 0 := by norm_num [← T.K_add d, T.rk_K, t.width, e, e', -rk_eq_zero]
  exact .of_eq (rk_eq_zero.1 z) (eq_of_le_of_rk_le le_top (by simp; linarith [rk_sup_add_inf (T.K E) (T.K E'), t.rk_K e, t.rk_K e']))

variable [Complete Ω] [IsRich Ω] {v : C.Var} {k : SubField Ω} {ψ ψ' : Profile G} {ε : ℝ}

variable (v k ψ ψ') in
structure Setup where
  (T U : Frame Ω G P)
  c : Cross Ω
  F : Auto Ω
  δ : ℝ
  mem : T ∈ v.frames
  full : Full C 2 T
  mem' : U ∈ v.frames
  full' : Full C 1 U
  isFor : c.IsFor k (T.K (ψ.about v.base)) (T.K (ψ'.about v.base))
  const : v.const c.x.graph ∧ v.const c.x'.graph ∧ v.const c.split.graph
  proj : ∃ N, k N ∧ c.x'.graph = (T.K (ψ'.about v.base)).comap .snd ⊓ N.comap (.fst - .snd)
  down : ∃ S o p, S.Countable ∧ ∀ E, U.K E = (c.cancel (S := S) isFor.x' o p).down (T.K (ψ'.about v.base + E))
  dom : v.dom U F.1.graph
  div : HasDiv v v.base (⇑ψ - ⇑ψ') F.1.graph δ δ
  near {E : Divisor G P} {m : Auto Ω} : E.mass = 1 → Disjoint E (ψ'.about v.base) → m.1.graph = c.ratio (T.K E) → dist m.1.graph (v.reduce U E F.1.graph) ≤ δ

theorem exists_iso_Γ {F B} (h : IsEquation v v.base ψ ψ' F B ε) (one : ψ.mass = 1) (m : T ∈ v.frames) (t : Full C 2 T) (o : On T.sitesᶜ F.1.graph) :
    ∃ Θ, v.const Θ ∧ GraphIso Θ ⊥ (T.K (ψ'.about v.base)) ⊥ (T.K (ψ.about v.base)) ∧ dist Θ (v.Γ T B) ≤ 14 * ε := by
  have c (ψ) := v.const_K m (v.rational_base.div ψ)
  have r := t.rk_K (E := ψ.about v.base) (by simpa)
  have r' := t.rk_K (E := ψ'.about v.base) (by simpa [← h.mass_eq])
  have a := h.excess_sections_le m o
  have b := h.dist_Γ_le m o (by simp [one, t.width])
  have z := Theta.rk_Γ_ker m (by simp [t.width]) ⟨h.bdl.1, h.on o⟩ (.fst : Mat _ Unit)
  simp only [t.unit, t.width] at a b z
  have big (f : Mat (Unit ⊕ Unit) Unit) (X) := (rk_le_rk_add_excess X _).trans (add_le_add le_rfl ((excess_triangle₄ _ ((v.Γ T B).map f) _).trans
    (add_le_add ((excess_le_dist₂ ..).trans_eq (dist_comm ..)) ((excess_map_le₃ f _ (v.Γ T B ⊓ _)).trans ((excess_inf_le₂ ..).trans (add_le_add (excess_self₃ _).le a))))))
  obtain ⟨Θ, n, i, l⟩ := exists_iso_near (ε := 9 / 2 * ε) v.rich (v.const.inf (v.const_Γ T B) (v.const.prod (c ψ') (c ψ))) (c ψ') (c ψ) (r.trans r'.symm) inf_le_right
    (by linarith [big .fst (T.K (ψ'.about v.base))]) (by linarith [big .snd (T.K (ψ.about v.base))])
  replace l := (excess_mono₃ le_rfl inf_le_left).trans l
  have e := rk_map_fst_add Θ
  rw [i.source, i.slack, rk_bot] at e
  exact ⟨Θ, n, i, by linarith [dist_eq_two_mul_excess Θ (v.Γ T B), rk_exact (.fst : Mat _ Unit) (v.Γ T B), (abs_le.1 ((abs_rk_sub_le ..).trans b.1)).2, h.rk_ker_fst, h.nonneg]⟩

theorem exists_stage (full : C.IsFull) (r : k.Rich) (le : k ≤ v.const) (old : v.const ≤ old k) {F B} (h : IsEquation v v.base ψ ψ' F B ε) (f : v.field F.1.graph)
    (div : HasDiv v v.base (⇑ψ - ⇑ψ') F.1.graph ε ε) (one : ψ.mass = 1) (m : T ∈ v.frames) (t : Full C 2 T) (o : On T.sitesᶜ F.1.graph) :
    ∃ s : Setup v k ψ ψ', s.T = T ∧ s.δ = 58 * ε ∧ ∃ Θ g, v.const Θ ∧ s.c.x.graph = Θ.relComp s.c.x'.graph ∧ dist (perm g (v.Γ T B)) Θ ≤ 14 * ε := by
  have one' : (ψ'.about v.base).mass = 1 := by simpa [← h.mass_eq]
  have rat := v.rational_base.div ψ'
  have ε0 := h.nonneg
  obtain ⟨c, N, i, n, e, is⟩ := exists_cross r (old (v.const_K m rat)) (t.rk_K one')
  have cx : v.const c.x'.graph := e ▸ hasMap_projAlong i (v.const_K m rat) (le n)
  have cs : v.const c.split.graph := c.graph_split ▸ v.const.inter fun j => v.const.comap (v.const.relComp cx (le (is.b j)))
  obtain ⟨S, cS, -, oS⟩ := exists_on_union T.sites c.split.graph
  let d := c.cancel is.x' (On.inl (T.on_K _)) oS
  obtain ⟨U, copy, -, K⟩ := Frame.IsCopy.exists_down (T := T.sub (ψ'.about v.base)) d (T.countable.union cS) (by simp) (Set.empty_disjoint _)
  have u : U ∈ v.frames := ⟨full _ (v.sub_mem m rat).1 _ copy, fun α => K _ ▸ Cancel.In.down ⟨cs, v.const.top⟩ v.const.bot ((v.sub_mem m rat).2 α)⟩
  have t' : Full C 1 U := ⟨u.1, by norm_num [copy.width, t.width, one', -Divisor.mass_about], by simpa [K] using d.down_source (κ := Unit)⟩
  obtain ⟨g, R, fix, -, d₁, d₂, o'⟩ := exists_perm_fresh T.countable (cS.union U.countable) F.1.graph
  have off : On (T.sites ∪ S ∪ U.sites)ᶜ (perm g F.1.graph) := by
    have : T.sites ⊆ g '' T.sites := fun x m => ⟨x, m, fix x m⟩
    sites
  have off' : On (T.sites ∪ S ∪ U.sites)ᶜ (perm g B) := on_perm.2 (h.on (on_perm.1 off))
  have dF : v.dom U (perm g F.1.graph) := ⟨v.field.perm_mem g f, by sites⟩
  have dB : v.dom T (perm g B) := ⟨v.field.perm_mem g h.bdl.1, by sites⟩
  obtain ⟨Θ, cΘ, iso, near⟩ := exists_iso_Γ h one m t o
  replace iso := iso.hom (perm g).toHom
  simp only [(perm g).map_bot, On.fixed (T.on_K _) fix] at iso
  rw [← (perm g).dist_eq] at near
  replace cΘ := v.const.perm_mem g cΘ
  generalize perm g Θ = Θ at *
  have mem (y) : c.x' y ∈ T.K (ψ'.about v.base) := e ▸ projAlong_mem i y
  obtain ⟨x, gx⟩ : ∃ x : Ω.Map Unit Unit, x.graph = Θ.relComp c.x'.graph := ⟨_, Lin.Map.graph_ofGraph _
    (top_unique fun y _ => mem_map_fst.2 (by simpa using iso.mem_source.1 (mem y))) (by ext; rw [mem_comap_inr, iso.mem_slack]; simp)⟩
  have rel {y z} : x y = z ↔ Θ.Rel (c.x' y) z := by rw [← Lin.Map.rel_graph, gx]; simp
  have range : x.range = T.K (ψ.about v.base) := by rw [← iso.relImage_source, ← is.x']; ext; simp [rel]
  refine ⟨⟨T, U, { c with x := x, x_e := Lin.Map.ext fun y => rel.2 (by rw [← Lin.Map.mul_apply, c.right, ← rel]) }, Auto.copy g F, 58 * ε, m, t, u, t', ⟨is.e, is.a, is.b, range, is.x'⟩,
    ⟨gx ▸ v.const.relComp cΘ cx, cx, cs⟩, ⟨N, n, by simp [e, projAlong]⟩, ⟨_, _, oS, T.countable.union cS, K⟩, by rwa [Auto.graph_copy],
    by rw [Auto.graph_copy]; exact (div.perm g).mono (by linarith) (by linarith), fun {E a} mass j ga => ?_⟩, rfl, rfl, Θ, g, cΘ, gx, by rwa [dist_comm]⟩
  have w : E.mass ≤ T.width := by simp [mass, t.width]
  have w' : E.mass ≤ U.width := by simp [mass, t'.width]
  have l₁ : a.1.graph ≤ d.down (Θ ⊔ (T.K E).pow _) := ga.trans_le <| fun u r => d.mem_down.2 fun j => le_sup_left (a := Θ ⊔ _) <| by
    obtain ⟨y, z, rfl⟩ : ∃ y z, Sum.elim y z = u := ⟨_, _, Sum.elim_comp_inl_inr u⟩
    refine Lin.Sub.mem_sup.2 ⟨_, (rel (y := c.b j y)).1 rfl, Sum.elim 0 (c.x' (c.b j z) - x (c.b j y)), mem_pow.2 ?_, by ext (_ | _) <;> simp <;> rfl⟩
    rintro (_ | _)
    exacts [zero_mem _, sub_mem_comm_iff.1 ((Cross.rel_ratio _).1 r j)]
  have l₂ := v.down_reduce_le (T := T.sub (ψ'.about v.base)) (c.cancel (by simpa using is.x') (On.inl (T.on_K _)) oS) (v.sub_mem m rat) u copy.width K
    (Set.empty_disjoint _) (w'.trans_eq copy.width) dB (by simpa using off')
  rw [v.reduce_sub m dB (by norm_num [mass, one', t.width, -Divisor.mass_about]) j rat] at l₂
  replace l₂ := (d.down_inf_source _).ge.trans l₂
  have l₃ := ((excess_mono₃ l₁ l₂).trans (d.excess_down_le (by simp [d]) (by simp [d])))
  have l₄ := ((excess_mono₃ le_rfl (sup_le (v.Γ_le_reduce m w dB) (v.K_le_reduce m w dB))).trans (excess_sup_right_le Θ ..)).trans (excess_le_dist₂ ..)
  have l₅ := (excess_le_dist₂ ..).trans (v.dist_reduce_le u w' (A := perm g B) ⟨dB.1, by sites⟩ dF)
  rw [t.rk_K one', rk_bot] at l₃
  rw [Γ_perm fix] at l₄
  rw [Emb.dist_eq, t'.unit, mass] at l₅
  grw [Auto.graph_copy, dist_eq_two_mul_excess, excess_triangle₄ _ (v.reduce U E (perm g B)), l₃, l₅, v.rk_reduce u w' dF]
  norm_num [t'.unit, t'.width, mass]
  linarith [h.dist_le]

end Grand.Value
