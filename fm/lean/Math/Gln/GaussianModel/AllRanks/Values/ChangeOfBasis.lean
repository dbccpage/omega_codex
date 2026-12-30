import Gln.GaussianModel.AllRanks.Values.TorsionPointValues
import Gln.GaussianModel.AllRanks.Base.Sizes
import Gln.GaussianModel.AllRanks.Units.Reduction.ChangeOfBasis

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {k : SubField Ω} {ι : Type} [Finite ι] {K K' : Ω.Sub Unit} {S : Set Site} {s t δ ε : ℝ}

theorem exists_iso_near (r : k.Rich) {Γ : Ω.Sub (Unit ⊕ Unit)} (g : k Γ) (m : k K) (m' : k K') (e : rk K' = rk K) (le : Γ ≤ K.prod K')
    (a : rk K - ε ≤ rk (Γ.map .fst)) (b : rk K - ε ≤ rk (Γ.map .snd)) : ∃ Θ, k Θ ∧ GraphIso Θ ⊥ K ⊥ K' ∧ exc Θ Γ ≤ ε := by
  let Y (b : Bool) : Ω.Sub (Unit ⊕ Unit) := cond b (ker .fst) (ker .snd)
  have o (b) : old k (Y b) := le_baseConstantPart (by cases b <;> exact k.comap k.bot)
  have x (f : Mat (Unit ⊕ Unit) Unit) (C : Ω.Sub _) : exc C (ker f) = rk (C.map f) := by linarith [excess_eq_rank_sub_rank_inf₂ C (ker f), rk_exact f C]
  have p₁ : (K.prod K').map .fst = K := by ext; rw [mem_map_fst]; simpa using fun _ => ⟨0, zero_mem _⟩
  have p₂ : (K.prod K').map .snd = K' := by ext; rw [mem_map_snd]; simpa using fun _ => ⟨0, zero_mem _⟩
  have full (b) : exc (K.prod K') (Y b) = rk K := by cases b <;> simp only [Y, cond, x, p₁, p₂, e]
  obtain ⟨t, t0, big, tl⟩ : ∃ t ≥ 0, rk K - ε ≤ t ∧ ∀ b, t ≤ exc Γ (Y b) :=
    ⟨_, le_max_left .., le_max_right .., fun i => max_le (by simp) (by cases i <;> simpa only [Y, cond, x])⟩
  obtain ⟨C, c, l, rC, z⟩ := r.exists_general o g t0 ((tl true).trans (excess_le_rk₂ ..))
  obtain ⟨Θ, θ, lo, hi, rΘ, g⟩ := r.exists_general_between o c (k.prod m m') (l.trans le) (t := rk K)
    (by grw [rC, tl true, ← full true]; exact excess_mono₃ le le_rfl) (by simp)
  have one (b) : rk K ≤ exc Θ (Y b) := by
    obtain g | g := g b
    · have := z b; rw [min_eq_left (tl b), excess_eq_rank_sub_rank_inf₂] at this
      linarith [excess_eq_rank_sub_rank_inf₂ Θ (Y b), rk_mono (le_inf ((inf_comm ..).le.trans g) inf_le_right : Θ ⊓ Y b ≤ C ⊓ Y b)]
    · exact (full b).ge.trans (sub_le_sub_right (rk_mono (by order)) _)
  have a := (one true).trans_eq (x ..); have b := (one false).trans_eq (x ..)
  refine ⟨Θ, θ, ⟨eq_of_le_of_rk_le ((Lin.Sub.map_mono _ hi).trans p₁.le) a, rk_eq_zero.1 ((rk_nonneg _).antisymm' ?_),
    eq_of_le_of_rk_le ((Lin.Sub.map_mono _ hi).trans p₂.le) (e ▸ b), rk_eq_zero.1 ((rk_nonneg _).antisymm' ?_)⟩, (excess_mono₃ le_rfl l).trans ?_⟩ <;>
    linarith [rk_map_fst_add Θ, rk_map_snd_add Θ, excess_of_ge₂ lo]

theorem exists_cross (r : k.Rich) (o : old k K) (half : rk K = 2⁻¹) : ∃ (c : Cross Ω) (N : _) (i : IsCompl K N), k N ∧ c.x' = projAlong i ∧ c.IsFor k K K := by
  obtain ⟨N, n, i⟩ := r.exists_isCompl o
  obtain ⟨E, e, j⟩ := r.exists_isCompl (le_baseConstantPart n)
  have x := rk_add_of_isCompl i; have y := rk_add_of_isCompl j
  obtain ⟨θ, m, b, im, -⟩ := r.exists_auto n e (by simp at x y; linarith)
  replace j := j.symm
  have p := hasMap_projAlong j e n
  have ee (y) : projAlong j (projAlong j y) = projAlong j y := by simp
  have u (y) : projAlong j (θ (y - projAlong j y)) = θ (y - projAlong j y) :=
    (projAlong_eq_self j).2 (im.le (Lin.Map.mem_image.2 ⟨_, sub_projAlong_mem j y, rfl⟩))
  have w (y) : projAlong j (θ.inv b (projAlong j y)) = 0 := by
    obtain ⟨z, m, e⟩ := Lin.Map.mem_image.1 (im.ge (projAlong_mem j y)); simpa [← e]
  have q {X Y} (i : IsCompl X N) (j : IsCompl Y N) : projAlong i * projAlong j = projAlong i := Lin.Map.ext fun y =>
    .symm (sub_eq_zero.1 ((map_sub ..).symm.trans ((projAlong_eq_zero i).2 (sub_projAlong_mem j y))))
  have range : (projAlong i).range = K := by simp [Lin.Map.range, image_projAlong]
  refine ⟨⟨projAlong j, projAlong i, projAlong i, ![projAlong j, θ.inv b * projAlong j], ![projAlong j, θ * (1 - projAlong j)],
    Lin.Map.ext fun y => by simp [-map_sub, u, ee], fun a b => Lin.Map.ext fun y => by fin_cases a <;> fin_cases b <;> simp [ee, w], q .., q .., q ..⟩,
    N, i, n, rfl, p, Fin.forall_fin_two.2 ⟨p, (m.inv b).comp p⟩, Fin.forall_fin_two.2 ⟨p, m.comp (.sub .one p)⟩, range, range⟩

namespace Cross
variable (c : Cross Ω)

def split : Ω.Map Unit (Fin 2) := ⟨fun y j => c.x' (c.b j y) (), inter fun j => (c.x'.graph.relComp (c.b j).graph).comap (.prod 1 (.pull fun _ => j)),
  fun y z => by simp [← Lin.Map.graph_comp, Lin.Sub.Rel, Lin.Map.mem_graph, funext_iff, Unique.forall_iff]⟩

omit [Complete Ω] [Tensor Ω] in
theorem graph_split : c.split.graph = inter fun j => (c.x'.graph.relComp (c.b j).graph).comap (.prod 1 (.pull fun _ => j)) := rel_ext fun y z => by
  rw [Lin.Map.rel_graph]
  change (fun j => c.x' (c.b j y) ()) = z ↔ _
  simp [← Lin.Map.graph_comp, Lin.Sub.Rel, Lin.Map.mem_graph, funext_iff, Unique.forall_iff]

@[simps n ψ Q new] def cancel (e : c.x'.range = K) (o : On S K) (p : On S c.split.graph) : Cancel S ⊥ K where
  n := 2
  ψ := c.split
  Q := ⊤
  new := ∅
  countable := by simp
  disjoint := by simp
  le := bot_le
  on_bot := by simp
  on_top := o
  on_Q := by simp
  on_ψ := On.inl p
  injective := bot_unique fun y m => by
    have z (j) : c.x' (c.b j y) = 0 := by simpa using! mem_pow.1 (Lin.Map.mem_preimage.1 m) j
    simpa [z, eq_comm] using congrArg (· y) (show ∑ j, c.a j * (c.e * c.x' * c.b j) = 1 by simp only [c.left, c.e_b, c.sum])
  range := by
    simp only [pow_bot, sup_bot_eq, bot_sup_eq, inf_top_eq, ← e]
    refine le_antisymm (Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun j => Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)) fun z m => ?_
    choose y _ e using fun j => Lin.Map.mem_image.1 (mem_pow.1 m j)
    refine Lin.Map.mem_image.2 ⟨∑ j, c.a j (y j), trivial, funext fun j => ?_⟩
    change c.x' _ () = _
    simp [← Lin.Map.mul_apply _ _ (c.a _), ← Lin.Map.mul_apply _ c.x', c.mul, c.right, DFunLike.ite_apply, -Fin.sum_univ_two, e]

end Cross

theorem hasSize_down {E' E : L.Sub Unit} (c : Cancel S E' E) (z : E' = ⊥) {X : L.Sub ι} (x : HasSize X s δ) (p : HasSize c.ψ.graph t ε) :
    HasSize (c.down X) (Nat.card ι * t + c.n * s) (Nat.card ι * ε + c.n * δ) := by
  subst z
  have := Fintype.ofFinite ι
  refine HasSize.relPreimage ?_ ?_
  · convert HasSize.inter fun i : ι => p.comap (.prod (.pull fun _ => i) (.pull (i, ·))) <;> try simp
    ext; simp [Lin.Map.mem_graph, funext_iff]
  · convert HasSize.inter fun j : Fin c.n => x.comap (.pull (·, j)) <;> try simp
    ext; simp

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {T U : Frame Ω G P} {A : Ω.Sub ι} {w : ℝ}

omit [IsRich Ω] in
theorem down_Γ (c : Cancel S ⊥ K) (e : T.K 0 = K) (k : c.In v.const.toClass) (new : c.new = ∅) (m : T ∈ v.frames) (u : U ∈ v.frames) (f : Full C T.width U)
    (le : ∀ α : Profile G, c.down (T.K (α.about v.pt)) ≤ U.K (α.about v.pt)) (a : v.dom T A) (b : v.dom U A) (o : On Sᶜ A) : c.down (v.Γ T A) = v.Γ U A := by
  subst e
  have off (X : Ω.Sub ι) : On c.newᶜ X := by simp [new]
  have := T.unit_pos; have := U.unit_pos; have w := f.pos
  have r : rk (T.K 0) - rk (⊥ : Ω.Sub Unit) = T.unit / U.unit := by simp [T.rk_K, w.le, f.unit]
  refine eq_of_le_of_rk_le (v.le_Γ (k.down v.const.bot (v.const_Γ T A)) (by simp [f.top]) (squeeze_zero (fun α => div_nonneg (div_nonneg (exc_nonneg ..) this.le) α.mass_nonneg)
    (fun α => div_le_div_of_nonneg_right ?_ α.mass_nonneg) (v.tendsto_jets_Γ m a))) ?_
  · have l : c.down (T.mark (α.about v.pt) A) ≤ U.mark (α.about v.pt) A := by
      rw [Frame.mark, c.down_sup (off _) (off _) (pow_mono (T.K_le _)), c.down_inf_source, c.down_off (Y := A) (by simpa [new]), Frame.mark, f.top]
      exact sup_le_sup (fun y m => mem_pow.2 fun i => le α (c.mem_down.2 fun j => by have := c.mem_down.1 m j; simp only [pow_bot, sup_bot_eq] at this ⊢; exact mem_pow.1 this i)) (by simp)
    grw [Frame.jets, ← l, c.excess_down_le (off _) (off _), r, Frame.jets]
    exact le_of_eq (by field_simp)
  · rw [c.rk_down_of_le (off _) (by simp) (v.Γ_le T A), r, v.rk_Γ m a, v.rk_Γ u b, f.width]
    exact le_of_eq (by simp; field_simp)

omit [IsRich Ω] in
theorem Γ_perm {g : Equiv.Perm Site} (fix : ∀ s ∈ T.sites, g s = s) : v.Γ T (perm g A) = perm g (v.Γ T A) := by
  rw [← v.Γ_move, show T.move g = T by ext1; exacts [funext fun E => On.fixed (T.on_K E) fix, rfl, rfl, Set.EqOn.image_eq_self fix]]

structure Halves (H : General v L) (T U : Frame Ω G P) (w s δ : ℝ) : Prop where
  mem : U ∈ v.frames
  full : Full C w U
  out : ∃ (E : Divisor G P) (S : _) (K₀ K : _) (c : Cancel S K₀ K), K₀ = ⊥ ∧ v.Div E ∧ E.mass = w ∧ S.Countable ∧ T.K E = K ∧ c.n = 2 ∧ c.new = ∅ ∧ c.In v.const.toClass ∧
    HasSize (H.emb c.ψ.graph) s δ ∧ ∀ α : Profile G, c.down (T.K (α.about v.pt)) ≤ U.K (α.about v.pt)

theorem isBase_halves {I : Type*} {l : Filter I} {H : General v L} {T U : I → Frame Ω G P} {c : ℝ} (b : IsBase H c (w * 2) l T) (s0 : 0 ≤ s)
    (h : ∀ δ > 0, ∀ᶠ i in l, Halves H (T i) (U i) w (w * s) δ) : IsBase H (4 * c + s) w l U := by
  have w0 : 0 < w := by linarith [b.pos]
  have c1 := b.one_le
  refine ⟨w0, by linarith, (h 1 one_pos).mono fun i h => ⟨h.mem, h.full.width, h.full.top⟩, fun {ι _ 𝓑 t Λ ε} thick t1 p q => ?_⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos q) (Λ * Nat.card ι)
  filter_upwards [b.frame, b.tilt thick.copies t1 p (by positivity : 0 < ε / 4), h δ δ0] with i ⟨m, width, _⟩ k h B mem σ o target le
  obtain ⟨E, S, _, K, d, rfl, div, mass, cS, e, n, new, const, z, ker⟩ := h.out
  obtain ⟨g, R, fix, -, d₁, d₂, o'⟩ := exists_perm_fresh (U i).countable (cS.union (T i).countable) B
  have oU : On (U i).sitesᶜ (perm g B) := by
    have : (U i).sites ⊆ g '' (U i).sites := fun x m => ⟨x, m, fix x m⟩
    sites
  have f := v.field.perm_mem g target.bdl.1
  have a : v.dom (T i) (perm g B) := ⟨f, by sites⟩
  have Γ : d.down (v.Γ (T i) (perm g B)) = perm g (v.Γ (U i) B) := by
    rw [← Γ_perm fix, ← down_Γ (T := (T i).sub E) d (by simpa) const new (v.sub_mem m div) h.mem (by simpa [width, mass, mul_two] using h.full)
      (fun α => (d.down_mono ((T i).K_anti le_add_self)).trans (ker α)) a ⟨f, oU⟩ (by sites), v.Γ_sub m a div, e, d.down_inf_source]
  have k := k _ ⟨B, mem, target.bdl, g, rfl⟩ σ a.2 (.perm (target.mono (by nlinarith)) g) (le.mono (H.rational.mono fun y r => by
    simp [General.tilt, (v.val y).map_perm g target.bdl.1, H.emb.map_perm g (v.const_val r target.bdl.1)]))
  have cK := e ▸ v.const_K m div
  obtain ⟨Y, y, -, -, eq⟩ := exists_tiltHt p.le Neutral.top (le_top (a := H.emb (v.Γ (T i) (perm g B))))
  have := (hasSize_down (d.pmap H.emb const v.const.bot cK) H.emb.map_bot (X := H.emb (v.Γ (T i) (perm g B))) ⟨Y, y, le_rfl, le_rfl⟩
    ((congrArg (HasSize · _ _) (H.emb.graph_onMap const.1)).mpr z)).tiltHt_le p.le
  rw [← d.pmap_down _ _ _ _ (v.const_Γ ..), Γ, H.emb.map_perm g (v.const_Γ ..), tiltHt_perm, show (d.pmap H.emb const v.const.bot cK).n = 2 from n] at this
  have σ0 := le.nonneg fun _ => tiltHt_nonneg p.le _
  have t0 := sub_nonneg.2 t1
  have x : 0 ≤ (2 * c + s) * t * σ + (t - 1) * (Nat.card ι * (w * s)) := by positivity
  push_cast at this; linarith

end Grand.Value
