import Gln.GaussianModel.AllRanks.Units.ThinDivisorAction
import Gln.GaussianModel.AllRanks.Base.Sizes

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass Function

variable {Ω L : Lin} {ι : Type} [Finite ι] {Λ η ε c w s δ : ℝ}

namespace Jets
section
variable [Ranked Ω] [Ranked L] {Q : Class Ω} {F F' : Auto Ω}

theorem dist_inv (φ : PSpec Q L) (f : Q F.1.graph) (a : Auto L) : dist a⁻¹.1.graph (φ F⁻¹.1.graph) ≤ dist a.1.graph (φ F.1.graph) := by
  rw [Auto.graph_inv, Auto.graph_inv, φ.map_relSymm f]; exact dist_comap_le ..

theorem dist_mul (φ : PSpec Q L) (f : Q F.1.graph) (f' : Q F'.1.graph) (a b : Auto L) :
    dist (a * b).1.graph (φ (F * F').1.graph) ≤ dist a.1.graph (φ F.1.graph) + dist b.1.graph (φ F'.1.graph) := by
  let Z {Ω : Lin} (a b : Auto Ω) : Ω.Sub ((Unit ⊕ Unit) ⊕ Unit) := b.1.graph.comap (Mat.fst.prod 1) ⊓ a.1.graph.relSymm.comap (Mat.snd.prod 1)
  have e {Ω : Lin} (a b : Auto Ω) : (a * b).1.graph = (Z a b).map .fst := Auto.graph_mul a b
  have r {Ω : Lin} [Ranked Ω] (a b : Auto Ω) : rk (Z a b) = 1 := by
    rw [← rk_map_eq (f := .fst), ← e]; · simp
    intro u m z
    have := (Lin.Map.mem_graph.1 (Lin.Sub.mem_comap.1 m.1)).symm
    simp_all [funext_iff]
  have z : Q (Z F F') := Q.inf (Q.comap f') (Q.comap (Q.relSymm f))
  have h₁ : exc (φ (Z F F')) (Z a b) ≤ exc (φ F'.1.graph) b.1.graph + exc (φ F.1.graph) a.1.graph := by
    grw [φ.inf_le (Q.comap f') (Q.comap (Q.relSymm f)), φ.comap_le _ f', φ.comap_le _ (Q.relSymm f), φ.map_relSymm f, excess_inf_inf, excess_comap_le₄,
      excess_comap_le₄, relSymm, relSymm, excess_comap_le₄]
  have h₂ : exc (a * b).1.graph (φ (F * F').1.graph) ≤ exc (Z a b) (φ (Z F F')) := by grw [e, e, ← φ.map_le _ z, excess_map_le₃]
  rw [excess_swap₂ (φ _) (Z a b), φ.rk_eq z, r, r] at h₂
  rw [dist_comm a.1.graph, dist_comm b.1.graph]
  simp only [dist_eq_two_mul_excess, φ.rk_eq f, φ.rk_eq f', φ.rk_eq (Auto.mul_mem f f'), Lin.Map.rk_graph]; linarith

theorem dist_pow (φ : PSpec Q L) (f : Q F.1.graph) (a : Auto L) : ∀ k : ℕ, dist (a ^ k).1.graph (φ (F ^ k).1.graph) ≤ k * dist a.1.graph (φ F.1.graph)
  | 0 => by simp only [pow_zero, Auto.graph_one]; simp
  | k + 1 => by grw [pow_succ, pow_succ, dist_mul φ (Auto.pow_mem f k) f, dist_pow φ f a k, Nat.cast_succ, add_one_mul]

theorem dist_conj (a b x y : Auto L) : dist (x * a * y).1.graph (x * b * y).1.graph ≤ dist a.1.graph b.1.graph := by
  simp only [Auto.graph_mul]; grw [dist_relComp, dist_relComp]; simp

end

theorem exists_sites [Sited Ω] (A : Ω.Sub ι) : ∃ S : Set Site, S.Countable ∧ On Sᶜ A ∧
    ∀ U : Set Site, U.Countable → ∃ g : Equiv.Perm Site, g '' U ⊆ S ∧ (On Uᶜ A → perm g A = A) := by
  classical
  obtain ⟨R, c, o⟩ := exists_on A
  obtain ⟨u, i, new⟩ := Site.exists_new ℕ c
  refine ⟨_, Set.countable_range u, On.compl o (Set.disjoint_left.2 (by simpa)), fun U d => ?_⟩
  obtain ⟨f, j⟩ := Set.countable_iff_exists_injOn.1 d
  obtain ⟨g, e⟩ := Site.exists_extend (d.union c) (f := fun s => if s ∈ U then u (f s) else s) fun x a y b e => by
    simp only at e; split_ifs at e with p q q
    exacts [j p q (i e), (new _ (e ▸ b.resolve_left q)).elim, (new _ (e ▸ a.resolve_left p)).elim, e]
  exact ⟨g, Set.image_subset_iff.2 fun s m => by simp [e s (.inl m), m], fun h => On.fixed (On.inter o h) fun s m => (e s (.inr m.1)).trans (by simp [show s ∉ U from m.2])⟩

end Jets

open Jets

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {H : General v L} {T : Frame Ω G P} {E E' : Divisor G P} {β β' ψ ψ' : Profile G} {σ : G → ℝ} {x : P} {F : Auto Ω}

def General.bases (H : General v L) (c w : ℝ) : Filter (Frame Ω G P) := sSup {l | IsBase H c w l id}

theorem IsBase.tendsto {I : Type*} {l : Filter I} {T : I → Frame Ω G P} (h : IsBase H c w l T) : Tendsto T l (H.bases c w) := le_sSup ⟨h.pos, h.one_le, h.frame, h.tilt⟩

namespace Jets

theorem tendsto_move (g : Frame Ω G P → Equiv.Perm Site) : Tendsto (fun T => T.move (g T)) (H.bases c w) (H.bases c w) :=
  tendsto_iff_comap.2 (sSup_le fun _ h => (IsBase.move h g).tendsto.le_comap)

theorem bases_fills (one : β.mass = 1) : ∀ᶠ T in H.bases c w, Fills v T ((w • β).about x) :=
  eventually_sSup.2 fun _ h => h.frame.mono fun _ k => ⟨k.1, by simpa [h.pos.le, one] using k.2.1.symm, k.2.2⟩

theorem disjoint_of_free (free : Injective fun g : G => g • x) (j : Disjoint ψ ψ') : Disjoint (ψ.about x) (ψ'.about x) := Divisor.disjoint_def.2 fun y => by
  by_contra! n
  obtain ⟨u, a, e⟩ := Divisor.about_pos.1 (Divisor.apply_pos.2 n.1)
  obtain ⟨u', b, e'⟩ := Divisor.about_pos.1 (Divisor.apply_pos.2 n.2)
  obtain rfl := free (e.trans e'.symm)
  exact (Divisor.disjoint_def.1 j u).elim a.ne' b.ne'

theorem disjoint_smul (j : Disjoint ψ ψ') (t : ℝ) : Disjoint (t • ψ) (t • ψ') :=
  Divisor.disjoint_def.2 fun u => (Divisor.disjoint_def.1 j u).imp (by simp +contextual) (by simp +contextual)

variable (H) in
def Smooth (β : Profile G) : Prop := ∃ (β' : Profile G) (s : ℝ), Disjoint β β' ∧ ∀ t > 0, ∃ F : ℕ → Auto Ω,
  HasDivisor v v.base (⇑(t • β) - ⇑(t • β')) atTop F ∧ ∀ δ > 0, ∀ᶠ j in atTop, H.Size (F j).1.graph (t * s) δ

variable (H) in
structure Plenty : Prop where
  free : Injective fun g : G => g • v.base
  dense (γ : Profile G) : ∀ ε > 0, ∃ β, Smooth H β ∧ (γ - β).mass + (β - γ).mass ≤ ε

theorem Plenty.tilt_K (h : Plenty H) (c : ℝ) (γ : Profile G) (p : 0 ≤ Λ) (q : 0 < ε) :
    ∀ᶠ w in 𝓝[>] 0, ∀ᶠ T in H.bases c w, tiltHt Λ (H.emb (T.K ((w • γ).about v.base))) ≤ ε := by
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt (half_pos q) (2 * Λ)
  obtain ⟨β, ⟨β', s, j, k⟩, near⟩ := h.dense γ η pos
  filter_upwards [small (fun w => 6 * c * (w * s + w)) 0 (half_pos q), self_mem_nhdsWithin] with w e (z : 0 < w)
  obtain ⟨F, d, size⟩ := k w z
  refine eventually_sSup.2 fun l (b : IsBase ..) => ?_
  filter_upwards [b.size_K (disjoint_of_free h.free (disjoint_smul j w)) d size pos, b.frame] with T k ⟨m, width, top⟩
  simp only [id] at *
  have u : T.unit * w = 1 := by simpa [top, width, z.le] using (T.rk_K 0).symm
  have t := tiltHt_le_add p (H.emb (T.K ((w • γ).about v.base))) (H.emb (T.K ((w • β).about v.base)))
  have sub (ψ φ : Profile G) : w • ψ - w • φ = w • (ψ - φ) := by ext; simp [z.le, mul_max_of_nonneg, mul_sub]
  grw [H.emb.dist_eq (v.const_K m (v.rational_base.div _)) (v.const_K m (v.rational_base.div _)), T.dist_K_about_le, sub, sub, Divisor.mass_smul, Divisor.mass_smul,
    ← mul_add, ← mul_assoc T.unit, max_eq_left z.le, u, near, k.tiltHt_le p] at t
  linarith

theorem excMod_poles {B} (h : IsEquation v x ψ ψ' F B ε) : v.excMod (ψ'.about x) (ker .fst) B ≤ (2 + ψ'.mass) * ε := by
  obtain ⟨R, c, o⟩ := exists_on F.1.graph
  obtain ⟨T, m, e, d⟩ := v.exists_frame (ψ.mass + ε + ψ'.mass) c
  replace o := On.compl o d
  have w : (ψ'.about x).mass ≤ T.width := by rw [Divisor.mass_about]; linarith [h.nonneg, ψ.mass_nonneg]
  have b : v.dom T B := ⟨h.bdl.1, h.on o⟩
  have k : v.dom T (ker .fst : Ω.Sub (Unit ⊕ Unit)) := by in_class
  have a := v.exc_reduce_sections_le_h1 m w b h.bdl
  rw [Curve.Var.h1, h.h0_eq (by simp [e])] at a
  have l : (T.K (ψ'.about x)).prod (T.K (ψ.about x)) ≤ v.reduce T (ψ'.about x) (ker .fst) := by
    rw [Lin.Sub.ker, comap_fst, v.reduce_prod m w (Class.bot _) (Class.top _), v.reduce_const m w (Class.top _) (Class.top _)]
    exact Lin.Sub.prod_mono (by simpa using v.K_le_reduce (ι := Unit) m w (Class.bot _)) (le_sup_of_le_right (by simpa using T.K_le _))
  have t := excess_triangle₄ (v.reduce T (ψ'.about x) B) (v.Γ T B ⊔ (T.K (ψ'.about x)).pow _) (v.reduce T (ψ'.about x) (ker .fst))
  rw [Roch.excess_sup_of_le₂ (v.K_le_reduce m w k)] at t
  refine le_of_mul_le_mul_left ?_ T.unit_pos
  rw [← v.excess_reduce m w k b, excess_swap₂, v.rk_reduce m w k, v.rk_reduce m w b, rk_ker_fst, Divisor.mass_about]
  linarith [(excess_mono₃ le_rfl l).trans (h.excess_sections_le m o), mul_le_mul_of_nonneg_left (abs_le.1 h.rk_near).1 (Roch.cell_nonneg T ψ')]

theorem Smooth.hasParams (h : Smooth H β) (free : Injective fun g : G => g • v.base) (one : β.mass = 1) (p : 0 ≤ Λ) :
    ∃ s, ∀ w > 0, HasParams H ((w • β).about v.base) Λ (w * s) := by
  obtain ⟨β', s, j, k⟩ := h
  refine ⟨s + 1, fun w z S c ε q => ?_⟩
  have mass : (w • β).mass = w := by simp [one, z.le]
  obtain ⟨η, pos, h₀, h₁, h₂, h₃, h₄⟩ := (eventually_mem_nhdsWithin.and <| (small ((1 + w) * ·) 0 q).and <| (small id 0 z).and <| (small id 0 q).and <| (small ((2 + w) * ·) 0 (mul_pos z q)).and <|
    small (fun η => Λ * (η + η)) 0 z).exists
  simp only [id, zero_add] at h₁ h₂ h₃ h₄
  obtain ⟨F, d, size⟩ := k w z
  obtain ⟨i, ⟨B, b⟩, size⟩ := (((neg_sub (⇑(w • β)) _ ▸ d.inv).isEquation (disjoint_of_free free (disjoint_smul j w)).symm pos).and (size η pos)).exists
  obtain ⟨g, o⟩ := exists_on_compl c B
  have e := b.mass_eq.trans mass
  have t := b.ht_near
  have k : perm g (ker .fst : Ω.Sub (Unit ⊕ Unit)) = ker .fst := by simp
  refine ⟨_, o, (TargetLe.mono ⟨b.bdl, fun _ => b.target⟩ ?_).perm g, ?_, by simpa using b.rk_near.trans h₂, ?_, ?_,
    (((size.inv.move b.bdl.1 ((dist_comm ..).trans_le b.dist_le)).perm g).le Λ p).trans (by linarith)⟩
  · rw [Divisor.mass_about]; linarith
  · rw [e] at t; rw [v.ht_perm, Divisor.mass_about]
    linarith [(abs_le.1 t).2, mul_le_mul_of_nonneg_left (abs_le.1 b.rk_near).2 z.le]
  · rw [← k, ← Hom.map_inf, Emb.rk_eq]; exact b.rk_ker_fst.trans h₂
  · rw [← k, v.excMod_perm g (by in_class) b.bdl.1, Divisor.mass_about]; exact (excMod_poles b).trans (by rwa [mass])

theorem Smooth.exists_small (h : Smooth H β) (free : Injective fun g : G => g • v.base) (one : β.mass = 1) (c : ℝ) (p : 0 < Λ) (q : 0 < ε) :
    ∃ θ > 0, ∀ w ≤ θ, ∀ A : Ω.Sub (Unit ⊕ Unit), H.Size A θ θ → HasDiv v v.base 0 A θ θ →
      ∀ᶠ T in H.bases c w, On T.sitesᶜ A → tiltHt Λ (H.emb (v.reduce T ((w • β).about v.base) A)) ≤ ε := by
  obtain ⟨s, par⟩ := h.hasParams free one p.le
  obtain ⟨θ, _, k⟩ := Jets.exists_small (H := H) (I := Frame Ω G P) (Unit ⊕ Unit) c s p q
  obtain ⟨θ, pos, rfl⟩ : ∃ θ' > 0, θ' + Λ * θ' = θ := ⟨θ / (1 + Λ), by positivity, by field_simp⟩
  have le : θ ≤ θ + Λ * θ := le_add_of_nonneg_right (by positivity)
  refine ⟨θ, pos, fun w lt A size div => eventually_sSup.2 fun l (b : IsBase ..) => ?_⟩
  obtain ⟨Y, y, hY, dY⟩ := (hasDiv_zero v.rational_base).1 div
  obtain ⟨S, n, o, g⟩ := exists_sites A
  choose g sub fix using fun T : Frame Ω G P => g _ T.countable
  have mass : ((w • β).about v.base).mass = w := by simp [one, b.pos.le]
  have d := v.rational_base.div (w • β)
  filter_upwards [k (mass.symm ▸ b.move g) (.of_forall sub) n (mass.symm ▸ par w b.pos) d (by linarith) size.field o (size.le Λ p.le) y (hY.trans le) (dY.trans le),
    b.frame] with T k ⟨m, e, _⟩ o
  simp only [id] at *
  have c := v.const_reduce m (mass.trans e.symm).le ⟨size.field, o⟩ d
  rwa [← fix T o, v.reduce_move m (mass.trans e.symm).le ⟨size.field, o⟩, H.emb.map_perm _ c, tiltHt_perm] at k

theorem excMod_triangle (E : Divisor G P) (X Y Z : Ω.Sub ι) : v.excMod E X Z ≤ v.excMod E X Y + v.excMod E Y Z := by
  simp only [v.excMod_eq, ← mul_add]; exact mul_le_mul_of_nonneg_left (excess_triangle₄ ..) E.mass_nonneg

theorem exists_auto_near (h : HasDiv v x (⇑ψ - ⇑ψ') F.1.graph s δ) (j : Disjoint (ψ.about x) E) (j' : Disjoint (ψ'.about x) E) (d : v.Div E) (f : Fills v T E)
    (a : v.dom T F.1.graph) : ∃ m : Auto Ω, v.const m.1.graph ∧ dist m.1.graph (v.reduce T E F.1.graph) ≤ 4 * ((s + (ψ.mass + 3 * E.mass) * δ) / E.mass) := by
  obtain ⟨B, b, hB, dB⟩ := h.exists_bundle_divisorHeight_le
  obtain ⟨R, c, o⟩ := exists_on B
  obtain ⟨U, m, e, new⟩ := v.exists_frame (ψ.mass + E.mass) c
  replace o : v.dom U B := ⟨b.1, On.compl o new⟩
  have n := ψ.mass_nonneg; have w := f.pos; have u := U.unit_pos
  have le : E.mass ≤ U.width := by linarith
  have r : rk (v.reduce T E F.1.graph) = 1 := (f.spec.rk_eq a).trans (by simp)
  have key (p : Mat (Unit ⊕ Unit) Unit) (i : Mat Unit (Unit ⊕ Unit)) (φ : Profile G) (j : Disjoint (φ.about x) E) (mass : ψ.mass = φ.mass)
      (l : ((U.K (ψ'.about x)).prod (U.K (ψ.about x))).map p = U.K (φ.about x)) (z : ∀ X : Ω.Sub _, rk (X.map p) + rk (X.comap i) = rk X) (inj : F.1.graph.comap i = ⊥) :
      rk ((v.reduce T E F.1.graph).comap i) ≤ (s + (ψ.mass + 3 * E.mass) * δ) / E.mass := by
    have k (T) : v.dom T (ker p : Ω.Sub _) := by in_class
    have a₁ := le_rk_of_divHt (ψ := ψ) (ψ' := ψ') h.1 m b o.2
    set Z := v.Γ U B ⊓ ((U.K (ψ'.about x)).pow Unit).prod ((U.K (ψ.about x)).pow Unit)
    have a₂ : rk (B ⊓ ker p) ≤ δ := by
      linarith [rk_le_rk_add_excess (B ⊓ ker p) (F.1.graph ⊓ ker p), excess_inf_right_le B F.1.graph (ker p), excess_le_dist₂ B F.1.graph, rk_exact p F.1.graph, z F.1.graph,
        (congrArg rk inj).trans rk_bot]
    have a₃ : rk (Z ⊓ ker p) ≤ _ := (rk_mono (inf_le_inf_right _ inf_le_left)).trans (Theta.rk_Γ_ker m (w.le.trans le) o p)
    have a₄ : rk (Z.map p) ≤ U.unit * v.excMod E B (ker p) := by
      have t : Z.map p ⊓ U.K E ≤ U.K (φ.about x) ⊓ U.K E := inf_le_inf_right _ ((Lin.Sub.map_mono _ inf_le_right).trans (by simp [l]))
      rw [← U.K_add j, U.K_eq_bot (E := _ + _).2 (by simp [e, mass]), le_bot_iff] at t
      have y := v.reduce_le_comap m le (k U) (Class.bot _) le_rfl
      rw [v.reduce_const m le (Class.bot _) (Class.bot _), Frame.mark, bot_inf_eq, sup_bot_eq, pow_unit] at y
      rw [← v.excess_reduce m le o (k U)]
      exact le_trans (by rw [← Ideals.excess_map_eq_excess_comap₅, excess_eq_rank_sub_rank_inf₂, t, rk_bot, sub_zero]) (excess_mono₃ (a := Z) (inf_le_left.trans (v.Γ_le_reduce m le o)) y)
    have a₅ := excMod_triangle (v := v) E B F.1.graph (ker p)
    grw [v.excMod_le E b.1 a.1, excess_le_dist₂, dB, f.excMod_eq a (k T), f.const (A := ker p) (by in_class) (k T).2, ← Ideals.excess_map_eq_excess_comap₅, excess_bot₂] at a₅
    have a₆ := (abs_le.1 ((abs_rk_sub_le ..).trans dB)).1
    rw [Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one] at a₆; rw [e] at a₁ a₃
    rw [le_div_iff₀ w, eq_sub_of_add_eq' (z _), r]
    refine le_of_mul_le_mul_left ?_ u
    linarith [rk_exact p Z, mul_le_mul_of_nonneg_left a₂ (show 0 ≤ U.unit * (ψ.mass + E.mass) by positivity), mul_le_mul_of_nonneg_left a₅ u.le,
      mul_le_mul_of_nonneg_left hB u.le, mul_le_mul_of_nonneg_left a₆ (mul_pos u w).le]
  obtain ⟨θ, c, bij, near⟩ := v.rich.exists_bijective_near (v.const_reduce f.mem f.mass.le a d)
  refine ⟨.ofMap θ bij, c, near.trans ?_⟩
  rw [r, Nat.card_unique, Nat.cast_one]
  linarith [key .fst .inr ψ' j' h.mass_eq (by simp) rk_map_fst_add (by simp),
    key .snd .inl ψ j rfl (by simp) rk_map_snd_add ((relPreimage_bot _).symm.trans ((Lin.Map.injective_iff _).1 (Auto.bijective F).1))]

theorem eventually_auto_near (free : Injective fun g : G => g • x) (j : ∀ u, 0 < β u → σ u = 0) (q : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ (F : Auto Ω) T,
    HasDiv v x σ F.1.graph θ θ → Fills v T (β.about x) → v.dom T F.1.graph → ∃ m : Auto Ω, v.const m.1.graph ∧ dist m.1.graph (v.reduce T (β.about x) F.1.graph) ≤ ε := by
  obtain ⟨ψ, ψ', rfl⟩ | n := em (∃ ψ ψ' : Profile G, ⇑ψ - ⇑ψ' = σ)
  swap; exact .of_forall fun _ _ _ h => let ⟨_, _, e, _⟩ := h.exists_profiles; (n ⟨_, _, e⟩).elim
  have e : ⇑ψ - ⇑ψ' = ⇑(ψ - ψ') - ⇑(ψ' - ψ) := by ext u; simp; grind
  have d : Disjoint (ψ - ψ') β ∧ Disjoint (ψ' - ψ) β := by
    constructor <;> exact Divisor.disjoint_def.2 fun u => or_iff_not_imp_right.2 fun n => by simp [sub_eq_zero.1 (j u (Divisor.apply_pos.2 n))]
  filter_upwards [small (fun θ => 4 * ((θ + ((ψ - ψ').mass + 3 * (β.about x).mass) * θ) / (β.about x).mass)) 0 q] with θ l F T h f a
  exact (exists_auto_near (e ▸ h) (disjoint_of_free free d.1) (disjoint_of_free free d.2) (h.1.div _) f a).imp fun _ h => ⟨h.1, by linarith [h.2]⟩

theorem dist_reduce_reduce {A : Ω.Sub (Unit ⊕ Unit)} (h : HasDiv v x 0 A s δ) (f : Fills v T E) (f' : Fills v T E') (a : v.dom T A) :
    dist (v.reduce T E A) (v.reduce T E' A) ≤ 2 * (δ + T.unit * s) := by
  obtain ⟨B, b, o, hB, dB⟩ : ∃ B, v.Subbundle₃ B ∧ On T.sitesᶜ B ∧ v.ht B ≤ s ∧ dist A B ≤ δ := by
    obtain ⟨B, b, l, d⟩ := (hasDiv_zero h.1).1 h
    obtain ⟨g, e, o⟩ := exists_perm_off T.countable a.2 B
    exact ⟨_, by simpa, o, by simpa, by rwa [← e, Emb.dist_eq, dist_comm]⟩
  have k {E} (f : Fills v T E) : dist (v.reduce T E A) (v.Γ T B) ≤ δ + T.unit * s := by
    refine (dist_triangle _ (v.reduce T E B) _).trans (add_le_add ((f.spec.dist_le a ⟨b.1, o⟩).trans dB) ?_)
    rw [dist_comm, dist_of_le (v.Γ_le_reduce f.mem f.mass.le ⟨b.1, o⟩), ← f.spec_apply, f.spec.rk_eq ⟨b.1, o⟩, v.rk_Γ f.mem ⟨b.1, o⟩]
    linarith [mul_le_mul_of_nonneg_left ((v.le_ht b T.width).trans hB) T.unit_pos.le, congr($(f.mass ▸ f.unit_mul) * rk B)]
  linarith [(dist_triangle_right ..).trans (add_le_add (k f) (k f'))]

def Fills.reductionsAtHeight (f : Fills v T E) (H : General v L) (d : v.Div E) : PSpec (v.dom T) L :=
  ⟨fun A => H.emb (v.reduce T E A), fun a => (H.emb.rk_eq (v.const_reduce f.mem f.mass.le a d)).trans (f.spec.rk_eq a),
    fun a b l => H.emb.toPPoint.le_comap (v.const_reduce f.mem f.mass.le a d) (v.const_reduce f.mem f.mass.le b d) (f.spec.le_comap a b l)⟩

variable (H β σ) in
structure IsCell : Prop where
  smooth : Smooth H β
  mass : β.mass = 1
  apart : Disjoint (tsupport β) (tsupport σ)

variable {ρ : G → InvertibleMatrixClass L} {Θ : ℕ → Auto Ω}

theorem IsCell.mixes (b : IsCell H β σ) (h : Plenty H) (t : H.IsTheta σ ρ s Θ) (c : ℝ) (p : 0 < Λ) (q : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ w in 𝓝[>] 0, ∀ᶠ j in atTop,
    ∀ᶠ T in H.bases c w, (∀ j, On T.sitesᶜ (Θ j).1.graph) → ∀ a : Auto L, dist a.1.graph (H.emb (v.reduce T ((w • β).about v.base) (Θ j).1.graph)) ≤ η →
      Mixes Λ β ρ (matrixClass a) ε := by
  filter_upwards [small ((46 * Λ + 6) * ·) 0 q, self_mem_nhdsWithin] with η le (z : 0 < η)
  obtain ⟨θ, pos, k⟩ := b.smooth.exists_small h.free b.mass c p z
  obtain ⟨N, near⟩ := t.eventually_near pos
  have div := t.divisor.eventually (half_pos pos) (half_pos pos)
  obtain ⟨i, ge, di, val⟩ := ((eventually_ge_atTop N).and (div.and (t.values β.hasCompactSupport b.apart _ (half_pos z)))).exists
  obtain ⟨n, γ, mix⟩ := exists_mixes (H := H) h.free b.mass (t.field i) (by simp) p.le z fun u l => (val u (subset_tsupport _ l.ne')).trans_lt (half_lt_self z)
  obtain ⟨ζ, pζ, lt⟩ := exists_pos_mul_lt z n
  filter_upwards [mix, eventually_all.2 fun k => h.tilt_K c (γ k) p.le pζ, Ioc_mem_nhdsGT pos] with w mix ker lw
  filter_upwards [eventually_ge_atTop N, div] with j ge' dj
  filter_upwards [k w lw.2 _ (near j ge' i ge).1 (by simpa only [add_neg_cancel, add_halves] using dj.mul di.inv), eventually_all.2 ker,
    bases_fills (x := v.base) b.mass] with T k ker f o a da
  have dom (j) : v.dom T (Θ j).1.graph := ⟨t.field j, o j⟩
  obtain ⟨m, dm, mix⟩ := mix T f (o i) ((Finset.sum_le_sum fun k _ => ker k).trans (by simpa using lt.le))
  let φ := f.reductionsAtHeight H (v.rational_base.div _)
  have d := (dist_mul φ (dom j) (Auto.inv_mem (dom i)) a m⁻¹).trans (add_le_add da ((dist_inv φ (dom i) m).trans dm))
  have := (tiltHt_le_add p.le ..).trans (add_le_add (k (Auto.mul_mem (o j) (Auto.inv_mem (o i)))) (mul_le_mul_of_nonneg_left d p.le))
  simpa only [inv_mul_cancel_right] using (mix.mul p.le (a * m⁻¹)).mono (by linarith)

theorem IsCell.auto_near (b : IsCell H β σ) (h : Plenty H) (t : H.IsTheta σ ρ s Θ) (w : ℝ) (q : 0 < η) : ∀ᶠ j in atTop, ∀ T, Fills v T ((w • β).about v.base) →
    On T.sitesᶜ (Θ j).1.graph → ∃ a : Auto L, dist a.1.graph (H.emb (v.reduce T ((w • β).about v.base) (Θ j).1.graph)) ≤ η := by
  obtain ⟨θ, k, pos⟩ := ((eventually_auto_near (v := v) (β := w • β) (σ := σ) h.free
    (fun u l => image_eq_zero_of_notMem_tsupport (b.apart.notMem_of_mem_left (subset_tsupport _ (right_ne_zero_of_mul l.ne')))) q).and eventually_mem_nhdsWithin).exists
  filter_upwards [t.divisor θ pos] with j d T f o
  obtain ⟨m, c, l⟩ := k _ T d.2 f ⟨d.1, o⟩
  exact ⟨.map H.emb.toPHom m, by rwa [Auto.graph_map _ c, H.emb.dist_eq c (v.const_reduce f.mem f.mass.le ⟨d.1, o⟩ (v.rational_base.div _))]⟩

theorem cross (b : IsCell H β σ) (b' : IsCell H β' σ) (h : Plenty H) (t : H.IsTheta σ ρ s Θ) (c : ℝ) (p : 0 < Λ) (q : 0 < ε) :
    ∀ᶠ w in 𝓝[>] 0, ∃ θ > 0, ∀ᶠ T in H.bases c w, ∀ (F : Auto Ω) (m m' : Auto L), v.dom T F.1.graph → HasDiv v v.base σ F.1.graph θ θ →
      dist m.1.graph (H.emb (v.reduce T ((w • β).about v.base) F.1.graph)) ≤ θ → dist m'.1.graph (H.emb (v.reduce T ((w • β').about v.base) F.1.graph)) ≤ θ →
      ∃ a a' : Auto L, matrixClass (m * m'⁻¹) = matrixClass (a * a'⁻¹) ∧ Mixes Λ β ρ (matrixClass a) ε ∧ Mixes Λ β' ρ (matrixClass a') ε := by
  obtain ⟨η, z, le, k, k'⟩ := (eventually_mem_nhdsWithin.and <| (small (fun η => Λ * (3 * η)) 0 (half_pos q)).and <|
    (b.mixes h t c p (half_pos q)).and (b'.mixes h t c p q)).exists
  filter_upwards [k, k', self_mem_nhdsWithin] with w k k' (pw : 0 < w)
  obtain ⟨θ, pos, lt⟩ := (eventually_mem_nhdsWithin.and (small ((6 + 4 * w⁻¹) * ·) 0 (ε := η) z)).exists
  obtain ⟨j, k, k', n, n', dj⟩ := (k.and <| k'.and <| (b.auto_near h t w z).and <| (b'.auto_near h t w z).and (t.divisor.eventually pos pos)).exists
  obtain ⟨R, cR, oR⟩ := exists_on_family fun j => (Θ j).1.graph
  choose g new using fun T : Frame Ω G P => Site.exists_disjoint T.countable cR
  refine ⟨θ, pos, ?_⟩
  have fills := (bases_fills (H := H) (c := c) (w := w) (x := v.base) b.mass).and (bases_fills (x := v.base) b'.mass)
  filter_upwards [(tendsto_move g).eventually (k.and (k'.and fills)), fills] with T ⟨k, k', f, f'⟩ old F m m' dom div dm dm'
  have copy {β : Profile G} {m : Auto L} (f : Fills v T (β.about v.base)) (d : dist m.1.graph (H.emb (v.reduce T (β.about v.base) F.1.graph)) ≤ θ) :
      dist (Auto.copy (g T) m).1.graph (H.emb (v.reduce (T.move (g T)) (β.about v.base) (Auto.copy (g T) F).1.graph)) ≤ θ := by
    rwa [Auto.graph_copy, Auto.graph_copy, v.reduce_move f.mem f.mass.le dom, H.emb.map_perm _ (v.const_reduce f.mem f.mass.le dom (v.rational_base.div _)), Emb.dist_eq]
  replace dm := copy old.1 dm; replace dm' := copy old.2 dm'
  replace div := Auto.graph_copy (g T) F ▸ div.perm (g T)
  replace dom : v.dom (T.move (g T)) (Auto.copy (g T) F).1.graph := Auto.graph_copy (g T) F ▸
    ⟨v.field.perm_mem _ dom.1, by rw [Frame.move_sites, ← Equiv.image_compl]; exact On.image dom.2 _⟩
  rw [← matrixClass_copy (g T), map_mul, map_inv]
  generalize Auto.copy (g T) F = F, Auto.copy (g T) m = m, Auto.copy (g T) m' = m' at *
  have o (j) : On (T.move (g T)).sitesᶜ (Θ j).1.graph := On.compl (oR j) (new T).symm
  have dΘ : v.dom (T.move (g T)) (Θ j).1.graph := ⟨t.field j, o j⟩
  obtain ⟨a, da⟩ := n _ f (o j); obtain ⟨a', da'⟩ := n' _ f' (o j)
  have dg := Auto.mul_mem (Auto.inv_mem dΘ) dom
  have x := dist_reduce_reduce (neg_add_cancel σ ▸ dj.inv.mul div) f f' dg
  rw [← H.emb.dist_eq (v.const_reduce f.mem f.mass.le dg (v.rational_base.div _)) (v.const_reduce f.mem f'.mass.le dg (v.rational_base.div _)),
    show (T.move (g T)).unit = w⁻¹ from eq_inv_of_mul_eq_one_left (by simpa [pw.le, b.mass] using f.unit_mul)] at x
  let φ := f.reductionsAtHeight H (v.rational_base.div _); let φ' := f'.reductionsAtHeight H (v.rational_base.div _)
  have y := (dist_mul φ (Auto.inv_mem dΘ) dom a⁻¹ m).trans (add_le_add ((dist_inv φ dΘ a).trans da) dm)
  have y' := (dist_mul φ' (Auto.inv_mem dΘ) dom a'⁻¹ m').trans (add_le_add ((dist_inv φ' dΘ a').trans da') dm')
  have d := (dist_conj _ _ a (m'⁻¹ * a')).trans ((dist_triangle4 ..).trans (add_le_add (add_le_add y x) ((dist_comm ..).trans_le y')))
  rw [dist_comm, show a * (a'⁻¹ * m') * (m'⁻¹ * a') = a by group] at d
  exact ⟨_, a', congrArg matrixClass (by group), ((k o a da).move p.le (ε := 3 * η) (d.trans (by linarith))).mono (by linarith), k' o a' da'⟩

end Jets
end Grand
