import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.ClassImageUpToCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.NonHyperelliptic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.WeightOneInjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Punctures.WeightZeroKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {A₀ : Cu X Y₀.Q} {n : ℕ} {l : Fin n → Y.Q → ℂ_[p]} {g : Fin n → X.Ω}
theorem six_le_card_forms_and_basePointFree {h : ℕ} {x : Ix h → Y.Q} (sx : Y.IsSurfaceSystemOf ⊤ x) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (h6 : 6 ≤ h) (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) :
    6 ≤ n ∧ (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ H ∈ Submodule.span (Qb p) (Set.range g), A.IsRegularAtPlace ⊤ H V) ∧ ∀ V : A.P, (fun i => X.ev V (g i)) ≠ 0 := by
  have hp := Y.odd
  obtain ⟨L, hL, _, _, _, rfl⟩ := sx.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sx.1 k.2
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  obtain ⟨d0, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  have k : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ H, A.Lw ⊤ H ∧ (V ∈ X.PP A.t A.Bᶜ → X.ev V H ≠ 0) ∧ (V ∉ X.PP A.t A.Bᶜ → A.IsRegularAtPlace ⊤ H V) := fun V v => by
    obtain ⟨P, a⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V).1 v
    obtain ⟨ω, o, b, c⟩ := exists_regular_differential_ord_eq_zero (by omega) P
    have l := (lw (ω / _)).2 (by rw [div_mul_cancel₀ _ d0]; exact (mem_formSubspaceOfDivisor_iff _ _).2 (.inr b))
    have q := And.intro (div_ne_zero o d0) ((congrArg _ (div_mul_cancel₀ ω d0)).trans c)
    exact ⟨_, l, fun w => (eval_ne_zero_iff_ord_mul_differential_eq_zero hp nc hL tL a l w).2 q, fun w => (rg_iff_ordw_eq_zero hp nc hL tL a l v w).2 q⟩
  refine ⟨?_, fun V v => (k V v).imp fun H q => ⟨(sp _).1 q.1, fun w w' m => q.2.2 (exists_pm_iff_pl_and_notMem_PP.1 ⟨w, w', m⟩).2 w w' m⟩, fun V o => ?_⟩
  · have r := riemann_roch₂ (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)
    rw [dm_WW_eq_finrank_WS, dim_riemannRoch_zero] at r
    have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) := .span_of_finite _ (Set.finite_range _)
    have a := LinearMap.finrank_le_finrank_of_injective (f := (L.val.toLinearMap ∘ₗ LinearMap.mulRight (Qb p) (dx (Qb p) L ⟨A.t, tL⟩)⁻¹).restrict (p := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L))
      (q := Submodule.span (Qb p) (Set.range g)) fun ω m => (sp _).1 ((lw (ω * _⁻¹)).2 (by rwa [inv_mul_cancel_right₀ d0])))
      fun a b e => Subtype.ext (mul_right_cancel₀ (inv_ne_zero d0) (Subtype.ext (congrArg Subtype.val e :)))
    have b := finrank_range_le_card (R := Qb p) g
    simp [deg] at r
    rw [Set.finrank, Fintype.card_fin] at b
    omega
  · obtain ⟨H, a, b, -⟩ := k V V.2.1
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 a)
    exact b V.2 (by simp [(eval_sum_smul_of_mem V.2.1 c fun i => ((sp _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 V).2, fun i => show X.ev V (g i) = 0 from congrFun o i])
variable (A₀ A) in
def isWeightPreservingLinear (v : (Y.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]) : Prop := (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ (a : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → v (a • l + m) = a • v l + v m) ∧ ∀ k l, A.HasWeight₂ ⊤ k l → A₀.HasWeight₂ ⊤ k (v l)
variable {v : (Y.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]}
theorem map_sum_smul_of_isWeightPreservingLinear (h : isWeightPreservingLinear A A₀ v) {I : Type} (T : Finset I) {l : I → Y.Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) (b : I → ℂ_[p]) : v (∑ i ∈ T, b i • l i) = ∑ i ∈ T, b i • v (l i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using h.1 0 (d1_zero _) 1 0 (d1_zero _)
  | cons i T _ o => rw [Finset.sum_cons, Finset.sum_cons, h.1 _ (z i) _ _ (cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ T z b).1, o]
theorem near_exists_galois_action_top (tg : A.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Y.Q) := ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1
theorem isWeightPreservingLinear_of_isInjectiveLinearOnHoms (tg : A.IsProPGroupOfCurve₂) (q : IsInjectiveLinearOnHoms A₀ A v) : isWeightPreservingLinear A A₀ v := by
  refine ⟨fun l z => (q.1 l z).2.2, fun k l w => ⟨(q.1 l w.1).1, nearOne_mono (nearOne_and (nearOne_and q.2 w.2) (near_exists_galois_action_top tg)) fun s ⟨⟨a, b⟩, κ, c, _⟩ μ d u _ => ?_⟩⟩
  obtain ⟨k1, k2⟩ := a μ κ d c l w.1
  have := (q.1 (X.res s • l) (e1_gal _ w.1 fun u _ => (map_one (galoisRingHom₂ _)).symm)).2.2 (zC p (X.χ s) ^ k) 0 (d1_zero _)
  rw [add_zero, show v 0 = 0 by simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _), add_zero, k2, ← show l ∘ κ = zC p (X.χ s) ^ k • X.res s • l from funext fun v => b κ c v trivial, k1] at this
  exact congrFun this u
theorem wv_sum_and_bz_sum_eq_ev_sum (h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) (a : Fin n → Qb p) :
    A.HasWeight₂ ⊤ 1 (∑ i, (a i : ℂ_[p]) • l i) ∧ ∀ V, A.bz 1 (∑ i, (a i : ℂ_[p]) • l i) V = X.ev V (∑ i, a i • g i) := by
  obtain ⟨z, b⟩ := cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ .univ (fun i => (h i).1.1) fun i => (a i : ℂ_[p])
  refine ⟨⟨z, nearOne_mono (nearOne_and (nearOne_forall fun i => (h i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (a i))) fun s o κ k u m => ?_⟩, fun V => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ k u m, o.2 i]; ring
  · rw [b, (eval_sum_smul_of_mem V.2.1 a fun i => (h i).2.1.2.1 V).2]
    simp [(h _).2.2, PadicComplex.coe_eq, Algebra.smul_def]
variable (A) in
theorem exists_coeffs_formValue_weightPreserving (tg : A.IsProPGroupOfCurve₂) : ∃ (n : ℕ) (l : Fin n → Y.Q → ℂ_[p]) (g : Fin n → X.Ω), LinearIndependent (Qb p) g ∧ (∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) ∧
    (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) ∧ (∀ c, A.HasWeight₂ ⊤ 1 c → ∃ b : Fin n → Qb p, c = ∑ i, (b i : ℂ_[p]) • l i) ∧
    ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], ∀ (Y₀ : ClosedProPSurfaceGroup p) (A₀ : Cu X Y₀.Q) v, A₀.IsProPGroupOfCurve₂ → isWeightPreservingLinear A A₀ v → ∀ V, A₀.bz 1 (v c) V = ∑ i, b i * A₀.bz 1 (v (l i)) V := by
  obtain ⟨m, n, e, l, g, li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X Y.odd _ A tg ⟨⊤, Subgroup.normal_top⟩
  refine ⟨n, l, g, li, sp, fun i => ⟨(hl i).1, (sp _).2 (Submodule.subset_span ⟨i, rfl⟩), (hl i).2⟩, fun c w => (exists_eq_sum_of_wv Y.odd (near_exists_galois_action_top tg) (fun i => (he i).1) (fun i => (hl i).1) un w).imp
    fun b k => funext fun u => by simpa using k u, fun c z => ?_⟩
  obtain ⟨⟨a, b⟩, k, -⟩ := un c z
  refine ⟨b, fun Y₀ A₀ v t0 M V => ?_⟩
  rw [show c = ∑ i, Sum.elim a b i • Sum.elim e l i from funext fun u => by simpa using k u trivial, map_sum_smul_of_isWeightPreservingLinear M _ (fun i => i.rec (fun i => (he i).1.1) fun i => (hl i).1.1),
    (cocycle_finset_sum_and_form_sum (A := A₀) Y.odd co_holds ⊤ .univ (l := fun i => v (Sum.elim e l i)) (fun i => i.rec (fun i => (M.2 _ _ (he i).1).1) fun i => (M.2 _ _ (hl i).1).1) _).2]
  simp [fun i => bz_eq_zero_of_weight_zero t0 ⊤ (M.2 _ _ (he i).1)]
theorem exists_logForms_of_weightPreserving_image (tg : A.IsProPGroupOfCurve₂) (t0 : A₀.IsProPGroupOfCurve₂) (q : IsInjectiveLinearOnHoms A₀ A v) (li : LinearIndependent (Qb p) g) (h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) :
    ∃ G : Fin n → X.Ω, LinearIndependent (Qb p) G ∧ (∀ f ∈ Submodule.span (Qb p) (Set.range G), A₀.Lw ⊤ f) ∧ ∀ i, A₀.HasWeight₂ ⊤ 1 (v (l i)) ∧ A₀.Lw ⊤ (G i) ∧ ∀ V, A₀.bz 1 (v (l i)) V = X.ev V (G i) := by
  obtain ⟨m, l', g', -, sp, h', r, -⟩ := exists_coeffs_formValue_weightPreserving A₀ t0
  have M := isWeightPreservingLinear_of_isInjectiveLinearOnHoms tg q
  choose b e using fun i => r _ (M.2 _ _ (h i).1)
  have k : ∀ i, A₀.HasWeight₂ ⊤ 1 (v (l i)) ∧ A₀.Lw ⊤ (∑ j, b i j • g' j) ∧ ∀ V, A₀.bz 1 (v (l i)) V = X.ev V (∑ j, b i j • g' j) := fun i =>
    ⟨M.2 _ _ (h i).1, (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩), e i ▸ (wv_sum_and_bz_sum_eq_ev_sum h' _).2⟩
  refine ⟨_, Fintype.linearIndependent_iff.2 fun a o => Fintype.linearIndependent_iff.1 li a ?_, fun f m => (sp _).2 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (sp _).1 (k i).2.1) m), k⟩
  obtain ⟨w, c⟩ := wv_sum_and_bz_sum_eq_ev_sum k a
  obtain ⟨w', c'⟩ := wv_sum_and_bz_sum_eq_ev_sum h a
  have := eq_zero_of_weightOne_of_form_eq_zero t0 w (funext fun V => by rw [c, o, place_ev_zero V.2.1]; simp)
  rw [← map_sum_smul_of_isWeightPreservingLinear M _ fun i => (h i).1.1] at this
  rw [(q.1 _ w'.1).2.1 this] at c'
  refine eq_zero_of_ev_eq_zero_off_finite ev_holds₂ Y.odd A.mp.rc.1 A.mp.rc.2.1 fun V m => (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 ((c' ⟨V, m⟩).symm.trans ?_)
  simpa using congrFun (cocycle_finset_sum_and_form_sum (A := A) Y.odd co_holds ⊤ ∅ (fun i => (h i).1.1) 0).2 _
theorem mem_span_of_values_eq_sum (h : ∀ i (V : A.P), g i ∈ V.1) {G : X.Ω} {b : Fin n → ℂ_[p]} (m : ∀ V : A.P, G ∈ V.1) (e : ∀ V : A.P, X.ev V G = ∑ i, b i * X.ev V (g i)) : G ∈ Submodule.span (Qb p) (Set.range g) := by
  obtain ⟨φ, k⟩ := (Algebra.linearMap (Qb p) ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap (Qb p) ℂ_[p]).injective)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => φ (b i), sub_eq_zero.1 (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ Y.odd A.mp.rc.1 A.mp.rc.2.1 fun V v => ?_)⟩
  have a := eval_sum_smul_of_mem v.1 (fun i => φ (b i)) fun i => h i ⟨V, v⟩
  rw [place_ev_sub v.1 a.1 (m ⟨V, v⟩), a.2, ← show φ (X.ev V G) = X.ev V G from LinearMap.congr_fun k _, e ⟨V, v⟩, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [coe_Qb_eq_algebraMap, mul_comm (b i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem line_of_goodForm (tg : A.IsProPGroupOfCurve₂) {L : Y.Q → ℂ_[p]} {G : X.Ω} {m : ℕ} {V : Fin m → A.P} (hb : IsBoundedHom ⊤ L) (wv : A.HasWeight₂ ⊤ 1 L) (e : ∀ W, A.bz 1 L W = X.ev W G) (gd : A.Gd ⊤ G) (ze : ∀ W : A.P, X.ev W G = 0 ↔ ∃ i, A.AreConjugatePlaces₂ ⊤ (V i) W)
    (key : ∀ (i : Fin 4 → Fin m), ∀ c ∈ L '' (⊤ : Subgroup Y.Q), A.IsBoundaryOfFourPointClass ⊤ L (V ∘ i) c → i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3) : A.StableLineWithZeros ⊤ L V := by
  have hp := Y.odd
  refine ⟨⟨hb, wv, fun i => ?_⟩, fun j z ψ c ow nz zc h => ?_, key⟩
  · obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
    have e2 : ∀ W : A.P, jt D ![G] ![1] W 0 = A.bz 1 L W := fun W => by simp [jt, e]
    obtain ⟨ρ, b, sh, bd⟩ := orderOfZeroOfForms_holds p X hp _ _ _ _ _ (co_mp A.mp ⊤ (q := id) continuousOn_id fun _ _ _ _ => rfl) 1 ![G] ![1] D 1 hD
      (fun i => by simpa using ⟨gd.1.1, fun W o => gd.1.2.1 ⟨W, o⟩, fun W w w' o => (gd.1.2.2 W w w' o).1⟩) (V i) (V i).2 fun j hj => by
        obtain rfl : j = 0 := by omega
        rw [e2, e, (ze _).2 ⟨i, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩]; simp
    exact ⟨ρ, b, sh, fun W o => e2 W ▸ bd W o⟩
  · have e4 : ∀ W, A.bz ψ.1 (ψ.1 - 1) W = z * X.ev W G := fun W => by
      rw [(j_R.2.2.2.2 p X hp _ A ⟨⊤, Subgroup.normal_top⟩ tg).2 L j z ψ hb ow, ← e]; rfl
    refine unramifiedParameter_statement_holds p X hp _ A ⊤ _ ψ.1 c z tg gd nz zc e4 fun W o => ?_
    obtain ⟨i, cj⟩ := (ze W).1 o
    exact form_zero_at_conjugate_place hp co_holds ⊤ zc cj (h i) (by rw [e4, o]; simp)
end ProPGrothendieck.HyperbolicCurves
