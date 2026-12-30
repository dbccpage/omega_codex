import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Covering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.ExponentialNaturality

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem finrank_eq_and_range_eq_of_count {C A U U' W : Type} [Field C] [AddCommGroup A] [Module C A] [AddCommGroup U] [Module C U] [AddCommGroup U'] [Module C U'] [AddCommGroup W] [Module C W]
    [FiniteDimensional C U] [FiniteDimensional C U'] (P : A →ₗ[C] U) (P' : A →ₗ[C] U') (Φ : A →ₗ[C] W) (T : Submodule C W) [FiniteDimensional C T] {g m : ℕ}
    (hU : Module.finrank C U = g + g) (hU' : Module.finrank C U' = m) (hT : Module.finrank C T ≤ g + m) (sur : Function.Surjective (P.prod P')) (le : LinearMap.range Φ ≤ T)
    (k : ∀ l, Φ l = 0 → P' l = 0) (hK : Module.finrank C ((LinearMap.ker Φ).map P) ≤ g) : Module.finrank C ((LinearMap.ker Φ).map P) = g ∧ LinearMap.range Φ = T := by
  obtain ⟨σ, hσ⟩ := (P.prod P').exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sur)
  have e (u) : (P (σ u), P' (σ u)) = u := LinearMap.congr_fun hσ u
  have r := (Φ ∘ₗ σ).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, hU, hU'] at r
  have l1 : LinearMap.range (Φ ∘ₗ σ) ≤ LinearMap.range Φ := LinearMap.range_comp_le_range _ _
  have l2 := Submodule.finrank_mono (l1.trans le)
  have l3 : Module.finrank C (LinearMap.ker (Φ ∘ₗ σ)) ≤ Module.finrank C ((LinearMap.ker Φ).map P) :=
    LinearMap.finrank_le_finrank_of_injective (f := (P ∘ₗ σ).restrict (p := LinearMap.ker (Φ ∘ₗ σ)) (q := (LinearMap.ker Φ).map P) fun u m => ⟨σ u, m, rfl⟩)
      ((injective_iff_map_eq_zero _).2 fun u h => Subtype.ext (by
        have : P (σ u) = 0 := congrArg Subtype.val h
        rw [← e u, this, k _ u.2]; rfl))
  refine ⟨by omega, le.antisymm ?_⟩
  rw [← Submodule.eq_of_le_of_finrank_le (l1.trans le) (by omega)]
  exact l1
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au}
theorem pl_of_pm_homomorphismSpace {V : X.ValuationRings} {w w' : X.Ω} (h : IsParameterWithDlog t B V w w') : IsPlaceTrivialOnConstants ℚ_[p] V := h.elim (·.1.1) (·.1)
theorem eq_zero_of_ev_eq_zero_off_finite (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) {f : X.Ω} (h : ∀ V ∈ X.PP t Bᶜ, X.ev V f = 0) : f = 0 := by
  by_contra n
  obtain ⟨-, a, b⟩ := (ev p X hp).2 t ht
  obtain ⟨z, h1, h2⟩ := ((b f n).and hB.compl_mem_cofinite).exists
  obtain ⟨V, m⟩ := (a z).1
  exact ((valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 (h1 V m)).2 (h V (PP_mono (by simpa using h2) m))
theorem residues_eq_of_values_eq (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) {n : ℕ} {a : Fin n → ℂ_[p]} {G : Fin n → X.Ω} {F : X.Ω} (hG : ∀ i, ChartFunctionCondition t B J (G i)) (hF : ChartFunctionCondition t B J F)
    (h : ∀ V ∈ X.PP t Bᶜ, ∑ i, a i * X.ev V (G i) = X.ev V F) {W w w'} (m : IsParameterWithDlog t B W w w') : ∑ i, a i * X.ev W (w' * G i) = X.ev W (w' * F) := by
  have key (φ : Module.Dual (Qb p) ℂ_[p]) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (u : X.Ω) (h1 : ∀ i, u * G i ∈ V) (h2 : u * F ∈ V) :
      φ (∑ i, a i * X.ev V (u * G i) - X.ev V (u * F)) = X.ev V (u * (∑ i, X.c (φ (a i)) * G i - X.c (φ 1) * F)) := by
    have h3 (i) : X.c (φ (a i)) * (u * G i) ∈ V := mul_mem (c_mem_valuationSubring v _) (h1 i)
    have s (x : ℂ_[p]) (y : Qb p) : φ (x * y) = φ x * y := by rw [coe_Qb_eq_algebraMap, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_left_comm u]
    rw [place_ev_sub v (sum_mem fun i _ => h3 i) (mul_mem (c_mem_valuationSubring v _) h2), place_ev_sum v _ _ fun i _ => h3 i, place_ev_c_mul v _ h2, map_sub, map_sum, ← s, one_mul]
    simp only [s, place_ev_c_mul v _ (h1 _)]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (Qb p)]
  intro φ
  rw [key φ (pl_of_pm_homomorphismSpace m) w' (fun i => (hG i).2.2 _ _ _ m) (hF.2.2 _ _ _ m), eq_zero_of_ev_eq_zero_off_finite ev hp ht hB (f := _ - _) fun V v => ?_, mul_zero, place_ev_zero (pl_of_pm_homomorphismSpace m)]
  have := key φ v.1 1 (fun i => by simpa using (hG i).2.1 V v) (by simpa using hF.2.1 V v)
  simp only [one_mul] at this
  rw [← this, h V v, sub_self, map_zero]
theorem norm_residue_le_of_nm (w0 : W0) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) (nB : B.Nonempty) {G : X.Ω} {η : ℝ} (hG : ChartFunctionCondition t B J G) (h0 : 0 ≤ η) (h : PlaceFunctionBoundCondition t B (X.ev · G) η)
    {W w w'} (m : IsParameterWithDlog t B W w w') : ‖X.ev W (w' * G)‖ ≤ η := by
  obtain ⟨n, c, co, ne⟩ := proTwoSectionsEllipticCurve_of_base w0 p X hp t B ht hB nB
  obtain ⟨i, hi⟩ := boundaryPlacesOnCharts_of_hypothesis w0 p X hp t B n c co W w w' m
  obtain ⟨a, aB, ⟨b, hb⟩, nr⟩ := ne i
  have sb : (c i).Y0 ⊆ X.PP t Bᶜ := co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  have bd := ((((w0.gm p X hp (c i)).1 ((t - X.c a) * G) ⟨η, h0⟩).2.1 ?_) W hi).2
  swap
  · filter_upwards [eventually_cofinite_ne 0] with z z0 hz V v
    have y : V ∈ (c i).Y0 := PP_mono (by simpa using ⟨hz, z0⟩) v
    obtain ⟨b', hb', l⟩ := h V (sb y)
    rw [place_ev_mul v.1 (sub_mem (sb y).2.1 (c_mem_valuationSubring v.1 _)) (hG.2.1 V (sb y)), place_ev_sub v.1 (sb y).2.1 (c_mem_valuationSubring v.1 _), placeValue_const v.1, norm_mul, mul_comm]
    refine le_trans ?_ l
    simpa using mul_le_mul_of_nonneg_left (nr V y b' hb') (norm_nonneg (X.ev V G))
  have v := hi.1
  have mG := hG.2.2 _ _ _ m
  rcases m with ⟨m, rfl, rfl⟩ | ⟨-, m, rfl, rfl⟩
  · have z : X.ev W ((c i).τ 0) = 0 := by
      by_contra z
      exact (sb ⟨hi.1, hi.2.1, hi.2.2, z⟩).2.2 m.2.2
    have : X.ev W t = a := by
      rcases hb with hb | hb
      · rw [hb, place_ev_add v (c_mem_valuationSubring v _) (mul_mem (c_mem_valuationSubring v _) hi.2.1), place_ev_c_mul v _ hi.2.1, z, placeValue_const v, mul_zero, add_zero]
      · have τ0 : (c i).τ 0 ≠ 0 := fun e => (c i).tr (e ▸ isAlgebraic_zero)
        have e : (t - X.c a) * (c i).τ 0 = X.c b := by rw [hb]; field_simp; ring
        have := congrArg (X.ev W) e
        rw [place_ev_mul v (sub_mem m.2.1 (c_mem_valuationSubring v _)) hi.2.1, z, mul_zero, placeValue_const v] at this
        rw [hb, ← this, map_zero, zero_div, add_zero, placeValue_const v]
    rwa [this]
  · have t0 : t ≠ 0 := fun e => m (e ▸ zero_mem _)
    have q := inv_mem_and_ev_inv_eq_zero_of_notMem v m
    have e : (t - X.c a) * G = -(-t * G) + X.c a * (t⁻¹ * (-t * G)) := by field_simp; ring
    rw [e, place_ev_add v (neg_mem mG) (mul_mem (c_mem_valuationSubring v _) (mul_mem q.1 mG)), place_ev_c_mul v _ (mul_mem q.1 mG), place_ev_mul v q.1 mG, q.2, place_ev_neg v mG] at bd
    rwa [zero_mul, mul_zero, add_zero, norm_neg] at bd
theorem unipotent_eq_one_iff {x : ℂ_[p]} : !![1, x; 0, 1] = 1 ↔ x = 0 :=
  ⟨fun h => by simpa using congrFun (congrFun h 0) 1, fun h => by rw [h, Matrix.one_fin_two]⟩
theorem homomorphismSpace_rc (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) {l : X.Au → ℂ_[p]} : IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) ↔ (∀ s ∈ J, ∀ s' ∈ J, l (s * s') = l s + l s') ∧
    (∀ ε > 0, AutomorphismCondition X fun s => ‖l s‖ ≤ ε) ∧ ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → l s = 0 := by
  refine ⟨fun k => ⟨fun s a s' b => ?_, fun ε e => ?_, fun V m s a b => unipotent_eq_one_iff.1 (k.2.2.2.2.2.2 V m s a b).2⟩, fun k => ⟨h.1, h.2.1, h.2.2.1, unipotent_eq_one_iff.2 ?_, fun s a s' b => ?_, fun ε e => ?_,
    fun V m s a b => ⟨(h.2.2.2.2.2.2 V m s a b).1, unipotent_eq_one_iff.2 (k.2.2 V m s a b)⟩⟩⟩
  · simpa [add_comm] using congrFun (congrFun (k.2.2.2.2.1 s a s' b) 0) 1
  · exact (k.2.2.2.2.2.1 ε e).imp fun S a => ⟨a.1, fun s m => by simpa using (a.2 s m).2 0 1⟩
  · simpa using k.1 1 J.one_mem 1 J.one_mem
  · simp [k.1 s a s' b, add_comm]
  · obtain ⟨S, a, b⟩ := h.2.2.2.2.2.1 ε e
    obtain ⟨T, a', b'⟩ := k.2.1 ε e
    refine ⟨S ∪ T, a.union a', fun s m => ⟨(b s (Fx_le_Fx_of_subset (by grind) m)).1, fun i j => ?_⟩⟩
    have := b' s (Fx_le_Fx_of_subset (by grind) m)
    fin_cases i <;> fin_cases j <;> simp [this, e.le]
theorem gm_and_homomorphismSpace {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (b : AutomorphismCondition X Q) : AutomorphismCondition X fun s => P s ∧ Q s := by
  obtain ⟨S, a, a'⟩ := a
  obtain ⟨T, b, b'⟩ := b
  exact ⟨S ∪ T, a.union b, fun s m => ⟨a' s (Fx_le_Fx_of_subset (by grind) m), b' s (Fx_le_Fx_of_subset (by grind) m)⟩⟩
theorem gm_imp {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (h : ∀ s, P s → Q s) : AutomorphismCondition X Q := a.imp fun _ a => ⟨a.1, fun s m => h s (a.2 s m)⟩
theorem homomorphismSpace_gm_of_rc (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) : AutomorphismCondition X (· ∈ J) := (h.2.2.2.2.2.1 1 one_pos).imp fun _ a => ⟨a.1, fun s m => (a.2 s m).1⟩
theorem homomorphismSpace_congr_of_rc (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) {l l' : X.Au → ℂ_[p]} (k : IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1])) (e : ∀ s ∈ J, l' s = l s) : IsUnramifiedContinuousRep X t B J (fun s => !![1, l' s; 0, 1]) := by
  rw [homomorphismSpace_rc h] at k ⊢
  exact ⟨fun s a s' b => by rw [e _ a, e _ b, e _ (mul_mem a b), k.1 s a s' b], fun ε z => gm_imp (gm_and_homomorphismSpace (homomorphismSpace_gm_of_rc h) (k.2.1 ε z)) fun s a => e s a.1 ▸ a.2,
    fun V m s a b => (e s (h.2.2.2.2.2.2 V m s a b).1).trans (k.2.2 V m s a b)⟩
def unipotentHomSpace (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) : Submodule ℂ_[p] (X.Au → ℂ_[p]) where
  carrier := {l | IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1])}
  zero_mem' := (homomorphismSpace_rc h).2 ⟨by simp, fun ε e => gm_imp (homomorphismSpace_gm_of_rc h) fun _ _ => by simpa using e.le, by simp⟩
  add_mem' {l l'} k k' := by
    replace k := (homomorphismSpace_rc h).1 k
    replace k' := (homomorphismSpace_rc h).1 k'
    exact (homomorphismSpace_rc h).2 ⟨fun s a s' b => by simp only [Pi.add_apply, k.1 s a s' b, k'.1 s a s' b]; ring,
      fun ε z => gm_imp (gm_and_homomorphismSpace (k.2.1 ε z) (k'.2.1 ε z)) fun s a => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.1 a.2),
      fun V m s a b => by simp [k.2.2 V m s a b, k'.2.2 V m s a b]⟩
  smul_mem' u l k := by
    replace k := (homomorphismSpace_rc h).1 k
    refine (homomorphismSpace_rc h).2 ⟨fun s a s' b => by simp only [Pi.smul_apply, k.1 s a s' b, smul_add],
      fun ε z => gm_imp (k.2.1 (ε / (‖u‖ + 1)) (by positivity)) fun s a => ?_, fun V m s a b => by simp [k.2.2 V m s a b]⟩
    rw [le_div_iff₀ (by positivity)] at a
    rw [Pi.smul_apply, norm_smul]
    nlinarith [norm_nonneg (l s)]
def cornerLinearMap (c : CornerRules) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) : unipotentHomSpace h →ₗ[ℂ_[p]] (X.PP t Bᶜ → ℂ_[p]) where
  toFun l V := cr X t 1 l V
  map_add' l l' := funext fun V => by simpa using (((c p X hp t B J V V.2).2 1 l l').1 l.2 l'.2).2 1
  map_smul' u l := funext fun V => by
    have z := (((c p X hp t B J V V.2).2 1 0 0).1 (unipotentHomSpace h).zero_mem (unipotentHomSpace h).zero_mem).2 1
    have := (((c p X hp t B J V V.2).2 1 l 0).1 l.2 (unipotentHomSpace h).zero_mem).2 u
    simp only [one_smul, add_zero, one_mul, left_eq_add] at z this
    simpa [z] using this
theorem homomorphismSpace_cr_of_rc (c : CornerRules) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) {l l' : X.Au → ℂ_[p]} (e : ∀ s ∈ J, l' s = l s) {V} (v : V ∈ X.PP t Bᶜ) : cr X t 1 l' V = cr X t 1 l V := by
  unfold cr
  rw [((c p X hp t B J V v).1 2 _ _).1 (gm_imp (homomorphismSpace_gm_of_rc h) fun s a => by rw [e s a])]
end
end ProPGrothendieck.PadicSimpsonCocycles
