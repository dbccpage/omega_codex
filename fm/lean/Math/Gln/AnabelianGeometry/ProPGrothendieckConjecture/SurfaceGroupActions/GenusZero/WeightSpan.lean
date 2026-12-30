import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.SumOfConjugates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.TransformationFormula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.WeightEigenfunctions

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom EventuallyMatrixRelation exists_isZeroExtendedHom_restrict exists_gl_columns_mem_of_span_top ho_conj_eq_of_inv_mul_mem conjugateSum ho_conjugateSum_and_conj_invariant galois_smul_eq_galoisExtendCompletion map_pow_eq_nsmul_of_additive_on_subgroup map_one_eq_zero_of_additive_on_subgroup invariantHomomorphismsExtend_holds)
open scoped Classical

theorem cb_galois_smul₂ {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] (φ : ι → X.Q → ℚ_[p]) (σ : padicAbsGaloisGroup p) (c : ι → ℂ_[p]) (q : X.Q) :
    cb φ (fun i => σ • c i) q = σ • cb φ c q := by
  have : ∀ a, galoisExtendCompletion σ (algebraMap ℚ_[p] ℂ_[p] a) = algebraMap ℚ_[p] ℂ_[p] a := padicAbsGalois_smul_algebraMap σ
  simp only [cb, galois_smul_eq_galoisExtendCompletion, map_sum, Algebra.smul_def, map_mul, this]

theorem exists_diagonal_of_mul_self_eq_neg {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (Θ : Matrix ι ι K) (h : Θ * Θ = -Θ) :
    ∃ (w : ι → ℤ) (P : GL ι K), (∀ i, w i = 0 ∨ w i = -1) ∧ Θ * P.1 = P.1 * diagonal (fun i => (w i : K)) := by
  obtain ⟨P, hP⟩ := exists_gl_columns_mem_of_span_top {u : ι → K | ∃ k : ℤ, (k = 0 ∨ k = -1) ∧ Θ *ᵥ u = (k : K) • u} (by
    intro c _
    have ec : c = (-(Θ *ᵥ c)) + (c + Θ *ᵥ c) := by abel
    rw [ec]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨-1, Or.inr rfl, ?_⟩) (Submodule.subset_span ⟨0, Or.inl rfl, ?_⟩)
    · rw [mulVec_neg, mulVec_mulVec, h, neg_mulVec, neg_neg]; simp
    · rw [mulVec_add, mulVec_mulVec, h, neg_mulVec]; simp)
  choose w hw e using hP
  refine ⟨w, P, hw, ?_⟩
  ext k i
  rw [mul_diagonal, mul_comm]
  exact congrFun (e i) k

theorem span_weight_zero_or_one_homs (hA : LayerCohomologyBasis) {p : ℕ} [Fact p.Prime] {X : Fr p} {ii : X.Q →* X.J} (hi : IsFibreMap X ii) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {O' : Subgroup X.Q} (hT : TransformsBy₂ ρ φ) (hH : IsHomomorphismBasis O' φ) (O : OpenSubgroup X.Q) (hO : O' ≤ O.toSubgroup)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (a : Γ →* X.E) (ha : Continuous a) (B : Set Γ) (r : Γ → padicAbsGaloisGroup p) (w : ι → ℤ) (hw : ∀ i, w i = 0 ∨ w i = -1)
    (hN : EventuallyMatrixRelation B r (fun e => ρ (a e)) fun c P P' => P' = P * diagonal fun i => c ^ w i) (f : O →* Multiplicative ℂ_[p]) (hf : Continuous f) :
    (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
      ∀ᶠ e in nhds (1 : Γ), e ∈ B → ∀ u v : O, (v : X.Q) = X.κ (a e) u → ψ v = zC p (padicCyclotomicChar (r e)) ^ m * r e • ψ u} := by
  obtain ⟨-, -, hb, hfu⟩ := hA.2 p X ι ρ φ O' hT hH
  have hn : O'.Normal := (hfu ii hi).1
  have : Finite (X.Q ⧸ O') := Subgroup.quotient_finite_of_isOpen O' hH.1
  have : O'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup)
  have n0 : (O'.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have m0 : (Fintype.card (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨P, hP⟩ := hN
  let ψ : ι → X.F := fun i => cb φ fun k => P.1 k i
  have hψ : ∀ i, IsZeroExtendedHom O' (ψ i) := fun i => (hb _).mp ⟨_, rfl⟩
  choose h hh eh using fun i => (invariantHomomorphismsExtend_holds X.Q ℂ_[p] O' O.toSubgroup _ hH.1 hn hO (ho_conjugateSum_and_conj_invariant (hψ i)).1 (ho_conjugateSum_and_conj_invariant (hψ i)).2).exists
  have pw : ∀ i (u : X.Q), u ∈ O → (O'.index : ℂ_[p]) * h i u = conjugateSum O' O.toSubgroup (ψ i) (u ^ O'.index) := by
    intro i u hu
    rw [← eh i _ (Subgroup.pow_index_mem O' u), map_pow_eq_nsmul_of_additive_on_subgroup _ _ (hh i).2.2 hu, nsmul_eq_mul]
  obtain ⟨F, hF, eF⟩ := exists_isZeroExtendedHom_restrict O' O.toSubgroup hH.1 hO (fun u => (f u).toAdd) hf (fun u v => by simp)
  obtain ⟨c, hc⟩ := (hb _).mpr hF
  have eF' : ∀ q, F q = ∑ i, (P⁻¹.1 *ᵥ c) i * ψ i q := by
    intro q
    have : c = ∑ i, (P⁻¹.1 *ᵥ c) i • fun k => P.1 k i := by
      funext k
      have : (P.1 *ᵥ (P⁻¹.1 *ᵥ c)) k = c k := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [← this, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hc]
    conv_lhs => rw [this]
    change ntL φ _ q = _
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul]
    rfl
  have e : (fun u : O => (f u).toAdd) = ∑ i, ((Fintype.card (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) : ℂ_[p])⁻¹ * (P⁻¹.1 *ᵥ c) i) • fun u : O => h i u := by
    funext u
    apply mul_left_cancel₀ n0
    apply mul_left_cancel₀ m0
    have e1 : conjugateSum O' O.toSubgroup F (u ^ O'.index) = Fintype.card (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) * (O'.index * (f u).toAdd) := by
      unfold conjugateSum
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine (eF (y.out⁻¹ * (show O.toSubgroup from u) ^ O'.index * y.out) (hn.conj_mem' _ (Subgroup.pow_index_mem O' (u : X.Q)) _)).trans ?_
      change (f ((show O from y.out)⁻¹ * u ^ O'.index * (show O from y.out))).toAdd = _
      simp
    rw [← e1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    unfold conjugateSum
    simp only [eF']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := pw i u u.2
    unfold conjugateSum at this
    rw [← Finset.mul_sum, ← this]
    field_simp
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(hh i).1.comp continuous_subtype_val, fun u v => (hh i).2.2 _ u.2 _ v.2, (-w i).toNat, by have := hw i; omega, ?_⟩)
  have ev : ∀ᶠ e in nhds (1 : Γ), ∀ y : O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup, (y.out : X.Q)⁻¹ * X.κ (a e) y.out ∈ O' := by
    refine eventually_all.mpr fun y => ?_
    have : Continuous fun e : Γ => (y.out : X.Q)⁻¹ * X.κ (a e) y.out :=
      continuous_const.mul (X.con.2.2.comp (ha.prodMk continuous_const))
    exact this.continuousAt.preimage_mem_nhds (hH.1.mem_nhds (by simp))
  filter_upwards [hP, ev] with e hP ev hB u v huv
  have c0 : zC p (padicCyclotomicChar (r e) : ℤ_[p]) ≠ 0 := ((padicCyclotomicChar (r e)).isUnit.map (zC p)).ne_zero
  have rule : ∀ q, ψ i (X.κ (a e) q) = zC p (padicCyclotomicChar (r e)) ^ (-w i).toNat * r e • ψ i q := by
    intro q
    have h1 := combination_rep_mulVec_apply hT (a e) (fun k => r e • P.1 k i) (X.κ (a e) q)
    have h2 : (bc (ρ (a e)) *ᵥ fun k => r e • P.1 k i) = zC p (padicCyclotomicChar (r e)) ^ w i • fun k => P.1 k i := by
      funext k
      have := congrFun (congrFun (hP hB) k) i
      rw [mul_diagonal, mul_comm] at this
      exact this
    rw [h2, action_inv_action, cb_galois_smul₂, show cb φ = ntL φ from rfl, map_smul] at h1
    have h3 : zC p (padicCyclotomicChar (r e)) ^ w i * ψ i (X.κ (a e) q) = r e • ψ i q := h1
    rw [← h3, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ c0, show (((-w i).toNat : ℕ) : ℤ) + w i = 0 by have := hw i; omega, zpow_zero, one_mul]
  apply mul_left_cancel₀ n0
  have h4 : (O'.index : ℂ_[p]) * r e • h i u = r e • ((O'.index : ℂ_[p]) * h i u) := by
    rw [galois_smul_eq_galoisExtendCompletion, galois_smul_eq_galoisExtendCompletion, map_mul, map_natCast]
  rw [mul_left_comm, h4, pw i u u.2, pw i v v.2, huv, ← map_pow]
  unfold conjugateSum
  rw [galois_smul_eq_galoisExtendCompletion, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← galois_smul_eq_galoisExtendCompletion, ← rule, ← ho_conj_eq_of_inv_mul_mem (hψ i) (ev y), map_mul, map_mul, map_inv]

theorem ZW1_of_DC_HA : StableNormalLevels → LayerCohomologyBasis → WeightsFromOperators := by
  intro hD hA p _ X i hi E _ _ pr S a Θ hpr h2 hN O f hf
  obtain ⟨N, hNO, hNo, hNn, hNs, -, -⟩ := hD p X O.toSubgroup O.isOpen
  obtain ⟨d, ρ, φ, hT, hH⟩ := hA.1 p X N ⟨hNo, hNs⟩
  obtain ⟨w, P, hw, hP⟩ := exists_diagonal_of_mul_self_eq_neg _ (h2 _ ρ φ N hT hH)
  have hR := ((hA.2 p X _ ρ φ N hT hH).2.2.2 i hi).2.1
  exact span_weight_zero_or_one_homs hA hi hT hH O hNO pr hpr S a w hw (hN _ ρ hR w P hP) f hf

end ProPGrothendieck.SurfaceGroupOuterActions.K
