import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck Matrix Filter
theorem averaging_of_layerCohomology (ha : LayerCohomology) (tf : InvariantHomomorphismsExtend) : AV := by
  classical
  intro p _ X ι _ _ ρ φ N t m κ _ _ ρ' φ' O w Θ t' m' le nt q j
  obtain ⟨s, -, i1, -, -, inj, su, cm⟩ := ha.2 p X ι ρ φ N t m
  obtain ⟨-, -, i2, -, -, inj', su', -⟩ := ha.2 p X κ ρ' φ' O t' m'
  have nm := normal_of_stable s
  have : Finite (X.Q ⧸ N) := N.quotient_finite_of_isOpen s.1
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (O ⧸ N.subgroupOf O)
  choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).1 ((m.2.2 _).2 (isZeroExtendedHom_dite s.1 (h := fun x : N => φ' k x) ((isZeroExtendedHom_of_homBasis m' k).1.comp continuous_subtype_val)
    fun u v => (isZeroExtendedHom_of_homBasis m' k).2.2 _ (le u.2) _ (le v.2)))
  let R : Matrix ι κ ℚ_[p] := of fun i k => r k i
  have ex : ∀ c c', (∀ y ∈ N, cb φ c y = cb φ c' y) → c = c' := fun c c' e => inj (funext fun y => (em (y ∈ N)).elim (e y) fun n =>
    (((su _).1 ⟨c, rfl⟩).2.1 y n).trans (((su _).1 ⟨c', rfl⟩).2.1 y n).symm)
  have a : ∀ c, ∀ y ∈ N, cb φ (bc R *ᵥ c) y = cb φ' c y := fun c y n => by
    have : ∀ k, φ' k y = ∑ i, r k i * φ i y := fun k => by simpa [n] using (congrFun (hr k) y).symm
    simp only [cb, this, R, mulVec, dotProduct, map_apply, of_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have b : ∀ e, bc R * bc (ρ' e) = bc (ρ e) * bc R := fun e => toLin'.injective (LinearMap.ext fun c => ex _ _ fun y n => by
    simp only [toLin'_apply, ← mulVec_mulVec]
    rw [a _ y n, cb_mulVec_eq_cb_action_inv t, cb_mulVec_eq_cb_action_inv t', a _ _ (s.2 _ y n)])
  have b' := (nt.2 κ ι ρ' ρ t'.1 t.1).1 R (.of_forall fun e => map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (by simpa only [Matrix.map_mul] using b e))
  let P := ∑ x : O ⧸ N.subgroupOf O, bc (ρ (X.j x.out))
  have v : ∀ y : O, bc (ρ (X.j y)) * P = P := fun y => by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm y) _ _ fun x => ?_
    have := i1 _ (Subgroup.mem_subgroupOf.1 <| QuotientGroup.eq.1 ((MulAction.Quotient.coe_smul_out _ y x).trans (QuotientGroup.out_eq' _).symm))
    rw [← Matrix.map_mul, ← map_mul, ← map_mul, ← mul_one (ρ _), ← this, ← map_mul, ← map_mul]
    congr 3
    simp [mul_assoc]
  choose S hS using fun c => show ∃ c', bc R *ᵥ c' = P *ᵥ c by
    obtain ⟨h, ⟨h1, h2⟩, -⟩ := tf X.Q ℂ_[p] N O _ s.1 nm le ((su _).1 ⟨P *ᵥ c, rfl⟩) fun y n x => by
      conv_rhs => rw [← v ⟨y, n⟩⁻¹, ← mulVec_mulVec, cb_mulVec_eq_cb_action_inv t, ← map_inv, action_inclusion_eq_conj]
      simp
    obtain ⟨c', rfl⟩ := (su' _).2 h1
    exact ⟨c', ex _ _ fun y n => (a _ y n).trans (h2 y n)⟩
  let S' : Matrix κ ι ℂ_[p] := of fun k i => S (Pi.single i 1) k
  have e1 : bc R * S' = P := Matrix.ext fun i k => (congrFun (hS (Pi.single k 1)) i).trans (by simp)
  have e2 : S' * bc R = (N.relIndex O : ℂ_[p]) • 1 := toLin'.injective (LinearMap.ext fun c => inj' ((tf X.Q ℂ_[p] N O _ s.1 nm le ((su _).1 ⟨P *ᵥ bc R *ᵥ c, rfl⟩) fun y n x => by
      conv_rhs => rw [← v ⟨y, n⟩⁻¹, ← mulVec_mulVec, cb_mulVec_eq_cb_action_inv t, ← map_inv, action_inclusion_eq_conj]
      simp).unique ⟨(su' _).1 ⟨_, rfl⟩, fun y n => by rw [← a _ y n, toLin'_apply, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, e1]⟩ ⟨(su' _).1 ⟨_, rfl⟩, fun y n => by
      rw [← a _ y n, toLin'_apply, mulVec_mulVec, mulVec_mulVec, Matrix.sum_mul, Matrix.mul_smul, Matrix.mul_one]
      simp [← b, i2, Subgroup.relIndex, Subgroup.index, Nat.cast_smul_eq_nsmul]⟩))
  have e3 := mul_aeval_eq_aeval_mul_of_semiconj b' (Polynomial.X ^ j)
  simp only [Polynomial.aeval_X_pow] at e3
  rw [finsum_eq_sum_of_fintype, ← smul_eq_mul, ← trace_smul, ← one_mul (bc _ * _), ← smul_mul_assoc, ← e2, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, b, Matrix.mul_assoc _ (bc R),
    e3, Matrix.mul_assoc, Matrix.mul_assoc, e1, Finset.mul_sum, Finset.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, map_mul, bc, bc, bc, Matrix.map_mul, mul_assoc, ((cm w Θ nt _).pow_right j).eq]
end ProPGrothendieck.SurfaceGroupOuterActions.C
