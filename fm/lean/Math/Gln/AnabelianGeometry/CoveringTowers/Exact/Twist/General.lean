import Gln.AnabelianGeometry.CoveringTowers.Exact.Defs
import Gln.AnabelianGeometry.CoveringTowers.Example.Transvections

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix hiding transvection
open Polynomial Symplectic Topology

namespace General

section Discriminant

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def discriminant (A : Matrix ι ι R) : R :=
  (A - 1).det * resultant A.charpoly (derivative A.charpoly) (Fintype.card ι) (Fintype.card ι - 1)

theorem map_discriminant (f : R →+* S) (A : Matrix ι ι R) :
    f (discriminant A) = discriminant (f.mapMatrix A) := by
  rw [discriminant, map_mul, f.map_det, map_sub, map_one, ← resultant_map_map, ← derivative_map,
    ← charpoly_map]
  rfl

theorem discriminant_ne_zero_iff {F : Type*} [Field F] [CharZero F] {A : Matrix ι ι F} :
    discriminant A ≠ 0 ↔ (A - 1).det ≠ 0 ∧ A.charpoly.Separable := by
  rw [discriminant, mul_ne_zero_iff, Separable, ← isUnit_resultant_iff_isCoprime A.charpoly_monic,
    natDegree_derivative, charpoly_natDegree_eq_dim, isUnit_iff_ne_zero]

theorem continuous_discriminant [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (discriminant : Matrix ι ι R → R) :=
  ((discriminant (mvPolynomialX ι ι R)).continuous_eval.comp
    (continuous_pi fun i : ι × ι => continuous_id.matrix_elem i.1 i.2)).congr fun A =>
      (map_discriminant _ _).trans (congrArg _ (mvPolynomialX_mapMatrix_eval A))

theorem exists_discriminant_eq_eval (j : ℕ) (A B : Matrix ι ι R) :
    ∃ q : R[X], ∀ t, discriminant ((A + t • B) ^ j) = q.eval t := by
  refine ⟨discriminant ((A.map C + (X : R[X]) • B.map C) ^ j), fun t => ?_⟩
  rw [← coe_evalRingHom, map_discriminant, map_pow]
  congr 2
  ext
  simp [-X_mul_C]

end Discriminant

variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_finiteIndex {l E : Type*} [Fintype l] [DecidableEq l] [Group E]
    {r : E →* Matrix (l ⊕ l) (l ⊕ l) ℚ_[p]}
    (hr : ∀ v : l ⊕ l → ℤ_[p], ∃ s, r s = transvection (algebraMap ℤ_[p] ℚ_[p] ∘ v) 1)
    {f : Matrix (l ⊕ l) (l ⊕ l) ℚ_[p] → ℚ_[p]} (hf : ∀ A B, ∃ q : ℚ_[p][X], ∀ t, f (A + t • B) = q.eval t)
    (U : Subgroup E) [U.Normal] [U.FiniteIndex] {e : E} (hU : ∀ u ∈ U, f (r (e * u)) = 0)
    {B : Matrix (l ⊕ l) (l ⊕ l) ℚ_[p]} (hB : B ∈ symplecticGroup l ℚ_[p]) : f (r e * B) = 0 := by
  let P (D : Matrix (l ⊕ l) (l ⊕ l) ℚ_[p]) := ∀ u ∈ U, f (r (e * u) * D) = 0
  let H : Submonoid (Matrix (l ⊕ l) (l ⊕ l) ℚ_[p]) :=
    { carrier := {B | ∀ D, P D → P (B * D)}
      one_mem' D hD := by rwa [one_mul]
      mul_mem' h h' D hD := by rw [mul_assoc]; exact h _ (h' D hD) }
  have hH (v : l ⊕ l → ℤ_[p]) : Example.IsDirection H (algebraMap ℤ_[p] ℚ_[p] ∘ v) := by
    intro a D hD u hu
    obtain ⟨s, hs⟩ := hr v
    generalize algebraMap ℤ_[p] ℚ_[p] ∘ v = w at hs ⊢
    obtain ⟨q, hq⟩ : ∃ q : ℚ_[p][X], ∀ t, f (r (e * u) * (transvection w t * D)) = q.eval t := by
      simpa only [transvection_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] using hf _ _
    rw [hq, q.eq_zero_of_infinite_isRoot, eval_zero]
    refine Set.infinite_of_injective_forall_mem (Nat.cast_injective.comp
      (mul_right_injective₀ (Subgroup.FiniteIndex.index_ne_zero (H := U)))) fun k => ?_
    have := hD _ (mul_mem hu (pow_mem (U.pow_index_mem s) k))
    rwa [← mul_assoc, map_mul, ← pow_mul, map_pow, hs, Example.transvection_pow, mul_one, mul_assoc,
      hq] at this
  suffices B ∈ H by simpa using this 1 (by simpa only [P, mul_one]) 1 U.one_mem
  refine Example.symplecticGroup_le_of_isDirection (fun v => ?_) hB
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) v
  choose w hw using hb
  convert (hH w).smul (algebraMap ℤ_[p] ℚ_[p] b)⁻¹
  rw [eq_inv_smul_iff₀ (IsLocalization.map_units ℚ_[p] b).ne_zero]
  exact funext fun i => (hw i).symm

theorem exists_similitude (g : ℕ) {m : ℚ_[p]} (hm : ‖m‖ = 1) {j : ℕ} (hj : 0 < j) :
    ∃ D, D * J (Fin g) ℚ_[p] * Dᵀ = m • J (Fin g) ℚ_[p] ∧ discriminant (D ^ j) ≠ 0 := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  have hx₀ : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx)
  let a : Fin g ⊕ Fin g → ℤ := Sum.elim (fun i => i + 1) fun i => -(i + 1)
  let d (i : Fin g ⊕ Fin g) : ℚ_[p] := Sum.elim (fun _ => m) 1 i * x ^ a i
  have hd (i) : ‖d i‖ = ‖x‖ ^ a i := by cases i <;> simp [d, hm]
  have key {y z : ℚ_[p]} (h : y ^ j = z ^ j) : ‖y‖ = ‖z‖ :=
    (pow_left_inj₀ (norm_nonneg y) (norm_nonneg z) hj.ne').1 (by simpa only [norm_pow] using congr(‖$h‖))
  have hinj := zpow_right_injective₀ (one_pos.trans hx) hx.ne'
  refine ⟨diagonal d, ?_, ?_⟩
  · have (i : Fin g) : d (.inl i) * d (.inr i) = m := by
      simp only [d, a, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_mul, _root_.zpow_neg]
      exact mul_inv_cancel_right₀ (zpow_ne_zero _ hx₀) m
    ext (i | i) (k | k) <;> by_cases h : i = k <;> simp [J, h, this, mul_comm (d (.inr _))]
  rw [discriminant_ne_zero_iff, diagonal_pow, ← diagonal_one, diagonal_sub, det_diagonal, charpoly_diagonal,
    separable_prod_X_sub_C_iff, Finset.prod_ne_zero_iff]
  refine ⟨fun i _ h => ?_, fun i k h => ?_⟩
  · have : a i = 0 := hinj (by simpa [hd] using key ((sub_eq_zero.1 h).trans (one_pow j).symm))
    cases i <;> simp only [a, Sum.elim_inl, Sum.elim_inr] at this <;> omega
  · have : a i = a k := hinj (by simpa [hd] using key h)
    cases i <;> cases k <;> simp only [a, Sum.elim_inl, Sum.elim_inr] at this <;> grind

end General

open General

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (Φ : Extension (SurfaceGroup p g) G)

theorem eventually_isGeneral : ∀ᶠ e in residual Φ.group, IsGeneral ρ (Φ.proj e) := by
  let i := algebraMap ℤ_[p] ℚ_[p]
  let r := i.mapMatrix.toMonoidHom.comp (ρ.hom.comp Φ.proj).toMonoidHom
  have hr (e) : r e = i.mapMatrix (ρ.hom (Φ.proj e)) := rfl
  have hc : Continuous r := (ρ.hom.comp Φ.proj).continuous.matrix_map continuous_subtype_val
  refine eventually_countable_forall.2 fun j => Filter.eventually_imp_distrib_left.2 fun hj => ?_
  suffices ∀ᶠ e in residual Φ.group, discriminant (r e ^ j) ≠ 0 from this.mono fun e he => by
    rwa [discriminant_ne_zero_iff, hr, ← map_pow, ← i.mapMatrix.map_one, ← map_sub, ← i.map_det,
      map_ne_zero_iff i (IsFractionRing.injective _ _), i.mapMatrix_apply, charpoly_map] at he
  refine residual_of_dense_open (isOpen_ne.preimage (continuous_discriminant.comp (hc.pow j)))
    (dense_iff_inter_open.2 fun O hO ⟨e, he⟩ => by_contra fun hne => ?_)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO.preimage (continuous_const_mul e)) (by simpa)
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨D, hD, hD₀⟩ := exists_similitude g (m := i (ρ.multiplier (Φ.proj e)))
    (PadicInt.isUnit_iff.1 ((Group.isUnit _).map ρ.multiplier)) hj
  rw [← one_mul D, ← r.map_one, ← mul_inv_cancel e, r.map_mul, mul_assoc] at hD₀
  refine hD₀ (eq_zero_of_finiteIndex (f := fun A => discriminant (A ^ j)) (fun v => ?_)
    (exists_discriminant_eq_eval j) U.toSubgroup (fun u hu => by_contra fun h => hne ⟨_, hU hu, h⟩) ?_)
  · obtain ⟨s, hs⟩ := Φ.proj_surjective.exists.1 (ρ.full _ (transvection_mem v 1))
    exact ⟨s, by rw [hr, hs, i.mapMatrix_apply, transvection_map, map_one]⟩
  have h : r e⁻¹ * J _ _ * (r e⁻¹)ᵀ = i (ρ.multiplier (Φ.proj e⁻¹)) • J (Fin g) ℚ_[p] := by
    simpa only [Matrix.map_mul, Matrix.map_smul' i _ _ i.map_mul, map_J, transpose_map, hr, i.mapMatrix_apply]
      using congr(($(ρ.similitude (Φ.proj e⁻¹))).map i)
  rw [SymplecticGroup.mem_iff]
  trans r e⁻¹ * (D * J _ _ * Dᵀ) * (r e⁻¹)ᵀ
  · simp only [transpose_mul, mul_assoc]
  rw [hD, mul_smul_comm, smul_mul_assoc, h, smul_smul]
  simp only [← map_mul, mul_inv_cancel, map_one, one_smul]

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
