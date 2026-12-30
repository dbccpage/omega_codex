import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Scalars
import Gln.GaussianModel.AllRanks.ShtukaField.Embedding

noncomputable section
namespace Grand
open Module Matrix NumberField

variable (n : ℕ) [HasField n]

instance Fld.instAlgebraQbar : Algebra (Fld n) (AlgebraicClosure ℚ) := (embeddingInAlgebraicClosure₂ n).toAlgebra
theorem algebraMap_eq_fieldEmb : algebraMap (Fld n) (AlgebraicClosure ℚ) = embeddingInAlgebraicClosure₂ n := rfl

section
variable {R S : Type*} [CommRing R] [Algebra (Fld n) R] [CommRing S] [Algebra (Fld n) S]

def linDir : (Fin (frank n) → R) →ₗ[R] Fin n → R :=
  .pi fun i => algebraMap (Fld n) R (fieldBasis n ((restrictionIndexEquiv n).symm i).2) • .proj ((restrictionIndexEquiv n).symm i).1
def headDir {R : Type*} (α : Fin n → R) (i : Fin (frank n)) : R := α (restrictionIndexEquiv n (i, 0))
def IsLinDir (α : Fin n → R) : Prop := ∃ β, linDir n β = α

theorem linDir_apply (β : Fin (frank n) → R) (i) : linDir n β i = algebraMap (Fld n) R (fieldBasis n ((restrictionIndexEquiv n).symm i).2) * β ((restrictionIndexEquiv n).symm i).1 := rfl
@[simp] theorem linDir_restrictionIndexEquiv (β : Fin (frank n) → R) (p) : linDir n β (restrictionIndexEquiv n p) = algebraMap (Fld n) R (fieldBasis n p.2) * β p.1 := by simp [linDir_apply]
@[simp] theorem headDir_linDir (β : Fin (frank n) → R) : headDir n (linDir n β) = β := by ext; simp [headDir]
theorem linDir_injective : Function.Injective (linDir n (R := R)) := Function.LeftInverse.injective (headDir_linDir n)
@[simp] theorem isLinDir_linDir (β : Fin (frank n) → R) : IsLinDir n (linDir n β) := ⟨β, rfl⟩
theorem map_linDir (f : R →ₐ[Fld n] S) (β : Fin (frank n) → R) (i) : f (linDir n β i) = linDir n (fun j => f (β j)) i := by simp [linDir_apply]

variable {n} {α α' : Fin n → R}
theorem IsLinDir.eq (h : IsLinDir n α) : linDir n (headDir n α) = α := by obtain ⟨β, rfl⟩ := h; simp
theorem IsLinDir.zero : IsLinDir n (0 : Fin n → R) := ⟨0, map_zero _⟩
theorem IsLinDir.add : IsLinDir n α → IsLinDir n α' → IsLinDir n (α + α') := (LinearMap.range (linDir n)).add_mem
theorem IsLinDir.sub : IsLinDir n α → IsLinDir n α' → IsLinDir n (α - α') := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a - b, by rw [map_sub, p, q]⟩
theorem IsLinDir.smul (r : R) : IsLinDir n α → IsLinDir n (r • α) := (LinearMap.range (linDir n)).smul_mem r
theorem IsLinDir.map (h : IsLinDir n α) (f : R →ₐ[Fld n] S) : IsLinDir n fun i => f (α i) := by
  obtain ⟨β, rfl⟩ := h; simp [map_linDir]

variable [Algebra ℚ R]

variable (n) in
theorem sum_linDir (x) (β : Fin (frank n) → R) : ∑ i, restrictionCoordinates n x i • linDir n β i = ∑ j, algebraMap (Fld n) R (x j) * β j := by
  rw [sum_restrictionIndexEquiv n]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← (fieldBasis n).sum_repr (x j)]
  simp only [restrictionCoordinates_restrictionIndexEquiv, linDir_restrictionIndexEquiv, map_sum, map_rat_smul, Finset.sum_mul, smul_mul_assoc]

theorem IsLinDir.sum_mult (h : IsLinDir n α) (c t) : ∑ i, (mult n c *ᵥ t) i • α i = algebraMap (Fld n) R c * ∑ i, t i • α i := by
  obtain ⟨β, rfl⟩ := h
  obtain ⟨x, rfl⟩ := (restrictionCoordinates n).surjective t
  simp only [mult_restrictionCoordinates, sum_linDir, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem isLinDir_iff : IsLinDir n α ↔ ∀ c t, ∑ i, (mult n c *ᵥ t) i • α i = algebraMap (Fld n) R c * ∑ i, t i • α i := by
  refine ⟨IsLinDir.sum_mult, fun h => ⟨headDir n α, funext fun i => ?_⟩⟩
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  have := h (fieldBasis n p.2) (restrictionCoordinates n (Pi.single p.1 1))
  rw [mult_restrictionCoordinates, ← Pi.single_smul, smul_eq_mul, mul_one, ← restrictionBasis_restrictionIndexEquiv, restrictionCoordinates_restrictionBasis, restrictionCoordinates_single] at this
  simpa [Pi.single_apply, headDir] using this.symm

theorem IsLinDir.comp (h : IsLinDir n α) {A : Matrix (Fin n) (Fin n) ℚ} (e : ∀ c, A * mult n c = mult n c * A) : IsLinDir n fun j => ∑ i, A i j • α i := by
  have k (t : Fin n → ℚ) : ∑ j, t j • ∑ i, A i j • α i = ∑ i, (A *ᵥ t) i • α i := by
    simp only [Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, smul_smul, mul_comm]; exact Finset.sum_comm
  exact isLinDir_iff.2 fun c t => by rw [k, k, mulVec_mulVec, e, ← mulVec_mulVec, h.sum_mult]
end

open 𝔸 Filter in
theorem eventually_isIntegral {K : Type*} [Field K] [NumberField K] (x : K) : ∀ᶠ N : ℕ in divisible, IsIntegral ℤ (N * x) := by
  obtain ⟨d, z, h⟩ := exists_integral_multiples ℤ ℚ {x}
  filter_upwards [divisible_dvd (Int.natAbs_ne_zero.2 z)] with N m
  obtain ⟨c, e⟩ := Int.dvd_natCast.2 m
  have := (h x (by simp)).zsmul c
  rwa [smul_smul, mul_comm, ← e, zsmul_eq_mul, Int.cast_natCast] at this

open 𝔸 Filter in
theorem eventually_isIntegral_map {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] (l : K →ₗ[ℚ] E) :
    ∀ᶠ N : ℕ in divisible, ∀ x, IsIntegral ℤ x → IsIntegral ℤ (N * l x) := by
  filter_upwards [eventually_all.2 fun k => eventually_isIntegral (l (integralBasis K k))] with N h x i
  exact (Submodule.span_le (p := (integralClosure ℤ E).toSubmodule.comap ((N : E) • l).toAddMonoidHom.toIntLinearMap)).2
    (Set.range_subset_iff.2 h) ((mem_span_integralBasis K).2 ⟨⟨x, i⟩, rfl⟩)

open 𝔸 Filter in
theorem exists_latticeDenominator : ∃ D : ℕ, D ≠ 0 ∧ (∀ a, IsIntegral ℤ (D * fieldBasis n a)) ∧
    ∀ a b x, IsIntegral ℤ x → IsIntegral ℤ (D * (fieldBasis n).repr (x * fieldBasis n b) a) :=
  (divisible_ne_zero.and <| (eventually_all.2 fun _ => eventually_isIntegral _).and <| eventually_all.2 fun a => eventually_all.2 fun b =>
    eventually_isIntegral_map ((fieldBasis n).coord a ∘ₗ .mulRight ℚ (fieldBasis n b))).exists

@[irreducible] def latticeDenominator : ℕ := (exists_latticeDenominator n).choose

theorem latticeDenominator_ne_zero : latticeDenominator n ≠ 0 := by unfold latticeDenominator; exact (exists_latticeDenominator n).choose_spec.1
theorem latticeDenominator_pos : 0 < latticeDenominator n := Nat.pos_of_ne_zero (latticeDenominator_ne_zero n)
instance latticeDenominator.instNeZero : NeZero (latticeDenominator n) := ⟨latticeDenominator_ne_zero n⟩
theorem latticeDenominator_basis (a) : IsIntegral ℤ (latticeDenominator n * fieldBasis n a) := by unfold latticeDenominator; exact (exists_latticeDenominator n).choose_spec.2.1 a

variable {n}
theorem latticeDenominator_repr_mul {x} (h : IsIntegral ℤ x) (a b) : ∃ m : ℤ, m = latticeDenominator n * (fieldBasis n).repr (x * fieldBasis n b) a := by
  unfold latticeDenominator; exact IsIntegrallyClosed.isIntegral_iff.1 ((exists_latticeDenominator n).choose_spec.2.2 a b x h)
theorem latticeDenominator_repr {x} (h : IsIntegral ℤ x) (a) : ∃ m : ℤ, m = latticeDenominator n * (fieldBasis n).repr x a := by simpa using latticeDenominator_repr_mul h a 0
theorem latticeDenominator_fieldLinearForm {x} (h : IsIntegral ℤ x) : ∃ m : ℤ, m = latticeDenominator n * fieldLinearForm n x := by simpa only [fieldLinearForm_eq] using latticeDenominator_repr h 0
theorem latticeDenominator_restrictionCoordinates {x : Fin (frank n) → Fld n} (h : ∀ j, IsIntegral ℤ (x j)) (i) : ∃ m : ℤ, m = latticeDenominator n * restrictionCoordinates n x i := by
  rw [restrictionCoordinates_apply]; exact latticeDenominator_repr (h _) _
theorem latticeDenominator_mult {c} (h : IsIntegral ℤ c) (i j) : ∃ m : ℤ, m = latticeDenominator n * mult n c i j := by
  obtain ⟨p, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨q, rfl⟩ := (restrictionIndexEquiv n).surjective j
  rw [mult_restrictionIndexEquiv]; split_ifs
  exacts [latticeDenominator_repr_mul h .., ⟨0, by simp⟩]
theorem latticeDenominator_restrictionCoordinates_symm (t : Fin n → ℤ) (j) : IsIntegral ℤ (latticeDenominator n * (restrictionCoordinates n).symm (fun i => t i) j) := by
  rw [restrictionCoordinates_symm_apply, Finset.mul_sum]
  exact .sum _ fun a _ => by rw [mul_smul_comm, Int.cast_smul_eq_zsmul]; exact (latticeDenominator_basis n a).zsmul _

end Grand
