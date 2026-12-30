import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Nonvanishing
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.LocalUnitCondition
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def EveryPlaceLiesOverPlace : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  ∀ (g' : ℤ) (K0' : B.HDiv ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))
    (om' : (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →ₗ[ka'] ka')
    (ψ' : AddChar ka' (PadicAlgCl l)), FunctionalEquationEnv g' K0' om' ψ' pi' →
  (r : ℤ) * (g' - 1) = (C.index : ℤ) * (g - 1) →
  (∀ x : B.HPlace ka K, {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y}.Finite ∧
    ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : placeLiesOver₃ x y), r * y.deg / x.deg = C.index) →
  ∀ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsTwistedNormPullbackLocal ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) →
    ∀ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), ∃ x : B.HPlace ka K, placeLiesOver₃ x y

def LocalSumRatioRootOfUnity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K)
    (pi' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))ˣ), (∀ V, B.IsUnif V (pi' V : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) →
  ∀ (g' : ℤ) (K0' : B.HDiv ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))
    (om' : (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →ₗ[ka'] ka')
    (ψ' : AddChar ka' (PadicAlgCl l)), FunctionalEquationEnv g' K0' om' ψ' pi' →
  (r : ℤ) * (g' - 1) = (C.index : ℤ) * (g - 1) →
  (∀ x : B.HPlace ka K, {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y}.Finite ∧
    ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : placeLiesOver₃ x y), r * y.deg / x.deg = C.index) →
  ∀ (M' : Finset (B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)))) (ch' : Ide ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →* (PadicAlgCl l)ˣ),
    IsTwistedNormPullbackLocal ka' r j pi pi' M M' ch ch' (extendCharByOneGalois N C η) →
    ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))), placeLiesOver₃ x y → x ∈ HeckeConductorPlaces M ch →
      ∃ k : ℕ, 0 < k ∧ (localResidueGaussSum ψ' om' pi' K0' ch'⁻¹ y /
        localResidueGaussSum ψ om pi K0 ch⁻¹ x ^ (r * y.deg / x.deg)) ^ k = 1

theorem exists_mul_pow_eq_one_of_exists_pow_eq_one {R : Type} [CommMonoid R] {a b : R} (ha : ∃ k : ℕ, 0 < k ∧ a ^ k = 1)
    (hb : ∃ k : ℕ, 0 < k ∧ b ^ k = 1) : ∃ k : ℕ, 0 < k ∧ (a * b) ^ k = 1 := by
  obtain ⟨k1, h1, e1⟩ := ha
  obtain ⟨k2, h2, e2⟩ := hb
  refine ⟨k1 * k2, Nat.mul_pos h1 h2, ?_⟩
  rw [mul_pow, pow_mul, e1, one_pow, one_mul, mul_comm, pow_mul, e2, one_pow]

theorem exists_pow_pow_eq_one_of_exists_pow_eq_one {R : Type} [CommMonoid R] {a : R} (ha : ∃ k : ℕ, 0 < k ∧ a ^ k = 1)
    (m : ℕ) : ∃ k : ℕ, 0 < k ∧ (a ^ m) ^ k = 1 := by
  obtain ⟨k, hk, e⟩ := ha
  exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, e, one_pow]⟩

theorem exists_div_pow_eq_one_of_exists_pow_eq_one {R : Type} [Field R] {a b : R} (ha : ∃ k : ℕ, 0 < k ∧ a ^ k = 1)
    (hb : ∃ k : ℕ, 0 < k ∧ b ^ k = 1) : ∃ k : ℕ, 0 < k ∧ (a / b) ^ k = 1 := by
  obtain ⟨k1, h1, e1⟩ := ha
  obtain ⟨k2, h2, e2⟩ := hb
  refine ⟨k1 * k2, Nat.mul_pos h1 h2, ?_⟩
  rw [div_pow, pow_mul, e1, one_pow, mul_comm, pow_mul, e2, one_pow, div_one]

theorem exists_prod_pow_eq_one_of_exists_pow_eq_one {R ι : Type} [CommMonoid R] (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, ∃ k : ℕ, 0 < k ∧ f i ^ k = 1) : ∃ k : ℕ, 0 < k ∧ (∏ i ∈ s, f i) ^ k = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact exists_mul_pow_eq_one_of_exists_pow_eq_one (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_coe_unit_pow_eq_one {R : Type} [CommMonoid R] (u : Rˣ) (n : ℕ) (hn : 0 < n) (h : u ^ n = 1) :
    ∃ k : ℕ, 0 < k ∧ (u : R) ^ k = 1 :=
  ⟨n, hn, by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]⟩

theorem nCond_inv {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type}
    [CommMonoid R] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) :
    HeckeConductorPlaces M ch⁻¹ = HeckeConductorPlaces M ch := by
  unfold HeckeConductorPlaces
  congr 1
  funext v
  simp only [MonoidHom.inv_apply, ne_eq, inv_eq_one]

theorem finite_resP_of_isFunField {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (v : B.HPlace ka K) : Finite (PlaceResidueField ka K v) := by
  have hres := (base_holds ka K hK).2.2.2.2.2.2.1 v
  exact Nat.finite_of_card_ne_zero (by rw [hres.2]; exact pow_ne_zero _ Nat.card_pos.ne')

end FunctionFieldLFunctionRoots
end G
end PadicSections
