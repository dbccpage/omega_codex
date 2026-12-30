import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.NebentypusDeterminant

theorem coe_smul_algebraic_integer {F : Fld} (g : Qb ≃ₐ[F] Qb) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

section gal
variable (F : Fld) [NumberField F]

instance smulCommF : SMulCommClass (Qb ≃ₐ[F] Qb) (𝓞 F) Zb where
  smul_comm g a x := by
    apply RingOfIntegers.ext
    rw [coe_smul_algebraic_integer, Algebra.smul_def, Algebra.smul_def]
    change g (((algebraMap (𝓞 F) Zb a : Zb) : Qb) * (x : Qb)) = ((algebraMap (𝓞 F) Zb a : Zb) : Qb) * g (x : Qb)
    rw [map_mul]
    congr 1
    exact g.commutes ((a : F))

instance isInvF : Algebra.IsInvariant (𝓞 F) Zb (Qb ≃ₐ[F] Qb) where
  isInvariant x hx := by
    have h1 : (x : Qb) ∈ Set.range (algebraMap F Qb) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro f
      have := congrArg (fun y : Zb => (y : Qb)) (hx f)
      simpa [coe_smul_algebraic_integer] using this
    obtain ⟨y, hy⟩ := h1
    have hint : IsIntegral ℤ y := by
      have hx : IsIntegral ℤ (x : Qb) := x.2
      rw [← hy] at hx
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F Qb) (algebraMap F Qb).injective).mp hx
    refine ⟨⟨y, hint⟩, ?_⟩
    apply RingOfIntegers.ext
    exact hy

theorem frob_exists (P : Ideal Zb) [hP : P.IsMaximal] (hne : P.under (𝓞 F) ≠ ⊥) :
    ∃ σ : Qb ≃ₐ[F] Qb, σ • P = P ∧ ∀ x : Zb, σ • x - x ^ Nat.card (𝓞 F ⧸ P.under (𝓞 F)) ∈ P := by
  letI : TopologicalSpace Zb := ⊥
  haveI : DiscreteTopology Zb := ⟨rfl⟩
  haveI : ContinuousSMul (Qb ≃ₐ[F] Qb) Zb := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    convert stabilizer_isOpen_of_isIntegral (K := F) (L := Qb) (x : Qb) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      have := congrArg (fun y : Zb => (y : Qb)) h
      simpa [coe_smul_algebraic_integer] using this
    · intro h
      apply RingOfIntegers.ext
      rw [coe_smul_algebraic_integer]
      exact h
  haveI : Algebra.IsIntegral (𝓞 F) Zb := Algebra.IsIntegral.tower_top ℤ
  haveI : (P.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) P
  haveI : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  letI : Fintype (𝓞 F ⧸ P.under (𝓞 F)) := Fintype.ofFinite _
  letI : Field (Zb ⧸ P) := Ideal.Quotient.field P
  letI : Field (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.Quotient.field _
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ P.under (𝓞 F)) (Zb ⧸ P) := inferInstance
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Qb ≃ₐ[F] Qb) (P.under (𝓞 F)) P
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ P.under (𝓞 F)) (Zb ⧸ P))
  refine ⟨σ.1, σ.2, fun x => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    show Ideal.Quotient.mk P (σ.1 • x) = Ideal.Quotient.stabilizerHom P (P.under (𝓞 F)) (Qb ≃ₐ[F] Qb) σ (Ideal.Quotient.mk P x) from
      (Ideal.Quotient.stabilizerHom_apply P (P.under (𝓞 F)) (Qb ≃ₐ[F] Qb) σ x).symm, hσ,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow, Nat.card_eq_fintype_card, sub_self]

end gal
theorem mem_range_of_pow_card {k L : Type*} [Field k] [Fintype k] [Field L] [Algebra k L] (z : L)
    (hz : z ^ Fintype.card k = z) : z ∈ Set.range (algebraMap k L) := by
  classical
  have hc : 1 < Fintype.card k := Fintype.one_lt_card
  have hf0 : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero L hc
  have hS : Finset.univ.image (algebraMap k L) ⊆
      (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots.toFinset := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp [← map_pow, FiniteField.pow_card]
  have hcard : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots.toFinset.card ≤
      (Finset.univ.image (algebraMap k L)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap k L).injective, Finset.card_univ]
    calc _ ≤ Multiset.card (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).natDegree := Polynomial.card_roots' _
      _ = Fintype.card k := FiniteField.X_pow_card_sub_X_natDegree_eq L hc
  have heq := Finset.eq_of_subset_of_card_le hS hcard
  have hz' : z ∈ (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp [hz]
  rw [← heq] at hz'
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hz'
  exact ⟨t, ht⟩

theorem res_exists (F K : Fld) [NumberField F] [NumberField K] (P : Ideal Zb) [P.IsMaximal]
    (hne : P.under (𝓞 F) ≠ ⊥) (hspl : DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal F ≤ DworkFamily.St.Gal K) (a : 𝓞 K) :
    ∃ y : 𝓞 F, algebraMap (𝓞 K) Zb a - algebraMap (𝓞 F) Zb y ∈ P := by
  obtain ⟨σ, hσP, hσx⟩ := frob_exists F P hne
  let τ : AbsGaloisRat := σ.restrictScalars ℚ
  have hτD : τ ∈ DworkFamily.St.DecompositionGroupAt P := by
    show τ • P = P
    rw [Ideal.pointwise_smul_def] at hσP ⊢
    convert hσP using 2
    exact RingHom.ext fun x => RingOfIntegers.ext rfl
  have hτG : τ ∈ DworkFamily.St.Gal F := by
    show τ ∈ F.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩
  have hτK : τ ∈ K.fixingSubgroup := hspl ⟨hτD, hτG⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτK
  have hfix : σ • algebraMap (𝓞 K) Zb a = algebraMap (𝓞 K) Zb a := by
    apply RingOfIntegers.ext
    rw [coe_smul_algebraic_integer]
    exact hτK _ (((a : K)).2)
  have h1 := hσx (algebraMap (𝓞 K) Zb a)
  rw [hfix] at h1
  have : (P.under (𝓞 F)).IsMaximal := Ideal.IsMaximal.under (𝓞 F) P
  have : Finite (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  letI : Fintype (𝓞 F ⧸ P.under (𝓞 F)) := Fintype.ofFinite _
  letI : Field (Zb ⧸ P) := Ideal.Quotient.field P
  letI : Field (𝓞 F ⧸ P.under (𝓞 F)) := Ideal.Quotient.field _
  have h2 : Ideal.Quotient.mk P (algebraMap (𝓞 K) Zb a) ^ Fintype.card (𝓞 F ⧸ P.under (𝓞 F)) =
      Ideal.Quotient.mk P (algebraMap (𝓞 K) Zb a) := by
    rw [← Nat.card_eq_fintype_card, ← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h1
  obtain ⟨t, ht⟩ := mem_range_of_pow_card _ h2
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, ← ht]
  rfl

end ArtinGaloisProofs.NebentypusDeterminant
