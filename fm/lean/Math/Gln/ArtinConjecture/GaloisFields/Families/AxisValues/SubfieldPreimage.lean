import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ShapeStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeCoefficientField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)

theorem fd_of_equiv {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B] (e : A ≃+* B)
    [FiniteDimensional ℚ A] : FiniteDimensional ℚ B :=
  LinearEquiv.finiteDimensional e.toRatAlgEquiv.toLinearEquiv

def comapEquiv {K L : Type*} [Field K] [Field L] (ι : K ≃+* L) (S : Subfield L) :
    S.comap ι.toRingHom ≃+* S where
  toFun x := ⟨ι x, x.2⟩
  invFun y := ⟨ι.symm y, by simp [Subfield.mem_comap]⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; exact map_mul ι x.1 y.1
  map_add' x y := by ext; exact map_add ι x.1 y.1

theorem fd_comap {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] (ι : K ≃+* L) (S : Subfield L)
    [FiniteDimensional ℚ S] : FiniteDimensional ℚ (S.comap ι.toRingHom) :=
  fd_of_equiv (comapEquiv ι S).symm

def subfieldToIntermediateField {K : Type*} [Field K] [CharZero K] (S : Subfield K) : IntermediateField ℚ K :=
  S.toIntermediateField (fun x => by simpa using SubfieldClass.ratCast_mem S x)

def toIntermediateFieldRatEquiv {K : Type*} [Field K] [CharZero K] (S : Subfield K) : subfieldToIntermediateField S ≃+* S where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl
  map_add' x y := rfl

def ifEquiv {K : Type*} [Field K] [CharZero K] (S : IntermediateField ℚ K) : S ≃+* S.toSubfield where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl
  map_add' x y := rfl

theorem fd_sup {K : Type*} [Field K] [CharZero K] (S T : Subfield K) (hS : FiniteDimensional ℚ S)
    (hT : FiniteDimensional ℚ T) : ∃ U : Subfield K, FiniteDimensional ℚ U ∧ S ≤ U ∧ T ≤ U := by
  haveI : FiniteDimensional ℚ (subfieldToIntermediateField S) := fd_of_equiv (toIntermediateFieldRatEquiv S).symm
  haveI : FiniteDimensional ℚ (subfieldToIntermediateField T) := fd_of_equiv (toIntermediateFieldRatEquiv T).symm
  refine ⟨(subfieldToIntermediateField S ⊔ subfieldToIntermediateField T).toSubfield, fd_of_equiv (ifEquiv _), ?_, ?_⟩
  · intro x hx
    exact (le_sup_left : subfieldToIntermediateField S ≤ subfieldToIntermediateField S ⊔ subfieldToIntermediateField T) hx
  · intro x hx
    exact (le_sup_right : subfieldToIntermediateField T ≤ subfieldToIntermediateField S ⊔ subfieldToIntermediateField T) hx

variable {B : Base} {D : Datum B}

theorem p_mem_distinguishedPrime (A : F0 D) : (B.p : Zb) ∈ A.Pv := by
  have h1 := A.hPv.2
  have h2 := D.hvv
  rw [← h1] at h2
  simpa [Ideal.under, Ideal.mem_comap] using h2

theorem p_mem_cPv (A : F0 D) : (B.p : Zb) ∈ A.c0 • A.Pv := by
  have h := Ideal.smul_mem_pointwise_smul A.c0 _ A.Pv (p_mem_distinguishedPrime A)
  have e : A.c0 • (B.p : Zb) = B.p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb A.c0) B.p
  rwa [e] at h

theorem not_same_of_p {G : Fld} {P Q : Ideal Zb} (hQ : (B.p : Zb) ∈ Q) (hP : (B.p : Zb) ∉ P) :
    ¬ ArtinGalois.Data.LieOverSamePlace G P Q := by
  intro h
  apply hP
  have : ((B.p : 𝓞 G)) ∈ Ideal.under (𝓞 G) Q := by simpa [Ideal.under, Ideal.mem_comap] using hQ
  rw [← show Ideal.under (𝓞 G) P = Ideal.under (𝓞 G) Q from h] at this
  simpa [Ideal.under, Ideal.mem_comap] using this

theorem arithmetic_one (f10 : AxisWeightMapUnique) (apis : WeightRingProperties) (A : F0 D) (c : Coef B) : A.Ari 1 := by
  obtain ⟨⟨j, hj, -⟩, -⟩ := f10 B D A
  obtain ⟨χ, hμ, -, -, -⟩ := (apis B D c).2.2.2.1 1 1
    (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩) (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩)
  refine ⟨?_, j, χ, hj, ?_⟩
  · simpa using (continuous_const : Continuous fun _ : A.Wax => (1 : Ql B.p))
  · rw [hμ]; rfl

theorem psiEta_unr (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (B.p : Zb) ∉ P) :
    ∀ h ∈ DworkFamily.St.Ine P ⊓ Gal (D.kF ⊔ A.M), A.psiEta η h = 1 := by
  intro h hh
  have h1 := A.unrψ P hP hp h hh
  have h2 := A.isW.ram P hP (not_same_of_p (p_mem_distinguishedPrime A) hp) (not_same_of_p (p_mem_cPv A) hp) h hh
  simp [F0.psiEta, F0.xi, h1, h2]

end ArtinGaloisProofs.HeckeCoefficientField
