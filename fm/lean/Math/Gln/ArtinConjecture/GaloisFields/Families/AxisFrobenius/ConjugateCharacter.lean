import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.SmallPrimeStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.CMField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeFrobeniusValues
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation ArtinGalois.Fam.BlockValuations ArtinGalois.Fam.HeckeFrobeniusValues
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.GaloisReciprocityTransfer (compositeField)

lemma mk_int (k : Fld) (z : Zb) (hz : (z : Qb) ∈ k) : ∃ y : 𝓞 k, algebraMap (𝓞 k) Zb y = z := by
  have hi : IsIntegral ℤ (⟨(z : Qb), hz⟩ : k) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ k Qb) (algebraMap k Qb).injective).1 z.2
  exact ⟨⟨⟨(z : Qb), hz⟩, hi⟩, Subtype.ext rfl⟩

lemma under_congr {G k : Fld} (hle : G ≤ k) {P P' : Ideal Zb} (h : P.under (𝓞 k) = P'.under (𝓞 k)) :
    P.under (𝓞 G) = P'.under (𝓞 G) := by
  ext x
  obtain ⟨y, hy⟩ := mk_int k (algebraMap (𝓞 G) Zb x) (hle (x : G).2)
  show algebraMap (𝓞 G) Zb x ∈ P ↔ algebraMap (𝓞 G) Zb x ∈ P'
  rw [← hy]
  exact Iff.of_eq (congrArg (fun I : Ideal (𝓞 k) => y ∈ I) h)

lemma under_smul_congr {k : Fld} (s : AbsGaloisRat) (hs : ∀ x ∈ k, s⁻¹ x ∈ k) {P P' : Ideal Zb}
    (h : P.under (𝓞 k) = P'.under (𝓞 k)) : (s • P).under (𝓞 k) = (s • P').under (𝓞 k) := by
  ext x
  obtain ⟨y, hy⟩ := mk_int k (s⁻¹ • algebraMap (𝓞 k) Zb x) (hs _ (x : k).2)
  show algebraMap (𝓞 k) Zb x ∈ s • P ↔ algebraMap (𝓞 k) Zb x ∈ s • P'
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hy]
  exact Iff.of_eq (congrArg (fun I : Ideal (𝓞 k) => y ∈ I) h)

lemma p_mem_of_samePl {G : Fld} {P P' : Ideal Zb} (h : LieOverSamePlace G P P') (n : ℕ) (hn : (n : Zb) ∈ P') :
    (n : Zb) ∈ P := by
  have h1 : (n : 𝓞 G) ∈ P'.under (𝓞 G) := by
    show algebraMap (𝓞 G) Zb n ∈ P'; rw [map_natCast]; exact hn
  have h2 : (n : 𝓞 G) ∈ P.under (𝓞 G) := by unfold LieOverSamePlace at h; rw [h]; exact h1
  have := (show algebraMap (𝓞 G) Zb n ∈ P from h2)
  rwa [map_natCast] at this

lemma nat_mem_smul (s : AbsGaloisRat) {P : Ideal Zb} (n : ℕ) (hn : (n : Zb) ∈ P) : (n : Zb) ∈ s • P := by
  have e : s⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s⁻¹) n
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]; exact hn

section chi
variable {B : Base} {D : Datum B} (A : F0 D)

lemma a_one : A.a 1 = 0 := by
  have h := A.isW.hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact (add_eq_left.1 h.symm)

def chi (η : A.Wax →* (Ql B.p)ˣ) : Gal (compositeField A) →* (Ql B.p)ˣ where
  toFun g := η (A.xi g)
  map_one' := by
    show η (Multiplicative.ofAdd (A.a 1)) = 1
    rw [a_one, ofAdd_zero, map_one]
  map_mul' x y := by
    show η (Multiplicative.ofAdd (A.a ((x : AbsGaloisRat) * y))) =
      η (Multiplicative.ofAdd (A.a x)) * η (Multiplicative.ofAdd (A.a y))
    rw [A.isW.hom x x.2 y y.2, ofAdd_add, map_mul]

lemma chi_apply (η : A.Wax →* (Ql B.p)ˣ) (g : Gal (compositeField A)) : chi A η g = η (A.xi g) := rfl

lemma chi_cont (η : A.Wax →* (Ql B.p)ˣ) (hη : A.Ari η) : Continuous (chi A η) := by
  have hx : Continuous fun g : Gal (compositeField A) => (Multiplicative.ofAdd (A.a g) : A.Wax) :=
    continuous_ofAdd.comp A.isW.cont.domRestrict
  rw [Units.continuous_iff]
  refine ⟨hη.1.comp hx, ?_⟩
  have : (fun g : Gal (compositeField A) => (((chi A η g)⁻¹ : (Ql B.p)ˣ) : Ql B.p)) =
      fun g : Gal (compositeField A) => ((η ((Multiplicative.ofAdd (A.a g) : A.Wax)⁻¹) : (Ql B.p)ˣ) : Ql B.p) := by
    funext g; rw [map_inv]; rfl
  rw [this]
  exact hη.1.comp (continuous_inv.comp hx)

lemma chi_unr (η : A.Wax →* (Ql B.p)ˣ) (P : Ideal Zb) (hP : P.IsMaximal) (h1 : ¬ LieOverSamePlace A.Gv P A.Pv)
    (h2 : ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv)) (g : Gal (compositeField A)) (hg : (g : AbsGaloisRat) ∈ Ine P) : chi A η g = 1 := by
  rw [chi_apply]
  show η (Multiplicative.ofAdd (A.a g)) = 1
  rw [A.isW.ram P hP h1 h2 g ⟨hg, g.2⟩, ofAdd_zero, map_one]

lemma chi_conj (η : A.Wax →* (Ql B.p)ˣ) (g g' : Gal (compositeField A)) (e : (g' : AbsGaloisRat) = A.c0 * g * A.c0⁻¹) :
    chi A η g' = (chi A η g)⁻¹ := by
  rw [chi_apply, chi_apply]
  show η (Multiplicative.ofAdd (A.a g')) = (η (Multiplicative.ofAdd (A.a g)))⁻¹
  rw [e, A.isW.inv g g.2, ofAdd_neg, map_inv]
end chi

end ArtinGaloisProofs.HeckeFrobeniusValues
