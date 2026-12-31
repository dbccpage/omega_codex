import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SumOfCharactersStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.CoordinateImage
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.CMField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius

set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UniqueSmallPlace
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem max_smul (g : AbsGaloisRat) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

theorem p_smul (g : AbsGaloisRat) {P : Ideal Zb} (hp : (B.p : Zb) ∈ P) : (B.p : Zb) ∈ g • P := by
  have h : g • (B.p : Zb) ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 hp
  rwa [show g • (B.p : Zb) = (B.p : Zb) from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g) B.p] at h

theorem natCast_under {k : Fld} (n : ℕ) (P : Ideal Zb) : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : Zb) ∈ P := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem conj_smul_conj_smul_ideal (P : Ideal Zb) : A.c0 • A.c0 • P = P := by
  rw [← mul_smul, ArtinGaloisProofs.CMFieldArtinMap.cc_sq A.hc0, one_smul]

theorem hkF : D.kF ≤ D.kF ⊔ A.M := le_sup_left

theorem E_le_compositum : B.E ≤ D.kF := (le_sup_left : B.E ≤ B.E ⊔ D.F)

theorem base_field_le_compositum : D.F ≤ D.kF := (le_sup_right : D.F ≤ B.E ⊔ D.F)

theorem same_c0 {k : Fld} (hk : k ≤ D.kF ⊔ A.M) {P Q : Ideal Zb} (h : LieOverSamePlace k P Q) :
    LieOverSamePlace k (A.c0 • P) (A.c0 • Q) := by
  unfold LieOverSamePlace at h ⊢
  ext a
  have hs : A.c0⁻¹ • algebraMap (𝓞 k) Zb a = A.c0 • algebraMap (𝓞 k) Zb a := by
    rw [show A.c0⁻¹ = A.c0 from inv_eq_of_mul_eq_one_right (ArtinGaloisProofs.CMFieldArtinMap.cc_sq A.hc0)]
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, hs]
  set y : Zb := A.c0 • algebraMap (𝓞 k) Zb a with hy
  have hyk : (y : Qb) ∈ k := ArtinGaloisProofs.CMFieldArtinMap.stab A hk (a : k).2
  have hi : IsIntegral ℤ (⟨(y : Qb), hyk⟩ : k) :=
    (CompatibilityTheory.isIntegral_algebraMap_iff (B := Qb) (algebraMap k Qb).injective).1 y.2
  exact SetLike.ext_iff.1 h (⟨_, hi⟩ : 𝓞 k)

theorem sameF (P : Ideal Zb) : LieOverSamePlace D.F (A.c0 • P) P := ArtinGaloisProofs.F10_two.smul_same (ArtinGaloisProofs.CMFieldArtinMap.complexConj_mem_gal A.hc0) P

theorem exists_prime_induced_by_embedding (P : Ideal Zb) (hP : P.IsMaximal) (hp : (B.p : Zb) ∈ P) :
    ∃ Q : Ideal Zb, DworkFamily.St.Ind B.jp Q := by
  haveI := hP.isPrime
  obtain ⟨σ, hσ⟩ := AutomorphyLifting.KrasnerCrystalline.exInd (l := B.p) hP hp
  letI := σ.toAlgebra
  haveI : IsScalarTower ℚ Qb (Ql B.p) := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => by simp)
  let g : AbsGaloisRat := AlgEquiv.ofBijective (B.jp.toRatAlgHom.restrictNormal' Qb) (Algebra.IsAlgebraic.algHom_bijective _)
  have hg : ∀ x, σ (g x) = B.jp x := AlgHom.restrictNormal_commutes B.jp.toRatAlgHom Qb
  refine ⟨g⁻¹ • P, fun x => ?_⟩
  rw [Ideal.mem_inv_pointwise_smul_iff, hσ, ← hg]
  rfl

theorem prime_mem_Pv : (B.p : Zb) ∈ A.Pv := (ArtinGaloisProofs.F10_two.over_p_of_lies_vv A.hPv).2

theorem mem_Pv_under_iff_norm_lt_one {x : 𝓞 B.E} : x ∈ A.Pv.under (𝓞 B.E) ↔ ‖B.jp ((x : B.E) : Qb)‖ < 1 := by
  obtain ⟨Q, hQ⟩ := exists_prime_induced_by_embedding A.Pv A.hPv.1 (prime_mem_Pv A)
  rw [show A.Pv.under (𝓞 B.E) = Q.under (𝓞 B.E) from A.vp A.Pv Q A.hPv hQ, Ideal.under_def, Ideal.mem_comap, hQ]
  rfl

theorem two {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∈ P) :
    LieOverSamePlace B.E P A.Pv ∨ LieOverSamePlace B.E (A.c0 • P) A.Pv := by
  haveI := hP.isPrime
  haveI := A.hPv.1.isPrime
  obtain ⟨g, hg⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.trans_G A.Pv P ((AutomorphyLifting.SplitPrimesAndLiftingRestatement.span_under B.fp.out A.hPv.1.ne_top (prime_mem_Pv A)).symm.trans
    (AutomorphyLifting.SplitPrimesAndLiftingRestatement.span_under B.fp.out hP.ne_top hp))
  rcases ArtinGaloisProofs.F10_two.E_two (B := B) A.hc0 g with h | h
  · exact Or.inl (hg ▸ ArtinGaloisProofs.F10_two.smul_same h A.Pv)
  · right
    rw [hg, show A.c0 • g • A.Pv = (A.c0⁻¹ * g) • A.Pv by
      rw [inv_eq_of_mul_eq_one_right (ArtinGaloisProofs.CMFieldArtinMap.cc_sq A.hc0), mul_smul]]
    exact ArtinGaloisProofs.F10_two.smul_same h A.Pv

theorem not_c0 {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∈ P) : ¬ LieOverSamePlace B.E P (A.c0 • P) :=
  ArtinGaloisProofs.F10_two.cc_moves A.hc0 hP hp

include A in
theorem samePlace_kF_of_samePlace {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hp : (B.p : Zb) ∈ P)
    (hF : LieOverSamePlace D.F P Q) (hE : LieOverSamePlace B.E P Q) : LieOverSamePlace D.kF P Q := by
  haveI := hP.isPrime
  haveI := hQ.isPrime
  obtain ⟨g, hgF, rfl⟩ := CharactersWithLocalConditions.trans_primes D.F P Q hF
  rcases ArtinGaloisProofs.F10_two.E_two (B := B) A.hc0 g with h | h
  · exact (ArtinGaloisProofs.F10_two.smul_same (show g ∈ Gal D.kF from ArtinGaloisProofs.F10_two.mem_sup.2 ⟨h, hgF⟩) P).symm
  · exfalso
    refine not_c0 A hP hp (hE.trans ?_)
    rw [show g • P = A.c0 • (A.c0⁻¹ * g) • P by rw [← mul_smul, mul_inv_cancel_left]]
    exact same_c0 A ((E_le_compositum (D := D)).trans (hkF A)) (ArtinGaloisProofs.F10_two.smul_same h P)

end ArtinGaloisProofs.UniqueSmallPlace
