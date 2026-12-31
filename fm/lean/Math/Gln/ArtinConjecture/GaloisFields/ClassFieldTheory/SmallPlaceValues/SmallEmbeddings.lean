import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.Statement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.EmbeddingMatching
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.PlacesAboveP
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateWeights
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeWeightsAtInfinity
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam
open LocalCorrespondence (lf)
open ArtinGaloisProofs.PlaceEmbeddingCount (CompletionContinuousEmbedding restrictCompletionEmbedding)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem eq_jp_of_small_embedding {σ : Qb →+* Ql B.p} {P : Ideal Zb} (hσ : DworkFamily.St.Ind σ P) (hs : LieOverSamePlace A.Gv P A.Pv) :
    ∀ x ∈ B.E, σ x = B.jp x := by
  obtain ⟨P0, hP0m, hP0p, h0⟩ := (PadicHodge.trans B.p).ind B.jp
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.DescendedFormWeight.exists_aut B.jp σ
  rcases ArtinGaloisProofs.F10_two.E_two (B := B) A.hc0 g with h1 | h1
  · intro x hx
    rw [hg]
    show B.jp (g x) = B.jp x
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 x hx]
  · exfalso
    have cc : ∀ z : Qb, A.c0 (A.c0 z) = z := fun z => by
      rw [← AlgEquiv.mul_apply, ArtinGaloisProofs.CharacterHodgeTateWeights.cc_sq A.hc0]
      rfl
    have hc : ∀ y ∈ B.E, g y = A.c0 y := fun y hy => by
      have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 y hy
      rw [ArtinGaloisProofs.CharacterHodgeTateWeights.cc_inv A.hc0] at h
      have h' : A.c0 (A.c0 (g y)) = A.c0 y := congrArg A.c0 h
      rwa [cc] at h'
    have a : LieOverSamePlace B.E A.Pv P0 := A.vp A.Pv P0 A.hPv h0
    have b : LieOverSamePlace B.E P A.Pv := ArtinGaloisProofs.CharacterHodgeTateWeights.samePl_mono (ArtinGaloisProofs.CharacterHodgeTateWeights.coefficientField_le_placeField A) hs
    have c : LieOverSamePlace B.E P (A.c0 • P0) := by
      unfold LieOverSamePlace
      ext x
      have hy : ((algebraMap (𝓞 B.E) Zb x : Zb) : Qb) ∈ B.E := by
        show ((x : B.E) : Qb) ∈ B.E
        exact (x : B.E).2
      have e0 : A.c0 • P0 = A.c0⁻¹ • P0 := by rw [ArtinGaloisProofs.CharacterHodgeTateWeights.cc_inv A.hc0]
      rw [e0, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
        Ideal.mem_inv_pointwise_smul_iff, hσ, h0, hg]
      show ‖B.jp (g ((algebraMap (𝓞 B.E) Zb x : Zb) : Qb))‖ < 1 ↔
        ‖B.jp (A.c0 ((algebraMap (𝓞 B.E) Zb x : Zb) : Qb))‖ < 1
      rw [hc _ hy]
    unfold LieOverSamePlace at a b c
    exact ArtinGaloisProofs.CharacterHodgeTateWeights.e_split A ⟨hP0m, hP0p⟩ (a.symm.trans (b.symm.trans c))

theorem lies_of_ind {K : Fld} [NumberField K] {τ : K →+* Ql B.p} {w' : RamanujanSelberg.Pl K} (hτ : Ind τ w')
    {σ : Qb →+* Ql B.p} (hσ : σ.comp (algebraMap K Qb) = τ) {P : Ideal Zb} (hPm : P.IsMaximal)
    (hP : DworkFamily.St.Ind σ P) : Lies P w' := by
  refine ⟨hPm, ?_⟩
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, hP, hτ x, ← hσ]
  rfl

theorem a_last (χ : Arith D) (τ : D.F →+* Ql B.p) :
    (lamOf χ).a τ (lastIndex₂ D) = -((B.b : ℤ) * B.κ) - χ.m τ := by
  have hp := B.hp
  have h7 := B.h7
  have hv : (((lastIndex₂ D).val : ℕ) : ℤ) = 2 * B.b := by
    simp only [lastIndex₂, Datum.N]
    omega
  have hl : (lastIndex₂ D).val + 1 = D.N := by
    simp only [lastIndex₂, Datum.N]
    omega
  simp only [RegularWeightTuple.a, lamOf, basic, hl, if_true]
  rw [hv]
  ring

def toD {K1 : Fld} [NumberField K1] {h : D.kF ≤ K1} (χa : Arith (D.noR K1 h)) : Arith D where
  μ := χa.μ
  δ := 1
  cμ := χa.cμ
  cδ := by
    simp only [MonoidHom.one_apply, Units.val_one]
    exact continuous_const
  fδ := IsOfFinOrder.one
  χ := χa.χ
  fχ := χa.fχ
  m := χa.m
  m0 := χa.m0
  eq := χa.eq

end ArtinGaloisProofs.HeckeWeightsAtInfinity
