import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.AbsoluteConvergence
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_small
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ex SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory

theorem dual_eq_conj_of_unitary (B : Bas) (L : LocalGLRepresentationTheorems) (smo : StrongMultiplicityOne₃) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n))
    (u : π.Unitary) : π.dual.1 = T.conjFunctionSubmodule π.1 := by
  let π' : Cusp k (Fin n) := ⟨_, (B.cusps _ n π).2.2.1⟩
  refine congrArg Subtype.val (smo _ _ π.dual π' (.of_forall fun v => ?_))
  have R := Lc.isRec L.ht (ptV k v)
  have g := fun ρ : Cusp k (Fin n) => (B.locF _ _ ρ v).1.1
  exact R.inj _ _ _ (g _) (g _) ((SteinbergAndConvergenceLemmas.dual_par B L (ptV k v) π).trans
    (R.dual _ _ _ (g _) (g _) ((B.locF _ _ π v).2.2.2.2.2.2.2 u π' rfl)).symm)

theorem symm_fin (W : WeilGroupTheorems) (B : Bas) (L : LocalGLRepresentationTheorems) (smo : StrongMultiplicityOne₃) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ}
    (π : Cusp k (Fin n)) (u : π.Unitary) (v : AdelicSymplecticBasics.Pl k) :
    (π.par (ptV k v)).map (fun a => (a.1, -a.2)) = π.par (ptV k v) := by
  have h := isLoc_bar (dual_eq_conj_of_unitary B L smo π u) (B.locF _ _ π v).1
  exact flip_of (W.laws _) ((SteinbergAndConvergenceLemmas.dual_par B L (ptV k v) π).symm.trans
    ((Red.rec_iso L.ht h.1 ((B.locF _ _ _ v).2.2.1 _ h)).symm.trans
      (langlandsParam_complexConjugate W L.ht L.z1 L.z93 (B.locF _ _ π v).1.1 (isComplexConjugateRep_conj _))))

theorem symm_re (B : Bas) (L : LocalGLRepresentationTheorems) (smo : StrongMultiplicityOne₃) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ}
    (π : Cusp k (Fin n)) (u : π.Unitary) (w : RP k) :
    (π.parR w).map (fun a => (a.1, -a.2)) = π.parR w := by
  have h := (B.locInf _ _ π).1 w
  exact flip_of laws_real (h.2.1.symm.trans (h.2.2.1 _ (dual_eq_conj_of_unitary B L smo π u)))

theorem unitary_exponents_small_finite (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n)
    (u : π.Unitary) (v : AdelicSymplecticBasics.Pl k) :
    (∀ a ∈ π.par (ptV k v), |a.2| < 1 / 2) ∧ (π.par (ptV k v)).map (fun a => (a.1, -a.2)) = π.par (ptV k v) :=
  ⟨(LocalLanglandsCorrespondence.uniP_of_in I S k ⟨⟨n, π⟩, hn⟩ v u).1, symm_fin LocalCoefficients.wlf (TotallyRealFunctoriality.ArtinLocalParameters₃.bas S) (LocalCoefficients.Det.locP S) BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ π u v⟩

theorem unitary_exponents_small_real (S : SupercuspidalCorrespondenceExists) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n)
    (u : π.Unitary) (w : RP k) :
    (∀ a ∈ π.parR w, |a.2| < 1 / 2) ∧ (π.parR w).map (fun a => (a.1, -a.2)) = π.parR w :=
  ⟨(RankinSelbergTheory.Main.ms k n π hn u).1 w _ ((((LocalCoefficients.locInf k n π).1 w).1 _).2 rfl),
    symm_re (TotallyRealFunctoriality.ArtinLocalParameters₃.bas S) (LocalCoefficients.Det.locP S) BaseChangeAndInduction.Main.strongMultiplicityOne_holds₃ π u w⟩

theorem unitary_exponents_small_complex {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) (w : CP k) :
    ∀ a ∈ π.parC w, |a.2.re| < 1 / 2 :=
  (RankinSelbergTheory.Main.ms k n π hn u).2 w _ ((((LocalCoefficients.locInf k n π).2 w).1 _).2 rfl)

def ComplexExponentSymmetry : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary →
  ∀ w, (π.parC w).map (fun a => (a.1, -star a.2)) = π.parC w
end ArtinGaloisProofs.e_small
