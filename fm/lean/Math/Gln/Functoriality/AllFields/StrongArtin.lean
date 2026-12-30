import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MixedArtin
import Gln.Functoriality.AdmissibleClasses.StrongArtin.MatchingCuspForm
import Gln.Functoriality.AdmissibleClasses.MainClauses.Statement
import Gln.Functoriality.AllFields.Lemmas
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FunctorialityAllFields.StrongArtin₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
def IndF (K : Fld) [NumberField K] : Prop := ∀ (E : Fld) [NumberField E] (h : K ≤ E) (η : Hecke E), IsOfFinOrder η.χ →
  ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric η) A
theorem strong_artin_satake (eg : Eig) (mi : MonomialRepresentationOfCocycle) (va : VAg) (hA : MtA) (hB : MtB) (h1 : VirtualIrreducibleCuspidal) (hR : ArtinReciprocityForCharacters) (K : Fld) [NumberField K] (i0 : IndF K)
    (n : ℕ) (ρ : Gal K →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (ir : Irred ρ) : ∃ π : CF K, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) := by
  have fl₀ := fl
  obtain ⟨L₁, fL₁, hL₁⟩ := fl
  obtain ⟨L, le, fd, e⟩ := SolubleArtinAutomorphy.fld_of fL₁ ρ.ker fun g hg => hL₁ g hg
  have nL : NumberField L := { to_finiteDimensional := fd }
  have nN : (RelativeGaloisSubgroup K L).Normal := by rw [e]; infer_instance
  have go : GalOver K L := ⟨le, fun g hg h hh => nN.conj_mem ⟨h, Gal_anti le hh⟩ hh ⟨g, hg⟩⟩
  have t : ∀ g : Gal K, (g : G) ∈ Gal L → ρ g = 1 := fun g hg => by
    have m : g ∈ RelativeGaloisSubgroup K L := hg
    rw [e] at m
    exact m
  obtain ⟨I, _, m, E, fdE, leE, χ, ψ, q0, q1, q2, q3, -⟩ := CMBaseChange.exists_brauer_decomposition_trivial_count ρ go t
  have fq : ∀ i, Finite (Gal K ⧸ RelativeGaloisSubgroup K (E i)) := fun i => by
    have := fdE i
    have := finiteIndex_gal_of_finiteDimensional (E i)
    have : (RelativeGaloisSubgroup K (E i)).FiniteIndex := inferInstance
    exact Subgroup.finite_quotient_of_finiteIndex
  refine h1 K (WeilDeligneTheory.ch ρ) ⟨n, ρ, fl₀, ir, fun g => SolubleArtinAutomorphy.e0 _ g⟩ ((va K).2.1 I m
    (fun i => induceCharacter (Gal K) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (subgroupExtendByZero₃ fun g => (χ i g : ℂ)))) (WeilDeligneTheory.ch ρ) (fun i => ?_) (fun g hg => ?_))
  · have nE : NumberField (E i) := { to_finiteDimensional := fdE i }
    have flχ : HasFiniteLevel₅ (χ i) := ⟨L, fd, q1 i⟩
    obtain ⟨η, art, fo⟩ := (hR (E i)).1 (χ i) flχ
    obtain ⟨-, mt, -⟩ := (hA (E i) 0 0 0 0 (mt0 _)).2.2.2.2.2.2.2.2.1 (χ i) η flχ art
    obtain ⟨A, uA, wA⟩ := i0 (E i) (leE i) η fo
    have mI := ((hB K (E i) (leE i) A _ _).2 (SolubleArtinAutomorphy.charFn_chr (χ i) flχ) mt uA).1 wA
    have := fq i
    have lN : RelativeGaloisSubgroup K L ≤ RelativeGaloisSubgroup K (E i) := fun g hg => Gal_anti (q0 i) hg
    have tψ : ∀ x (h : x ∈ RelativeGaloisSubgroup K L), ψ i ⟨x, lN h⟩ = 1 := fun x h => by
      rw [q2 i x (lN h)]
      exact q1 i ⟨x, lN h⟩ h
    obtain ⟨c, ck, cc⟩ := BrauerQuotientLemmas.exists_cocycle_character_eq_indChar (RelativeGaloisSubgroup K (E i)) eg (ψ i) (RelativeGaloisSubgroup K L) lN tψ
    have cm : Chf K (subgroupExtendByZero₃ c.ch) := (mi K K L L (Gal K ⧸ RelativeGaloisSubgroup K (E i)) c ((1 : Gal K) : Gal K ⧸ RelativeGaloisSubgroup K (E i)) le_rfl le go inferInstance ck
      fun a ha x => (ck a ha x).1).1
    obtain ⟨m', ρ', fl', hρ⟩ := cm
    refine (va K).2.2.1 A _ ⟨m', ρ', fl', fun g => ?_⟩ mI
    rw [← hρ, ind_res_eq_indChar (χ i) (ψ i) (q2 i) g, SolubleArtinAutomorphy.e0, cc]
  · have := fq
    have e1 := q3 ⟨g, hg⟩
    show WeilDeligneTheory.ch ρ g = _
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, hg⟩).trace from SolubleArtinAutomorphy.e0 _ ⟨g, hg⟩, ← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := fq i
    rw [show induceCharacter (Gal K) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (subgroupExtendByZero₃ fun g => (χ i g : ℂ))) g = _ from ind_res_eq_indChar (χ i) (ψ i) (q2 i) ⟨g, hg⟩]
theorem artin (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (K : Type) [Field K] [NumberField K] (k : Fld) [NumberField k] (s : k ≃+* K) (i : IndF k) :
    ArtinIf K fun _ _ => True :=
  have H := AdmissibleField.prerequisites_holds hG
  H.ab K k s (fun _ _ => True) _ (fun _ _ _ _ _ _ _ _ => trivial) fun n r f ir _ =>
    let ⟨π, m⟩ := strong_artin_satake SolubleTowers.eig H.monI H.vg H.mA H.mB H.v1 H.art k i n r f ir
    ⟨π, m, AdmissibleClasses.P.V.infN k n r π f m⟩
theorem artin_holomorphy_rat_of_induction (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (i : IndF UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) : DedekindConjecture₂.Hol ℚ := fun N ρ c ir ne =>
  (artin hG ℚ UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 (IntermediateField.botEquiv ℚ Qb).toRingEquiv i N ρ c ir trivial).2 ne
end FunctorialityAllFields.StrongArtin₂
