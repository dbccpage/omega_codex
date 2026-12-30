import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductHalving
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TensorProducts
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.Pd
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (ofUnitaryCusp)
open SolubleTowers.E3 (RepresentationTensorProductClause eventually_good_place_cofinite weakTensorProduct_comm tensor_of_tempered_ae spherical_singleton_add_singleton temperedAE_ofUnitaryCusp infChar_singleton_ofUnitaryCusp tens_comm under_pointPlace_eq)
theorem tensorTower_fld (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (hp : PlaceDictionary₃) (tp : TPa) (hA : TemperedAtSphericalPlaces₂) (hx : WXt) (hi : InfCharTensorAdmissible)
    {F K : Fld} [NumberField F] [NumberField K] [Algebra F K] (h : F ≤ K) (inc : RamanujanSelberg.Inc F K) (tr : IsTotallyReal F)
    (sc : HasSolubleGaloisClosure F K) : RepresentationTensorProductClause F K := by
  intro π π'
  have uX : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uZ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π'} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π'
  obtain ⟨B, hB⟩ := tp F K h tr sc {ofUnitaryCusp π} {ofUnitaryCusp π'} uX uZ
  obtain ⟨c1, -, c3, -, -⟩ := hp F K h inc
  obtain ⟨-, -, -, -, c5⟩ := hp K K le_rfl fun _ => rfl
  obtain ⟨S, rS, hU, hS⟩ := c5 B
  have adm : Adm K := adm_of tr sc
  have W : IsWeakTensorProduct₂ {ofUnitaryCusp π} {ofUnitaryCusp π'} B := by
    filter_upwards [eventually_good_place_cofinite I h (({ofUnitaryCusp π} : Isob K) + {ofUnitaryCusp π'})] with w g using (hB w trivial g).2
  have rkl := T.rkl T.up K
  have hrk : RamanujanSelberg.rkS S = π.1.1 * π'.1.1 := by
    have : Infinite (AutomorphicTensorProduct.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨w, ⟨g, s⟩, s'⟩ := (((eventually_good_place_cofinite I h (({ofUnitaryCusp π} : Isob K) + {ofUnitaryCusp π'})).and
      ((rkl.1 π).2.2)).and (rkl.1 π').2.2).exists
    obtain ⟨b1, b2⟩ := hB w trivial g
    rw [← (rkl.2 S).2 _ _ (hS w b1), b2, E3.card_tens, isobaric_satake_singleton, isobaric_satake_singleton]
    exact congrArg₂ (· * ·) ((rkl.1 π).2.1 w s) ((rkl.1 π').2.1 w s')
  refine ⟨S, hrk, fun w hw => ?_, fun ht => ?_⟩
  · have g : Gd h (({ofUnitaryCusp π} : Isob K) + {ofUnitaryCusp π'}) w := fun P hP e => by
      have e1 := (c1 w).1
      refine ⟨(c3 (w.under (𝓞 F)) fun x hx => (hw x hx).1).2 P hP (e.trans e1), ?_⟩
      have hx := hw (PolarisedDeformation.pt K P hP).v (by rw [← (c1 _).1, under_pointPlace_eq, e, e1])
      exact spherical_singleton_add_singleton hx.2.1 hx.2.2
    obtain ⟨b1, b2⟩ := hB w trivial g
    have := hS w b1
    rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
    exact this
  · have H : AutomorphicTensorProduct.Unit B ∧ (∀ v, SphI {ofUnitaryCusp π} v → SphI {ofUnitaryCusp π'} v → SphI B v ∧ satI B v = tens (satI {ofUnitaryCusp π} v) (satI {ofUnitaryCusp π'} v)) ∧
        ∀ φ, isobaricInfinitesimalCharacter B φ = (isobaricInfinitesimalCharacter {ofUnitaryCusp π} φ).bind fun p => (isobaricInfinitesimalCharacter {ofUnitaryCusp π'} φ).map (p + ·) := by
      rcases ht with t1 | t2
      · exact tensor_of_tempered_ae I hA hx hi adm uX uZ (temperedAE_ofUnitaryCusp t1) W
      · obtain ⟨a, b, c⟩ := tensor_of_tempered_ae I hA hx hi adm uZ uX (temperedAE_ofUnitaryCusp t2) (weakTensorProduct_comm W)
        exact ⟨a, fun v s s' => by rw [tens_comm]; exact b v s' s, fun φ => by rw [E3.add_comm']; exact c φ⟩
    obtain ⟨u1, u2⟩ := hU H.1
    refine ⟨u1, fun w p p' => ?_, fun τ => ?_⟩
    · obtain ⟨b1, b2⟩ := H.2.1 w (isobaric_spherical_singleton_iff.2 p) (isobaric_spherical_singleton_iff.2 p')
      have := hS w b1
      rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
      exact this
    · rw [u2, H.2.2, infChar_singleton_ofUnitaryCusp, infChar_singleton_ofUnitaryCusp]
end SolubleTowers.N.Pd
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
theorem tPa (I : AutomorphicTensorProduct.In) (T : TPn) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (NU : NonUnitaryIsobaricCyclicTransfer) : TPa := tensor_product_admissible I T Q Cm TF AO NU
theorem tensorAll (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (M : ModelsInAlgClosure) (hp : PlaceDictionary₃) (hW : TwF) (tp : TPa) (hA : TemperedAtSphericalPlaces₂) (hx : WXt) (hi : InfCharTensorAdmissible) :
    SolubleTowers.TensorAll := by
  intro F K _ _ _ _ _ _ H
  obtain ⟨k, k', _, _, _, s, σ, le, inc, hc, tR, -, -, -⟩ := M F K
  exact E3.tensor_of T (E3.towerTensorProduct_transport_ringEquiv s σ hc T (Pd.tensorTower_fld I T hp tp hA hx hi le inc (tR inferInstance) (SolubleClosureModels.solC s σ le inc hc H)))
end SolubleTowers.N
end
end
