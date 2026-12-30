import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace NonsplitLocalIdentities
theorem exists_small_segments_ch_nu {x : Pt} {ψ} (G : GoodPsi x ψ) {z : ℂ} (hz : |z.re| < 1 / 2) :
    ∃ M, IsUnlinkedSegmentProduct (ch (nu x z)) M ∧ Sm M := by
  have c : Cu (ch (nu x z)) := cuspidal_charClass (nu_cont z)
  obtain ⟨t, e⟩ : ∃ t, Ex (ch (nu x z)) t := ⟨_, hasCentralExponent_of_cuspidal c⟩
  refine ⟨{(ch (nu x z), 0)}, (isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨c.gp G, ?_, ?_, ?_⟩, ?_⟩
  · intro p m; rw [Multiset.mem_singleton.1 m]; exact c
  · intro p m q m'
    rw [Multiset.mem_singleton.1 m, Multiset.mem_singleton.1 m']
    exact not_linked_of_abs_centre_sub_lt_one c c (by simp)
  · simp [c.supp, str, BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]
  · intro p m
    rw [Multiset.mem_singleton.1 m]
    exact ⟨c, t, e, by rw [← TensorLocalData.re_eq_of_hasCentralExponent_character e]; exact hz⟩
theorem gammaData_of_lEpsilon_representative {k : Fld} [NumberField k] (gl : Glob) (π : CF k) (v : AutomorphicTensorProduct.Pl k) {b : Cl (ptV k v)} (h : 0 < dm b)
    (h' : IsGenericClass (ψv v) b) {P Pd ε} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) b.out.2 (ψv v) P Pd ε) :
    BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) b P Pd ε := by
  obtain ⟨a, c, -⟩ := gl _ _ π.f v π.2
  have e : cl b.out.2 = b := LocalHarmonicAnalysis.LinkedSegments.cl_out b
  exact ⟨_, _, _, _, ⟨π.2, a, c⟩, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (e.symm ▸ h) (e.symm ▸ h'), rfl, e, L⟩
theorem gammaData_localComponentClass_pair {k : Fld} [NumberField k] (gl : Glob) (π π' : CF k) (v : AutomorphicTensorProduct.Pl k) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) (ψv v) P Pd ε) : BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) (localComponentClass π'.f v) P Pd ε := by
  obtain ⟨a, c, -⟩ := gl _ _ π.f v π.2
  obtain ⟨a', c', -⟩ := gl _ _ π'.f v π'.2
  exact ⟨_, _, _, _, ⟨π.2, a, c⟩, ⟨π'.2, a', c'⟩, rfl, rfl, L⟩
end NonsplitLocalIdentities
theorem local_factor_identities_nonsplit (gl : Glob) (ex : LocalExponentBounds) : LocIdN := by
  intro k k' _ _ d s σ η C hd τ Sg a uτ uS ua u w hov hs c H P Pd ε PK PdK εK hL hK z
  obtain rfl : und C.le w = u := mem_placesOver₆.1 (hov ▸ Finset.mem_singleton_self w)
  have hD : BaseChangeLocalDatum C.le a w = (Zs a (und C.le w)).map fun z => ch (nu _ z) := by rw [BaseChangeLocalDatum, if_pos hs]
  set u := und C.le w with hu
  set D : Multiset (Cl (ptV k u)) := (Zs a u).map fun z => ch (nu _ z) with hDd
  have Gu := (SupportCharacterSeparation.pos gl Sg u).2.2
  have Gw := (SupportCharacterSeparation.pos gl τ w).2.2
  have hgen : AllClassesGenericPosDim (ψv u) D := fun b m => by
    obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨(cuspidal_charClass (nu_cont z')).pos, (cuspidal_charClass (nu_cont z')).gp Gu⟩
  have irr : IrrM (ψv u) D := irreducible_multiset_of_small_segments Gu hgen fun b m => by
    obtain ⟨z', m', rfl⟩ := Multiset.mem_map.1 m
    exact NonsplitLocalIdentities.exists_small_segments_ch_nu Gu (abs_re_formUnramifiedExponents_lt_half gl ex a ua u hs z' m')
  have sp : supp (localComponentClass a.f u) = D.bind supp := by
    have : D.bind supp = D.bind fun b => {b} := Multiset.bind_congr fun b m => by
      obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m
      exact (cuspidal_charClass (nu_cont z')).supp
    rw [this, Multiset.bind_singleton, Multiset.map_id', (formUnramifiedExponents_spec gl a u hs).2]
  have p0 := SupportCharacterSeparation.pos gl Sg u
  choose! Q Qd ε' hQ using fun b (m : b ∈ D) => BaseChangeAndInduction.G.exists_classRankinSelbergData Gu p0.1 (hgen b m).1 p0.2.1 (hgen b m).2
  have q := (NonsplitLocalIdentities.gammaData_localComponentClass_pair gl Sg a u hK).symm Gu
  obtain ⟨e1, e2, e3⟩ := GL2ConverseAnalysis.gammaData_irreducible_product Gu hgen irr sp hQ q
  have key : ∀ z' ∈ Zs a u, (∀ s, evq w (P (ch (nu _ z'))) s = evq u (Q (ch (nu _ z'))) s) ∧
      (∀ s, evq w (Pd (ch (nu _ z'))) s = evq u (Qd (ch (nu _ z'))) s) ∧
      ∀ s, ε (ch (nu _ z')) s = c * ε' (ch (nu _ z')) s := by
    intro z' m
    have mD : ch (nu _ z') ∈ D := Multiset.mem_map_of_mem _ m
    have mW : ch (nu (ptV k' w) z') ∈ BaseChangeLocalDatum C.le a w := hD ▸ Multiset.mem_map_of_mem (fun z => ch (nu (ptV k' w) z)) m
    have cu' := cuspidal_charClass (nu_cont z' (x := ptV k' w))
    have gd' := NonsplitLocalIdentities.gammaData_of_lEpsilon_representative gl τ w cu'.pos (cu'.gp Gw) (hL _ mW)
    have cχ : Continuous (nu (ptV k u) z') := nu_cont z'
    have := g1L gl ex k k' d s σ η C hd u w hov τ {Sg} c uτ (fun _ h => Multiset.mem_singleton.1 h ▸ uS)
      (fun χ cχ => by simpa using H χ cχ) (nu _ z') (P (ch (nu _ z'))) (Pd (ch (nu _ z'))) (ε (ch (nu _ z')))
      (fun _ => Q (ch (nu _ z'))) (fun _ => Qd (ch (nu _ z'))) (fun _ => ε' (ch (nu _ z'))) cχ
      ((SupportCharacterSeparation.localData_iff_classRankinSelbergData gl (continuous_compNorm rfl cχ)).2 (by rw [characterCompNorm_nu rfl]; exact gd'))
      (fun π m' => by rw [Multiset.mem_singleton.1 m']; exact (SupportCharacterSeparation.localData_iff_classRankinSelbergData gl cχ).2 (hQ _ mD))
    simpa using this
  have hc : Multiset.card (Zs a u) = a.rk := by
    obtain ⟨-, -, -, hdm, -⟩ := gl k a.rk a.f u a.2
    rw [← rank_map_unramifiedChar (x := ptV k u), ← (formUnramifiedExponents_spec gl a u hs).2, rk_supp (by rw [hdm]; exact a.2), hdm]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, GL2ConverseAnalysis.evq_multiset_prod₂, hD, hDd, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z' m => (key z' m).1 z)
  · rw [e2, GL2ConverseAnalysis.evq_multiset_prod₂, hD, hDd, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z' m => (key z' m).2.1 z)
  · have e3z : εK z = (D.map fun a => ε' a z).prod := congrFun e3 z
    rw [e3z, hD, hDd, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def]
    rw [Multiset.map_congr rfl fun z' m => (key z' m).2.2 z, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, hc]
end AutomorphicTensorProduct
