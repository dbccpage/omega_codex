import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.DescentSteps
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SortedCuspidalProduct
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.SupercuspidalBaseChange
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {k : Fld} [NumberField k] {N : ℕ}

theorem cuspidal_class_of_supercuspidal {π : Cusp k (Fin N)} {s : AutomorphicTensorProduct.Pl k} (h : AutomorphicRepresentationsGL.SC (π.loc s)) : Cu (AutomorphicTensorProduct.localComponentClass π s) :=
  LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal ⟨⟨0, h.1⟩⟩ h.2.1 h.2.2

theorem supercuspidal_of_cuspidal_class (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin N)} {s : AutomorphicTensorProduct.Pl k} (hN : 0 < N) (h : Cu (AutomorphicTensorProduct.localComponentClass π s)) :
    AutomorphicRepresentationsGL.SC (π.loc s) :=
  ⟨hN, (G k N π s hN).1, h.sc⟩

theorem dim_localComponentClass_pos₂ (G : BaseChangeAndInduction.Glob) (π : Cusp k (Fin N)) (s : AutomorphicTensorProduct.Pl k) (hN : 0 < N) : 0 < dm (AutomorphicTensorProduct.localComponentClass π s) := by
  rw [(G k N π s hN).2.2.2.1]; exact hN

theorem supp_ne (G : BaseChangeAndInduction.Glob) (π : Cusp k (Fin N)) (s : AutomorphicTensorProduct.Pl k) (hN : 0 < N) : supp (AutomorphicTensorProduct.localComponentClass π s) ≠ 0 := by
  intro e
  have h := (LocalHarmonicAnalysis.LinkedSegments.ex_supp (dim_localComponentClass_pos₂ G π s hN)).2
  rw [e, (G k N π s hN).2.2.2.1] at h
  simp at h; omega

theorem cuspidal_class_of_card_supp_eq_one (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin N)} {s : AutomorphicTensorProduct.Pl k} (hN : 0 < N)
    (h : Multiset.card (supp (AutomorphicTensorProduct.localComponentClass π s)) = 1) : Cu (AutomorphicTensorProduct.localComponentClass π s) := by
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 h
  have g := G k N π s hN
  have cc : Cu c := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (dim_localComponentClass_pos₂ G π s hN) c (by rw [hc]; exact Multiset.mem_singleton_self c)
  have e : AutomorphicTensorProduct.localComponentClass π s = c :=
    LocalHarmonicAnalysis.LinkedSegments.gu' _ _ _ _ g.2.2.1 g.2.2.2.2.1 (cc.gp g.2.2.1) (by rw [hc, cc.supp])
  exact e ▸ cc

theorem not_sph (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin N)} {s : AutomorphicTensorProduct.Pl k} (hN : 1 < N) (h : Cu (AutomorphicTensorProduct.localComponentClass π s)) :
    ¬ (π.loc s).Sph := by
  intro hs
  obtain ⟨-, -, -, -, -, -, -, -, -, hS, -⟩ := G k N π s (by omega)
  obtain ⟨-, Z, -, hZ⟩ := hS hs
  rw [h.supp] at hZ
  have hm : AutomorphicTensorProduct.localComponentClass π s ∈ Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ z) := by rw [← hZ]; exact Multiset.mem_singleton_self _
  obtain ⟨z, -, e⟩ := Multiset.mem_map.1 hm
  have := (G k N π s (by omega)).2.2.2.1
  rw [← e, BaseChangeAndInduction.dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)] at this
  omega

end UnitarySimilitudeShimura.SupercuspidalBaseChange
