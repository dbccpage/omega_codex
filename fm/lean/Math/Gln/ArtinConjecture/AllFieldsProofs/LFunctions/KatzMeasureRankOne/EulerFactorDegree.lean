import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Polynomial
namespace ArtinAllFieldsLemmas.EulerFactorDegreeBound
open ArtinSoluble ArtinSoluble.Z
open AutomorphicRepresentationsGL (Hecke)

theorem euler_natDegree_le (π : Form) (h : π.N = 1) (w : RamanujanSelberg.Pl π.K) : (π.euler w).natDegree ≤ 1 := by
  obtain ⟨η, k, H⟩ := π.exists_isHecke h
  by_cases u : η.Unr w
  · obtain ⟨a, ε, r, ha, -⟩ := Form.FC.llc.2.2.1
    obtain ⟨su, nm, -⟩ := ha (LocalCorrespondence.lf w)
    obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
    have hn := nm Φ
    rw [hΦ, zpow_neg_one] at hn
    rw [H.euler_unr u hn]
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_C_mul_le _ _ |>.trans (natDegree_X_le)
  · simp [H.euler_ram u]

end ArtinAllFieldsLemmas.EulerFactorDegreeBound

theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.natDegree_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.NatDegree := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.NatDegree
  intro p _ B _ π v h
  refine le_trans ?_ h.ge
  exact Polynomial.natDegree_map_le.trans (ArtinAllFieldsLemmas.EulerFactorDegreeBound.euler_natDegree_le π h _)
