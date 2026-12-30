import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.DirectSum
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.RamifiedTwists
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinGaloisProofs.InducedConductorBound
open LocalCorrespondence LocalCorrespondence.LF

variable {x y : LF}

theorem f_fin (e : Ext x y) : e.f.Finite := by
  obtain ⟨M, M', l, hb, -, -, -⟩ := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact x y e
  obtain ⟨F, hF, -⟩ := WeilDeligneTheory.F.ext M.pt M'.pt l
  have h := (LocalCorrespondence.Fin0.exc WeilDeligneDictionary.Fin1.ovFact x y e M M' l hb).1 F hF
  have hc : e.f = (M'.c.toRingHom.comp F).comp M.c.symm.toRingHom :=
    RingHom.ext fun a => by simpa using h (M.c.symm a)
  rw [hc]
  exact RingHom.Finite.comp (RingHom.Finite.comp (RingHom.Finite.of_surjective _ M'.c.surjective)
    (WeilDeligneTheory.F.fin_ext l.1 hF)) (RingHom.Finite.of_surjective _ M.c.symm.surjective)

theorem psi_ex (hS : LocalDataNonempty) (e : Ext x y) (D : Ms x) : ∃ D' : Ms y, ∀ b, D'.ψ b = D.ψ (e.tr b) := by
  let _ : Algebra x.K y.K := e.f.toAlgebra
  have : Module.Finite x.K y.K := f_fin e
  have : ContinuousSMul x.K y.K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
  let ψ' : AddChar y.K Circle := D.ψ.compAddMonoidHom (Algebra.trace x.K y.K).toAddMonoidHom
  have hc : Continuous ψ' := D.cont.comp (LinearMap.continuous_of_finiteDimensional (Algebra.trace x.K y.K))
  have hn : ψ' ≠ 1 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 D.ne
    obtain ⟨b, hb⟩ := Algebra.trace_surjective x.K y.K a
    refine DFunLike.ne_iff.2 ⟨b, ?_⟩
    show D.ψ (Algebra.trace x.K y.K b) ≠ _
    rw [hb]; simpa using ha
  obtain ⟨D', hD'⟩ := (hS.1 y).2.1 ψ' hc hn
  exact ⟨D', fun b => by rw [hD']; rfl⟩

theorem nrm_im (e : Ext x y) {w' : y.W} {w : x.W} (h : e.Im w' w) (s : ℂ) : nrm s w = nrm s w' := by
  obtain ⟨M, M', l, -, -, -, hI⟩ := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact x y e
  have hw : (M.θ w : CharactersWithLocalConditions.G) = M'.θ w' := (hI w' w).1 h
  rw [← WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M s w, ← WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M' s w']
  have := (WeilDeligneTheory.E.liesOver_one_of_le₂ l).nrm WeilDeligneTheory.weil s (g := (M'.θ w' : CharactersWithLocalConditions.G)) (M'.θ w').2
  rw [this, hw, inv_one, one_mul, mul_one]

end ArtinGaloisProofs.InducedConductorBound
