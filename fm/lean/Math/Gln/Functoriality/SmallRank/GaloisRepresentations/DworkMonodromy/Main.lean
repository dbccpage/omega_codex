import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Goursat
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.KummerCovers
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.RootsOfUnitySums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DworkSumClosedForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup

theorem big (gt : DworkFamily.M.BigImageGroupCriterion) (c1 : DworkFamily.M.CaseI) (c2 : DworkFamily.M.CaseII) : DworkFamily.DworkBigMonodromy := bigH gt c1 c2

theorem bigMonodromyGoursat_of_cases (gt : DworkFamily.M.BigImageGroupCriterion) (c1 : DworkFamily.M.CaseI) (c2 : DworkFamily.M.CaseII) (gour : DworkFamily.M.GoursatSimpleFactor) : DworkFamily.BigMonodromyGoursatTwoPrimes := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := big gt c1 c2 n hn hn2
  refine ⟨max C (4 * n ^ 2 + n + 23), ?_⟩
  intro N u e p l _ _ jp jl Jp Jl Fp Fl P he hd ho hJ hnN hpN hlN hCp hl hnp
  have hC1 : C < p := (le_max_left _ _).trans_lt hCp
  have hC2 : 4 * n ^ 2 + n + 23 < p := (le_max_right _ _).trans_lt hCp
  have hn3 : 3 ≤ n := by have := hn.two_le; omega
  have hle : p ≤ p ^ n ^ 2 := Nat.le_self_pow (by positivity) p
  obtain ⟨Xp, b1, b2⟩ := hC N u e p jp Jp Fp P he hd ho hJ hnN hpN hC1
  obtain ⟨Xl, d1, d2⟩ := hC N u e l jl Jl Fl P he hd ho hJ hnN hlN (by omega)
  refine ⟨Xp, Xl, b2, d2, d1, ?_⟩
  let Y₁ : DworkGeometricSubgroup₂ N n u P →* GL (Fin n) (kl p) := (rr P Fp Xp⁻¹).comp (DworkGeometricSubgroup₂ N n u P).subtype
  let Y₂ : DworkGeometricSubgroup₂ N n u P →* GL (Fin n) (kl l) := (rr P Fl Xl⁻¹).comp (DworkGeometricSubgroup₂ N n u P).subtype
  have e1 : ∀ g, Y₁ g = Xp * Fp.rhob g.1.1 * Xp⁻¹ := fun g => by
    show rr P Fp Xp⁻¹ g.1 = _
    rw [conjResidualRep_apply, inv_inv]
  have e2 : ∀ g, Y₂ g = Xl * Fl.rhob g.1.1 * Xl⁻¹ := fun g => by
    show rr P Fl Xl⁻¹ g.1 = _
    rw [conjResidualRep_apply, inv_inv]
  have main := goursat_exists_of_ratM gour Y₁ Y₂ hn hn3 hC2 hnp hl
    (fun g => by rw [e1]; exact b2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := b1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e1]
      show Xp * Fp.rhob g * Xp⁻¹ = h
      rw [hr]
      group)
    (fun g => by rw [e2]; exact d2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := d1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e2]
      show Xl * Fl.rhob g * Xl⁻¹ = h
      rw [hr]
      group)
  intro h hh
  obtain ⟨g, ⟨c, hc⟩, c', hc'⟩ := main h hh
  refine ⟨g.1.1, g.2, ⟨c, by rw [← e1, hc]⟩, c', ?_⟩
  have e3 := e2 g
  rw [hc'] at e3
  have e4 : Fl.rhob g.1.1 = Xl⁻¹ * (Xl * Fl.rhob g.1.1 * Xl⁻¹) * Xl := by group
  rw [e4, ← e3, mul_assoc, smul_one_comm, inv_mul_cancel_left]

end DworkFamily

end
end
section

namespace DworkFamily.M
theorem caseI_of_traceIdentity (tr : TrId) (kl : Kill) : CaseI := by
  intro N n u p _ j J F p0 X0 hP hp hn h0 hd
  obtain ⟨θ, e, b, B, h1, h2⟩ := tr N n u p j J F p0 X0 hP hp hn h0 hd
  exact kl N n u p j J θ e b B hP hp hn h1 h2
theorem caseI : CaseI := caseI_of_traceIdentity (traceIdentity_of_kummerCoversOfLine kummer_covers_holds) (kill sumB sumC powerResidueJacobiSumChar_holds art)
end DworkFamily.M

namespace DworkFamily
theorem big_of_sc (sc : M.CoversOfMultiplicativeGroup) : DworkBigMonodromy := big M.gt M.caseI (M.case2 sc)
theorem big2_of_sc (sc : M.CoversOfMultiplicativeGroup) : BigMonodromyGoursatTwoPrimes := bigMonodromyGoursat_of_cases M.gt M.caseI (M.case2 sc) M.goursatSimpleFactor_holds
end DworkFamily

end
section

namespace DworkFamily
theorem bigMain : DworkBigMonodromy := big_of_sc M.sc
theorem big2Main : BigMonodromyGoursatTwoPrimes := big2_of_sc M.sc
end DworkFamily

end
