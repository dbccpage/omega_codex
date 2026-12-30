import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule NumberField Polynomial ModularityOverCMFields.FrobeniusPolynomialPairs
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.L

theorem genOf : GenOf := by
  intro l _ k F ρb q _ hg hS
  obtain ⟨hp, hql, -, h12, hc⟩ := hg
  obtain ⟨P, hm, pP⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P hp
  have := hm
  obtain ⟨σ, hσ⟩ := WeilDeligneTheory.ex_frob ⊥ P
  have fix : σ • P = P := (WeilDeligneTheory.frob_loc hσ).1
  have q0 : normOfPlaceUnder ⊥ P = q := card_bot hp hm pP
  have D : ∀ x : G, x * σ * x⁻¹ ∈ Gal F ∧ IsFrob ⊥ (x • P) (x * σ * x⁻¹) := fun x => by
    have q1 : normOfPlaceUnder ⊥ (x • P) = q := card_bot hp (max_x hm x) (mem_x pP x)
    refine ⟨hS _ (max_x hm x) (mem_x pP x) ?_, frob_x hσ x (CharactersWithLocalConditions.mem_Gal.2 fun y hy => by
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact (x * σ * x⁻¹).commutes r) (q1.trans q0.symm)⟩
    show (x * σ * x⁻¹) • (x • P) = x • P
    rw [mul_smul, mul_smul, inv_smul_smul, fix]
  have lP : (l : Zb) ∉ P := fun c => by
    have h1 := Int.natCast_dvd_natCast.1 ((int_mem hp hm pP l).1 (by simpa using c))
    exact hql ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 h1)
  have heb : eb l σ = (q : kl l) := by
    unfold eb
    rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hm lP hσ, q0, map_natCast, map_natCast]
  refine ⟨σ, fun x => (D x).1, by rwa [heb], fun x s α β α' β' _ h1 h2 => ?_⟩
  rw [show s * (x * σ * x⁻¹) * s⁻¹ = (s * x) * σ * (s * x)⁻¹ by group] at h2
  rw [heb]
  exact (hc _ _ _ _ (max_x hm x) (max_x hm (s * x)) (mem_x pP x) (mem_x pP (s * x)) (D x).2 (D (s * x)).2).2
    α β α' β' h1 h2
end ModularityOverCMFields.L
