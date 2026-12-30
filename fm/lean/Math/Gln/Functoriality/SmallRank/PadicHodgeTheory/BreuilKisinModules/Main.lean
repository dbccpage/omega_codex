import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.PeriodRingTensorProducts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RootSubgroupPermutation

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting

namespace BreuilKisin
theorem kisin_potentially_crystalline_lifting_rings : LocalLiftingRing.CrystallineQuotientRingExists PadicHodge.D :=
  kisin_potentially_crystalline_lifting_rings_of (cl fn (fun p _ => sq (rg p) (fn p)) int' ops
    (fun p _ => lim (fn p) (iv' p) (ops p) (ub' p))
    fun p _ => typ (fn p) (sq (rg p) (fn p)) (ops p) (ub' p)) (fun p _ => sq (rg p) (fn p))
    fun p _ => loc (rg p) (fn p) (tat p) (fPt p) (art (fn p) (iv' p))
theorem pd (m : ℕ) (W : World m) (c : W.cris = PadicHodge.cris m) (s : W.simB = LocalLiftingRing.simB PadicHodge.D m) : TensorProductLifting.PD W :=
  PadicHodge.pd eg kisin_potentially_crystalline_lifting_rings m W c s
theorem potentiallyDiagonalisable_of_potentiallyCrystalline (n p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol p))
    (fd : FiniteDimensional ℚ k) (hm : P.IsMaximal) (hp : (p : Zb) ∈ P) (r : IsRep (AutomorphyLiftingStatement.loc k P) ρ)
    (hc : PadicHodge.D.IsPotentiallyCrystalline₂ k P ρ) : ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ LocalLiftingRing.IsDiagonalizableLift PadicHodge.D k' P ρ :=
  PadicHodge.potentiallyDiagonalisable_of_potentiallyCrystalline₂ eg kisin_potentially_crystalline_lifting_rings n p k P ρ fd hm hp r hc
theorem deformationRing_hypotheses_holds : LocalLiftingRing.LiftingRingHypotheses PadicHodge.D := LocalLiftingRing.liftingRingHypotheses_of_laws PadicHodge.laws' kisin_potentially_crystalline_lifting_rings
theorem tameRatio (m : ℕ) : LarsenPink.TameRatio m (PadicHodge.cris m) (PadicHodge.eta m) := LarsenPink.tameRatio eg m
end BreuilKisin
