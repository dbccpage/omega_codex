import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ZerosWithMultiplicity.CountOfZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.V
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
theorem zerosAreSplit_of_lemmas (lm : SimpleZerosLiftsValues) (sp : ZeroSplits) (bp : NoCommonZeroOnLevel) : ZerosAreSplit := by
  intro p hp X p2 A e r c hy c4 cc er hz po
  obtain ⟨A₁, l, kp, H⟩ := bp p X p2 A cc
  refine ⟨A₁, l, kp, fun D l' => ?_⟩
  have b : A.IsCoveringWithSameCusps D := ⟨((Op_iff_of_Le l _).1 l'.1).1, l'.2.trans l.2⟩
  obtain ⟨k, d, μ, z, s⟩ := M.zd_4 p2 hy (.inr c4) er hz (fun o => by
    obtain ⟨V, v⟩ := c4
    obtain ⟨t, ρ, β, sh⟩ := exists_sheet_at_place p2 A (A.st _ (v 0).1).1
    obtain ⟨x, φ, lo⟩ := (l1_holds p X p2 A _ _ _ _ sh).1.2 e hz
    exact po _ (v 0).1 ((((l1_holds p X p2 A _ _ _ _ lo.2.1).2 p X.ζ _ X.ep hz).2 x _ lo.2).1.1 (o.2 _ _ _ _ _ _ lo).1)) po
  obtain ⟨m, y, a, zy, ly, sy⟩ := ((lm p X p2 A).2 D b).1 e k d μ 0 _ z (hom_indicator_of_le hz b) (by simp)
  obtain ⟨β, o, n⟩ := H D m (d ∘ a) y l' fun i => ⟨(z _).1.1, (zy i).1.1, ly i⟩
  have one : ∀ {e k} {d : Fin k → _} {μ}, HasZerosOfExactOrders D e d μ → ∀ i, HasZerosOfExactOrders D e ![d i] ![μ i] := fun h i => Fin.forall_fin_one.2 ⟨(h i).1, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨x, l1⟩ := (eventually_all.2 fun i => sp p X p2 D _ _ (y i) _ 0 (one zy i) o.1 (Nat.zero_le _) (fun _ _ _ q => absurd q (Nat.not_lt_zero _)) (n i)).exists
  choose K Y N z1 z2 z3 using l1
  have n1 : ∀ i j, N i j = 1 := fun i j => (z3 i j).2.resolve_right fun q => (z1 i j).1.2.2.1 q.1
  let ι := (Fintype.equivFinOfCardEq (show Fintype.card (Σ i, Fin (K i)) = r * D.J.relIndex A.J by
    rw [Fintype.card_sigma, ← s, ← sy]; exact Finset.sum_congr rfl fun i _ => by simpa [n1] using z2 i)).symm
  refine ⟨x • β, ⟨(baM D).smul_mem x o.1, fun V c t m q => by rw [Pi.smul_apply, o.2 V c t m q, smul_zero]⟩, fun s => Y _ (ι s).2, fun s => ⟨((lm p X p2 D).1 _ _).1 (n1 _ (ι s).2 ▸ one (z1 _) _), fun s' g j W u u' => ι.injective ?_⟩⟩
  beta_reduce at u u'
  generalize ι s = q at u
  generalize ι s' = q' at u'
  obtain ⟨i, q⟩ := q
  obtain ⟨i', q'⟩ := q'
  obtain rfl := (zy i).2 i' g j W ((z3 i q).1 u) ((z3 i' q').1 u')
  exact congrArg _ ((z1 i q).2 q' g j W u u')
end ProPGrothendieck.CurvesOverTowers.V
