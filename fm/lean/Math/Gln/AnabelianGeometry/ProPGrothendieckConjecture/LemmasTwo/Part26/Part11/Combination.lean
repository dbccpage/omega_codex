import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
theorem g0_of (tt : TT) (fx : FX) (gs : FixedClassesGiveGoodModel) (sm : ExtensionAuxiliaryStatement) : G0 := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc l l' hl hl' n n' b b' i i'
  obtain ⟨⟨t, m, tr, d⟩, c⟩ := tt p g Ω P M h p2 gn mc
  obtain ⟨x, e⟩ := gs p Ω M l l' t m mc.1 tr hl.out hl'.out n n' (d.trans_lt b) ((Nat.mul_le_mul_left l d).trans_lt b')
    (fx p g Ω P M h p2 gn mc l ⊤ M n ⟨le_rfl, fun s => iff_of_true trivial fun z o => s.1.commutes ⟨z, o⟩⟩ i) fun y k =>
      let ⟨O, a, u⟩ := c l hl.out.ne_zero y k; fx p g Ω P M h p2 gn mc l' O _ n' u (i' O _ a u)
  exact sm p Ω M x p2 mc.1 e
theorem eventually_norm_le_one_of_isAlgebraic {κ : Type} [Field κ] {z : κ} (a : IsAlgebraic ℤ z) : ∀ᶠ p in Filter.atTop, ∀ (_ : Fact (Nat.Prime p)) (ι : κ →+* Qb p), ‖ι z‖ ≤ 1 := by
  obtain ⟨N, n, i⟩ := a.exists_integral_multiple
  filter_upwards [Filter.eventually_gt_atTop N.natAbs] with p o hp ι
  have u : ‖(N : Qb p)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact (Padic.norm_int_le_one N).eq_of_not_lt fun w => (Nat.le_of_dvd (Int.natAbs_pos.2 n) (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 w))).not_gt o
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.map ι.toIntAlgHom).tower_top (A := G.unitBallValuationSubring₂ p))
  have w : ‖ι (N • z)‖ ≤ 1 := (show y.1 = ι (N • z) from e) ▸ y.2
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, u, one_mul] at w
theorem co_of (c1 : C1) (lc : LC) (lo : LocalExtensionStatement) (ul : UnramifiedConsequence) (ui : InertiaActionStatement) (g0 : G0) (no : ConditionsNecessary) (nc : NecessityAuxiliaryStatement) : CriterionWithoutLocalClause := by
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre
  refine ⟨fun ⟨l, _, gm⟩ => (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p o => ?_, fun s => c1 K κ P E j π x g ?_⟩
  · have : Fact p.Prime := ⟨o.1⟩
    exact ⟨this, no p g K κ P E j π a b o.2 x g2 pre l gm, nc p g K κ P E j π a b o.2 x g2 pre l gm⟩
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  obtain ⟨l, ⟨_, -, m⟩, b1⟩ := s.exists_gt (g + 1)
  obtain ⟨l', ⟨_, -, m'⟩, b2⟩ := s.exists_gt (l * (g + 1))
  obtain ⟨c, u⟩ := ul l g K κ P E j π a b (by omega) x g2 pre m ⊤
  choose c' u' using ul l' g K κ P E j π a b (by nlinarith) x g2 pre m'
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ((c.eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z)).and (((k_fin pre l).eventually_all.2 fun O _ => (c' O).eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z)).and (Filter.eventually_gt_atTop (l + l'))))
  refine (s.sdiff (Set.finite_lt_nat B)).mono ?_
  rintro p ⟨⟨hp, cy, lm⟩, o⟩
  obtain ⟨i1, i2, i3⟩ := hB p (not_lt.1 o)
  have p2 : p ≠ 2 := by omega
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] Qb p).toRingHom
  obtain ⟨k, hk, -⟩ := k_act x
  let k' := k.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)
  obtain ⟨Ω, _, _, _, M, h, gn, mc, loc⟩ := lo p g K κ P E j π a b p2 x g2 pre ι _ k' rfl (fun z => hk _) (lc p g K κ P E j π a b p2 x g2 pre ι _ k' rfl (fun z => hk _) cy lm)
  have ui := ui p g Ω P M h p2 gn mc K κ E ι j π x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 loc
  refine ⟨hp, Ω, _, _, ‹_›, M, h, ι, gn, mc, loc, g0 p g Ω P M h p2 gn mc l l' (by omega) (by omega) b1 b2 (ui l ⊤ c M u (fun z w => i1 z w hp ι) ⟨le_rfl, fun s => iff_of_true trivial fun z o => s.1.commutes ⟨z, o⟩⟩)
    fun O L w y => ui l' O _ L (u' O) (fun z v => i2 O w z v hp ι) y, fun O ψ Γ H η q _ h1 h2 => lm_main x.1 x.2.1 x.2.2.2.2 (by simp) lm O ψ Γ H η q h1 fun f => (h2 f).trans (and_congr_left' ?_)⟩
  exact ⟨fun w => ⟨w.1, w.2.1, fun y v => by rw [show y = 1 by simpa using v]; exact lq_one w⟩, fun w => ⟨w.1, w.2.1, nofun⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
