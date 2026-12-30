import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PointsOverPoint.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V PowerSeries
theorem nw_of_not_kl {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} (p2 : p ≠ 2) (rv : V.SecondTailReductionStatement) {η e r} {d : Fin r → _} (hη : IsCompatibleRootsOfUnity₃ 2 η) (z : IsZeroFamilyOffCusps A e d)
    (H : ∀ i N, CurvesOverTowers.HasFewCyclicDegreePExtensions N → ∃ σ ∈ N, ∃ (n : ℕ) (b : Fin (n + 2) → _) (φ : Fin (n + 2) → ℕ → ℂ_[p]), (∀ t, V.IsResidueFree A (b t) ∧ IsFormSeriesOnSheet A (b t) (d i) (φ t)) ∧ ¬ KummerExponentsMatch X.ζ X.ζ (σ, 1) (CurvesOverTowers.rs (d i).φ (d i).z φ) 0) : ValuesMoveOnLevel A η e r := fun U j e₁ l h q => by
  obtain ⟨y, w, u⟩ := (localExpansionLemma_holds p X p2 A e r d U z l).2 j e₁ h q
  refine rv p X p2 U η e₁ _ y hη w fun i N s => ?_
  obtain ⟨i', u⟩ := u i
  obtain ⟨σ, m, n, b, φ, a, c⟩ := H i' N s
  have z0 := ((zero_order_one_iff_isSimpleZeroOffCusps p2).2 (z i').1 0).1
  have w0 := ((zero_order_one_iff_isSimpleZeroOffCusps p2).2 (w i).1 0).1
  choose ψ hψ using fun t => exists_isFormSeriesOnSheet w0.1 (hom_indicator_of_le (a t).1.1 l)
  refine ⟨σ, m, n, _, ψ, fun t => ⟨⟨hom_indicator_of_le (a t).1.1 l, fun V v s o f => (Set.indicator_of_mem o _).trans ((a t).1.2 V (l.2 ▸ v) s (l.1.1 o) f)⟩, hψ t⟩, fun k => c ?_⟩
  have p0 : (p : ℂ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  have e1 : dv (d i').φ (d i').z = fun n => (p : ℂ_[p]) ^ j * dv (y i).φ (y i).z n := (formCoeff_eq_of_liesOverPoint p2 z0.1 l w0.1 u z0.2.1 (φ₁ := (p : ℂ_[p]) ^ j • (y i).φ) (by
    simpa [q, IsFormSeriesOnSheet, add_comm, ← succ_nsmul, sub_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p]] using (l2_holds p X p2 U _ _ _ _ _ _ _ w0.2.1).2.1 (p ^ j - 1) _ _ _ w0.2.1)).symm.trans (funext (formCoeff_smul _))
  have e2 : CurvesOverTowers.rs (y i).φ (y i).z ψ = p ^ (j * (n + 1)) * CurvesOverTowers.rs (d i').φ (d i').z φ := by
    simp only [CurvesOverTowers.rs, e1, fun t => show dv (ψ t) (y i).z = dv (φ t) (d i').z from formCoeff_eq_of_liesOverPoint p2 z0.1 l w0.1 u (a t).2 (hψ t)]
    rw [show (mk fun k => (p : ℂ_[p]) ^ j * dv (y i).φ (y i).z (k + 1)) = (p : ℂ_[p]) ^ j • mk fun k => dv (y i).φ (y i).z (k + 1) from by ext; simp, PowerSeries.smul_inv, smul_pow, mul_smul_comm, map_smul, smul_eq_mul, pow_mul, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ p0)]
  rw [e2] at k
  rw [KummerExponentsMatch, ← map_add_atTop_eq_nat (j * (n + 1)), eventually_map]
  exact k.mono fun t => Exists.imp fun _ o => by simpa only [pow_add, mul_assoc, mul_zero] using o
theorem valuesMoveOnDeeperLevels_of_inertiaLiftsToGaussRing (gz : V.FirstTailReductionStatement) (nz : V.SingleZeroCase) (rv : V.SecondTailReductionStatement) : ValuesMoveOnDeeperLevels := by
  intro p hp X p2 A η e r d hη hy cc zf n0
  choose B₁ B b1 b2 b3 b4 using fun i => gz p X p2 A e (d i) cc (zf i).1
  obtain ⟨A₁, a1, a2, a3⟩ := exists_common_covering p2 B₁ b1 b2
  refine ⟨A₁, a1, a2, fun A₂ l₂ => ?_⟩
  have l : A.IsCoveringWithSameCusps A₂ := K.k_tr a1 l₂
  obtain rfl | r0 := eq_or_ne r 0
  · refine Eventually.of_forall fun m U e₁ lU _ hz i => ?_
    obtain ⟨d₃, z₃, -⟩ := (localExpansionLemma_holds p X p2 A e 0 d U zf (K.k_tr l lU)).2 m e₁ hz i
    exact nw_of_not_kl p2 rv hη z₃ fun i => (Fin.cast (zero_mul _) i).elim0
  have L := localExpansionLemma_holds p X p2 A e r d A₂ zf l
  obtain ⟨j, e₂, h₂, s₂, i₂⟩ := L.1 r0
  obtain ⟨d₂, z₂, y₂⟩ := L.2 j e₂ h₂ i₂
  choose c hc using y₂
  have he : A.IsPadicClass p e := hz_of_zo hη (zf ⟨0, r0.bot_lt⟩).1
  have N := fun i => nz p X p2 A₂ e₂ (d₂ i) (B (c i)) (Hy_of_Le l hy) (z₂ i).1 s₂ (fun V v => residue_ne_zero_on_covering p2 l he i₂ (n0 V (l.2 ▸ v))) (b3 (c i))
    (b4 (c i) A₂ e₂ (d₂ i) (K.k_tr (a3 (c i)) l₂) (z₂ i).1 (hc i))
  filter_upwards [(tendsto_sub_atTop_nat j).eventually (eventually_all.2 N), eventually_ge_atTop j] with m hm jm U e₁ lU mU hz iU
  obtain ⟨q1, q2⟩ := level_iff_dvd_primitive_part jm i₂ lU.1.1 mU iU
  obtain ⟨d₃, z₃, y₃⟩ := (localExpansionLemma_holds p X p2 A₂ e₂ _ d₂ U z₂ lU).2 (m - j) e₁ hz q2
  have R := nw_of_not_kl p2 rv hη z₃ fun i N sN => (y₃ i).elim fun i' y => hm i' U e₁ (d₃ i) N lU q1 q2 (z₃ i).1 y sN
  rwa [mul_assoc, mul_comm (A₂.J.relIndex A.J), Subgroup.relIndex_mul_relIndex _ _ _ lU.1.1 l.1.1] at R
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
