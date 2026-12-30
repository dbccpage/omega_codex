import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.WeightZeroWalls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.VanishingGerm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Topology
theorem w2_kill {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h}
    {X : ClosedCurveField p} {A : Cu X Q} (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e) {N : Set (MulAut Q)} {R : Set Q} (tr : ∀ n ∈ N, IsTrivialOnHoms p O n ∧ ∀ u ∈ R, n.symm u ∈ R) {ψ : CharacterSpace₂ p O} (so : MatricesSpanTop O x i e N ψ)
    (hR : ∀ u ∈ R, ∀ c, ψ.1 u = 1 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → A.bz ψ.1 c = 0 → c u = 0) (h2 : 2 ≤ Module.finrank ℂ_[p] (A.KernelCocycleValues O x ψ.1)) {y} (m : y ∈ R) (k : ψ.1 y = 1) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c) : c y = 0 := by
  classical
  have d := sub_ne_zero.2 so.1
  have io : ∀ u, ψ.1 u = 1 → u ∈ O := fun u a => by_contra fun n => one_ne_zero (a.symm.trans (ψ.2.2 u n))
  let v : Q → Fin r → ℂ_[p] := fun u j => kc O x i ψ.1 (e j) u
  suffices v y = 0 by simpa [d, k, show ∀ j, kc O x i ψ.1 (e j) y = 0 from congrFun this] using cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z (io y k)
  by_contra o
  obtain ⟨j, hj⟩ := Function.ne_iff.1 o
  refine absurd (h2.trans ((Submodule.finrank_mono (t := Submodule.span ℂ_[p] {ψ.1 ∘ x - 1}) (Submodule.span_le.2 ?_)).trans (finrank_span_le_card _))) (by simp)
  rintro _ ⟨c, z, rfl, b⟩
  have : ∀ M ∈ Submodule.span ℂ_[p] ((my O x i e · ψ.1) '' N), signedCocycleCoordinates x i e ψ.1 c ⬝ᵥ v y ᵥ* M = 0 := fun M a => by
    induction a using Submodule.span_induction with
    | mem M a =>
      obtain ⟨n, a, rfl⟩ := a
      have t := (tr n a).1
      have w := character_comp_eq_of_tv H t ψ
      have w' : ψ.1 ∘ n.symm = ψ.1 := by ext u; simpa using (congrFun w (n.symm u)).symm
      have k' : ψ.1 (n.symm y) = 1 := (congrFun w' y).trans k
      have : v y ᵥ* my O x i e n ψ.1 = (ψ.1 (x i) - 1) ^ 2 • v (n.symm y) := funext fun j => by
        have z' := dp_comp H.ch (dp_sym t.1) (H.U.k ψ.2.1 i (e j))
        rw [w'] at z'
        have := cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z' (io y k)
        rw [k] at this
        simp only [Matrix.vecMul, dotProduct, my_apply, w, mul_comm (v _ _)]
        refine this.symm.trans ?_
        simp only [v, Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring
      rw [this, dotProduct_smul, dotProduct, ← cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z (io _ k'), hR _ ((tr n a).2 y m) c k' z b, k']
      simp
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.vecMul_add, dotProduct_add, a, b, add_zero]
    | smul _ _ _ a => rw [Matrix.vecMul_smul, dotProduct_smul, a, smul_zero]
  have P : ∀ l, signedCocycleCoordinates x i e ψ.1 c l = 0 := fun l => by
    have := this (Matrix.vecMulVec (Pi.single j 1) (Pi.single l 1)) (so.2 ▸ trivial)
    rw [Matrix.vecMul_vecMulVec, dotProduct_single_one, dotProduct_smul, dotProduct_single_one, smul_eq_zero] at this
    exact this.resolve_left hj
  refine Submodule.mem_span_singleton.2 ⟨c (x i) / (ψ.1 (x i) - 1), funext fun l => ?_⟩
  have := cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en z (H.U.m l)
  simp only [P, zero_mul, Finset.sum_const_zero, mul_eq_zero, d, false_or, sub_eq_zero] at this
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Pi.one_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ d]
theorem w2_holds : W2 := by
  obtain ⟨qe, qw, qv, qc, -⟩ := j_Y
  intro p _ Y S O h x hs ch X A tg cs r i e N ζ R y en so tr hR hy
  have tv := fun n m => (tr n m).1
  classical
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S qe qw qv qc hs ch (fun i j u => kc_apply_mem_la qe S hs ch qw i j) i
  obtain ⟨-, -, -, s4⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x hs
  obtain ⟨-, -, e3⟩ := qe p Y S O h x hs ch
  have W := (qw p Y S O h x hs ch).2
  have h2 : 2 ≤ h := let ⟨_, _, c⟩ := hs.2; c.1
  obtain ⟨δ, d0, d1, d2⟩ := wf_del H tv so
  have dL : δ ∈ AnalyticFunctionAlgebra₂ p O := Algebra.adjoin_le (by
    rintro _ ⟨a, b, u, m, rfl | rfl⟩
    exacts [H.R a b u m, H.W u]) d0
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans (rw_p1 (p := p)))
  obtain ⟨l₀, b₀, f₀⟩ := exists_free_boundedHom_line hs e3
  obtain ⟨o, o1⟩ := exists_character_eq_exp_mul_boundedHom b₀ (z := 0) (by simpa using p0)
  simp only [zero_mul, exp_zero] at o1
  have t : Tr o := ⟨0, by simpa using o1⟩
  have G := fun l b φ m => ((W l b).2 0 φ ((W l b).1 φ m)).2.2 o t
  obtain ⟨F₀, g₀, -⟩ := (G l₀ b₀ δ dL).1
  obtain ⟨k, k0⟩ : ∃ k, coeff k F₀ ≠ 0 := by
    by_contra! c
    exact d1 (congrFun ((qc p Y S O h x hs ch).2.2 l₀ b₀ f₀ δ dL o t ((PowerSeries.ext c : F₀ = 0) ▸ g₀)) ζ)
  obtain ⟨g, hg⟩ := coefficientsAtOnePolynomial_of_kernelValuesFinrank j_Y p Y S O h x hs ch δ d0 k
  choose n hn using fun k => s4 _ (hy k).1.1
  replace hn : ∀ k l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l (y k) = (zC p ∘ n k) ⬝ᵥ (l ∘ x) := hn
  have n0 : ∀ k, (zC p ∘ n k) ⬝ᵥ (l₀ ∘ x) ≠ 0 := fun k c => let ⟨m, a, b⟩ := (hy k).1.2; b (f₀ _ (hy k).1.1 ((hn k _ b₀.1).trans c) m a)
  choose a b ab using fun k => wf_ex h2 (n := zC p ∘ n k) fun c => n0 k (by rw [c, zero_dotProduct])
  have ex := fun β => (e3 1 β (cocycle_one_zero O)).2 (by simp [sy])
  obtain ⟨k, j, c, f⟩ := wf_poly (fun k => wf_L (zC p ∘ n k)) (fun k => wf_M (a k) (b k) ((zC p ∘ n k) ⬝ᵥ standardSymplecticMatrix₃ (b k)) ((zC p ∘ n k) ⬝ᵥ standardSymplecticMatrix₃ (a k))) g _
    (hg _ o _ b₀ o1 g₀ ▸ k0) n0 ab (fun j β β1 β2 β3 => by
    obtain ⟨l, z, rfl, l1⟩ := ex β
    have hb : IsBoundedHom O l := ⟨z, fun u m => (l1 u m).trans β1⟩
    have yO := (hy j).1.1
    have m := H.R (a j) (b j) _ yO
    obtain ⟨F, g1, -⟩ := (G l hb δ dL).1
    obtain ⟨F', g2, -⟩ := (G l hb _ m).1
    have q : F * F' = 0 := (G l hb _ (mul_mem dL m)).1.unique (((G l hb δ dL).2 F g1).2.2 _ _ g2).2 ⟨⟨0, series_bounded_zero le_rfl⟩, fun w ψ w1 s => by
      obtain ⟨n, ow⟩ := exists_isExponentialOnLine Y.odd hb t w1 s
      refine (vanishingOnSubdisc_holds p Y S O h x hs ch {l} l 0 _ hb zero_lt_one ((W l hb).1 _ (mul_mem dL m)) (fun u v => v.2 l rfl z) (fun ξ a b => mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => ?_)) n w ψ ow
        fun u v => ?_).trans (mp_zero w).symm
      · exact w2_kill H en tr (d2 ξ d) (fun u v c => hR u v ξ c a) ((kernelValuesFinrank_holds p Y S O h x hs ch X A tg cs ξ a).ge.trans' h2) (hy j).2 (b _ ⟨yO, by rintro _ rfl -; exact (hn j _ z).trans β2⟩) (H.U.k ξ.2.1 _ _)
      · rw [s u v.1, o1 u v.1, v.2 l rfl z, mul_zero, exp_zero, one_mul]⟩
    rw [← hg l o F hb o1 g1, (mul_eq_zero.1 q).resolve_right fun q => β3 ?_, map_zero]
    refine wf_der Y.odd (M := ‖(standardSymplecticMatrix₃ (b j) : _ → ℂ_[p])‖ + ‖(standardSymplecticMatrix₃ (a j) : _ → ℂ_[p])‖) fun w w1 => ?_
    obtain ⟨ψ, s⟩ := exists_character_eq_exp_mul_boundedHom hb w1
    have c0 : kc O x (a j) ψ.1 (b j) (y j) = 0 := (g2.2 w ψ w1 fun u v => by rw [o1 u v, one_mul, s u v]).trans (q ▸ mp_zero w)
    have nm : ∀ u ∈ O, ‖ψ.1 u - 1‖ ≤ ‖w‖ := fun u v => by
      have := (norm_mul_le w _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb.2 u v))
      rwa [s u v, ← exp_zero, ((ex_holds₂ p ℂ_[p] Y.odd (by simp)).1 _ 0 (this.trans w1.le) (by simp)).2.1, sub_zero]
    obtain ⟨c, c1, c2, c3⟩ := (e3 ψ.1 (kv (a j) (b j) (ψ.1 ∘ x - 1)) ψ.2.1).2 (by rw [symplecticForm_koszulVector]; ring)
    obtain ⟨l', z', c4, -⟩ := ex (c ∘ x)
    rw [H.U.ex (H.U.k c1 _ _) c1 (fun d => (H.U.v c1 _ _ d).trans (congrFun c2 d).symm) yO] at c0
    convert norm_le_of_almost_additive_of_vanish_on_generators hs (d := fun u => l' u - c u) (z'.2.1.sub c1.2.1) (fun u v u' v' => ?_) (fun d => sub_eq_zero.2 (congrFun c4 d)) _ yO using 2
    · simp [c0, hn j l' z', c4, c2, kv, s _ (H.U.m _)]
    rw [(z'.2.2.2 u v u' v').2, (c1.2.2.2 u v u' v').2, show ∀ a b c d e : ℂ_[p], c + (1 : Y.Q → ℂ_[p]) u * d - (a + e * b) - (c - a) - (d - b) = -(b * (e - 1)) from
      fun _ _ _ _ _ => by simp only [Pi.one_apply]; ring, norm_neg, norm_mul, norm_pow, sq, ← mul_assoc]
    refine mul_le_mul ((c3 u' v').trans ((norm_sub_le _ _).trans ?_)) (nm u v) (norm_nonneg _) (by positivity)
    rw [norm_smul, norm_smul, mul_comm _ ‖w‖, mul_add]
    gcongr <;> exact nm _ (H.U.m _))
  refine ⟨k, j, c, fun l m s u => mul_left_cancel₀ (n0 k) ?_⟩
  have f1 := f (l ∘ x)
  have f2 := f (m ∘ x)
  simp only [← hn _ l s, ← hn _ m u, wf_L, LinearMap.coe_mk, AddHom.coe_mk] at f1 f2
  linear_combination l (y k) * f2 - m (y k) * f1
end ProPGrothendieck.HyperbolicCurves
