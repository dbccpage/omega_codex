import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LinearCoefficient.Formula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.RankFactorization.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise
section
variable (qe : CharacterDiscOfFreeGroup) (wa : ProperRingLawsAndGerms) (rj : KoszulCocycleRows) (vr : VanishingOnSubdisc) (bb : BB) (dwp : DW') {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
  {X : ClosedCurveField p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (cs : ∀ V, ¬ A.IsCuspPlace V) {G : X.Ω} (gd : A.Gd O G) {l : Y.Q → ℂ_[p]} {t : ℂ_[p]} (hl : ∀ V, A.bz 1 l V = t * X.ev V G)
include fr gd hl in
theorem zero_order_one_of_eval_eq_zero (V : A.P) (o : X.ev V G = 0) : A.HasZeroOfOrderAtLeast O l V 1 := by
  obtain ⟨J', j1, -, j2⟩ := (co_holds p X Y.odd _ _ _ Y.Q _ A.mp ⟨O, fr.1⟩).1
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ Y.odd A.mp.rc.1
  have ej : (J' : Set X.Au) = A.LayerAutomorphismSet O := Set.ext j1
  have e : ∀ W : A.P, jt D (fun _ : Fin 1 => G) (fun _ => t) W 0 = A.bz 1 l W := fun W => by simp [jt, hl]
  obtain ⟨ρ, b, sh, bd⟩ := orderOfZeroOfForms_holds p X Y.odd _ _ _ Y.Q _ (j2 Y.Q id continuousOn_id fun _ _ _ _ => rfl) 1 (fun _ => G) (fun _ => t) D 1 hD
    (fun _ => ⟨fun s o => gd.1.1 s ((j1 s).1 o), fun W o => gd.1.2.1 ⟨W, o⟩, fun W w w' o => (gd.1.2.2 W w w' o).1⟩) V V.2 fun j hj => by
      obtain rfl : j = 0 := by omega
      simp [e, hl, o]
  exact ⟨ρ, b, ej ▸ sh, fun W o => e W ▸ bd W o⟩
include qe rj bb S fr ch tg gd hl in
theorem exists_eq_smul_add_smul_of_symplectic_eq_zero (hb : IsBoundedHom O l) (t0 : t ≠ 0) {z} (z0 : z ≠ 0) {ψ : CharacterSpace₂ p O} (ow : IsExponentialOnLine l 0 z ψ) {i} (d : ψ.1 (x i) - 1 ≠ 0) {W : Ix h → ℂ_[p]}
    (H : ∀ V : A.P, X.ev V G = 0 → sy W (fun j => A.bz ψ.1 (kc O x i ψ.1 j) V) = 0) : ∃ a b : ℂ_[p], W = a • standardSymplecticMatrix₃ i + b • (ψ.1 ∘ x - 1) := by
  have C := (co_holds p X Y.odd _ _ _ Y.Q _ A.mp ⟨O, fr.1⟩).2
  have R := rj p Y S O h x fr ch X A i i
  obtain ⟨c, c1, c2, -⟩ := ((qe p Y S O h x fr ch).2.2 ψ.1 (W - (sy (ψ.1 ∘ x - 1) W / (ψ.1 (x i) - 1)) • standardSymplecticMatrix₃ i) ψ.2.1).2 (by
    rw [symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_dualVector]; exact sub_eq_zero.2 (div_mul_cancel₀ _ d).symm)
  have e : ∀ V, A.bz ψ.1 (ψ.1 - 1) V = z * t * X.ev V G := fun V => by rw [(R.2.2.2 l hb).1 0 z ψ ow, mul_assoc, ← hl]; rfl
  have q := kc_cocycle_and_comp_eq_kv qe S fr ch ψ.2.1 i i
  have r0 : A.bz ψ.1 (kc O x i ψ.1 i) = 0 := ((C _ _ q.1).1 _ _ (fun _ _ => rfl) (twisted_cocycle_eqOn_of_comp_eq fr q.1 ψ.2.1 (q.2.trans (sub_self _)))).trans
    (by simpa using (C _ _ ψ.2.1).2.1 1 _ ψ.2.1)
  obtain ⟨b, hb⟩ := bb p X Y.odd Y.Q A ⟨O, fr.1⟩ G ψ.1 c _ tg gd (mul_ne_zero z0 t0) c1 e fun V o => mul_left_cancel₀ d (by
    rw [R.2.1 _ c V c1 (by simp [e, o]), c2, symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_dualVector, symplectic_antisymm, H V o, r0]; simp)
  exact ⟨_, b, eq_add_of_sub_eq' (c2.symm.trans (funext fun j => hb _ (generator_mem_subgroup₄ fr j)))⟩
include qe wa rj vr bb dwp S fr ch tg cs gd hl in
theorem y1_key (hb : IsBoundedHom O l) (t0 : t ≠ 0) {y} (hy : y ∈ O) (ly : l y = 0) (H : ∀ (ζ : CharacterSpace₂ p O) c, Tr ζ → ζ.1 y = 1 → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz ζ.1 c = 0 → c y = 0) {η}
    (hη : ∀ m : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → m y = sy η (m ∘ x)) {i} (hi : l (x i) ≠ 0) : (fun k => l (x i) * η k - l (x k) * η i) = 0 := by
  have hp := Y.odd
  have mp := mp_holds
  have C := (co_holds p X hp _ _ _ Y.Q _ A.mp ⟨O, fr.1⟩).2
  have R := rj p Y S O h x fr ch X A i
  obtain ⟨M, δ, d1, d2⟩ := dwp p Y S O h x fr ch X A tg cs
  have z0 : ‖(0 : ℂ_[p])‖ < (p : ℝ)⁻¹ := by simpa using zero_lt_one.trans (rw_p1 (p := p))
  have : Nonempty (CharacterSpace₂ p O) := ⟨(exists_character_eq_exp_mul_boundedHom hb z0).choose⟩
  choose! ξ e using fun z hz => exists_character_eq_exp_mul_boundedHom (z := z) hb hz
  have e1 : ∀ u ∈ O, (ξ 0).1 u = 1 := fun u hu => by simp [e 0 z0 u hu]
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := d1_zero O
  have hb' : IsBoundedHom O (-l) := ⟨by simpa using d1_lin (-1) hb.1 z1, fun u hu => by simpa using hb.2 u hu⟩
  have hl' : ∀ V, A.bz 1 (-l) V = -t * X.ev V G := fun V => by
    have := congrFun ((C _ _ hb.1).2.1 (-2) _ hb.1) V
    rw [show (-2 : ℂ_[p]) • l + l = -l by ext; simp; ring] at this
    refine this.trans ?_
    change -2 * A.bz 1 l V + A.bz 1 l V = _
    rw [hl]; ring
  obtain ⟨v, hv⟩ := exists_character_inversion (p := p) (O := O)
  obtain ⟨w1, w2⟩ := (wa p Y S O h x fr ch).2 l hb
  have an : ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, ∃ f, HasSeriesValuesNearZero f fun z => φ (ξ z) := fun φ m => by
    obtain ⟨f, a, b⟩ := ((w2 _ _ (w1 φ m)).2.2 (ξ 0) ⟨0, fun u hu => by simp [e1 u hu]⟩).1.exists
    exact ⟨f, a, fun z hz => (b z _ hz fun u hu => by rw [e1 u hu, one_mul, e z hz u hu]).symm⟩
  let P : Ix h → Ix h → AnalyticFunctionAlgebra₂ p O := fun k j => Sum.elim (fun k => M (.inr k) j) (fun k => -M (.inl k) j) k
  have pe : ∀ ψ (a b : Ix h → ℂ_[p]), sy a (M.map (·.1 ψ) *ᵥ b) = ∑ k, a k * ∑ j, (P k j).1 ψ * b j := fun ψ a b => by
    rw [sy_mulVec_eq_sum]
    exact Finset.sum_congr rfl fun k _ => by cases k <;> rfl
  have su : ∀ θ (f : Ix h → CharacterSpace₂ p O → ℂ_[p]), (∀ j, IsAnalyticAlongLineWithGrowth l θ (f j)) → IsAnalyticAlongLineWithGrowth l θ (∑ j, f j) := fun θ f H =>
    Finset.sum_induction_nonempty _ _ (fun z z' a b => ((w2 _ _ a).1 _ _ b).2 le_rfl) ⟨i, Finset.mem_univ i⟩ fun j _ => H j
  have mu : ∀ {θ φ φ'}, φ ∈ AnalyticFunctionAlgebra₂ p O → IsAnalyticAlongLineWithGrowth l θ φ' → IsAnalyticAlongLineWithGrowth l θ (φ * φ') := fun a b => by simpa only [zero_add] using ((w2 _ _ (w1 _ a)).1 _ _ b).1
  have van : ∀ V : A.P, X.ev V G = 0 → ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → δ.1 (ξ z) ≠ 0 →
      sy (fun k => kc O x i (ξ z).1 k y) (M.map (·.1 (ξ z)) *ᵥ fun j => A.bz (v (ξ z)).1 (kc O x i (v (ξ z)).1 j) V) = 0 := fun V o z hz n => by
    have u := fun j => neg_neg l ▸ (((wa p Y S O h x fr ch).2 _ hb').2 _ _ (((R j).2.2.2 _ hb').2 V 1 _ one_pos (zero_order_one_of_eval_eq_zero fr gd hl' V o) rfl).1).2.1 v fun ψ => (hv ψ).2
    have kl : ∀ u ∈ CommonHomKernel (p := p) O {m | m y = 0}, l u = 0 := fun u hu => hu.2 l ly hb.1
    have := vr p Y S O h x fr ch {m | m y = 0} l _ _ hb (by norm_num) (mu δ.2 (su _ _ fun k => mu ((R k).1 y hy) (su _ _ fun j => mu (P k j).2 (u j)))) kl (fun ζ tr o => by
      simp only [Finset.sum_apply, Pi.mul_apply, Function.comp, ← pe, (hv ζ).1]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => symplectic_eq_zero_on_span ?_ _ (d1 ζ tr n V i))
      rintro _ ⟨c, a, rfl, b⟩
      rw [symplectic_cocycle_eq_sub_one_mul qe S fr ch a i hy, H ζ c tr (o y ⟨hy, fun _ m _ => m⟩) a b, mul_zero]) 0 z (ξ z) (isExponentialOnLine_zero_and_norm_sub_one_le hp hb hz (e z hz)).1 fun u hu => by simp [e z hz u hu.1, kl u hu]
    simp only [Finset.sum_apply, Pi.mul_apply, Function.comp, ← pe] at this
    exact (mul_eq_zero.1 this).resolve_left n
  choose E g g1 g2 g3 using fun j => y1_ex hp (hb'.2 _ (generator_mem_subgroup₄ fr j))
  choose f hf using fun k => an _ ((R k).1 y hy)
  choose m hm using fun k j => an _ (M k j).2
  obtain ⟨a, ha⟩ := an _ δ.2
  refine y1_alg (a := l ∘ x) hi ?_ fun j hj => ?_
  · have := symplecticForm_row 1 (l ∘ x) η (l ∘ x) i
    rw [← hη l hb.1, ly, symplecticForm_self₃] at this
    rw [symplectic_antisymm]
    simpa using this
  have := y1_ps hp (φ := fun z k => kc O x i (ξ z).1 k y) (β := fun z => M.map (·.1 (ξ z)) *ᵥ kv i j (g · z)) (ha.mul mp hp (g1 i)) hf
    (fun k => (rw_sum mp hp .univ _ _ fun n => (hm k n).mul mp hp (((g1 i).mul mp hp (hasSeriesValuesNearZero_dualVector j n)).sub mp hp ((g1 j).mul mp hp (hasSeriesValuesNearZero_dualVector i n)))).congr fun _ _ => rfl)
    (mul_ne_zero (d2 _ e1).2 (g2 i ▸ neg_ne_zero.2 hi)) (funext fun k => ?_) fun z hz n o => ?_
  · rw [(d2 _ e1).1, Matrix.one_mulVec, symplecticForm_koszulVector, g2, g2, y1_one qe S fr ch hb e hy hη i _ (hf _), y1_one qe S fr ch hb e hy hη i _ (hf _), sub_self, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hi)
  · have q := kc_cocycle_and_comp_eq_kv qe S fr ch (ξ 0).2.1 i k
    exact twisted_cocycle_eqOn_of_comp_eq fr q.1 (ξ 0).2.1 (q.2.trans (by simp [kv, e1 _ (generator_mem_subgroup₄ fr _)])) hy
  have ev : ∀ u ∈ O, (v (ξ z)).1 u = exp (z * (-l) u) := fun u hu => by rw [(hv _).2, e z hz _ (inv_mem hu), (cocycle_inv₂ hb.1 hu).2]; simp
  have dv : ∀ k, (v (ξ z)).1 (x k) - 1 = z * g k z := fun k => by rw [ev _ (generator_mem_subgroup₄ fr k), g3 k z hz]
  obtain ⟨W, hW⟩ := exists_sy_eq_of_linear (fun b => sy (fun k => kc O x i (ξ z).1 k y) (M.map (·.1 (ξ z)) *ᵥ b)) fun u a b => by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, symplecticForm_add_right₂, symplecticForm_smul_right₂]
  obtain ⟨b, c, rfl⟩ := exists_eq_smul_add_smul_of_symplectic_eq_zero qe rj bb S fr ch tg gd hl' hb' (neg_ne_zero.2 t0) n (isExponentialOnLine_zero_and_norm_sub_one_le hp hb' hz ev).1 (dv i ▸ mul_ne_zero n (right_ne_zero_of_mul o))
    fun V o' => (hW _).trans (van V o' z hz (left_ne_zero_of_mul o))
  rw [← hW, symplecticForm_koszulVector]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Pi.one_apply, dv, hj, symplecticDual_apply_self, smul_eq_mul]
  ring
end
theorem y1_of (hY : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ KoszulCocycleRows ∧ KernelValuesFinrank) (vr : VanishingOnSubdisc) (bb : BB) (dwp : DW') : Y1 := by
  classical
  obtain ⟨qe, wa, -, -, -, -, -, -, rj, cq⟩ := hY
  rintro p _ Y S O h x fr ch X A tg cs y G l ⟨hy, l₀, z₀, n₀⟩ gd z hl ly
  by_contra N
  let U : OpenSubgroup Y.Q := ⟨O, fr.1⟩
  have C := fun U => (co_holds p X Y.odd _ _ _ Y.Q _ A.mp U).2
  have H : ∀ (ζ : CharacterSpace₂ p O) c, Tr ζ → ζ.1 y = 1 → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz ζ.1 c = 0 → c y = 0 := fun ζ c ⟨n, t⟩ o a b => by
    obtain ⟨K, hK⟩ := d1_ker U a t
    have q : NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := d1_mono (fun u m => (hK u m).1) a fun u m => (hK u m).2.symm
    have w : ∀ k : ℕ, c (y ^ k) = k * c y := fun k => by
      induction k with
      | zero => simpa using twistedCocycle_one_eq_zero a
      | succ k ih => rw [pow_succ', (a.2.2.2 _ hy _ (pow_mem hy k)).2, o, ih]; push_cast; ring
    obtain ⟨e, he⟩ := Y.pro K.toOpenSubgroup
    by_contra n
    exact N ⟨K, _, c, K.toSubgroup.pow_index_mem y, q, ((C K.toOpenSubgroup _ _ q).1 _ _ (fun u m => (hK u m).2.symm) fun _ _ => rfl).trans b,
      w _ ▸ mul_ne_zero (Nat.cast_ne_zero.2 (he ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) n⟩
  obtain ⟨η, hη⟩ := y1_eta fr hy
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := d1_zero O
  have b0 : A.bz 1 0 = 0 := by simpa using (C U _ _ z1).2.1 1 _ z1
  have k : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (∀ V, A.bz 1 l V = X.ev V G) → l y = 0 → l ∘ x ∈ Submodule.span ℂ_[p] {η} := fun l z hl ly => by
    by_cases o : l ∘ x = 0
    · exact o ▸ zero_mem _
    obtain ⟨i, hi⟩ := Function.ne_iff.1 o
    obtain ⟨M, hM⟩ := U.isClosed.isCompact.exists_bound_of_continuousOn z.2.1
    obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := 1 / (|M| + 1)) (by positivity)
    rw [lt_div_iff₀ (by positivity)] at t1
    have t2 := norm_pos_iff.1 t0
    have := y1_key qe wa rj vr bb dwp S fr ch tg cs gd (l := t • l + 0) (t := t) (fun V => (congrFun ((C U _ _ z).2.1 t _ z1) V).trans (by rw [← hl]; exact (congrArg (t * A.bz 1 l V + ·) (congrFun b0 V)).trans (add_zero _)))
      ⟨d1_lin t z z1, fun u hu => by
        rw [add_zero, Pi.smul_apply, norm_smul]
        nlinarith [(hM u hu).trans (le_abs_self M)]⟩ t2 hy (by simp [ly]) H hη (i := i) (by simpa [t2] using hi)
    replace this : ∀ k, l (x i) * η k = l (x k) * η i := fun k => mul_left_cancel₀ t2 (by simpa only [add_zero, Pi.smul_apply, smul_eq_mul, mul_assoc] using sub_eq_zero.1 (congrFun this k))
    have e : η i ≠ 0 := fun e => n₀ (by rw [hη _ z₀, show η = 0 from funext fun k => mul_left_cancel₀ hi ((this k).trans (by simp [e]))]; simp [sy])
    exact Submodule.mem_span_singleton.2 ⟨l (x i) / η i, funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, this, mul_div_cancel_right₀ _ e]; rfl⟩
  let ι : CharacterSpace₂ p O := ⟨fun u => if u ∈ O then 1 else 0, d1_mono le_rfl z1 fun u hu => if_pos hu, fun u hu => if_neg hu⟩
  have e1 : ∀ u ∈ O, ι.1 u = 1 := fun u hu => if_pos hu
  have tr : Tr ι := ⟨0, fun u hu => by simp [e1 u hu]⟩
  have le : A.KernelCocycleValues O x ι.1 ≤ Submodule.span ℂ_[p] {η} := Submodule.span_le.2 (by
    rintro _ ⟨c, a, rfl, b⟩
    have q : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c := d1_mono le_rfl a fun u m => (e1 u m).symm
    have b' : A.bz 1 c = 0 := ((C U _ _ a).1 _ _ e1 fun _ _ => rfl).symm.trans b
    have := sub_mem (k _ (d1_lin 1 z q) (fun V => (congrFun ((C U _ _ z).2.1 1 _ q) V).trans (by rw [← hl, one_smul]; exact (congrArg (A.bz 1 l V + ·) (congrFun b' V)).trans (add_zero _)))
      (by simp [ly, H ι c tr (e1 y hy) a b])) (k l z hl ly)
    rwa [one_smul, Pi.add_comp, add_sub_cancel_left] at this)
  have := (Submodule.finrank_mono le).trans (finrank_span_le_card _)
  obtain ⟨e, he⟩ := Y.pro U
  rw [cq p Y S O h x fr ch X A tg cs ι tr, Set.toFinset_singleton, Finset.card_singleton, ((systemsCocyclesSecondHomology_holds p Y O).2 h x fr).1, show O.index = _ from he] at this
  have := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos e) (show 0 < Y.g - 1 by have := Y.sf.1; omega)
  omega
end ProPGrothendieck.HyperbolicCurves
