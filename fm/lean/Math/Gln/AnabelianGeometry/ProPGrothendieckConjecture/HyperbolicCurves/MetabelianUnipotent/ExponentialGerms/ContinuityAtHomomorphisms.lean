import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.ParallelRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {hh r : ℕ} {x : Ix hh → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {i₀ : Ix hh} {l m c ψ e : Y.Q → ℂ_[p]}
theorem not_forall_conjugate_finite_places {I : Type} [Finite I] (V : I → A.P) : ¬ ∀ W, ∃ i, A.AreConjugatePlaces₂ ⊤ (V i) W ∨ A.AreConjugatePlaces₂ ⊤ W (V i) := fun h => by
  have k : ∀ V W : A.P, A.AreConjugatePlaces₂ ⊤ V W → X.ev W A.t = X.ev V A.t := fun V W ⟨s, m, e⟩ =>
    e ▸ (smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (A.mp.ft m.1), A.mp.rc.2.2.1 m.1⟩) (show V.1 ∈ X.PP A.t {X.ev V A.t} from ⟨V.2.1, V.2.2.1, rfl⟩)).2.2
  refine (zeros_lemma_holds p X Y.odd A.t A.B A.mp.rc.1 A.mp.rc.2.1).2.1 ((Set.finite_range fun i => X.ev (V i) A.t).subset ?_)
  rintro _ ⟨W, -, rfl⟩
  exact (h W).imp fun i o => o.elim (fun o => (k _ _ o).symm) (k _ _)
theorem exists_smul_isBoundedHom (w : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : ∃ t ≠ (0 : ℂ_[p]), IsBoundedHom ⊤ (t • m + 0) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn w.2.1
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  exact ⟨t⁻¹, inv_ne_zero (norm_pos_iff.1 t0), d1_lin _ w (d1_zero _), fun u m => by simpa [inv_mul_le_one₀ t0] using (hB u m).trans ((le_max_left _ _).trans ht.le)⟩
theorem eventually_ne_zero_and_norm_lt_inv : ∀ᶠ t : ℂ_[p] in 𝓝[≠] 0, t ≠ 0 ∧ ‖t‖ < (p : ℝ)⁻¹ :=
  Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball] using Metric.ball_mem_nhds (0 : ℂ_[p]) (k2_p0 (p := p))))
def isContinuousAtHoms (T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]) : Prop := ∀ (ψ γ : ℂ_[p] → Y.Q → ℂ_[p]) c, (∀ᶠ z in 𝓝[≠] 0, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (ψ z) (γ z) ∧ ∀ u, ‖ψ z u - 1‖ ≤ (p : ℝ)⁻¹) → IsBoundedHom ⊤ c →
  TendstoUniformly γ c (𝓝[≠] 0) → TendstoUniformly (fun z => T (γ z)) (T c) (𝓝[≠] 0)
theorem isContinuousAtHoms_of_mem_span {K : Set ((Y.Q → ℂ_[p]) → Y.Q → ℂ_[p])} (h : ∀ T ∈ K, isContinuousAtHoms T) : ∀ T ∈ Submodule.span ℂ_[p] K, isContinuousAtHoms T := fun T m => by
  induction m using Submodule.span_induction with
  | mem T m => exact h T m
  | zero => exact fun _ _ _ _ _ _ => tendsto_const_nhds.tendstoUniformly_const
  | add T T' _ _ a b => exact fun ψ γ c u v w => (a ψ γ c u v w).add (b ψ γ c u v w)
  | smul s T _ a => exact fun ψ γ c u v w => (uniformContinuous_const_smul s).comp_tendstoUniformly (a ψ γ c u v w)
include fr
theorem norm_le_of_approx_cocycle_generators {δ : ℝ} (a : Continuous e) (o : ψ 1 = 1) (n : ∀ u, ‖ψ u‖ ≤ 1) (h : ∀ a b, ‖e (a * b) - e a - ψ a * e b‖ ≤ δ) (g : ∀ i, ‖e (x i)‖ ≤ δ) (u : Y.Q) : ‖e u‖ ≤ δ := by
  obtain ⟨hO, z, hx, hz⟩ := fr
  have : CompactSpace (⊤ : Subgroup Y.Q) := isCompact_iff_compactSpace.1 isCompact_univ
  have e1 : ‖e 1‖ ≤ δ := by simpa [o] using h 1 1
  have n' : ∀ a b, ‖e b‖ ≤ δ → ‖ψ a * e b‖ ≤ δ := fun a b w => by simpa using norm_mul_le_mul_of_le_of_le (n a) w
  let H : Subgroup (⊤ : Subgroup Y.Q) :=
    { carrier := {u | ‖e u‖ ≤ δ}
      one_mem' := e1
      mul_mem' := fun {a b} v w => by simpa using ultrametric_norm_add_le_of_le_of_le (ultrametric_norm_add_le_of_le_of_le (h a b) (n' a b w)) v
      inv_mem' := fun {a} v => by simpa using ultrametric_norm_sub_le_of_le_of_le e1 (ultrametric_norm_add_le_of_le_of_le (h a⁻¹ a) (n' a⁻¹ a v)) }
  exact (isClosed_le (a.comp continuous_subtype_val).norm continuous_const).closure_subset_iff.2 ((Subgroup.closure_le H).2 (by rintro _ ⟨i, rfl⟩; exact (congrArg (‖e ·‖) (hx i)).symm.trans_le (g i)))
    (dense_closure_of_isProPSurfaceGroup z (exists_index_eq_prime_pow_of_isOpen Y ⊤ hO) hz ⟨u, trivial⟩)
include S
theorem isContinuousAtHoms_logarithm {κ : MulAut Y.Q} (sm : ActsTriviallyOnFrattiniQuotient p ⊤ κ) : isContinuousAtHoms (lg (p := p) κ) := fun ψ γ c z hc t => by
  obtain ⟨M, H⟩ := (j_p1 p Y S ⊤ hh x fr characteristic_top_surfaceGroup κ sm).2 _ (inv_lt_one_of_one_lt₀ (rw_p1 (p := p)))
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine Metric.tendstoUniformly_iff.2 fun ε ε0 => ?_
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (rw_p1 (p := p))).eventually_ge_atTop (M / (ε / 2))).exists
  have b : ∀ a : ℝ, a * p ^ (2 * k) ≤ M → a ≤ ε / 2 / p ^ k := fun a w => by
    rw [div_le_iff₀ (half_pos ε0)] at hk
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (le_of_eq_of_le (by ring) (w.trans hk)) (pow_pos p0 k)
  filter_upwards [z, Metric.tendstoUniformly_iff.1 t _ (lt_min one_pos (show 0 < ε / 2 / p ^ k by positivity))] with y z w u
  simp only [dist_eq_norm, lt_min_iff] at w ⊢
  have := ultrametric_norm_sub_le_of_le_of_le (ultrametric_norm_add_le_of_le_of_le (ultrametric_norm_sub_le_of_le_of_le (w ((κ ^ p ^ k) u)).2.le (w u).2.le) (b _ (H κ sm _ _ z.1 (fun v _ => ⟨z.2 v, by simpa using ultrametric_norm_sub_le_of_le_of_le (hc.2 v trivial) (w v).1.le⟩) u trivial k).1))
    (b _ (H κ sm _ _ hc.1 (fun v _ => ⟨by simp, hc.2 v trivial⟩) u trivial k).1)
  rw [show _ - _ = (p : ℂ_[p]) ^ k * (lg κ c u - lg κ (γ y) u) by ring, norm_mul, norm_pow, mp_norm_p, inv_pow, ← div_eq_inv_mul, div_le_div_iff_of_pos_right (by positivity)] at this
  exact this.trans_lt (half_lt_self ε0)
theorem exists_cocycle_family_tendstoUniformly {Ψ : ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (hΨ : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u)) (hl : IsBoundedHom ⊤ l) (x0 : l (x i₀) ≠ 0) (hc : IsBoundedHom ⊤ c) (o : sy (l ∘ x) (c ∘ x) = 0) :
    ∃ γ : ℂ_[p] → Y.Q → ℂ_[p], (∀ᶠ z in 𝓝[≠] 0, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 (γ z)) ∧ TendstoUniformly γ c (𝓝[≠] 0) := by
  let D : ℂ_[p] → Ix hh → ℂ_[p] := fun z => z⁻¹ • ((Ψ z).1 ∘ x - 1)
  have t : ∀ i, Tendsto (D · i) (𝓝[≠] 0) (𝓝 (l (x i))) := fun i => by
    have := (tendstoUniformly_exp_differenceQuotient (ψ := 1) (fun u => hl.2 u trivial) (by simp)).tendsto_at (x i)
    rw [one_mul] at this
    exact this.congr' (eventually_ne_zero_and_norm_lt_inv.mono fun z o => by simp [D, hΨ z o.2])
  have t' : Tendsto (fun z => (sy (D z) (c ∘ x) / D z i₀) • standardSymplecticMatrix₃ (R := ℂ_[p]) i₀) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun z => sy (D z) (c ∘ x)) (𝓝[≠] 0) (𝓝 (sy (l ∘ x) (c ∘ x))) := tendsto_finsetSum _ fun i _ => ((t _).mul_const _).sub ((t _).mul_const _)
    simpa [o] using (this.div (t i₀) x0).smul_const (standardSymplecticMatrix₃ (R := ℂ_[p]) i₀)
  have : ∀ z, ∃ γ, z ≠ 0 → D z i₀ ≠ 0 → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 γ ∧ γ ∘ x = c ∘ x - (sy (D z) (c ∘ x) / D z i₀) • standardSymplecticMatrix₃ i₀ := fun z => by
    by_cases n : z ≠ 0 ∧ D z i₀ ≠ 0
    · refine (((characterDiscOfFreeGroup_holds p Y S ⊤ hh x fr characteristic_top_surfaceGroup).2.2 _ _ (Ψ z).2.1).2 ?_).imp fun _ a _ _ => ⟨a.1, a.2.1⟩
      rw [show (Ψ z).1 ∘ x - 1 = z • D z from (smul_inv_smul₀ n.1 _).symm, symplectic_antisymm, symplecticForm_smul_right₂, symplectic_antisymm, symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_dualVector, div_mul_cancel₀ _ n.2]
      simp
    · exact ⟨0, fun a b => (n ⟨a, b⟩).elim⟩
  choose γ hγ using this
  have E := eventually_ne_zero_and_norm_lt_inv.and ((t i₀).eventually_ne x0)
  refine ⟨γ, E.mono fun z a => (hγ z a.1.1 a.2).1, tendstoUniformly_of_norm_sub_le (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_norm_zero).max t'.norm) (E.mono fun z a => ?_)⟩
  obtain ⟨z1, z2⟩ := hγ z a.1.1 a.2
  have n := fun u => norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl a.1.2 (u := u) trivial)
  refine norm_le_of_approx_cocycle_generators fr (e := γ z - c) ((cocycle_continuous_and_map_mul z1).2.1.sub (cocycle_continuous_and_map_mul hc.1).2.1) z1.2.2.1 (fun u => hΨ z a.1.2 u ▸ (n u).2) (fun u v => le_max_of_le_left ?_) fun i => le_max_of_le_right ?_
  · have := norm_mul_le_mul_of_le_of_le (((n u).1.trans (norm_mul _ _)).trans_le (mul_le_of_le_one_right (norm_nonneg z) (hl.2 u trivial))) (hc.2 v trivial)
    rw [← hΨ z a.1.2, mul_one] at this
    refine Eq.trans_le (congrArg norm ?_) this
    simp only [Pi.sub_apply, (cocycle_continuous_and_map_mul z1).2.2.2.2.2, (cocycle_continuous_and_map_mul hc.1).2.2.2.2.2, Pi.one_apply]; ring
  · rw [show (γ z - c) (x i) = (γ z ∘ x - c ∘ x) i from rfl, z2, sub_sub_cancel_left, Pi.neg_apply, norm_neg]
    exact norm_le_pi_norm _ _
include tg
theorem exists_orthogonal_hom_form_ne_zero (nc : ∀ V, ¬ A.IsCuspPlace V) (nh : A.NonhyperellipticSeparation) (wv : A.HasWeight₂ ⊤ 1 l) (V : A.P) : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c ∧ sy (l ∘ x) (c ∘ x) = 0 ∧ A.bz 1 c V ≠ 0 := by
  obtain ⟨m, n, e, f, G, -, lw, -, hf, -⟩ := weightsZeroAndOne_holds p X Y.odd Y.Q A tg ⟨⊤, normal_of_ch characteristic_top_surfaceGroup⟩
  by_contra! o
  refine not_forall_conjugate_finite_places (fun _ : Unit => V) fun W => ⟨(), .inr (nh W V fun H y _ => ?_)⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((lw H).1 y)
  rw [(sum_smul_mem_and_ev_sum_smul₂ V.2.1 (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 V) a).2]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((algebraMap (Qb p) ℂ_[p]).injective ((((hf i).2 V).symm.trans (o _ (hf i).1.1 ?_)).trans (map_zero _).symm))
  refine eq_zero_of_smul_eq_char_zpow_mul Y.odd A.mp.rc.1 tt_holds (i := -1) (by decide) (nearOne_mono (nearOne_and (nearOne_and ((galoisActionAndLayers_holds p X Y.odd Y.Q A tg).2.2.1 ⊤).1
    (kernelIsotropy_holds p Y S _ hh x fr characteristic_top_surfaceGroup X A tg nc).2) (nearOne_and wv.2 (hf i).1.2)) fun s ⟨⟨⟨κ, g, _⟩, a⟩, b, c⟩ _ => ?_)
  have z : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
  have r : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
  rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ z]
  refine mul_left_cancel₀ z (.trans ?_ (a κ g _ _ wv.1 (hf i).1.1))
  simp only [sy, Function.comp_apply, b κ g _ trivial, c κ g _ trivial, r, map_sum, map_sub, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end ProPGrothendieck.HyperbolicCurves
