import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.NonvanishingDensity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {V W I J : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [Fintype I] [Fintype J]
theorem hasSum_coeff_mul_prod_of_continuous_ringHom {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (f) : HasSum (fun d => zC p (coeff d f) * ∏ i, e (X i) ^ d i) (e f) := by
  obtain ⟨v, a, b, s⟩ := exists_continuous_eval_hasSum _ (norm_map_X_lt_one c)
  have := s f
  rwa [continuous_eval_mvPowerSeries_ext a c b] at this
theorem norm_continuous_mvPowerSeries_ringHom_le_one {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (f) : ‖e f‖ ≤ 1 := by
  rw [← (hasSum_coeff_mul_prod_of_continuous_ringHom c f).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_
  rw [norm_mul, norm_prod, SenTheoryCharts.norm_zC₂]
  exact mul_le_one₀ (PadicInt.norm_le_one _) (by positivity) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (norm_map_X_lt_one c i).le))
def fbG (f : MvPowerSeries (I ⊕ J) ℤ_[p]) (d : J →₀ ℕ) : MvPowerSeries I ℤ_[p] := fun a => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, d)) f
theorem hasSum_partial_coeff_mul_prod_inr {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} {e' : MvPowerSeries (I ⊕ J) ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (c' : Continuous e') (h : ∀ i, e' (X (.inl i)) = e (X i)) (f) :
    HasSum (fun d => e (fbG f d) * ∏ j, e' (X (.inr j)) ^ d j) (e' f) :=
  (((Equiv.prodComm _ _).trans Finsupp.sumFinsuppEquivProdFinsupp.symm).hasSum_iff.2 (hasSum_coeff_mul_prod_of_continuous_ringHom c' f)).prod_fiberwise fun d => by
    refine Eq.subst (motive := (HasSum · _)) (funext fun a => ?_) ((hasSum_coeff_mul_prod_of_continuous_ringHom c (fbG f d)).mul_right (∏ j, e' (X (.inr j)) ^ d j))
    simp only [Function.comp, Fintype.prod_sum_type, h, mul_assoc]; rfl
variable (W) in
def FibreBoundedFunctions (ψ : Pt p V) : Submodule ℂ_[p] (Pt p W → ℂ_[p]) := Submodule.span _ {F | ∃ φ ∈ BoundedCharacterFunctions p (V × W), F = fun χ => φ (ψ.coprod χ)}
def fbS (y : J → W) : Submodule ℂ_[p] (Pt p W → ℂ_[p]) where
  carrier := {F | ∃ (a : (J →₀ ℕ) → ℂ_[p]) (K : Set ℂ_[p]), IsCompact K ∧ (∀ d, a d ∈ K) ∧ ∀ χ : Pt p W, Continuous χ → HasSum (fun d => a d * ∏ j, (χ (y j) - 1) ^ d j) (F χ)}
  add_mem' := fun ⟨a, K, k, m, h⟩ ⟨b, L, l, n, g⟩ => ⟨a + b, K + L, k.add l, fun d => Set.add_mem_add (m d) (n d), fun χ c => by simpa [add_mul] using (h χ c).add (g χ c)⟩
  zero_mem' := ⟨0, {0}, isCompact_singleton, fun _ => rfl, fun _ _ => by simpa using hasSum_zero⟩
  smul_mem' := fun t _ ⟨a, K, k, m, h⟩ => ⟨t • a, t • K, k.smul t, fun d => Set.smul_mem_smul_set (m d), fun χ c => by simpa [mul_assoc] using (h χ c).mul_left t⟩
theorem continuous_character_coprod₃ {ψ : Pt p V} {χ : Pt p W} (c : Continuous ψ) (d : Continuous χ) : Continuous (ψ.coprod χ) := (c.comp continuous_fst).mul (d.comp continuous_snd)
variable [IsTopologicalGroup V] [IsTopologicalGroup W] {ψ : Pt p V} (c : Continuous ψ)
section
variable {x : I → V} {ω : V →* MvPowerSeries I ℤ_[p]} {y : J → W} {θ : W →* MvPowerSeries J ℤ_[p]} (u : IsUniversalCharacterBasis x ω) (w : IsUniversalCharacterBasis y θ)
include w
omit [IsTopologicalGroup W] in
theorem exists_character_param_unit_polydisc : ∃ P : (J → ℂ_[p]) → Pt p W, (∀ z, ‖z‖ < 1 → Continuous (P z) ∧ ∀ j, P z (y j) - 1 = z j) := by
  choose! P h using fun (z : J → ℂ_[p]) (n : ‖z‖ < 1) => show ∃ χ : Pt p W, Continuous χ ∧ ∀ j, χ (y j) - 1 = z j from
    let ⟨e, a, b, _⟩ := exists_continuous_eval_hasSum z ((pi_norm_lt_iff one_pos).1 n); ⟨e.toMonoidHom.comp θ, a.comp w.2.2.2.1, fun j => by simp [w.2.2.2.2.1, b]⟩
  exact ⟨P, h⟩
theorem exists_point_ne_zero_countable_compact_families {T L : Type} [TopologicalSpace T] [Countable L] {cf : T → (J →₀ ℕ) → ℂ_[p]} (cc : ∀ d, Continuous (cf · d)) (cb : ∀ f d, ‖cf f d‖ ≤ 1) {F : T → Pt p W → ℂ_[p]}
    (h : ∀ f (χ : Pt p W), Continuous χ → HasSum (fun d => cf f d * ∏ j, (χ (y j) - 1) ^ d j) (F f χ)) (K : L → Set T) (k : ∀ l, IsCompact (K l) ∧ ∀ f ∈ K l, ∃ χ : Pt p W, Continuous χ ∧ F f χ ≠ 0) :
    ∃ χ : Pt p W, Continuous χ ∧ ∀ l, ∀ f ∈ K l, F f χ ≠ 0 := by
  obtain ⟨P, q⟩ := exists_character_param_unit_polydisc w
  obtain ⟨E, e⟩ := exists_evaluation_universalCharacter w
  have s : ∀ z, ‖z‖ < 1 → ∀ f, HasSum (fun d => cf f d * ∏ i, z i ^ d i) (F f (P z)) := fun z n f => by simpa only [(q z n).2] using h f _ (q z n).1
  obtain ⟨z, a, b⟩ := (dense_iInter_of_isOpen (fun _ => isOpen_interior) fun l => dense_interior_nonvanishing_of_isCompact cc cb (E := fun z f => F f (P z)) s (k l).1 fun f m => by
    obtain ⟨χ, d, n⟩ := (k l).2 f m
    have o : ‖fun j => χ (y j) - 1‖ < 1 := (pi_norm_lt_iff one_pos).2 fun j => by simpa [← (e χ d).2, w.2.2.2.2.1] using norm_map_X_lt_one (e χ d).1 j
    exact ⟨_, o, (s _ o f).unique (h f χ d) ▸ n⟩).exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.2 (show (0 : ℝ) < 2⁻¹ by norm_num))
  replace b := mem_ball_zero_iff.1 b
  exact ⟨P z, (q z (by linarith)).1, fun l => interior_subset (Set.mem_iInter.1 a l) b.le⟩
include u c
theorem exists_evaluation_coprod_hasSum : ∃ (Ω : V × W →* MvPowerSeries (I ⊕ J) ℤ_[p]) (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (E : Pt p W → _ →+* ℂ_[p]), IsUniversalCharacterBasis (Sum.elim (fun i => (x i, 1)) fun j => (1, y j)) Ω ∧ Continuous e ∧ ∀ χ : Pt p W, Continuous χ →
    Continuous (E χ) ∧ (E χ).toMonoidHom.comp Ω = ψ.coprod χ ∧ ∀ f, HasSum (fun d => e (fbG f d) * ∏ j, (χ (y j) - 1) ^ d j) (E χ f) := by
  obtain ⟨Ω, v⟩ := exists_isUniversalCharacterBasis_prod u w
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter v
  obtain ⟨e, l⟩ := exists_evaluation_universalCharacter u
  refine ⟨Ω, e ψ, fun χ => E (ψ.coprod χ), v, (l ψ c).1, fun χ d => ?_⟩
  obtain ⟨a, b⟩ := k _ (continuous_character_coprod₃ c d)
  have t : ∀ i, E (ψ.coprod χ) (X i) = ψ.coprod χ (Sum.elim (fun i => (x i, 1)) (fun j => (1, y j)) i) - 1 := fun i => by simp only [← b, v.2.2.2.2.1]; simp
  exact ⟨a, MonoidHom.ext b, fun f => by simpa [t] using hasSum_partial_coeff_mul_prod_inr (l ψ c).1 a (fun i => by simp [t, ← (l ψ c).2, u.2.2.2.2.1]) f⟩
theorem fibreFunctions_le_series : FibreBoundedFunctions W ψ ≤ fbS y := Submodule.span_le.2 (by
  rintro _ ⟨φ, m, rfl⟩
  obtain ⟨Ω, e, E, v, ce, k⟩ := exists_evaluation_coprod_hasSum c u w
  obtain ⟨f, h⟩ := (mem_bf_iff_exists_finsupp v φ).1 m
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := Pi.compactSpace
  obtain ⟨a, K, b, d, s⟩ : (∑ g ∈ f.support, algebraMap _ ℂ_[p] (f g) • (E · g)) ∈ fbS y := sum_mem fun g _ => Submodule.smul_mem _ _ ⟨_, _, isCompact_range ce, fun d => ⟨fbG g d, rfl⟩, fun χ o => (k χ o).2.2 g⟩
  refine ⟨a, K, b, d, fun χ o => ?_⟩
  convert s χ o
  simp only [← (k χ o).2.1, h _ (k χ o).1, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Algebra.smul_def]; rfl)
end
theorem genericFibre_t {n : ℕ} {y : Fin n → W} {θ} (w : IsUniversalCharacterBasis (p := p) y θ) {a : (Fin n →₀ ℕ) → ℂ_[p]} {K} (k : IsCompact K) (m : ∀ d, a d ∈ K) (h : ∀ χ ∈ FiniteOrderCharacters₂ p W, HasSum (fun d => a d * ∏ j, (χ (y j) - 1) ^ d j) 0) : a = 0 := by
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  choose μ hμ using fun k => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (k + 1))
  have h2 : Tendsto (‖μ · - 1‖) atTop (𝓝 1) := by
    simp only [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ _)]
    simpa using (tendsto_const_nhds (x := (p : ℝ))).rpow (((tendsto_pow_atTop_atTop_of_one_lt p1).atTop_mul_const (sub_pos.2 p1)).const_div_atTop (-1)) (.inl (by positivity))
  obtain ⟨P, q⟩ := exists_character_param_unit_polydisc w
  have := coeff_eq_zero_of_hasSum_zero_of_compact (fun k => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (hμ k).pow_eq_one) h2 k (a ∘ Finsupp.equivFunOnFinite.symm) (fun _ => m _) fun t => by
    obtain ⟨d, e⟩ := q (fun j => μ (t j) - 1) ((pi_norm_lt_iff one_pos).2 fun j => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (hμ _).pow_eq_one)
    generalize P _ = χ at d e
    have r : ∀ v, χ v ^ p ^ (Finset.univ.sup t + 1) = 1 := mem_closed_subgroup_of_generators_mem₄ w ((χ ^ p ^ (Finset.univ.sup t + 1)).eqLocus 1) (isClosed_eq (d.pow _) continuous_const) fun j => show χ (y j) ^ _ = 1 by
      rw [sub_left_injective (e j)]; exact (hμ _).pow_eq_one_iff_dvd _ |>.2 (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ _))))
    have := h χ (((IsLocallyConstant.iff_continuous _).2 (d.subtype_mk (p := (· ∈ Polynomial.nthRootsFinset (p ^ (Finset.univ.sup t + 1)) (1 : ℂ_[p]))) fun v =>
      (Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos _) _).2 (r v))).comp Subtype.val)
    simpa [e, Function.comp_def] using Finsupp.equivFunOnFinite.symm.hasSum_iff.2 this
  exact funext fun d => by simpa using congrFun this d
variable (v : HasFreeFiniteRankHomology p V) (w : HasFreeFiniteRankHomology p W)
include v w c
theorem fibreFunction_eq_zero_of_finiteOrderCharacters {F} (m : F ∈ FibreBoundedFunctions W ψ) (h : ∀ χ ∈ FiniteOrderCharacters₂ p W, F χ = 0) (χ : Pt p W) (d : Continuous χ) : F χ = 0 := by
  obtain ⟨a1, a2, a3, _, _, _, a4⟩ := v
  obtain ⟨b1, b2, b3, _, _, _, b4⟩ := w
  obtain ⟨a, K, k, n, s⟩ := fibreFunctions_le_series c ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ m
  obtain rfl := genericFibre_t ⟨b1, b2, b3, b4⟩ k n fun χ o => h χ o ▸ s χ (IsLocallyConstant.continuous o)
  exact (s χ d).unique (by simpa using hasSum_zero)
theorem exists_common_point_ne_zero_on_fibre {T : Type} [Finite T] (F : T → Pt p W → ℂ_[p]) (m : ∀ t, F t ∈ FibreBoundedFunctions W ψ) (h : ∀ t, ∃ χ : Pt p W, Continuous χ ∧ F t χ ≠ 0) : ∃ χ : Pt p W, Continuous χ ∧ ∀ t, F t χ ≠ 0 := by
  obtain ⟨a1, a2, a3, _, _, _, a4⟩ := v
  obtain ⟨b1, b2, b3, _, _, _, b4⟩ := w
  choose a K k n s using fun t => fibreFunctions_le_series c ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ (m t)
  choose C l using fun t => (k t).isBounded.exists_pos_norm_le
  choose r o using fun t => NormedField.exists_lt_norm ℂ_[p] (C t)
  have r0 := fun t => (l t).1.trans (o t)
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  exact (exists_point_ne_zero_countable_compact_families ⟨b1, b2, b3, b4⟩ (cf := fun t d => (r t)⁻¹ * a t d) (F := fun t χ => (r t)⁻¹ * F t χ) (fun _ => continuous_of_discreteTopology)
    (fun t d => by rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (((l t).2 _ (n t d)).trans (o t).le) (norm_nonneg _)) (fun t χ d => by simpa [mul_assoc] using (s t χ d).mul_left (r t)⁻¹) (fun t => {t})
    fun t => ⟨isCompact_singleton, by rintro _ rfl; exact (h _).imp fun χ e => ⟨e.1, mul_ne_zero (inv_ne_zero (norm_pos_iff.1 (r0 _))) e.2⟩⟩).imp fun χ e => ⟨e.1, fun t => right_ne_zero_of_mul (e.2 t t rfl)⟩
theorem exists_genericPoint_fibre : ∃ χ : Pt p W, IsGenericPointOf {Ψ : Pt p (V × W) | Ψ.comp (.inl _ _) = ψ} (ψ.coprod χ) := by
  have f1 := @exists_common_point_ne_zero_on_fibre _ _ _ _ _ _ _ _ _ _ _ c v w
  obtain ⟨a1, a2, a3, n, _, _, a4⟩ := v
  obtain ⟨b1, b2, b3, n', _, _, b4⟩ := w
  obtain ⟨Ω, e, E, u, ce, k⟩ := exists_evaluation_coprod_hasSum c ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  have : CompactSpace (MvPowerSeries (Fin n ⊕ Fin n') ℤ_[p]) := Pi.compactSpace
  have : CompactSpace (MvPowerSeries (Fin n) ℤ_[p]) := Pi.compactSpace
  have cc : ∀ d, Continuous fun f : MvPowerSeries (Fin n ⊕ Fin n') ℤ_[p] => e (fbG f d) := fun d => ce.comp (continuous_pi fun a => WithPiTopology.continuous_coeff _ _)
  obtain ⟨χ, d, g⟩ := exists_point_ne_zero_countable_compact_families ⟨b1, b2, b3, b4⟩ cc (fun _ _ => norm_continuous_mvPowerSeries_ringHom_le_one ce _) (F := fun f χ => E χ f) (fun f χ o => (k χ o).2.2 f) (fun l : _ × ℕ => {f | 1 / ((l.2 : ℝ) + 1) ≤ ‖e (fbG f l.1)‖})
    fun l => ⟨(isClosed_le continuous_const (cc _).norm).isCompact, fun f m => by_contra fun o => by
      have := genericFibre_t ⟨b1, b2, b3, b4⟩ (a := fun d => e (fbG f d)) (isCompact_range ce) (fun _ => ⟨_, rfl⟩) fun χ t => by
        have := (k χ (IsLocallyConstant.continuous t)).2.2 f
        rwa [show E χ f = 0 from by_contra fun z => o ⟨χ, IsLocallyConstant.continuous t, z⟩] at this
      exact Nat.one_div_pos_of_nat.not_ge (m.out.trans_eq (norm_eq_zero.2 (congrFun this l.1)))⟩
  have g : ∀ f, E χ f = 0 → ∀ χ' : Pt p W, Continuous χ' → E χ' f = 0 := fun f z χ' o => ((k χ' o).2.2 f).unique (by
    have : ∀ t, e (fbG f t) = 0 := fun t => by_contra fun q => (exists_nat_one_div_lt (K := ℝ) (norm_pos_iff.2 q)).elim fun i l => g (t, i) f l.le z
    simpa [this] using hasSum_zero)
  obtain ⟨ι, cι, hι⟩ := exists_continuous_ringHom_comp_eq u (fv_holds₂ u) (θ := uc p _) (j := id) (ζ := 1) continuous_id (IsLocallyConstant.const 1) fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm
  let q (χ : ContinuousCharacterPoint p W) := vl (⟨_, continuous_character_coprod₃ c χ.2⟩ : ContinuousCharacterPoint p (V × W))
  have e1 : ∀ Ψ, ((vl Ψ).comp ι).toMonoidHom.comp Ω = Ψ.1 := fun Ψ => MonoidHom.ext fun t => (congrArg (vl Ψ) (DFunLike.congr_fun hι t)).trans (vl_uc_apply Ψ t)
  have e2 : ∀ χ : ContinuousCharacterPoint p W, (q χ).comp ι = E χ.1 := fun χ => ringHom_ext_of_character u ((continuous_boundedFunctionRing_value _).comp cι) (k _ χ.2).1 fun t => DFunLike.congr_fun ((e1 ⟨_, continuous_character_coprod₃ c χ.2⟩).trans (k χ.1 χ.2).2.1.symm) t
  let P := ⨅ χ, RingHom.ker (q χ)
  have mP : ∀ f, f ∈ P ↔ ∀ χ, q χ f = 0 := fun f => Ideal.mem_iInf
  have pP : P.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun o => by simpa using (mP _).1 o ⟨χ, d⟩, fun {a b} o => by
    by_contra! z
    simp only [mP, not_forall] at z
    choose φ m t using fun i : Bool => exists_boundedFunction_eq_value (cond i a b)
    obtain ⟨χ, d, l⟩ := f1 (fun i χ => φ i (ψ.coprod χ)) (fun i => Submodule.subset_span ⟨_, m i, rfl⟩) (by
      rintro (_ | _)
      exacts [z.2.elim fun χ n => ⟨_, χ.2, (t _ ⟨_, continuous_character_coprod₃ c χ.2⟩).trans_ne n⟩, z.1.elim fun χ n => ⟨_, χ.2, (t _ ⟨_, continuous_character_coprod₃ c χ.2⟩).trans_ne n⟩])
    exact mul_ne_zero ((t true ⟨_, continuous_character_coprod₃ c d⟩).symm.trans_ne (l true)) ((t false ⟨_, continuous_character_coprod₃ c d⟩).symm.trans_ne (l false)) ((map_mul (q ⟨χ, d⟩) a b).symm.trans ((mP _).1 o _))⟩
  let _ := ι.toAlgebra
  refine ⟨χ, MonoidHom.coprod_comp_inl .., continuous_character_coprod₃ c d, fun R r => ?_⟩
  obtain ⟨f, ⟨Ψ, m, n0⟩, h⟩ := Ti_iff_exists_nonvanishing_function.1 r
  refine h ⟨_, continuous_character_coprod₃ c d⟩ (MonoidHom.coprod_comp_inl ..) fun z => n0 ?_
  obtain ⟨φ, mφ, t⟩ := exists_boundedFunction_eq_value f
  obtain ⟨s, hs⟩ := (mem_bf_iff_exists_finsupp u φ).1 mφ
  have : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) := IsFractionRing.comap_isAlgebraic_iff.2 (inferInstance : Algebra.IsAlgebraic ℚ_[p] (PadicAlgCl p))
  obtain ⟨b, b0, ib⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ_[p] (s.support.image s)
  have ιC : ι.comp C = (algebraMap (PadicAlgCl p) (Br p (V × W))).comp (algebraMap ℤ_[p] _) := RingHom.ext fun a => boundedFunctionRing_ext fun Ψ =>
    PadicInt.denseRange_natCast.induction_on (p := fun a => vl Ψ (ι (C a)) = zC p a) a (isClosed_eq (((continuous_boundedFunctionRing_value Ψ).comp cι).comp WithPiTopology.continuous_C) SurfaceActionWeightCriterion.continuous_zC) (by simp)
  have va : ∀ (Ψ : ContinuousCharacterPoint p (V × W)) a, vl Ψ (algebraMap (PadicAlgCl p) _ a) = algebraMap _ _ a := fun _ _ => rfl
  have i : IsIntegral (MvPowerSeries (Fin n ⊕ Fin n') ℤ_[p]) (algebraMap (PadicAlgCl p) _ (algebraMap ℤ_[p] _ b) * f) := by
    rw [show f = ∑ g ∈ s.support, algebraMap _ _ (s g) * ι g from boundedFunctionRing_ext fun Ψ => by
      rw [← t, ← e1, hs _ ((continuous_boundedFunctionRing_value Ψ).comp cι)]; simp only [Finsupp.sum, map_sum, map_mul, va, Algebra.smul_def, RingHom.comp_apply], Finset.mul_sum]
    refine .sum _ fun g o => ?_
    rw [← mul_assoc, ← map_mul, ← Algebra.smul_def b]
    exact ((ib _ (Finset.mem_image_of_mem _ o)).map_of_comp_eq (T := MvPowerSeries (Fin n ⊕ Fin n') ℤ_[p]) C (algebraMap (PadicAlgCl p) (Br p (V × W))) ιC).mul (isIntegral_algebraMap (x := g))
  have : algebraMap (PadicAlgCl p) _ (algebraMap ℤ_[p] _ b) * f ∈ P := by_contra fun o => (Ideal.comap_lt_comap_of_integral_mem_sdiff (I := P) (J := RingHom.ker (q ⟨χ, d⟩)) (fun a o => (mP a).1 o _) ⟨Ideal.mul_mem_left _ _ z, o⟩ i).not_ge
    fun a o => (mP _).2 fun χ' => (DFunLike.congr_fun (e2 χ') a).trans (g a ((DFunLike.congr_fun (e2 ⟨χ, d⟩) a).symm.trans o) _ χ'.2)
  have := (mP _).1 this ⟨Ψ.1.comp (.inr _ _), Ψ.2.comp (.prodMk_right 1)⟩
  rw [map_mul, va, mul_eq_zero, or_iff_right (by simpa using b0)] at this
  obtain rfl : Ψ.1.comp (.inl V W) = ψ := m
  convert this using 2
  exact congrArg vl (Subtype.ext (MonoidHom.coprod_unique _).symm)
omit c in
theorem genericPoint_coprod_of_genericPoint_fibre {S} {χ : Pt p W} (a : IsGenericPointOf S ψ) (b : IsGenericPointOf {Ψ : Pt p (V × W) | Ψ.comp (.inl _ _) = ψ} (ψ.coprod χ)) : IsGenericPointOf {Ψ : Pt p (V × W) | Ψ.comp (.inl _ _) ∈ S} (ψ.coprod χ) := by
  refine ⟨by simpa using a.1, b.2.1, fun R ⟨φ, m, ⟨Ψ, s, d, n⟩, h⟩ => b.2.2 R ⟨φ, m, ?_, fun Φ o => h Φ (by rw [Set.mem_ofPred_eq, show _ = ψ from o]; exact a.1)⟩⟩
  have d1 : Continuous (Ψ.comp (.inl V W)) := d.comp (.prodMk_left 1)
  obtain ⟨ζ, z, e⟩ : ∃ ζ ∈ FiniteOrderCharacters₂ p W, φ ((Ψ.comp (.inl V W)).coprod ζ) ≠ 0 := by
    by_contra! o
    exact n (by simpa using fibreFunction_eq_zero_of_finiteOrderCharacters d1 v w (Submodule.subset_span ⟨φ, m, rfl⟩) o (Ψ.comp (.inr V W)) (d.comp (.prodMk_right 1)))
  have := v.1
  have := w.1
  exact ⟨ψ.coprod ζ, MonoidHom.coprod_comp_inl .., continuous_character_coprod₃ a.2.1 (IsLocallyConstant.continuous z), a.2.2 (fun ψ => φ (ψ.coprod ζ) ≠ 0) ⟨_, (boundedRingNoetherianFactorial_holds p V v).2.2.2.2.2 (V × W) Prod.fst (·.coprod ζ) (ζ.comp (.snd V W))
    (IsLocallyConstant.comp_continuous (g := ζ) (f := Prod.snd) z continuous_snd) continuous_fst (fun _ _ => rfl) φ m, ⟨_, s, d1, e⟩, fun _ _ _ o => o⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
