import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Logarithm.Extension

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
theorem exists_field_amalgamation {k P O : Type} [Field k] [CommRing P] [CommRing O] [IsDomain O] [Algebra k P] [Algebra k O] (f f' : P →ₐ[k] O) (i : Function.Injective f) (i' : Function.Injective f') :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (j j' : O →ₐ[k] Ω), Function.Injective j ∧ Function.Injective j' ∧ ∀ x, j (f x) = j' (f' x) := by
  have h : ∀ (K L L' : Type) [Field K] [Field L] [Field L'] (g : K →+* L) (g' : K →+* L'), ∃ (Ω : Type) (_ : Field Ω) (j : L →+* Ω) (j' : L' →+* Ω), ∀ x, j (g x) = j' (g' x) := fun K L L' _ _ _ g g' => by
    let _ := g.toAlgebra
    let _ := g'.toAlgebra
    obtain ⟨m, _⟩ := Ideal.exists_maximal (TensorProduct K L L')
    exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom, (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := K)).toRingHom,
      fun x => congrArg (Ideal.Quotient.mk m) ((Algebra.TensorProduct.includeRight (R := K) (A := L)).commutes x).symm⟩
  have := i.isDomain f
  have o := IsFractionRing.injective O (FractionRing O)
  obtain ⟨Ω, _, j, j', e⟩ := h (FractionRing P) _ _ (IsFractionRing.lift (g := (algebraMap O _).comp f.toRingHom) (o.comp i)) (IsFractionRing.lift (g := (algebraMap O _).comp f'.toRingHom) (o.comp i'))
  replace e : ∀ x, j (algebraMap O _ (f x)) = j' (algebraMap O _ (f' x)) := fun x => by simpa using e (algebraMap P _ x)
  let _ := ((j.comp (algebraMap O _)).comp (algebraMap k O)).toAlgebra
  exact ⟨Ω, _, _, ⟨j.comp (algebraMap O _), fun _ => rfl⟩, ⟨j'.comp (algebraMap O _), fun c => by have := e (algebraMap k P c); rw [f.commutes, f'.commutes] at this; exact this.symm⟩, j.injective.comp o, j'.injective.comp o, e⟩
variable {p : ℕ} [hp : Fact p.Prime]
section
def hasCoeffBound (ρ M : ℝ) (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ i n j, ‖cf i n j f‖ ≤ M / ρ ^ (i + j)
variable {ρ M M' : ℝ} {f g : PolynomialPowerSeries ℂ_[p]⟦X⟧}
theorem gaussNormBound_add (u : hasCoeffBound ρ M f) (v : hasCoeffBound ρ M g) : hasCoeffBound ρ M (f + g) := fun i n j => (congrArg norm polynomialPowerSeries_coeff_add).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u i n j) (v i n j)))
variable (r0 : 0 < ρ)
include r0
theorem gaussNormBound_const (c : ℂ_[p]) (h : ‖c‖ ≤ M) : hasCoeffBound (p := p) ρ M (c • 1) := fun i n j => by
  have := div_nonneg ((norm_nonneg c).trans h) (pow_pos r0 (i + j)).le
  rw [polynomialPowerSeries_coeff_smul, ← map_one io, cf_io_eq_ite]
  by_cases i = 0 <;> by_cases j = 0 <;> by_cases n = 0 <;> simp_all [coeff_one]
theorem gaussNormBound_mul (u : hasCoeffBound ρ M f) (v : hasCoeffBound ρ M' g) : hasCoeffBound ρ (M * M') (f * g) := fun i n j => by
  have : 0 ≤ M * M' / ρ ^ (i + j) := div_nonneg (by simpa using mul_nonneg ((norm_nonneg _).trans (u 0 0 0)) ((norm_nonneg _).trans (v 0 0 0))) (pow_pos r0 _).le
  rw [polynomialPowerSeries_coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun c a => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun b _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun e d =>
    (norm_mul_le_of_le (u _ _ _) (v _ _ _)).trans_eq ?_
  rw [div_mul_div_comm, ← pow_add, add_add_add_comm, Finset.HasAntidiagonal.mem_antidiagonal.1 a, Finset.HasAntidiagonal.mem_antidiagonal.1 d]
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]}
omit [TopologicalSpace Q] in
theorem gaussNormBound_planeCharacter_sub_one {ρ δ : ℝ} (r0 : 0 < ρ) (y : U) (h1 : ‖x y‖ ≤ δ) (h2 : ∀ n, ‖(a y).coeff n‖ ≤ δ) (h : δ * (p * ρ) ≤ ‖(p : ℂ_[p])‖) : hasCoeffBound ρ ‖(p : ℂ_[p])‖ (PlaneCharacter x a 1 y - 1) := fun i n j => by
  have d0 := (norm_nonneg _).trans h1
  have : ∀ j n, ‖(a y ^ j).coeff n‖ ≤ δ ^ j := fun j => j.rec (fun n => by rw [Nat.zero_eq, pow_zero, Polynomial.coeff_one]; split_ifs <;> simp) fun j ih n => by
    rw [pow_succ, pow_succ, Polynomial.coeff_mul]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => norm_mul_le_of_le (ih _) (h2 _)
  rw [polynomialPowerSeries_coeff_sub, cf_Ex_eq, ← map_one io, cf_io_eq_ite]
  obtain o | o := eq_or_ne (i + j) 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 o
    simp [Polynomial.coeff_one]
  rw [show (if n = 0 then coeff i (coeff j (1 : ℂ_[p]⟦X⟧⟦X⟧)) else 0) = 0 by by_cases i = 0 <;> by_cases j = 0 <;> simp_all [coeff_one], sub_zero, le_div_iff₀ (pow_pos r0 _), MonoidHom.one_apply, one_div, div_eq_mul_inv]
  refine le_trans (b := (δ * (p * ρ)) ^ (i + j)) ((mul_le_mul_of_nonneg_right (norm_mul_le_of_le (SeriesGrowthTranscendence.norm_factorial_inv_le_pow hp.1 PadicSimpsonCocycles.padicComplex_norm_prime₆ j) (norm_mul_le_of_le (norm_mul_le_of_le ((norm_pow _ i).trans_le (pow_le_pow_left₀ (norm_nonneg _) h1 i))
    (SeriesGrowthTranscendence.norm_factorial_inv_le_pow hp.1 PadicSimpsonCocycles.padicComplex_norm_prime₆ i)) (this j n))) (pow_pos r0 _).le).trans_eq (by ring)) ((pow_le_of_le_one (by positivity) (h.trans (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2.le) o).trans h)
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hQ : ProP p Q) {g} {a' b' : Fin g → Q} (sf : IsProPSurfaceGroup p a' b') {h} {z : _ → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter z χ) (hx : IsZeroExtendedHom U x)
include hQ sf u hx
theorem eval_eq_sum_planeCharacter_mul (ha : ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) {D} (hD : ∀ y, (a y).natDegree ≤ D) {k} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) {ρ : ℝ} (r0 : 0 < ρ) (n : ℕ) {c} (hc : c ∈ ContinuousTwistedCocycles χ) (y : U) : ∃ (B : Type) (_ : Fintype B) (A : B → U) (f f' : B → PolynomialPowerSeries ℂ_[p]⟦X⟧) (M : ℝ),
    (∀ b, hasCoeffBound ρ 1 (f b) ∧ hasCoeffBound ρ M (f' b)) ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) (ψ : U →* ℂ_[p]), Continuous ev → ψ ^ p ^ n = 1 → (∀ t, ev (χ t) = PlaneCharacter x a ψ t) → ev (c y) = ∑ b, PlaneCharacter x a ψ (A b) * f b ∧
      ∀ i m j, lg k (xt i m j (ev ∘ c)) y = cf i m j (∑ b, PlaneCharacter x a ψ (A b) * f' b) := by
  obtain ⟨ev₁, h₁, c₁, d₁⟩ := ev_ex hx ha (t := 1) (IsLocallyConstant.const 1) hD (ub_of_uv hQ u)
  obtain ⟨o, sz, cχ, hχ⟩ := u
  obtain ⟨cc, hc⟩ := continuous_and_cocycle_of_mem_Zc₂ hc
  have ⟨p0, p1⟩ := SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  have s0 := norm_pos_iff.2 p0
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have hU : ProP p U := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hx.1.prodMk (continuous_pi fun n : Fin (D + 1) => (ha n).1)).continuousOn
  obtain ⟨m, nm, hm⟩ := ((eventually_ge_atTop n).and (((tendsto_pow_atTop_nhds_zero_of_lt_one s0.le p1).mul_const (K * (p * ρ))).eventually_le_const ((zero_mul _).trans_lt s0))).exists
  obtain ⟨σ, Φ, cσ, cΦ, e1, e2, e3⟩ := exists_basis_decomposition_one_add_X_pow (p := p) (I := Fin h ⊕ Fin h) m
  have sχ : ∀ t, σ (χ t) = χ t ^ p ^ m := SurfaceGroupOuterActions.M.mk_dense hU sz ((σ.toMonoidHom.comp χ).eqLocus ((powMonoidHom (p ^ m)).comp χ)) (isClosed_eq (cσ.comp cχ) (cχ.pow _))
    (by rintro (i | i) <;> exact show σ (χ (z _)) = χ (z _) ^ _ by rw [hχ, e1])
  have xq : ∀ {x : Q → ℂ_[p]}, IsZeroExtendedHom U x → ∀ (t : U) (j : ℕ), x (t ^ j : U) = j * x t := fun hx t j => by
    induction j with
    | zero => simpa using hx.2.2 1 (one_mem _) 1 (one_mem _)
    | succ j i => rw [pow_succ, Subgroup.coe_mul, hx.2.2 _ (t ^ j).2 _ t.2, i]; push_cast; ring
  have cq : ∀ (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) (ψ : U →* ℂ_[p]), ψ ^ p ^ n = 1 → (∀ t, ev (χ t) = PlaneCharacter x a ψ t) → ∀ t, ev.comp σ (χ t) = PlaneCharacter x a 1 (t ^ p ^ m) := fun ev ψ u v t => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le nm
    rw [RingHom.comp_apply, sχ, ← map_pow, v, PlaneCharacter, map_pow, pow_add p, pow_mul (ψ t), ← MonoidHom.pow_apply, u, MonoidHom.one_apply, one_pow]; rfl
  replace h₁ := cq _ _ (one_pow _) h₁
  replace c₁ : Continuous (ev₁.comp σ) := c₁.comp cσ
  replace d₁ : ∀ f i n j, j * D < n → cf i n j (ev₁.comp σ f) = 0 := fun f => d₁ _
  generalize ev₁.comp σ = e at h₁ c₁ d₁
  have hX : ∀ i, MvPowerSeries.X i = χ (z i) - 1 := fun i => by rw [hχ]; ring
  have b1 : ∀ t, hasCoeffBound ρ ‖(p : ℂ_[p])‖ (e (χ t - 1)) := fun t => by
    have := norm_prod_le_iff.1 (hK t trivial)
    have w : ∀ {x : Q → ℂ_[p]}, IsZeroExtendedHom U x → ‖x t‖ ≤ K → ‖x (t ^ p ^ m : U)‖ ≤ ‖(p : ℂ_[p])‖ ^ m * K := fun hx l => by rw [xq hx, norm_mul, Nat.cast_pow, norm_pow]; gcongr
    rw [map_sub, map_one, h₁]
    exact gaussNormBound_planeCharacter_sub_one r0 _ (w hx this.1) (fun n => w (ha n) ((lt_or_ge n (D + 1)).elim (fun l => (norm_le_pi_norm _ (⟨n, l⟩ : Fin _)).trans this.2) fun l => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hD _).trans_lt l)]; exact norm_zero.trans_le ((norm_nonneg _).trans this.1))) (by rwa [mul_assoc])
  have o1 : ∀ {M f f'}, hasCoeffBound ρ 1 f → hasCoeffBound ρ M f' → hasCoeffBound (p := p) ρ M (f * f') := fun u v => by simpa only [one_mul] using gaussNormBound_mul r0 u v
  have b0 : ∀ f, hasCoeffBound ρ 1 (e f) := mem_closed_subring_of_X_mem ⟨⟨⟨⟨{f | hasCoeffBound ρ 1 (e f)}, fun u v => show hasCoeffBound _ _ _ by rw [map_mul]; exact o1 u v⟩, show hasCoeffBound _ _ _ by simpa using gaussNormBound_const r0 1 norm_one.le⟩,
    fun u v => show hasCoeffBound _ _ _ by rw [map_add]; exact gaussNormBound_add u v, show hasCoeffBound _ _ _ by simpa using gaussNormBound_const r0 (M := 1) 0 (by simp)⟩, fun u i n j => by rw [map_neg, polynomialPowerSeries_coeff_neg, norm_neg]; exact u i n j⟩
    (show IsClosed {f | hasCoeffBound ρ 1 (e f)} by
      simp only [hasCoeffBound, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun n => isClosed_iInter fun j => isClosed_le ((continuous_cf₂ i n j).comp c₁).norm continuous_const)
    fun i l n j => by rw [hX]; exact (b1 _ l n j).trans (div_le_div_of_nonneg_right p1.le (pow_pos r0 _).le)
  let J : Ideal (SurfacePowerSeriesRing p h) := ⟨⟨⟨{f | hasCoeffBound ρ ‖(p : ℂ_[p])‖ (e f)}, fun u v => show hasCoeffBound _ _ _ by rw [map_add]; exact gaussNormBound_add u v⟩, show hasCoeffBound _ _ _ by simpa using gaussNormBound_const r0 (M := ‖(p : ℂ_[p])‖) 0 (by simp)⟩,
    fun f _ u => show hasCoeffBound _ _ _ by rw [smul_eq_mul, map_mul]; exact o1 (b0 f) u⟩
  have br : ∀ r, ∀ f ∈ J ^ r, hasCoeffBound ρ (‖(p : ℂ_[p])‖ ^ r) (e f) := fun r => by
    induction r with
    | zero => exact fun f _ => by rw [pow_zero]; exact b0 f
    | succ r i =>
      intro f u
      rw [pow_succ] at u ⊢
      exact Submodule.mul_induction_on u (fun f u f' v => by rw [map_mul]; exact gaussNormBound_mul r0 (i f u) v) fun _ _ u v => by rw [map_add]; exact gaussNormBound_add u v
  have pA : (p : SurfacePowerSeriesRing p h) ∈ J.map σ := map_natCast σ p ▸ Ideal.mem_map_of_mem σ (show hasCoeffBound _ _ _ by
    have := gaussNormBound_const r0 (p : ℂ_[p]) le_rfl
    rwa [Nat.cast_smul_eq_nsmul, nsmul_one, ← map_natCast e] at this)
  obtain ⟨l, lc, ls, -, -, lk⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ hU sz
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.isOpenMap_subtype_val (⋂ i, {q | ‖(l i q).toAdd‖ < (p : ℝ) ^ (-m : ℤ)})
    (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_toAdd.comp (lc i).1).norm continuous_const)) ⟨1, by simp [hp.1.pos], rfl⟩
  replace hN : ∀ u ∈ N.toSubgroup, ∃ t : U, t = u ∧ χ t - 1 ∈ J.map σ := fun u hu => by
    obtain ⟨t, ht, rfl⟩ := hN hu
    choose γ hγ using fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).1 (Set.mem_iInter.1 ht i).le)
    obtain ⟨v, hv⟩ := ls γ
    have := lk χ.ker (isClosed_eq cχ continuous_const) (fun x y => by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (χ x), ← map_mul, mul_assoc, ← map_mul, ← map_mul]; simp) (t / v ^ p ^ m) (.inl fun i => by simp [hv, hγ])
    have w := map_mul χ (t / v ^ p ^ m) (v ^ p ^ m)
    rw [div_mul_cancel, this, one_mul, map_pow, ← sχ] at w
    exact ⟨t, rfl, by rw [w, ← map_one σ, ← map_sub]; exact Ideal.mem_map_of_mem σ (b1 v)⟩
  obtain ⟨j, hj⟩ := hQ N.toSubgroup N.isOpen N.isNormal'
  have := N.isNormal'
  obtain ⟨cw, μ, fl⟩ := iteratedDifference_extend_mem_ideal_pow o cc hc N.toSubgroup hj _ pA hN
  set w : Q → SurfacePowerSeriesRing p h := Function.extend (↑) c 0 with hw
  clear_value w
  obtain ⟨C, lb⟩ := logarithm_tendsto_and_norm_le hQ sf sm μ
  replace lb := fun b i n j => lb (‖(p : ℂ_[p])‖⁻¹ / ρ ^ (i + j)) (fun q => cf i n j (e (Φ (w q) b))) ((continuous_cf₂ i n j).comp (c₁.comp ((continuous_apply b).comp (cΦ.comp cw)))) (fun r l u y => by
    have f := fl r l u y
    rw [← Ideal.map_pow] at f
    have := br r _ (e3 _ _ f b) i n j
    rw [map_iteratedDifference_prime_mul (fun f => cf i n j (e (Φ f b))) (fun f f' => by rw [map_add, Pi.add_apply, map_add, polynomialPowerSeries_coeff_add]), norm_mul, ← le_inv_mul_iff₀ s0] at this
    exact this.trans_eq (by ring)) y
  choose A hA using fun b : Fin h ⊕ Fin h → Fin (p ^ m) => prod_mem (S := MonoidHom.mrange χ) (t := Finset.univ) fun i _ => pow_mem (MonoidHom.mem_mrange.2 ⟨z i, hχ i⟩) (b i : ℕ)
  obtain ⟨β, hβ⟩ : ∃ β : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧, ∀ b i n j, lg k (fun q => cf i n j (e (Φ (w q) b))) y = cf i n j (β b) := ⟨fun b => mb D fun i n j => lg k (fun q => cf i n j (e (Φ (w q) b))) y, fun b i n j =>
    .symm ((cf_mb_eq_ite ..).trans (ite_eq_left_iff.2 fun o => .symm (Tendsto.limUnder_eq (by simp [d₁ _ _ _ _ (not_le.1 o)]))))⟩
  simp only [hβ] at lb
  refine ⟨_, inferInstance, A, _, β, _, fun b => ⟨b0 (Φ (c y) b), fun i n j => (lb b i n j).1.trans_eq (mul_div_assoc _ _ _).symm⟩, fun ev ψ ce u v => ?_⟩
  have q : ev.comp σ = e := continuous_eval_mvPowerSeries_ext (ce.comp cσ) c₁ fun i => by rw [hX, map_sub, map_sub, map_one, map_one, cq ev ψ u v, h₁]
  have r : ∀ f, ev f = ∑ b, PlaneCharacter x a ψ (A b) * e (Φ f b) := fun f => by
    rw [← q]; conv_lhs => rw [e2 f]
    simp only [map_sum, map_mul, ← v, hA, RingHom.comp_apply]
  refine ⟨r _, fun i n j => ?_⟩
  rw [show xt i n j (ev ∘ c) = fun q => cf i n j (ev (w q)) from funext fun q => by
    by_cases u : q ∈ U
    · lift q to U using u
      simp only [hw, extend_coe_zero_apply_coe, extendByZero_apply_coe₂, Function.comp_apply]
    · simp only [hw, extend_coe_zero_apply_of_not_mem _ _ u, extendByZero_apply_of_not_mem₂ _ _ _ u, map_zero, polynomialPowerSeries_coeff_zero]]
  refine Tendsto.limUnder_eq ?_
  simp only [fun q => r (w q), polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub, mul_left_comm ((p : ℂ_[p]) ^ _)⁻¹]
  exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => (lb b _ _ _).2.const_mul _
theorem exists_common_field_on_leaf {t s : U →* ℂ_[p]} (ht : t ∈ FiniteOrderCharacters₂ p U) (hs : s ∈ FiniteOrderCharacters₂ p U) (o : ∀ y : U, x y = 0 → s y = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ_[p] Ω) (j j' : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω), Function.Injective j ∧ Function.Injective j' ∧ j' X = j X ∧
    ∀ (a : Q → Polynomial ℂ_[p]) D, (∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) → (∀ y, (a y).natDegree ≤ D) → mp j.toRingHom ∘ PlaneCharacter x a t = mp j'.toRingHom ∘ PlaneCharacter x a (t * s) ∧ ∀ ev ev' : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧, Continuous ev → Continuous ev' →
      (∀ y, ev (χ y) = PlaneCharacter x a t y) → (∀ y, ev' (χ y) = PlaneCharacter x a (t * s) y) → ∀ c ∈ ContinuousTwistedCocycles χ, mp j.toRingHom ∘ ev ∘ c = mp j'.toRingHom ∘ ev' ∘ c ∧ ∀ L : MulAut Q →₀ ℂ_[p], (∀ k ∈ L.support, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) →
        ∀ b b', ActsOnCoefficients (lw L) (ev ∘ c) b → ActsOnCoefficients (lw L) (ev' ∘ c) b' → mp j.toRingHom ∘ b = mp j'.toRingHom ∘ b' := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen u.1).isCompact
  obtain ⟨n, n1, n2⟩ := le_ord (ub_of_uv hQ u) ht hs
  have cx := hx.1.comp (continuous_subtype_val (p := (· ∈ U)))
  have ax := fun a b : U => hx.2.2 _ a.2 _ b.2
  obtain ⟨e, -, q⟩ := le_ev (ub_of_uv hQ u) cx ax ht
  obtain ⟨e', -, q'⟩ := le_ev (ub_of_uv hQ u) cx ax (ψ := t * s) (IsLocallyConstant.mul ht hs)
  obtain ⟨R, P, p1, p2, p3, p4⟩ := leaf_translation_ring_map cx ax hs o (Ψ := e.toMonoidHom.comp χ) (Ψ' := e'.toMonoidHom.comp χ) q q'
  obtain ⟨R', P', r1, r2, r3, r4⟩ := leaf_translation_ring_map cx ax (s := s ^ (p ^ n - 1)) (IsLocallyConstant.comp hs (· ^ (p ^ n - 1))) (fun y w => by simp [o y w]) (Ψ := e'.toMonoidHom.comp χ) (Ψ' := e.toMonoidHom.comp χ) q'
    (by rwa [mul_assoc, mul_pow_sub_one (pow_ne_zero _ hp.1.ne_zero), n2, mul_one])
  let S := P ⊓ P'.comap ((AlgHom.snd _ _ _).prod (AlgHom.fst _ _ _))
  obtain ⟨Ω, _, _, j, j', i, i', w⟩ := exists_field_amalgamation ((AlgHom.fst _ _ _).comp S.val) ((AlgHom.snd _ _ _).comp S.val) ((injective_iff_map_eq_zero _).2 fun ⟨⟨a, b⟩, m⟩ e => Subtype.ext (Prod.ext e (p1 b ((show a = 0 from e) ▸ m.1))))
    ((injective_iff_map_eq_zero _).2 fun ⟨⟨a, b⟩, m⟩ e => Subtype.ext (Prod.ext (r1 a ((show b = 0 from e) ▸ show (b, a) ∈ P' from m.2)) e))
  obtain ⟨ρ, r0, l, l'⟩ : ∃ ρ, 0 < ρ ∧ |R| ≤ ρ ∧ |R'| ≤ ρ := ⟨|R| + |R'| + 1, by positivity, by linarith [abs_nonneg R'], by linarith [abs_nonneg R]⟩
  have mx : ∀ f f' : PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ n l, j ((coeff l f).coeff n) = j' ((coeff l f').coeff n)) → mp j.toRingHom f = mp j'.toRingHom f' := fun f f' o => PowerSeries.ext fun l => Polynomial.ext fun n => by simpa [mp] using o n l
  have bd : ∀ {M f}, hasCoeffBound ρ M f → mp j.toRingHom f = mp j'.toRingHom f := fun {M f} b => mx f f fun n m => by
    have : ∀ R, |R| ≤ ρ → ∀ y : U, ∃ M, kuB R M (Finsupp.single (1 : U) ((coeff m f).coeff n) y) := fun R l y => by
      rw [Finsupp.single_apply]
      split_ifs
      exacts [⟨M / ρ ^ m, fun i => (mul_le_mul_of_nonneg_left (((le_abs_self _).trans_eq (abs_pow R i)).trans (pow_le_pow_left₀ (abs_nonneg R) l i)) (norm_nonneg _)).trans ((le_div_iff₀ (pow_pos r0 i)).1 ((b i n m).trans_eq (by ring)))⟩, ⟨0, fun i => by simp⟩]
    exact w ⟨((coeff m f).coeff n, (coeff m f).coeff n), by simpa using p4 _ (this R l), by simpa using r4 _ (this R' l')⟩
  have ms : ∀ (j : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω) (c : ℂ_[p]) f, mp j.toRingHom (c • f) = C (.C (algebraMap _ Ω c)) * mp j.toRingHom f := fun j c f => by simp [mp, Algebra.smul_def, PowerSeries.algebraMap_apply, ← j.commutes]
  refine ⟨Ω, _, _, j, j', i, i', (w ⟨(X, X), p2, r2⟩).symm, fun a D ha hD => ?_⟩
  have ex : ∀ y, mp j.toRingHom (PlaneCharacter x a t y) = mp j'.toRingHom (PlaneCharacter x a (t * s) y) := fun y => mx _ _ fun n l => by
    have : ∀ ψ : U →* ℂ_[p], (coeff l (PlaneCharacter x a ψ y)).coeff n = ((a y ^ l).coeff n / l.factorial) • ψ y • rescale (x y) (exp ℂ_[p]) := fun ψ => PowerSeries.ext fun i => (cf_Ex_eq ψ y i n l).trans (by rw [map_smul, coeff_smul_rescale_exp, smul_eq_mul]; ring)
    rw [this, this, map_smul, map_smul j']
    exact congrArg _ ((congrArg j (q y)).symm.trans ((w ⟨_, p3 y, r3 y⟩).trans (congrArg j' (q' y))))
  have n3 : (t * s) ^ p ^ n = 1 := by rw [mul_pow, n1, n2, mul_one]
  refine ⟨funext ex, fun ev ev' c c' v v' d m => ⟨funext fun y => ?_, fun L sm b b' a1 a2 => funext fun y => ?_⟩⟩
  · obtain ⟨B, _, A, f, _, _, f1, f2⟩ := eval_eq_sum_planeCharacter_mul hQ sf u hx ha hD (k := 1) ⟨continuous_id, fun _ => .rfl, fun y _ => ⟨1, trivial, fun l o => by simpa using Or.inr (show l 1 = 0 by simpa using (o.2.2.2 1 trivial 1 trivial).2)⟩⟩ r0 n m y
    simp only [Function.comp_apply, (f2 ev t c n1 v).1, (f2 ev' _ c' n3 v').1, map_sum, map_mul, ex, bd (f1 _).1]
  choose B _ A _ f _ f1 f2 using fun k : L.support => eval_eq_sum_planeCharacter_mul hQ sf u hx ha hD (sm k k.2) r0 n m y
  have : ∀ (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) ψ b, Continuous ev → ψ ^ p ^ n = 1 → (∀ t, ev (χ t) = PlaneCharacter x a ψ t) → ActsOnCoefficients (lw L) (ev ∘ d) b → b y = ∑ k : L.support, L k • ∑ i, PlaneCharacter x a ψ (A k i) * f k i := fun ev ψ b c u v o => polynomialPowerSeries_coeff_ext fun i n l => by
    rw [o, lw, Finsupp.sum, ← Finset.sum_coe_sort, Finset.sum_apply, polynomialPowerSeries_coeff_sum]
    exact Finset.sum_congr rfl fun k _ => (congrArg (L k * ·) ((f2 k ev ψ c u v).2 i n l)).trans (polynomialPowerSeries_coeff_smul _).symm
  simp only [Function.comp_apply, this ev t b c n1 v a1, this ev' _ b' c' n3 v' a2, map_sum, ms, map_mul, ex, bd (f1 _ _).2]
end ProPGrothendieck.SO.P
