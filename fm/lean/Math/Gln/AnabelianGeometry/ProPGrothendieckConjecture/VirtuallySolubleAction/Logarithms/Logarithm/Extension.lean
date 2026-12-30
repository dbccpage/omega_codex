import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Logarithm.Bounded

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_addMonoidHom_comp padicComplex_p_ne_zero_and_norm_lt_one)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]
open ProPGrothendieck.SeriesGrowthTranscendence
theorem bounded_series_iff_norm_coeff_mul_pow_le {R M : ℝ} {g : MvPowerSeries Unit ℂ_[p]} : Bd R M g ↔ ∀ d, ‖coeff d g‖ * R ^ d () ≤ M :=
  ⟨fun h d => by rw [← PowerSeries.coeff_def rfl]; exact h _, fun h k => by have := h (.single () k); rwa [Finsupp.single_eq_same] at this⟩
theorem exists_finsupp_bounded_sum_eq_sum {B U : Type} [Fintype B] (A : B → U) (g : B → MvPowerSeries Unit ℂ_[p]) {R ρ M : ℝ} (r : |R| ≤ ρ) (M0 : 0 ≤ M) (h : ∀ b, Bd ρ M (g b)) :
    ∃ a : U →₀ MvPowerSeries Unit ℂ_[p], (∀ t d, ‖coeff d (a t)‖ * R ^ d () ≤ M) ∧ ∀ w : U → MvPowerSeries Unit ℂ_[p], (a.sum fun t g => w t * g) = ∑ b, w (A b) * g b := by
  classical
  refine ⟨∑ b, .single (A b) (g b), fun t d => le_trans ?_ (bounded_series_iff_norm_coeff_mul_pow_le (p := p) (R := ρ) (g := (∑ b, Finsupp.single (A b) (g b)) t).1 ?_ d), fun w => ?_⟩
  · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg R) r _))) (norm_nonneg _)
  · rw [Finsupp.finsetSum_apply]
    refine series_bounded_sum _ _ ((abs_nonneg R).trans r) M0 fun b _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    exacts [h b, series_bounded_zero M0]
  · exact (map_sum (Finsupp.liftAddHom fun t => AddMonoidHom.mulLeft (w t)) _ _).trans (Finset.sum_congr rfl fun b _ => Finsupp.liftAddHom_apply_single _ _ _)
section
variable {Q : Type} [Group Q] {U : Subgroup Q}
theorem extend_coe_zero_apply_coe {A : Type} [Zero A] (f : U → A) (t : U) : Function.extend (↑) f (0 : Q → A) t = f t := Subtype.val_injective.extend_apply f 0 t
theorem extend_coe_zero_apply_of_not_mem {A : Type} [Zero A] (f : U → A) (q) (n : q ∉ U) : Function.extend (↑) f (0 : Q → A) q = 0 := Function.extend_apply' f (0 : Q → A) q fun ⟨t, e⟩ => n (e ▸ t.2)
theorem map_iteratedDifference_prime_mul {R : Type} [CommRing R] (Λ : R → ℂ_[p]) (h : ∀ a b, Λ (a + b) = Λ a + Λ b) (w : Q → R) (l y) : Λ (IteratedDifference₂ l (fun q => p * w (1 * q)) y) = p * IteratedDifference₂ l (fun q => Λ (w q)) y :=
  (iteratedDifference_addMonoidHom_comp (.mk' Λ h) _ l y).symm.trans ((congrArg (IteratedDifference₂ l · y) (funext fun q => by rw [one_mul, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]; rfl)).trans (iteratedDifference_addMonoidHom_comp (AddMonoidHom.mulLeft (p : ℂ_[p])) _ l y))
theorem iteratedDifference_extend_mem_ideal_pow [TopologicalSpace Q] [IsTopologicalGroup Q] {R : Type} [CommRing R] [TopologicalSpace R] {χ : U →* R} {c : U → R} (o : IsOpen (U : Set Q)) (cc : Continuous c) (hc : ∀ u v, c (u * v) = c u + χ u * c v)
    (N : Subgroup Q) [nN : N.Normal] {j : ℕ} (hj : N.index = p ^ j) (A : Ideal R) (pA : (p : R) ∈ A) (hN : ∀ u ∈ N, ∃ t : U, t = u ∧ χ t - 1 ∈ A) : Continuous (Function.extend (↑) c (0 : Q → R)) ∧
    ∃ m, ∀ r (l : List Q), r * (m + 1) ≤ l.length → ∀ y, IteratedDifference₂ l (fun q => p * Function.extend (↑) c (0 : Q → R) (1 * q)) y ∈ A ^ r := by
  set w : Q → R := Function.extend (↑) c 0
  set ι : Q → R := Function.extend (↑) (fun _ : U => 1) 0
  have cw : Continuous w := by
    rw [← continuousOn_univ, ← Set.union_compl_self (U : Set Q)]
    exact ContinuousOn.union_of_isClosed (continuousOn_iff_continuous_domRestrict.2 (cc.congr fun t => (extend_coe_zero_apply_coe c t).symm)) (continuousOn_const.congr (extend_coe_zero_apply_of_not_mem c)) (U.isClosed_of_isOpen o) o.isClosed_compl
  have ky : ∀ (t : U) q, w (t * q) = c t * ι q + χ t * w q ∧ ι (t * q) = ι q := fun t q => by
    by_cases u : q ∈ U
    · lift q to U using u
      simp only [w, ι, ← Subgroup.coe_mul, extend_coe_zero_apply_coe, hc, mul_one, and_self]
    · simp only [w, ι, extend_coe_zero_apply_of_not_mem _ _ u, extend_coe_zero_apply_of_not_mem _ _ (mt (U.mul_mem_cancel_left t.2).1 u), mul_zero, add_zero, and_self]
  let V := Submodule.span (R) (Set.range (fun x y => p * w (x * y)) ∪ Set.range fun x y => ι (x * y))
  have v1 : ∀ x, (fun y => p * w (x * y)) ∈ V := fun x => Submodule.subset_span (.inl ⟨x, rfl⟩)
  have v2 : ∀ x, (fun y => ι (x * y)) ∈ V := fun x => Submodule.subset_span (.inr ⟨x, rfl⟩)
  obtain ⟨μ, fl⟩ := iteratedDifference_mem_ideal_pow N hj _ pA V (fun x => (Submodule.span_le (p := V.comap (LinearMap.funLeft _ _ (x * ·)))).2 (by
      rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
      exacts [show (fun y => p * w (q * (x * y))) ∈ V by simpa only [mul_assoc] using v1 (q * x), show (fun y => ι (q * (x * y))) ∈ V by simpa only [mul_assoc] using v2 (q * x)]))
    fun u hu => (Submodule.span_le (p := (A • V).comap (LinearMap.funLeft _ _ (u * ·) - 1))).2 (by
      rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩) <;> obtain ⟨t, ht, tA⟩ := hN _ (nN.conj_mem u hu q) <;> have kq : ∀ y, q * (u * y) = t * (q * y) := fun y => by rw [ht]; group
      · refine Submodule.mem_comap.2 (Eq.mp (congrArg (· ∈ _) (funext fun y => ?_)) (add_mem (Submodule.smul_mem_smul (Ideal.mul_mem_right (c t) _ pA) (v2 q)) (Submodule.smul_mem_smul tA (v1 q))))
        simp [kq, ky]; ring
      · refine Submodule.mem_comap.2 (Eq.mp (congrArg (· ∈ _) (funext fun y => ?_)) (zero_mem _))
        simp [kq, ky])
  exact ⟨cw, μ, fun r => fl r _ (v1 1)⟩
end
set_option maxHeartbeats 400000 in
theorem logarithm_extension_holds : LA := by
  rintro p hp Q _ _ _ _ _ _ g a b G - hQ sf - - E _ _ _ _ κ - sm U h z χ x R n c y ⟨o, sz, cχ, hχ⟩ hx hc _ ⟨k, rfl⟩
  classical
  replace sm := sm k
  generalize κ k = k at sm
  by_cases ex : ∃ (ev : SurfacePowerSeriesRing p h →+* MvPowerSeries Unit ℂ_[p]) (ψ : U →* ℂ_[p]), Continuous ev ∧ ψ ^ p ^ n = 1 ∧ ∀ t d, coeff d (ev (χ t)) = ψ t * x t ^ d () / (d ()).factorial
  swap
  · exact ⟨0, 0, 0, by simp, fun ev ψ a b c => (ex ⟨ev, ψ, a, b, c⟩).elim⟩
  obtain ⟨ev₁, ψ₁, c₁, h₁⟩ := ex
  obtain ⟨cc, hc⟩ := continuous_and_cocycle_of_mem_Zc₂ hc
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  have s0 := norm_pos_iff.2 p0
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have hU : ProP p U := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  obtain ⟨ρ, r1, r0⟩ : ∃ ρ, |R| ≤ ρ ∧ 0 < ρ := ⟨|R| + 1, by linarith, by positivity⟩
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hx.1.continuousOn
  obtain ⟨m, nm, hm⟩ := ((eventually_ge_atTop n).and (((tendsto_pow_atTop_nhds_zero_of_lt_one s0.le p1).mul_const (K * (p * ρ))).eventually_le_const ((zero_mul _).trans_lt s0))).exists
  obtain ⟨σ, Φ, cσ, cΦ, e1, e2, e3⟩ := exists_basis_decomposition_one_add_X_pow (p := p) (I := Fin h ⊕ Fin h) m
  have sχ : ∀ t, σ (χ t) = χ t ^ p ^ m := SurfaceGroupOuterActions.M.mk_dense hU sz ((σ.toMonoidHom.comp χ).eqLocus ((powMonoidHom (p ^ m)).comp χ)) (isClosed_eq (cσ.comp cχ) (cχ.pow _))
    (by rintro (i | i) <;> exact show σ (χ (z _)) = χ (z _) ^ _ by rw [hχ, e1])
  have xq : ∀ (t : U) (j : ℕ), x (t ^ j : U) = j * x t := fun t j => by
    induction j with
    | zero => simpa using hx.2.2 1 (one_mem _) 1 (one_mem _)
    | succ j i => rw [pow_succ, Subgroup.coe_mul, hx.2.2 _ (t ^ j).2 _ t.2, i]; push_cast; ring
  have cf : ∀ (ev : SurfacePowerSeriesRing p h →+* MvPowerSeries Unit ℂ_[p]) (ψ : U →* ℂ_[p]), (ψ ^ p ^ n = 1 ∧ ∀ t d, coeff d (ev (χ t)) = ψ t * x t ^ d () / (d ()).factorial) →
      ∀ t d, coeff d (ev.comp σ (χ t)) = (p ^ m * x t) ^ d () / (d ()).factorial := fun ev ψ u t d => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le nm
    rw [RingHom.comp_apply, sχ, ← map_pow, u.2, xq, map_pow, pow_add p, pow_mul, ← MonoidHom.pow_apply, u.1]; simp [pow_add]
  replace h₁ := cf _ _ h₁
  replace c₁ : Continuous (ev₁.comp σ) := c₁.comp cσ
  generalize ev₁.comp σ = e at h₁ c₁
  have hX : ∀ i, X i = χ (z i) - 1 := fun i => by rw [hχ]; ring
  have b1 : ∀ t, Bd ρ ‖(p : ℂ_[p])‖ (e (χ t - 1)) := fun t => bounded_series_iff_norm_coeff_mul_pow_le.2 fun d => by
    rw [map_sub, map_one, map_sub, h₁, coeff_one]
    split_ifs with d0
    · simp [d0]
    have : ‖p ^ m * x t‖ * (p * ρ) ≤ ‖(p : ℂ_[p])‖ := le_trans (by rw [norm_mul, norm_pow, mul_assoc]; gcongr; exact hK _ trivial) hm
    rw [sub_zero, div_eq_mul_inv, norm_mul, norm_pow]
    refine le_trans (b := (‖p ^ m * x t‖ * (p * ρ)) ^ d ()) ?_ ((pow_le_of_le_one (by positivity) (this.trans p1.le) fun q => d0 (Finsupp.unique_ext q)).trans this)
    rw [mul_pow, mul_pow, mul_assoc]
    gcongr
    exact norm_factorial_inv_le_pow hp.1 PadicSimpsonCocycles.padicComplex_norm_prime₆ _
  have b0 : ∀ f, Bd ρ 1 (e f) := mem_closed_subring_of_X_mem ⟨⟨⟨⟨{f | Bd ρ 1 (e f)}, fun u v => show Bd _ _ _ by rw [map_mul]; exact bd_one_mul r0.le u v⟩, show Bd _ _ _ by rw [map_one]; exact series_bounded_one⟩,
    fun u v => show Bd _ _ _ by rw [map_add]; exact series_bounded_add r0.le u v, show Bd _ _ _ by rw [map_zero]; exact series_bounded_zero zero_le_one⟩, fun u => show Bd _ _ _ by rw [map_neg]; exact series_bounded_neg u⟩
    (show IsClosed {f | Bd ρ 1 (e f)} by
      simp only [bounded_series_iff_norm_coeff_mul_pow_le, Set.ofPred_forall]
      exact isClosed_iInter fun d => isClosed_le (((WithPiTopology.continuous_coeff _ d).comp c₁).norm.mul continuous_const) continuous_const)
    fun i => show Bd _ _ _ by rw [hX]; exact series_bounded_mono (b1 _) r0.le le_rfl p1.le
  let J : Ideal (SurfacePowerSeriesRing p h) := ⟨⟨⟨{f | Bd ρ ‖(p : ℂ_[p])‖ (e f)}, fun u v => show Bd _ _ _ by rw [map_add]; exact series_bounded_add r0.le u v⟩, show Bd _ _ _ by rw [map_zero]; exact series_bounded_zero s0.le⟩,
    fun f _ u => show Bd _ _ _ by rw [smul_eq_mul, map_mul]; exact bd_one_mul r0.le (b0 f) u⟩
  have br : ∀ r, ∀ f ∈ J ^ r, Bd ρ (‖(p : ℂ_[p])‖ ^ r) (e f) := fun r => by
    induction r with
    | zero => exact fun f _ => by rw [pow_zero]; exact b0 f
    | succ r i =>
      intro f u
      rw [pow_succ] at u ⊢
      exact Submodule.mul_induction_on u (fun f u f' v => by rw [map_mul]; exact series_bounded_mul r0.le (i f u) v) fun _ _ u v => by rw [map_add]; exact series_bounded_add r0.le u v
  have pA : (p : SurfacePowerSeriesRing p h) ∈ J.map σ := map_natCast σ p ▸ Ideal.mem_map_of_mem σ (show Bd _ _ _ by
    have := series_bounded_smul (p : ℂ_[p]) (series_bounded_one (r := ρ))
    rwa [mul_one, Nat.cast_smul_eq_nsmul, nsmul_one, ← map_natCast e] at this)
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
  replace lb := fun b d => lb (‖(p : ℂ_[p])‖⁻¹ / ρ ^ d ()) (fun q => coeff d (e (Φ (w q) b))) ((WithPiTopology.continuous_coeff _ d).comp (c₁.comp ((continuous_apply b).comp (cΦ.comp cw)))) (fun r l u y => by
    have f := fl r l u y
    rw [← Ideal.map_pow] at f
    have := bounded_series_iff_norm_coeff_mul_pow_le.1 (br r _ (e3 _ _ f b)) d
    rw [map_iteratedDifference_prime_mul (fun f => coeff d (e (Φ f b))) (fun f f' => by rw [map_add, Pi.add_apply, map_add, map_add]), norm_mul] at this
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos r0 _), le_mul_inv_iff₀ s0, mul_right_comm, mul_comm ‖_‖]
    exact this) y
  choose A hA using fun b : Fin h ⊕ Fin h → Fin (p ^ m) => prod_mem (S := MonoidHom.mrange χ) (t := Finset.univ) fun i _ => pow_mem (MonoidHom.mem_mrange.2 ⟨z i, hχ i⟩) (b i : ℕ)
  have M0 := zero_le_one.trans (le_max_left 1 (C * ‖(p : ℂ_[p])‖⁻¹))
  obtain ⟨a', a1, a2⟩ := exists_finsupp_bounded_sum_eq_sum A (fun b => e (Φ (c y) b)) r1 M0 fun b => series_bounded_mono (b0 _) r0.le le_rfl (le_max_left _ _)
  obtain ⟨β, hβ⟩ : ∃ β : _ → MvPowerSeries Unit ℂ_[p], ∀ b d, lg k (fun q => coeff d (e (Φ (w q) b))) y = coeff d (β b) := ⟨fun b d => lg k (fun q => coeff d (e (Φ (w q) b))) y, fun b d => (coeff_apply (fun d => lg k (fun q => coeff d (e (Φ (w q) b))) y) d).symm⟩
  simp only [hβ] at lb
  obtain ⟨b', b1, b2⟩ := exists_finsupp_bounded_sum_eq_sum A β r1 M0 fun b => bounded_series_iff_norm_coeff_mul_pow_le.2 fun d =>
    ((le_div_iff₀ (pow_pos r0 _)).1 ((lb b d).1.trans_eq (mul_div_assoc _ _ _).symm)).trans (le_max_right _ _)
  refine ⟨a', b', _, fun t d => ⟨a1 t d, b1 t d⟩, fun ev ψ ce u v => ?_⟩
  have q : ev.comp σ = e := continuous_eval_mvPowerSeries_ext (ce.comp cσ) c₁ fun i => by
    rw [hX, map_sub, map_sub, map_one, map_one, MvPowerSeries.ext fun d => (cf ev ψ ⟨u, v⟩ (z i) d).trans (h₁ _ d).symm]
  have r : ∀ f, ev f = ∑ b, ev (χ (A b)) * e (Φ f b) := fun f => by
    rw [← q]; conv_lhs => rw [e2 f]
    simp only [map_sum, map_mul, hA, RingHom.comp_apply]
  refine ⟨(r _).trans (a2 fun t => ev (χ t)).symm, fun d => ?_⟩
  rw [b2 fun t => ev (χ t), show Function.extend (↑) (fun t : U => coeff d (ev (c t))) (0 : Q → ℂ_[p]) = fun q => coeff d (ev (w q)) from funext fun q => by
    by_cases u : q ∈ U
    · lift q to U using u
      simp only [hw, extend_coe_zero_apply_coe]
    · simp only [hw, extend_coe_zero_apply_of_not_mem _ _ u, map_zero]]
  refine Tendsto.limUnder_eq ?_
  simp only [fun q => r (w q), map_sum, coeff_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub, mul_left_comm ((p : ℂ_[p]) ^ _)⁻¹]
  exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun i _ => (lb b i.2).2.const_mul _
end ProPGrothendieck.VirtuallySolubleAction
