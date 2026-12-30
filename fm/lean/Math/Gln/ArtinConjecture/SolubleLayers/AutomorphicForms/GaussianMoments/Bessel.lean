import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GaussianMoments.Hermite
noncomputable section
namespace ArtinSoluble.X.A1.Herm
open Filter Topology MeasureTheory ComplexConjugate

theorem exists_adapted {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] (F : ℕ → Submodule ℂ M) (mono : Monotone F)
    [∀ d, FiniteDimensional ℂ (F d)] : ∃ (I : Type) (e : I → M) (s : I → ℕ), Orthonormal ℂ e ∧ (∀ k, e k ∈ F (s k)) ∧
      (∀ k, ∀ j < s k, e k ∈ (F j)ᗮ) ∧ ∀ d, F d ≤ .span ℂ (e '' {k | s k ≤ d}) := by
  let K (d) := (⨆ j < d, F j)ᗮ ⊓ F d
  have o {j d} (h : j < d) (y : K d) : y.1 ∈ (F j)ᗮ := Submodule.orthogonal_le (le_iSup₂ (f := fun j (_ : j < d) => F j) j h) y.2.1
  have fam : OrthogonalFamily ℂ (fun d => K d) fun d => (K d).subtypeₗᵢ := fun i j ne y z =>
    ne.lt_or_gt.elim (fun h => o h z _ y.2.2) fun h => inner_eq_zero_symm.1 (o h y _ z.2.2)
  let b (d) := stdOrthonormalBasis ℂ (K d)
  refine ⟨_, _, Sigma.fst, fam.orthonormal_sigma_orthonormal fun d => (b d).orthonormal, fun k => (b k.1 k.2).2.2,
    fun k j h => o h _, fun d => ?_⟩
  induction d using Nat.strong_induction_on with | _ d ih
  have le : ⨆ j < d, F j ≤ F d := iSup₂_le fun _ h => mono h.le
  have := Submodule.finiteDimensional_of_le le
  refine (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection le).ge.trans (sup_le (iSup₂_le fun j h =>
    (ih j h).trans (Submodule.span_mono (Set.image_mono fun _ k => le_trans k h.le))) fun y h => ?_)
  lift y to K d using h
  rw [← (b d).sum_repr y, Submodule.coe_sum]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, i⟩, le_refl d, rfl⟩)

variable {ι I G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

abbrev l2 : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ

def mean : C(G, ℂ) →L[ℂ] ℂ := innerSL ℂ (l2 μ 1) ∘L l2 μ

theorem mean_eq (f) : mean μ f = ∫ g, f g ∂μ := (ContinuousMap.inner_toLp μ 1 f).trans (by simp)

theorem inner_eq (f g) : inner ℂ (l2 μ f) (l2 μ g) = mean μ (g * star f) := by rw [mean_eq]; exact ContinuousMap.inner_toLp μ f g

theorem norm_mean (f) : ‖mean μ f‖ ≤ ‖f‖ := by
  simpa [mean_eq] using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall f.norm_coe_le_norm)

theorem exp_apply (f : C(G, ℂ)) (g) : NormedSpace.exp f g = Complex.exp (f g) := by
  rw [NormedSpace.exp_continuousMap_eq, Complex.exp_eq_exp_ℂ]; rfl

namespace Sys
variable (S : Sys ι C(G, ℂ)) (e : I → C(G, ℂ)) (s : I → ℕ)

structure Adapted : Prop where
  ortho : Orthonormal ℂ fun k => l2 μ (e k)
  mem : ∀ k, e k ∈ S.F (s k)
  zero : ∀ k, ∀ j < s k, ∀ f ∈ S.F j, mean μ (e k * f) = 0
  span : ∀ d, S.F d ≤ .span ℂ (e '' {k | s k ≤ d})

theorem star_mem (st : ∀ p g, conj (S.x p g) = S.x (S.bar p) g) {d f} (h : f ∈ S.F d) : star f ∈ S.F d := by
  refine (Submodule.span_le (p := (S.F d).comap (starLinearEquiv ℂ).toLinearMap)).2 ?_ h
  rintro _ ⟨l, h, rfl⟩
  refine Submodule.subset_span ⟨l.map S.bar, by simpa [Function.comp_def, S.deg_bar] using h, Eq.trans ?_ (map_list_prod (starRingEnd _) _).symm⟩
  simp only [List.map_map]
  exact congrArg _ (List.map_congr_left fun p _ => ContinuousMap.ext fun g => (st p g).symm)

theorem exists_basis [μ.IsOpenPosMeasure] (st : ∀ p g, conj (S.x p g) = S.x (S.bar p) g) :
    ∃ (I : Type) (e : I → C(G, ℂ)) (s : _), S.Adapted μ e s := by
  obtain ⟨I, e', s, o, m, z, sp⟩ := exists_adapted (fun d => (S.F d).map (l2 μ).toLinearMap) fun _ _ h => Submodule.map_mono (S.F_mono h)
  choose e m eq using m
  obtain rfl : (fun k => l2 μ (e k)) = e' := funext eq
  refine ⟨I, e, s, o, m, fun k j h f hf => by rw [← star_star f, ← inner_eq]; exact z k j h _ ⟨_, S.star_mem st hf, rfl⟩, fun d => ?_⟩
  rw [← Submodule.map_le_map_iff_of_injective (f := (l2 μ).toLinearMap) (ContinuousMap.toLp_injective μ), Submodule.map_span, Set.image_image]
  exact sp d

variable {μ S e s} {N m : ℕ} {a : ι → ℂ} {r A C : ℝ} {t : ℂ}

theorem V_mul_star (st : ∀ p g, conj (S.x p g) = S.x (S.bar p) g) (a) :
    S.V N a * star (S.V N a) = (Real.exp (∑ p ∈ S.T N, ‖a p‖ ^ 2) : ℂ) • S.V N fun p => a p + conj (a (S.bar p)) := by
  ext g
  simp only [V, ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.smul_apply, exp_apply, ContinuousMap.sum_apply,
    Complex.star_def, ← Complex.exp_conj, Complex.ofReal_exp, smul_eq_mul, ← Complex.exp_add, map_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
  have two (f : ι → ℂ) : 2 * ∑ p ∈ S.T N, f p = ∑ p ∈ S.T N, (f p + f (S.bar p)) := by rw [Finset.sum_add_distrib, S.sum_bar, two_mul]
  refine congrArg _ (mul_left_cancel₀ two_ne_zero ?_)
  rw [two, two]
  exact Finset.sum_congr rfl fun p _ => by simp [term, st, S.bar_bar, ← Complex.mul_conj', map_ofNat]; ring

theorem tendsto_T : Tendsto S.T atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h _ k => S.mem_T.2 ((S.mem_T.1 k).trans h)) fun _ => ⟨_, S.mem_T.2 le_rfl⟩

variable (C0 : 0 ≤ C) (hx : ∀ p, ‖S.x p‖ ≤ C) (hr : 1 < r)
include C0 hx hr

theorem exists_lim (h : ∀ T, ∑ p ∈ T, ‖a p‖ * r ^ S.deg p ≤ A) : ∃ f, Tendsto (S.V · a) atTop (𝓝 f) ∧
    ∀ g, f g = Complex.exp (∑' p, a p * S.x p g - (∑' p, a p * a (S.bar p)) / 2) := by
  replace h (T) : ∑ p ∈ T, ‖a p‖ ≤ A := (Finset.sum_le_sum fun _ _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr.le)).trans (h T)
  have su := summable_of_sum_le (fun p => norm_nonneg (a p)) h
  have h1 : Summable fun p => a p • S.x p := (su.mul_right C).of_norm_bounded fun p => by grw [norm_smul, hx]
  have h2 : Summable fun p => a p * a (S.bar p) := (su.mul_right A).of_norm_bounded fun p => norm_mul_le_of_le le_rfl (by simpa using h {S.bar p})
  have := Tendsto.comp (h1.hasSum.sub ((h2.hasSum.div_const 2).smul_const 1)) S.tendsto_T
  refine ⟨_, (NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.tendsto.comp this, fun g => ?_⟩
  simp [exp_apply, ← ContinuousMap.tsum_apply h1]

variable (ha : ∑ p ∈ S.T N, ‖a p‖ * r ^ S.deg p ≤ A)
include ha

theorem norm_V (z) (hz : ‖z‖ ≤ r) : ‖S.V N (S.zs a z)‖ ≤ Real.exp (A * (C + A / 2)) := by
  replace ha : ∑ p ∈ S.T N, ‖S.zs a z p‖ ≤ A := (Finset.sum_le_sum fun p _ => by grw [zs, norm_mul, norm_pow, hz]).trans ha
  generalize S.zs a z = b at *
  have A0 : 0 ≤ A := le_trans (by positivity) ha
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun g => ?_
  grw [V, exp_apply, Complex.norm_exp_le_exp_norm, Real.exp_le_exp, ContinuousMap.sum_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun p h => ?_
  have : ‖b (S.bar p)‖ ≤ A := (Finset.single_le_sum (fun p _ => norm_nonneg (b p)) (by simpa [mem_T, S.deg_bar] using h)).trans ha
  rw [show S.term b p g = b p * (S.x p g - b (S.bar p) / 2) by simp [term]; ring]
  grw [norm_mul, norm_sub_le, norm_div, this, (S.x p).norm_coe_le_norm, hx]; simp

variable {n : ℕ} (h : S.Gauss n (mean μ)) (le : 2 * m ≤ n)
include h le

theorem mean_V : ‖mean μ (S.V N a) - 1‖ ≤ 2 * Real.exp (A * (C + A / 2)) / r ^ (m + 1) := by
  have := S.schwarz N a (n := n) (m := m) (t := 0) _ _ (norm_mean μ) (norm_mean μ) (by simp) (by omega)
    (fun j _ => by rw [h.mean N a j (by omega)]; cases j <;> simp) hr (norm_V C0 hx hr ha)
  simpa [V_zero, mean_eq μ 1] using this

omit ha in
theorem bessel (st : ∀ p g, conj (S.x p g) = S.x (S.bar p) g) (ha : ∑ p ∈ S.T N, ‖a p‖ * r ^ S.deg p ≤ A / 2)
    (hN : n ≤ N) (ad : S.Adapted μ e s) (ht : ‖t‖ ≤ 1) (J : Finset I) :
    ∑ k ∈ J, ‖t ^ s k * mean μ (e k * S.V N a)‖ ^ 2 ≤
      (1 + 2 * (2 * Real.exp (A * (C + A / 2)) / r ^ (m + 1))) ^ 2 * Real.exp (∑ p ∈ S.T N, ‖S.zs a t p‖ ^ 2) := by
  have r0 : 0 < r := by linarith
  have A0 : 0 ≤ A / 2 := le_trans (by positivity) ha
  obtain ⟨L, eL⟩ : ∃ L : ℂ → C(G, ℂ) →L[ℂ] EuclideanSpace ℂ J, ∀ t f k, L t f k = t ^ s k * mean μ (e k * f) :=
    ⟨fun t => (EuclideanSpace.equiv J ℂ).symm.toContinuousLinearMap ∘L .pi fun k => t ^ s k • mean μ ∘L ContinuousLinearMap.mul ℂ _ (e k), fun _ _ _ => rfl⟩
  have nL (t f) : ‖L t f‖ ^ 2 = ∑ k ∈ J, ‖t ^ s k * mean μ (e k * f)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort J]; simp only [eL]
  have bes {t : ℂ} (ht : ‖t‖ ≤ 1) (f) : ‖L t f‖ ^ 2 ≤ ‖mean μ (f * star f)‖ := by
    rw [nL]
    refine (Finset.sum_le_sum fun k _ => ?_).trans ((ad.ortho.sum_inner_products_le (l2 μ (star f))).trans ?_)
    · grw [norm_inner_symm, inner_eq, star_star, norm_mul, norm_pow, ht, one_pow, one_mul]
    · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_eq, star_star, mul_comm]; exact RCLike.re_le_norm _
  have bd {t : ℂ} (ht : ‖t‖ ≤ 1) (f) : ‖L t f‖ ≤ ‖f‖ :=
    le_of_sq_le_sq (by grw [bes ht, norm_mean, norm_mul_le, norm_star, sq]) (norm_nonneg _)
  have h1 := S.schwarz N a (n := n) (m := m) (L 1) (L t) (bd (by simp)) (bd ht) ht (by omega) (fun j _ => by
    ext k
    rcases lt_trichotomy j (s k) with lt | rfl | lt
    · simp [eL, ad.zero k j lt _ (S.H_mem N n a j)]
    · simp [eL]
    · simp [eL, h.orth N a hN (ad.mem k) lt (by omega)]) hr (norm_V C0 hx hr (A := A) (by linarith))
  replace ha : ∑ p ∈ S.T N, ‖S.zs a t p‖ * r ^ S.deg p ≤ A / 2 :=
    (Finset.sum_le_sum fun p _ => by grw [zs, norm_mul, norm_pow, ht, one_pow, mul_one]).trans ha
  generalize S.zs a t = b at *
  have h2 := mean_V (N := N) (A := A) (a := fun p => b p + conj (b (S.bar p))) C0 hx hr (by
    have := add_le_add ha ((S.sum_bar N _).trans_le ha)
    rw [add_halves, ← Finset.sum_add_distrib] at this
    exact (Finset.sum_le_sum fun p _ => by grw [norm_add_le, Complex.norm_conj, S.deg_bar, add_mul]).trans this) h le
  have h3 := bes norm_one.le (S.V N b)
  generalize 2 * Real.exp _ / r ^ (m + 1) = ε at *
  have ε0 := (norm_nonneg _).trans h1
  grw [V_mul_star st, map_smul, norm_smul, Complex.norm_of_nonneg (by positivity), norm_le_norm_add_norm_sub' (mean μ _) 1, h2, norm_one] at h3
  grw [← nL, norm_le_norm_add_norm_sub' (L t _) (L 1 (S.V N b)), h1]
  have D : 1 ≤ Real.exp (∑ p ∈ S.T N, ‖b p‖ ^ 2) := Real.one_le_exp (by positivity)
  generalize Real.exp _ = d at *
  generalize ‖L 1 _‖ = u at *
  nlinarith only [h3, mul_nonneg ε0 (sq_nonneg (u - 1)), mul_le_mul_of_nonneg_left h3 ε0, mul_le_mul_of_nonneg_left D ε0,
    mul_le_mul_of_nonneg_left D (sq_nonneg ε), ε0]

end Sys
end ArtinSoluble.X.A1.Herm
