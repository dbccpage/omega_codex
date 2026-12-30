import Gln.GaussianModel.AllRanks.Units.RationalLineHeight
import Gln.GaussianModel.AllRanks.SmallDirections.Convolution
import Gln.GaussianModel.AllRanks.TestFunctions.CompactSupportDense

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Function Jets MeasureTheory 𝔸

variable {n : ℕ} {Ω L : Lin} [World L] {ε η : ℝ} {β : Profile (FarGroup n)} {σ τ : Test (Fin n) ℝ} {X : InvertibleMatrixClass L}

namespace Jets

theorem exists_smooth_below (γ : Profile (FarGroup n)) (p : 0 < ε) : ∃ β ≤ γ, Test.IsTest (fun u => β (shift u)) ∧ γ.mass - ε < β.mass := by
  obtain ⟨δ, l, q⟩ := (((γ.tendsto_mass_lower.eventually_const_lt (sub_lt_self _ p)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0))).and eventually_mem_nhdsWithin).exists
  obtain ⟨φ, h⟩ := Test.exists_below (γ.continuous.comp shift.continuous) (γ.hasCompactSupport.comp_homeomorph shift) (fun _ => γ.nonneg _) q
  exact ⟨.ofFun (fun g => φ (shift.symm g)) (fun _ => (h _).1) (by fun_prop) (γ.hasCompactSupport.mono fun g n => (((h _).1.lt_of_ne' n).trans_le (h _).2.1).ne'),
    Divisor.le_def.2 fun _ => (h _).2.1, φ.isTest, l.trans_le (Divisor.mass_mono (Divisor.le_def.2 fun g => by
      have := h (shift.symm g); have q : 0 < δ := q; simp_all [q.le]))⟩

theorem isTest_smul (h : Test.IsTest fun u => β (shift u)) (c : ℝ) : Test.IsTest fun u => (c • β) (shift u) := (max c 0 • (⟨_, h⟩ : Test (Fin n) ℝ)).isTest

theorem exists_narrow {x : FarGroup n} {U} (h : U ∈ 𝓝 x) : ∃ β : Profile (FarGroup n), Test.IsTest (fun u => β (shift u)) ∧ β.mass = 1 ∧ tsupport β ⊆ U := by
  obtain ⟨V, m, c, l⟩ := exists_mem_nhds_isClosed_subset h
  obtain ⟨γ, one, s, -⟩ := exists_profile (isCompact_singleton (x := x)) isOpen_interior (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 m))
  obtain ⟨β, le, t, pos⟩ := exists_smooth_below γ (Divisor.mass_pos (E := γ).2 fun e => by simp [e] at one)
  rw [sub_self] at pos
  exact ⟨β.mass⁻¹ • β, isTest_smul t _, by simp [pos.ne', -Divisor.mass_eq_zero], (closure_minimal (fun g n => interior_subset
    (s ((Divisor.apply_pos.2 (right_ne_zero_of_mul n)).trans_le (Divisor.le_def.1 le g)).ne')) c).trans l⟩

theorem eventually_cheb_le (σ : Test (Fin n) ℝ) {K : Set (FarGroup n)} (c : IsCompact K) (p : 0 < ε) :
    ∀ᶠ u : FarGroup n in 𝓝 1, ∀ x ∈ K, ∀ g, u * x = g → Test.cheb (Test.translate (-shift.symm g) σ - Test.translate (-shift.symm x) σ) ≤ ε := by
  obtain ⟨R, h⟩ := c.bddAbove_image (f := fun x => (1 + ‖real (-shift.symm x)‖) ^ (n + 1)) (by fun_prop)
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p R
  filter_upwards [(shift.symm.continuous.neg.tendsto' 1 0 neg_zero).eventually ((Test.tendsto_cheb_translate σ 0).eventually_le_const q)] with u l x m g e
  have e : Test.translate (-shift.symm g) σ - Test.translate (-shift.symm x) σ = Test.translate (-shift.symm x) (Test.translate (-shift.symm u) σ - Test.translate 0 σ) := by
    rw [← e, show shift.symm (u * x) = shift.symm u + shift.symm x from rfl]
    ext y; simp only [Test.translate_apply, Test.sub_apply, sub_neg_eq_add, sub_zero, add_assoc, add_comm (shift.symm u)]
  rw [e]; exact (Test.cheb_translate_le ..).trans ((mul_le_mul_of_nonneg (h ⟨x, m, rfl⟩) l (by positivity) q.le).trans lt.le)

variable (σ β) in
structure Apart : Prop where
  test : Test.IsTest fun u => β (shift u)
  mass : β.mass = 1
  disjoint : Disjoint (tsupport β) (tsupport fun g => σ (shift.symm g))

end Jets

namespace General.HasThetas
variable [NeZero n] [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P} {v : C.Var}
  {H : General v L} {ρ : Test (Fin n) ℝ → InvertibleMatrixClass L} (h : H.HasThetas ρ)
include h

theorem smooth (t : Test.IsTest fun u => β (shift u)) : Smooth H β := by
  obtain ⟨x, j⟩ := (Divisor.eventually_disjoint β β).exists
  let χ : Test (Fin n) ℝ := ⟨_, t⟩
  have e (g) : (χ - Test.translate (shift.symm x) χ) (shift.symm g) = β g - β.about x g := by rw [Divisor.about_group_apply, ← div_eq_mul_inv]; rfl
  have c : HasCompactSupport χ := β.hasCompactSupport.comp_homeomorph shift
  obtain ⟨s, k⟩ := h.theta (σ := χ - Test.translate (shift.symm x) χ) (c.sub (c.comp_homeomorph (.subRight (shift.symm x))))
    ((integral_sub χ.integrable (Test.integrable _)).trans (sub_eq_zero.2 (integral_sub_right_eq_self χ _).symm))
  refine ⟨_, s + 1, j.symm, fun t p => (k t p).imp fun Θ k => ⟨?_, fun δ => k.eventually_size (by linarith)⟩⟩
  convert k.divisor using 2; rw [e]; simp [p.le, mul_sub]

theorem plenty (free : Injective fun g : FarGroup n => g • v.base) : Plenty H := ⟨free, fun γ _ p =>
  let ⟨β, l, t, m⟩ := exists_smooth_below γ p
  ⟨β, h.smooth t, by rw [Divisor.mass_sub l, tsub_eq_zero_of_le l, Divisor.mass_zero]; linarith⟩⟩

theorem isCell (a : Jets.Apart β σ) (t : ℝ) : IsCell H β fun g => t * σ (shift.symm g) := ⟨h.smooth a.test, a.mass, a.disjoint.mono_right tsupport_mul_subset_right⟩

end General.HasThetas

namespace Scalars
variable (ρ : Scalars n L)

theorem tendsto_disc (σ : Test (Fin n) ℝ) (x : FarGroup n) :
    Tendsto (fun g => disc (ρ (Test.translate (-shift.symm g) σ)) (ρ (Test.translate (-shift.symm x) σ))) (𝓝 x) (𝓝 0) := by
  obtain ⟨k, C, -, h⟩ := ρ.size_of_gauge
  refine squeeze_zero (fun _ => disc_nonneg ..) (fun _ => InvertibleMatrixClass.Size.disc_le (ρ.sub .. ▸ h _)) ?_
  simpa using ((Test.tendsto_gauge_translate σ _ k).comp (shift.symm.continuous.neg.tendsto x)).const_mul C

theorem continuous_tilt (σ : Test (Fin n) ℝ) (Z : InvertibleMatrixClass L) : Continuous fun g : FarGroup n => (ρ (Test.translate (-shift.symm g) σ) * Z).tilt 1 :=
  continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_sub_le_iff.2
    ⟨sub_le_iff_le_add'.2 (tilt_mul_le_disc zero_le_one ..), by rw [disc_comm]; exact sub_le_iff_le_add'.2 (tilt_mul_le_disc zero_le_one ..)⟩)
    (mul_zero (1 + 1 : ℝ) ▸ (ρ.tendsto_disc σ x).const_mul _)

theorem tilt_pow_le {α : Type} [Fintype α] {p : α → ℝ} {f : α → Test (Fin n) ℝ} (pos : ∀ a, 0 ≤ p a) (one : ∑ a, p a = 1)
    (h : ∀ Z, (X * Z).tilt 1 ≤ ∑ a, p a * (ρ (f a) * Z).tilt 1 + η) (l : ℕ) (Z) :
    (X ^ l * Z).tilt 1 ≤ ∑ w : Fin l → α, (∏ i, p (w i)) * (ρ (∑ i, f (w i)) * Z).tilt 1 + l * η := by
  induction l generalizing Z with
  | zero => simp
  | succ l k =>
    rw [pow_succ', mul_assoc]
    refine (h _).trans ((add_le_add (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (mul_left_comm (X ^ l) .. ▸ k (ρ (f a) * Z)) (pos a)) le_rfl).trans_eq ?_)
    rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one]
    simp [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.mul_sum, ρ.add, mul_assoc, mul_left_comm (ρ (f _)), add_mul, add_assoc]

theorem disc_pow_le (one : β.mass = 1) (e : ∀ x, τ x = ∫ u, σ (u + x) * β (shift u)) (p : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ X η,
    Mixes 1 β (fun g => ρ ((l : ℝ)⁻¹ • Test.translate (-shift.symm g) σ)) X η → disc (X ^ l) (ρ τ) ≤ l * η + ε := by
  let f (g : FarGroup n) := Test.translate (-shift.symm g) σ
  have Q := β.hasCompactSupport.isCompact.image shift.symm.continuous.neg
  obtain ⟨N, lσ, lτ, lat⟩ := (σ.hasLevel.eventually.and (τ.hasLevel.eventually.and (eventually_subset_lattice (Q.image continuous_finite)))).exists
  have level {g} (m : 0 < β g) : (f g).level ∣ N := Test.level_translate_dvd lσ.dvd (lat _ ⟨_, ⟨g, subset_tsupport _ m.ne', rfl⟩, rfl⟩)
  obtain ⟨C, pos, size⟩ := ρ.size_of_level lσ.ne_zero
  have near {φ ψ} (a : φ.level ∣ N) (b : ψ.level ∣ N) : disc (ρ φ) (ρ ψ) ≤ C * Test.cheb (φ - ψ) :=
    (InvertibleMatrixClass.Size.disc_le (ρ.sub .. ▸ size _ (Test.level_sub_dvd a b))).trans (add_zero _).le
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p (4 * C)
  obtain ⟨m, α, x, a, sum⟩ := β.exists_cells (thin_support (eventually_cheb_le σ β.hasCompactSupport.isCompact q))
  let γ i : Profile (FarGroup n) := (α i).about (x i)
  have close (i g) (n : γ i g ≠ 0) : 0 < β g ∧ Test.cheb (f g - f (x i)) ≤ δ :=
    ⟨(Divisor.apply_pos.2 n).trans_le (Divisor.le_def.1 ((Finset.single_le_sum (f := γ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans sum.le) g),
      (a i).1 (subset_tsupport _ ((Divisor.about_group_apply (α i) (x i) g).symm.trans_ne n)) _ (subset_tsupport _ (a i).2.ne') g (inv_mul_cancel_right ..)⟩
  have total : ∑ i, (γ i).mass = 1 := by rw [← Divisor.mass_sum, sum, one]
  have int {g : FarGroup n → ℝ} (c : Continuous g) (i) : Integrable fun u => γ i u * g u :=
    ((γ i).continuous.mul c).integrable_of_hasCompactSupport (γ i).hasCompactSupport.mul_right
  have split {g : FarGroup n → ℝ} (c : Continuous g) : ∫ u, β u * g u = ∑ i, ∫ u, γ i u * g u := by
    rw [← integral_finsetSum _ fun i _ => int c i, ← sum]; simp only [Divisor.sum_apply, Finset.sum_mul, γ]
  have riemann : Test.cheb (τ - ∑ i, (γ i).mass • f (x i)) ≤ δ := by
    choose t val le using fun i => Test.exists_convolve σ ((γ i).continuous.comp shift.continuous) ((γ i).hasCompactSupport.comp_homeomorph shift) fun _ => Divisor.nonneg ..
    rw [show τ = ∑ i, t i from Test.ext fun y => by simpa [e, val, ← integral_shift, mul_comm] using split (g := fun u => σ (shift.symm u + y)) (by fun_prop),
      ← Finset.sum_sub_distrib, ← one_mul δ, ← total, Finset.sum_mul]
    refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Divisor.mass_eq_integral, ← integral_shift]; exact le i _ _ fun u n => (close i _ n).2
  filter_upwards [Test.large_numbers σ Q q, eventually_gt_atTop 0] with l law z X η mix
  have lev {g} (m : 0 < β g) := (Test.level_smul_dvd (l : ℝ)⁻¹ _).trans (level m)
  have step (Z) : (X * Z).tilt 1 ≤ ∑ i, (γ i).mass * (ρ ((l : ℝ)⁻¹ • f (x i)) * Z).tilt 1 + ((1 + 1) * (C * ((l : ℝ)⁻¹ * δ)) + η) := by
    have c := ρ.continuous_tilt ((l : ℝ)⁻¹ • σ) Z
    simp only [map_smul] at c
    refine (mix Z _ c fun _ _ => le_rfl).trans ?_
    rw [split c, ← add_assoc, add_le_add_iff_right]
    refine (Finset.sum_le_sum fun i _ => integral_mono (int c i) ((γ i).integrable.mul_const
      ((ρ ((l : ℝ)⁻¹ • f (x i)) * Z).tilt 1 + (1 + 1) * (C * ((l : ℝ)⁻¹ * δ)))) fun g => ?_).trans_eq ?_
    · obtain e | n := eq_or_ne (γ i g) 0
      · simp only [e, zero_mul, le_rfl]
      refine mul_le_mul_of_nonneg_left ((tilt_mul_le_disc zero_le_one _ _ Z).trans (add_le_add le_rfl ?_)) (Divisor.nonneg ..)
      grw [near (lev (close i g n).1) (lev (a i).2), ← smul_sub, map_smul_eq_mul, (close i g n).2]; simp
    · simp only [integral_mul_const, ← Divisor.mass_eq_integral]; simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
  replace law := law (fun i => (γ i).mass) (fun i => -shift.symm (x i)) (by simp) total fun i => ⟨_, subset_tsupport _ (a i).2.ne', rfl⟩
  have word (w : Fin l → Fin m) : (ρ (∑ i, (l : ℝ)⁻¹ • f (x (w i))) * (ρ τ)⁻¹).tilt 1 ≤
      C * (Test.cheb ((l : ℝ)⁻¹ • ∑ i, f (x (w i)) - ∑ i, (γ i).mass • f (x i)) + δ) := by
    refine (near (Test.level_sum_dvd fun i _ => lev (a _).2) lτ.dvd).trans (mul_le_mul_of_nonneg_left ?_ pos)
    grw [← riemann, ← Finset.smul_sum, map_sub_rev _ τ, ← map_add_le_add, sub_add_sub_cancel]
  have s := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => mul_le_mul_of_nonneg_left (word w) (Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => (γ (w i)).mass_nonneg)
  simp only [mul_left_comm _ C, ← Finset.mul_sum] at s
  simp only [mul_add _ _ δ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Fintype.sum_pow fun i => (γ i).mass, total, one_pow] at s
  refine (ρ.tilt_pow_le (by simp) total step l _).trans ?_
  rw [mul_add, show l * ((1 + 1) * (C * ((l : ℝ)⁻¹ * δ))) = 2 * C * δ by field_simp; ring]
  linarith [mul_le_mul_of_nonneg_left law pos]

end Scalars
end Grand
