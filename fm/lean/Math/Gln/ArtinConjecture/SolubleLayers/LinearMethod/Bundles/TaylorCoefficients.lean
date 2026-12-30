import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.TaylorCoefficients
open Filter Topology Chars
variable {p : ℕ} [Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]

open Blk in
theorem finite_bad (K : PField p) [FiniteDimensional ℚ_[p] K] (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
    [CompleteSpace C] (r : ℝ) : {δ : Kˣ →ₜ* Cˣ | ‖(δ primeUnit₂ : C)‖ = r ∧ ¬ Off δ}.Finite := by
  have mp (m : Emb p K → ℤ) : mono m primeUnit₂ = (p : PadicAlgCl p) ^ ∑ σ, m σ := by
    simp only [mono, primeUnit₂, Units.val_mk0, map_natCast]
    induction (Finset.univ : Finset (Emb p K)) using Finset.cons_induction <;> simp [*, zpow_add₀ (NeZero.ne (p : PadicAlgCl p))]
  have key (κ : Kˣ → PadicAlgCl p) (e : ℤ) : {δ : Kˣ →ₜ* Cˣ | ‖(δ primeUnit₂ : C)‖ = r ∧ ∃ m : Emb p K → ℤ, (∀ σ, |m σ| = e * m σ) ∧ ¬ Avoids δ (mono m * κ)}.Finite := by
    simp only [avoids_iff, isUnit_iff_ne_zero, not_exists, not_not, sub_eq_zero, Pi.mul_apply]
    by_contra inf
    obtain ⟨δ₀, rfl, m₀, -, e₀⟩ := Set.Infinite.nonempty inf
    have κ0 : κ primeUnit₂ ≠ 0 := fun h => by simpa [h] using e₀ primeUnit₂
    refine inf ((((Set.Finite.pi' fun _ => Set.finite_Icc (-(e * ∑ σ, m₀ σ)) (e * ∑ σ, m₀ σ)).image fun m u => algebraMap _ C (mono m u * κ u)).preimage
      (f := fun (δ : Kˣ →ₜ* Cˣ) u => (δ u : C)) fun _ _ _ _ h => ext_val (congrFun h)).subset fun δ ⟨n, m, h, q⟩ => ⟨m, fun σ => abs_le.1 ?_, (funext q).symm⟩)
    simp only [q, e₀, norm_algebraMap', norm_mul, mp, norm_zpow, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))] at n
    rw [← zpow_right_injective₀ (norm_pos_iff.2 (NeZero.ne (p : ℚ_[p]))) Padic.norm_p_lt_one.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 κ0) n)]
    simp only [Finset.mul_sum, ← h]
    exact Finset.single_le_sum (fun σ _ => abs_nonneg (m σ)) (Finset.mem_univ σ)
  refine ((key 1 (-1)).union (key absK 1)).subset fun δ ⟨e, n⟩ => by_contra fun h => n
    ⟨fun m k => by_contra fun a => h (.inl ⟨e, m, by simpa, by simpa⟩), fun m k => by_contra fun a => h (.inr ⟨e, m, fun σ => by simpa using (k σ).le, a⟩)⟩

variable (C) in
theorem exists_log {a b : G} (h : Indep p a b) : ∃ η : Chars G C, logForm (.single a 1) η ≠ 0 ∧ logForm (.single b 1) η = 0 := by
  obtain ⟨l, m, h⟩ := h
  obtain ⟨η, k⟩ := exists_char_padicLog_eq (l := fun g => algebraMap ℚ_[p] C ((l g).toAdd * (m b).toAdd - (l b).toAdd * (m g).toAdd))
    ((continuous_algebraMap _ _).comp (((continuous_toAdd.comp l.continuous).mul continuous_const).sub
      (continuous_const.mul (continuous_toAdd.comp m.continuous)))) fun _ _ => by simp; ring
  refine ⟨η, ?_, by simp [(k b).1]⟩
  rwa [logForm_single, one_mul, (k a).1, map_ne_zero, sub_ne_zero]

theorem tendsto {a : ℕ → C} {f : C → C} (h : ∀ᶠ t in 𝓝[≠] 0, HasSum (fun m => a m * t ^ m) (f t)) : Tendsto f (𝓝[≠] 0) (𝓝 (a 0)) := by
  classical
  refine continuousAt_update_same.1 (HasFPowerSeriesAt.continuousAt (p := .ofScalars C a) (hasFPowerSeriesAt_iff.2 ((eventually_nhdsWithin_iff.1 h).mono fun t h => ?_)))
  obtain rfl | n := eq_or_ne t 0
  · simpa using HasSum.hasSum_at_zero (𝕜 := C) a
  · simpa [n, mul_comm] using h n

theorem coeff_eq {a : ℕ → C} {f : C → C} (h : ∀ᶠ t in 𝓝[≠] 0, HasSum (fun m => a m * t ^ m) (f t)) {n : ℕ} {d}
    (k : Tendsto (fun t => f t / t ^ n) (𝓝[≠] 0) (𝓝 d)) : a n = d := by
  have ne : ∀ᶠ t : C in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  induction n generalizing a f with
  | zero => exact tendsto_nhds_unique (tendsto h) (by simpa using k)
  | succ n ih =>
    have z := tendsto_nhds_unique (tendsto h) ((k.mul ((tendsto_id'.2 nhdsWithin_le_nhds).pow (n + 1))).congr' (ne.mono fun t n => by simp [n]))
    refine ih (a := fun m => a (m + 1)) (f := fun t => f t / t) ((h.and ne).mono fun t ⟨h, n⟩ => ?_) (by simpa only [div_div, pow_succ'] using k)
    simpa [z, pow_succ, ← mul_assoc, n] using ((hasSum_nat_add_iff' 1).2 h).div_const t

variable (G) in
theorem exists_taylor {ϖ : C} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) : ∃ θ : C → Chars (Multiplicative ℤ_[p]) C, θ 0 = 1 ∧ (∀ᶠ t in 𝓝 0, (θ t (.ofAdd 1) : C) - 1 = t) ∧
    ∀ F : Chars (G × Multiplicative ℤ_[p]) C → C, Approx (ball C .univ ‖ϖ‖) F → ∃ a : Chars G C → ℕ → C, (∀ n, Approx (ball C .univ ‖ϖ‖) (a · n)) ∧
      ∀ χ ∈ ball C .univ ‖ϖ‖, ∀ᶠ t in 𝓝 0, HasSum (fun m => a χ m * t ^ m) (F (χ.comp (.fst _ _) * (θ t).comp (.snd _ _))) := by
  have B : TorusBasis p fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]) := ⟨fun _ => ⟨.id _, rfl, by simp⟩,
    Dense.mono (X := ℤ_[p]) (Set.range_subset_iff.2 fun n => by
      rw [← nsmul_one]; exact Subgroup.pow_mem (x := Multiplicative.ofAdd (1 : ℤ_[p])) _ (Subgroup.subset_closure (by simp)) n) PadicInt.denseRange_natCast⟩
  let D := {t : C | ‖t‖ ≤ ‖ϖ‖}
  have ev : ∀ᶠ t in 𝓝 0, t ∈ D := tendsto_norm_zero.eventually_le_const (norm_pos_iff.2 h0)
  have bd := Laurent.bdd_pows (U := D) fun _ h => h
  choose! θ e using fun t (h : t ∈ D) => (B.existsUnique (fun _ => t) fun _ => lt_of_le_of_lt h h1).exists
  have mem (t) (h : t ∈ D) : θ t ∈ ball C .univ ‖ϖ‖ := (B.mem_ball (norm_nonneg _)).2 fun i => by rwa [e t h i]
  have un (x) : UnifLim (Laurent.pows C) D fun t => (θ t x : C) := (B.unif h1 (.apply x)).comp bd θ mem (by
    rintro _ ⟨m, rfl⟩; exact (Laurent.unif_id.pow bd (m ())).congr fun t h => by simp [mon, e t h ()])
  have R : Laurent.Rot D _ := (Laurent.round (· ≤ ‖ϖ‖)).rot_nat
  have ser {f : C → C} := R.exists_series (f := f) (fun m => ⟨ϖ, le_refl ‖ϖ‖, pow_ne_zero m h0⟩) (N := Laurent.pows C) fun g ⟨m, e⟩ => ⟨m, fun _ _ => e ▸ rfl⟩
  refine ⟨θ, B.ext fun i => sub_eq_zero.1 (e 0 ev.self_of_nhds i), ev.mono (e · · ()), fun F hF => ?_⟩
  choose! a ha using fun (χ : Chars G C) (h : χ ∈ ball C .univ ‖ϖ‖) => ser (hF.unif.comp bd (fun t => χ.comp (.fst _ _) * (θ t).comp (.snd _ _))
    (fun t k => mul_mem_ball h1 (fun _ _ => h _ trivial) fun _ _ => mem t k _ trivial) (by rintro _ ⟨g, rfl⟩; exact (UnifLim.const (χ g.1 : C)).mul bd (un g.2)))
  refine ⟨a, fun n => (UnifLim.of_approx ‖ϖ ^ n‖⁻¹ fun ε ε0 => ?_).approx, fun χ h => ev.mono (ha χ h)⟩
  obtain ⟨Q, c, le⟩ := hF.unif ε ε0
  obtain ⟨b, u, hb⟩ : ∃ b : Chars G C → ℕ → C, UnifLim (monomials G C) (ball C .univ ‖ϖ‖) (b · n) ∧
      ∀ χ, ∀ t ∈ D, HasSum (fun m => b χ m * t ^ m) (Q (χ.comp (.fst _ _) * (θ t).comp (.snd _ _))) := by
    clear le
    induction c with
    | single m v =>
      obtain ⟨g, rfl⟩ := m
      obtain ⟨b, h⟩ := ser (un g.2)
      exact ⟨fun χ m => χ g.1 * (b m * v), .of_comb (.single (M := monomials G C) ⟨g.1, rfl⟩ (b n * v)),
        fun χ t k => (((h t k).mul_left (χ g.1 : C)).mul_right v).congr_fun fun m => by ring⟩
    | add _ _ h k =>
      obtain ⟨⟨a, u, h⟩, b, v, k⟩ := And.intro h k
      exact ⟨a + b, u.add v, fun χ t m => ((h χ t m).add (k χ t m)).congr_fun fun m => add_mul ..⟩
  refine ⟨_, u, fun χ h => ?_⟩
  rw [le_inv_mul_iff₀' (norm_pos_iff.2 (pow_ne_zero n h0)), ← norm_mul]
  exact R.cauchy_sub (ha χ h) (hb χ) (fun t k => le _ (mul_mem_ball h1 (fun _ _ => h _ trivial) fun _ _ => mem t k _ trivial)) n (le_refl ‖ϖ‖)

end ArtinSoluble.L.LagrangianBundles.TaylorCoefficients
