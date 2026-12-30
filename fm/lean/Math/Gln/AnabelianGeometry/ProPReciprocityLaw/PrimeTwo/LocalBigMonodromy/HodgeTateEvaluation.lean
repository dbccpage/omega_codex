import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateEvaluation.RiemannSums

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology PowerSeries Laplace Descent
open scoped PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
  {Y : Curve p (PadicAlgCl p) P} {r : ℕ} {L : Leaf Y r} {ψ : Character p P}

namespace Rows
variable {i : Fin r} {ε : ℝ} {a : L.K} {U : OpenSubgroup L.G} {c : P → L.K⟦X⟧} {ρ : L.K⟦X⟧} {S : Ideal L.K}
  (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (hc : L.IsRationalCocycle ψ c)
include facts hc

theorem HasImagesIn.exists_moment (hS : HasImagesIn L i c S) (hU : IsDomain L i ψ a U) (n : ℕ) :
    ∃ w ∈ S, L.HasImageOn U (fun g => moment n (expSeries a * c (L.κ i g))) w := by
  refine GaussPointField.exists_hasImageOn_of_approx S fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := (eventually_mem_nhdsWithin.and (eventually_near_moment i a U facts hc n hε)).exists
  obtain ⟨φ, hφ, near⟩ := hU.exists_isEquivariant hδ
  obtain ⟨w, hw, image⟩ := hS.exists_hasImageOn facts hc hU (hφ.pow n)
  exact ⟨_, w, hw, image, fun g _ => h φ hφ near g⟩

theorem HasImagesIn.exists_hasHodgeTateEvaluation (hS : HasImagesIn L i c S) (hψ : IsOpen (ψ.ker : Set P)) :
    ∃ ρ, HasHodgeTateEvaluation L i c ρ ∧ (S = ⊥ → ρ = 0) := by
  obtain ⟨a, ha, -⟩ := exists_isPrimitive L i one_pos
  obtain ⟨U, hU⟩ := ha.exists_isDomain hψ
  choose w mem image using hS.exists_moment facts hc hU
  obtain ⟨f, hf⟩ := exists_moment_eq w
  obtain ⟨ρ, rfl⟩ : expSeries a ∣ f := (isUnit_expSeries a).dvd
  refine ⟨ρ, ⟨a, ha, hasSeriesImage_iff.2 fun n => hf n ▸ (image n).hasImage⟩, ?_⟩
  rintro rfl
  exact mul_left_cancel₀ (expSeries_ne_zero_series a) (ext_moment fun n => by simpa [hf] using mem n)

theorem HasImagesIn.exists_hasBound (hS : HasImagesIn L i c S) (hU : IsDomain L i ψ a U) (hε : 0 < ε) (ha : ‖a‖ ≤ ε) :
    ∃ B, ∀ φ, IsEquivariant L i U φ → (∀ y, ‖a + L.ω y - φ y‖ ≤ ε) → ∃ f, HasBound L.ω ε B f ∧
      (∀ n, L.HasImage (integralAlong L i c (φ · ^ n)) (moment n f)) ∧
      ∀ θ, IsSmooth L.ω ε θ → (∀ y, θ y ∈ L.algebraic) → L.HasImage (integralAlong L i c θ) (integral L.ω θ f) := by
  obtain ⟨B, hB, bound⟩ := L.exists_norm_image_le U
  refine ⟨B, fun φ hφ near => ?_⟩
  obtain ⟨δ, hδ, hφδ⟩ := hφ.smooth
  have pos := lt_min hε hδ
  have close (y) : ‖φ y - L.ω y‖ ≤ ε := norm_sub_le_trans ((norm_sub_rev ..).trans_le (near y)) (by simpa using ha)
  have small (g) (hg : g ∈ L.level U) (y) : ‖L.ω (L.κ i g * y) - L.ω y‖ ≤ ε := by
    rw [ω_mul, add_sub_cancel_right, ← add_sub_cancel_left a (L.ω _), ← hU.smul_eq g hg]
    exact norm_sub_le_trans (y := 0) (by simpa [L.norm_smul] using ha) (by simpa using ha)
  have disc (t) {x y} (h : ‖L.ω x - L.ω y‖ ≤ ε) : ‖L.ω x - L.ω t‖ ≤ ε ↔ ‖L.ω y - L.ω t‖ ≤ ε :=
    ⟨norm_sub_le_trans (by rwa [norm_sub_rev]), norm_sub_le_trans h⟩
  let piece (t : P) (n : ℕ) (y : P) := if ‖L.ω y - L.ω t‖ ≤ ε then (φ y - L.ω t) ^ n else 0
  have smooth (t n) : IsSmooth L.ω (min ε δ) (piece t n) := fun x y h => by
    simp only [piece, disc t (le_min_iff.1 h).1, hφδ x y (le_min_iff.1 h).2]
  choose w _ image using fun t n => hS.exists_hasImageOn (φ := piece t n) facts hc hU ⟨⟨_, pos, smooth t n⟩, fun g hg y => by
    simp only [piece, disc t (small g hg y), hφ.apply_mul g hg, smul_ite, smul_pow', smul_sub, smul_ω L hg.2, smul_zero]⟩
  choose F hF using fun t => exists_moment_eq (w t)
  have hFB (t) : MomentBound ε B (F t) := fun n => by
    rw [hF]
    refine bound _ _ _ (pow_pos hε n) (image t n) fun g _ =>
      ((facts.hasBound (hc.mem _) pos).norm_integral_le pos (smooth t n) fun y => ?_).trans_eq (one_mul _)
    simp only [piece]
    split_ifs with h
    · exact (norm_pow ..).trans_le (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_trans (close y) h) n)
    · simpa using (pow_pos hε n).le
  obtain ⟨T, cover, apart⟩ := exists_net (continuous_ω L) hε
  have partition (y) (x : L.K) : ∑ t ∈ T, (if ‖L.ω y - L.ω t‖ ≤ ε then x else 0) = x := by
    obtain ⟨t, ht, h⟩ := cover y
    rw [Finset.sum_eq_single_of_mem t ht fun u hu ne => ite_eq_right fun h' => ne (apart u hu t ht ((disc t h').1 h)),
      ite_eq_left h]
  refine ⟨∑ t ∈ T, expSeries (L.ω t) * F t, hasBound_sum hε.le hB.le fun t _ => (hFB t).hasBound_expSeries_mul _ t,
    fun n => ?_, fun θ hθ alg => ?_⟩
  · simp only [moment_sum, moment_mul, moment_expSeries, hF, mul_right_comm _ (w _ _), ← Finset.sum_product']
    refine hasImage_sum facts hc _ pos (fun j : P × ℕ => mul_mem (pow_mem (ω_mem_algebraic L j.1) _) (natCast_mem _ _))
      (fun j => smooth j.1 (n - j.2)) (fun j => (image _ _).hasImage) fun y => ?_
    rw [Finset.sum_product, ← partition y (φ y ^ n)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [piece]
    split_ifs
    · simp only [mul_right_comm _ (Nat.cast _), ← add_pow, add_sub_cancel]
    · simp
  · rw [integral_sum_expSeries_mul hε hθ (fun t => t) fun t _ => hFB t]
    simp only [← moment_zero_eq_constantCoeff, hF]
    refine hasImage_sum facts hc T pos alg (smooth · 0) (fun t => (image t 0).hasImage) fun y => ?_
    rw [← partition y (θ y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [piece]
    split_ifs with h
    exacts [by rw [hθ y t h, pow_zero, mul_one], mul_zero _]

theorem HasHodgeTateEvaluation.hasBound [IsTopologicalGroup P] (h : HasHodgeTateEvaluation L i c ρ) (hψ : IsOpen (ψ.ker : Set P)) (hε : 0 < ε) :
    (∃ B, HasBound L.ω ε B ρ) ∧ ∀ θ : Character p P, IsSmooth L.ω ε (fun y => L.const (θ y)) →
      L.HasImage (fun g => L.value θ (c (L.κ i g))) (L.value θ ρ) := by
  have hS := hasImagesIn_top (i := i) facts hc hψ
  obtain ⟨a, ha, small⟩ := exists_isPrimitive L i hε
  obtain ⟨U, hU⟩ := ha.exists_isDomain hψ
  obtain ⟨B, hB⟩ := hS.exists_hasBound facts hc hU hε small
  choose! φ hφ near using fun δ (hδ : δ ∈ Set.Ioc 0 ε) => hU.exists_isEquivariant hδ.1
  choose! f bound moments values using fun δ hδ => hB _ (hφ δ hδ) fun y => (near δ hδ y).trans hδ.2
  have mem : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Set.Ioc 0 ε := Ioc_mem_nhdsGT hε
  have lim : Tendsto f (𝓝[>] 0) (𝓝 (expSeries a * ρ)) := by
    refine tendsto_iff_moment.2 fun n => Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨w, -, image⟩ := hS.exists_moment facts hc hU n
    obtain rfl := image.hasImage.unique (hasSeriesImage_iff.1 (h.image ha) n)
    obtain ⟨A, -, hA⟩ := L.exists_norm_image_le U
    obtain ⟨η', hη', lt⟩ := exists_pos_mul_lt hη A
    filter_upwards [mem, eventually_near_moment i a U facts hc n hη'] with δ hδ close
    rw [dist_eq_norm]
    exact (hA _ _ _ hη' (((moments δ hδ n).hasImageOn (integralAlong_mul facts hc hU ((hφ δ hδ).pow n))).sub image)
      fun g _ => close _ (hφ δ hδ) (near δ hδ) g).trans_lt lt
  obtain ⟨hρ, integrals⟩ := hasBound_and_tendsto_integral (continuous_ω L) hε lim (mem.mono bound)
  have unit := momentBound_expSeries ((norm_neg a).trans_le small)
  rw [show ρ = expSeries (-a) * (expSeries a * ρ) by simp [← mul_assoc, ← expSeries_add_eq_mul]]
  refine ⟨⟨_, (unit.hasBound (ω_mul L)).mul (ω_mul L) hρ⟩, fun θ hθ => ?_⟩
  have image (δ hδ) := values δ hδ _ hθ fun _ => L.const_mem_algebraic _
  rw [Leaf.value, (unit.hasBound (ω_mul L)).integral_mul (ω_mul L) hρ hε hθ (by simp), unit.integral_eq (ω_mul L) hε hθ,
    tendsto_nhds_unique_of_eventuallyEq (integrals _ hθ) tendsto_const_nhds
      (mem.mono fun δ hδ => (image δ hδ).unique (image ε ⟨hε, le_rfl⟩))]
  simp only [map_one, Units.val_one, constantCoeff_expSeries_eq_one, one_mul]
  exact image ε ⟨hε, le_rfl⟩

end Rows

open Rows in
theorem Leaf.exists_isHodgeTateEvaluationForm [IsTopologicalGroup P] (L : Leaf Y r) (hψ : IsOpen (ψ.ker : Set P)) (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ)
    (i : Fin r) : ∃ ρ, L.IsHodgeTateEvaluationForm ψ i ρ := by
  let ρ (c) := Classical.epsilon (HasHodgeTateEvaluation L i c)
  have eq {c f} (h : HasHodgeTateEvaluation L i c f) : ρ c = f := HasHodgeTateEvaluation.unique (Classical.epsilon_spec ⟨f, h⟩) h
  have row {c} (hc : L.IsRationalCocycle ψ c) : HasHodgeTateEvaluation L i c (ρ c) :=
    Classical.epsilon_spec (((hasImagesIn_top facts hc hψ).exists_hasHodgeTateEvaluation facts hc hψ).imp fun _ => And.left)
  have image {c θ} (hc : L.IsRationalCocycle ψ c) (hθ : L.Contains θ) :
      L.HasImage (fun g => L.value θ (c (L.κ i g))) (L.value θ (ρ c)) := by
    obtain ⟨ε, hε, smooth⟩ := (eventually_mem_nhdsWithin.and (eventually_isSmooth hθ)).exists
    exact ((row hc).hasBound facts hc hψ hε).2 θ smooth
  refine ⟨ρ, fun h h' => eq ((row h).add (row h')), fun ha h => eq ((row h).mul_left ha), eq (hasHodgeTateEvaluation_coboundary L i hψ),
    fun hc => ?_, fun hc ε hε => ((row hc).hasBound facts hc hψ hε).1, image, fun hc zero => ?_⟩
  · filter_upwards [(row hc).conj hψ, facts.conj] with g h rational
    rw [eq (h ((rational _).2 hc)), smul_inv_smul₀ (by simp [cyclotomicValue])]
  · obtain ⟨f, h, hf⟩ := HasImagesIn.exists_hasHodgeTateEvaluation (S := ⊥) facts hc (fun θ hθ => ⟨_, zero θ hθ, image hc hθ⟩) hψ
    exact (eq h).trans (hf rfl)

end MainClauses.AnabelianReciprocity.ProP.Two
