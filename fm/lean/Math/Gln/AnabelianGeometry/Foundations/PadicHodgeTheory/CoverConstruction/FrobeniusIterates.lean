import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.Logarithm
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C1lD
variable {K : Type} [NormedCommRing K]

theorem at_zero_eq_pow_smul_at {l : ℕ} (C : Ce K) (y : C.Z l) (m : ℕ) : C.at y 0 = (l ^ m) • C.at y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (mem_compatibleSystems_iff₂ l _ _).1 y.2 m
    have h2 := congrArg Subtype.val h
    have hrel : C.at y m = l • C.at y (m + 1) := by simpa [Ce.at] using h2.symm
    rw [ih, hrel, smul_smul, ← pow_succ]

theorem log_nsmul_of_mem_level_one {l : ℕ} (C : Ce K) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) {g : C.Q} (hg : g ∈ C.G 1) (k : ℕ) :
    L (k • g) = (k : K) * L g := by
  induction k with
  | zero =>
    have h0 : (0 : C.Q) ∈ C.G 1 := zero_mem _
    have := log_add_of_mem_level_one C hq L hL h0 h0
    rw [add_zero] at this
    simp only [zero_smul, Nat.cast_zero, zero_mul]; linear_combination -this
  | succ k ih =>
    rw [succ_nsmul, log_add_of_mem_level_one C hq L hL (nsmul_mem hg k) hg, ih]; push_cast; ring

theorem logLevelZeroHom_eq_pow_mul {l : ℕ} (C : Ce K) (hq : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) (y : C.Z l) (m : ℕ) :
    LogLevelZeroHom C hq L hL y = (l : K) ^ m * L (C.at y m) := by
  have hG : C.at y m ∈ C.G 1 := (y.1 m).2
  rw [logLevelZeroHom_apply, at_zero_eq_pow_smul_at C y m, log_nsmul_of_mem_level_one C hq L hL hG]; push_cast; ring

end C1lD

section C1lD2
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O}

theorem at_mem_filtration_max_pow {l q : ℕ} (hq1 : 1 ≤ q) (C : PolarGapLaurentChart D S K) {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (ht0 : 0 ≤ t) (ht : t < 1)
    (hs : IsApproximateHom (fun x : S => x ^ q) ρ) (π : C.toCe.Z l →+ C.toCe.Z l) (hπ : C.LiftsCoefficientMap C (fun x : S => x ^ q) ρ π)
    (x : C.toCe.Z l) (m : ℕ) (hx : C.toCe.at x m ∈ C.toCe.G t) : C.toCe.at (π x) m ∈ C.toCe.G (max (t ^ q) ρ) := by
  have := C.ul.1
  have := C.um.1
  obtain ⟨z, -, hz1, hzt, hg⟩ := (mem_filtration_iff_normalForm C.toCe t ht0 _).1 hx
  have hco1 : ∀ j i, ‖C.co z j i‖ ≤ 1 := fun j i => (boundedLaurent_norm_coeff_le C.toLr z j i).trans hz1.le
  set f : LaurentCoefficientFamily r S := fun j i => C.co z j i ^ q
  have hf : C.co (C.of f) = f := by
    refine boundedLaurent_coeff_of₂ C.toLr f ⟨1, fun j i => ?_⟩ fun j => ?_
    · simp only [f, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hco1 j i)
    · have h := (boundedLaurent_tendsto_coeff_atBot C.toLr z j).pow q
      rwa [zero_pow (by omega)] at h
  set z' := C.of f
  have hz' : ‖z'‖ ≤ t ^ q := by
    refine boundedLaurent_norm_le_of_coeff C.toLr (by positivity) fun j i => ?_
    rw [hf]; simp only [f, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((boundedLaurent_norm_coeff_le C.toLr z j i).trans hzt) q
  have htq : t ^ q < 1 := pow_lt_one₀ ht0 ht (by omega)
  have hu := oneUnit_one_add C.toCe hz1
  have hu' := oneUnit_one_add C.toCe (hz'.trans_lt htq)
  have key := hπ x m (1 + z) (1 + z') hu hg (fun j i => ?_)
  · have h1 : C.toCe.cl (1 + z') ∈ C.toCe.G (max (t ^ q) ρ) :=
      classFiltration_mono C.toCe (le_max_left _ _) (class_mem_of_norm_sub_one_le C.toCe hu' (by simpa using hz'))
    have h2 : C.toCe.at (π x) m - C.toCe.cl (1 + z') ∈ C.toCe.G (max (t ^ q) ρ) :=
      classFiltration_mono C.toCe (le_max_right _ _) key
    have := add_mem h2 h1
    rwa [sub_add_cancel] at this
  · rw [map_add, Pi.add_apply, Pi.add_apply, map_add, Pi.add_apply, Pi.add_apply, hf, boundedLaurent_coeff_one₂]
    simp only [f]
    split_ifs with hi
    · have e : 1 + C.co z j i ^ q - (1 + C.co z j i) ^ q = -((1 + C.co z j i) ^ q - 1 ^ q - C.co z j i ^ q) := by ring
      rw [e, norm_neg]
      exact (hs.2 1 _ (by simp) (hco1 j i)).2.1
    · simp [hρ0]

theorem at_frobenius_iterate_mem_max {l q : ℕ} (hq1 : 1 ≤ q) (C : PolarGapLaurentChart D S K) {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (ht0 : 0 ≤ t) (ht : t < 1)
    (hs : IsApproximateHom (fun x : S => x ^ q) ρ) (π : C.toCe.Z l →+ C.toCe.Z l) (hπ : C.LiftsCoefficientMap C (fun x : S => x ^ q) ρ π)
    (x : C.toCe.Z l) (m : ℕ) (hx : C.toCe.at x m ∈ C.toCe.G t) :
    ∀ n, C.toCe.at (π^[n] x) m ∈ C.toCe.G (max (t ^ (q ^ n)) ρ) := by
  intro n
  induction n with
  | zero => simpa using classFiltration_mono C.toCe (le_max_left _ _) hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h0 : 0 ≤ max (t ^ (q ^ n)) ρ := le_max_of_le_right hρ0
    have h1 : max (t ^ (q ^ n)) ρ < 1 := max_lt (pow_lt_one₀ ht0 ht (by positivity)) hρ
    refine classFiltration_mono C.toCe ?_ (at_mem_filtration_max_pow hq1 C hρ0 hρ h0 h1 hs π hπ _ m ih)
    refine max_le ?_ (le_max_right _ _)
    rcases le_total (t ^ (q ^ n)) ρ with h | h
    · rw [max_eq_right h]
      exact (pow_le_of_le_one hρ0 hρ.le (by omega)).trans (le_max_right _ _)
    · rw [max_eq_left h, ← pow_mul, ← pow_succ]; exact le_max_left _ _

theorem eventually_at_frobenius_iterate_mem {l q : ℕ} (hq2 : 2 ≤ q) (C : PolarGapLaurentChart D S K) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsApproximateHom (fun x : S => x ^ q) ρ) (π : C.toCe.Z l →+ C.toCe.Z l) (hπ : C.LiftsCoefficientMap C (fun x : S => x ^ q) ρ π)
    (x : C.toCe.Z l) (m : ℕ) : ∀ᶠ n in atTop, C.toCe.at (π^[n] x) m ∈ C.toCe.G ρ := by
  have hG : C.toCe.at x m ∈ C.toCe.G 1 := (x.1 m).2
  obtain ⟨z, -, hz1, -, hg⟩ := (mem_filtration_iff_normalForm C.toCe 1 zero_le_one _).1 hG
  have hx : C.toCe.at x m ∈ C.toCe.G ‖z‖ := by
    rw [hg]; exact class_mem_of_norm_sub_one_le C.toCe (oneUnit_one_add C.toCe hz1) (by simp)
  have hit := at_frobenius_iterate_mem_max (by omega) C hρ0.le hρ (norm_nonneg z) hz1 hs π hπ x m hx
  have ht : Tendsto (fun n : ℕ => ‖z‖ ^ n) atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz1
  filter_upwards [ht.eventually (ge_mem_nhds hρ0)] with n hn
  have hle : ‖z‖ ^ (q ^ n) ≤ ‖z‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg z) hz1.le (Nat.lt_pow_self (by omega : 1 < q)).le
  simpa [max_eq_right (hle.trans hn)] using hit n

end C1lD2
end PadicSections.G.LocalCurveModels
