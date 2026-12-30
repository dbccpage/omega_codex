import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.SuccessiveApproximation
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section T
variable {B : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [IsAlgClosed B] {l : ℕ} [Fact l.Prime]
  [CharP B l] {s : B → B} {ρ : ℝ}

theorem norm_rootApproximantLimit (hN : IsApproximateHom s ρ) (hn : ∀ y, ‖s y‖ = ‖y‖) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x : B} (hx : ‖x‖ ≤ 1) :
    ‖RootApproximantLimit l s x‖ = ‖x‖ := by
  have h := (continuous_norm.tendsto _).comp (tendsto_rootApproximant hN hρ0 hρ1 hx)
  have e : ∀ n, ‖RootApproximant l s n x‖ = ‖x‖ := fun n => by
    rw [RootApproximant, norm_pow, hn, norm_primePowerRoot_pow]
  have h' : Tendsto (fun n => ‖RootApproximant l s n x‖) atTop (𝓝 ‖x‖) := by simp only [e]; exact tendsto_const_nhds
  exact tendsto_nhds_unique h h'

theorem rootApproximantLimit_add (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x y : B} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    RootApproximantLimit l s (x + y) = RootApproximantLimit l s x + RootApproximantLimit l s y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  have h1 := ((tendsto_rootApproximant hN hρ0 hρ1 hxy).sub (tendsto_rootApproximant hN hρ0 hρ1 hx)).sub (tendsto_rootApproximant hN hρ0 hρ1 hy)
  have h2 : Tendsto (fun n => RootApproximant l s n (x + y) - RootApproximant l s n x - RootApproximant l s n y) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_pow_prime_pow (fun n => ?_) hρ0 hρ1
    simp only [RootApproximant, primePowerRoot_add]
    rw [← sub_pow_char_pow, ← sub_pow_char_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hN.2 _ _ (norm_primePowerRoot_le_one n hx) (norm_primePowerRoot_le_one n hy)).2.1) _
  have := tendsto_nhds_unique h1 h2
  exact (sub_eq_zero.1 (by rw [sub_sub] at this; exact this)).trans rfl

theorem rootApproximantLimit_mul (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x y : B} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    RootApproximantLimit l s (x * y) = RootApproximantLimit l s x * RootApproximantLimit l s y := by
  have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  have h1 := (tendsto_rootApproximant hN hρ0 hρ1 hxy).sub ((tendsto_rootApproximant hN hρ0 hρ1 hx).mul (tendsto_rootApproximant hN hρ0 hρ1 hy))
  have h2 : Tendsto (fun n => RootApproximant l s n (x * y) - RootApproximant l s n x * RootApproximant l s n y) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_pow_prime_pow (fun n => ?_) hρ0 hρ1
    simp only [RootApproximant, primePowerRoot_mul]
    rw [← mul_pow, ← sub_pow_char_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hN.2 _ _ (norm_primePowerRoot_le_one n hx) (norm_primePowerRoot_le_one n hy)).2.2) _
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

theorem rootApproximantLimit_one (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : RootApproximantLimit l s 1 = 1 := by
  have h1 := (tendsto_rootApproximant hN hρ0 hρ1 (x := (1 : B)) (by rw [norm_one])).sub_const 1
  have h2 : Tendsto (fun n => RootApproximant l s n 1 - 1) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_pow_prime_pow (fun n => ?_) hρ0 hρ1
    simp only [RootApproximant, primePowerRoot_one]
    rw [show (1 : B) = 1 ^ l ^ n from (one_pow _).symm, ← sub_pow_char_pow, norm_pow, one_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hN.1 _
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

end T

theorem exists_isometric_ringHom_approximating {B : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [IsAlgClosed B]
    (l : ℕ) [Fact l.Prime] [CharP B l] {s : B → B} {ρ : ℝ} (hN : IsApproximateHom s ρ) (hn : ∀ y, ‖s y‖ = ‖y‖) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ T : B →+* B, (∀ x, ‖T x‖ = ‖x‖) ∧ ∀ x, ‖x‖ ≤ 1 → ‖T x - s x‖ ≤ ρ := by
  let A := (NormedField.valuation (K := B)).valuationSubring
  have memA : ∀ x : B, x ∈ A ↔ ‖x‖ ≤ 1 := fun x => by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm,
      NNReal.coe_one]
  let g : A →+* B :=
    { toFun := fun x => RootApproximantLimit l s x.1
      map_one' := rootApproximantLimit_one (l := l) hN hρ0 hρ1
      map_mul' := fun x y => rootApproximantLimit_mul hN hρ0 hρ1 ((memA _).1 x.2) ((memA _).1 y.2)
      map_zero' := by
        have := norm_rootApproximantLimit hN hn hρ0 hρ1 (x := (0 : B)) (by simp)
        rw [norm_zero, norm_eq_zero] at this; exact this
      map_add' := fun x y => rootApproximantLimit_add hN hρ0 hρ1 ((memA _).1 x.2) ((memA _).1 y.2) }
  have hgn : ∀ x : A, ‖g x‖ = ‖(x : B)‖ := fun x => norm_rootApproximantLimit hN hn hρ0 hρ1 ((memA _).1 x.2)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := hgn x
    rw [hx, norm_zero, eq_comm, norm_eq_zero] at this
    exact Subtype.ext this
  refine ⟨IsFractionRing.lift (A := A) (K := B) hg, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, norm_div, norm_div, hgn, hgn]
    rfl
  · have e : x = algebraMap A B ⟨x, (memA x).2 hx⟩ := rfl
    rw [e, IsFractionRing.lift_algebraMap]
    exact norm_rootApproximantLimit_sub_le hN hρ0 hρ1 hx

theorem tiltOfIsometryIsRingHom_holds : TiltOfIsometryIsRingHom := by
  intro l _ Ω κ B _ _ _ _ b ρ sh fl htt hch hρl hρ1 σ hσ
  obtain ⟨⟨hUl, hBac, hNsh, hNfl, -⟩, hiv1, hiv2⟩ := htt
  have _u : IsUltrametricDist B := hUl.1
  have _cs : CompleteSpace B := hUl.2.1
  have _a := hBac
  have hl : l.Prime := Fact.out
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hfl : ∀ z, ‖fl z‖ = ‖z‖ := fun z => by rw [← (hiv1 (fl z)).1, hiv2]
  have hn : ∀ y, ‖fl (σ (sh y))‖ = ‖y‖ := fun y => by rw [hfl, hσ, (hiv1 y).1]
  have hsh1 : ∀ x, ‖x‖ ≤ 1 → ‖sh x‖ ≤ 1 := fun x hx => by rw [(hiv1 x).1]; exact hx
  have hN : IsApproximateHom (fun y => fl (σ (sh y))) ρ := by
    refine ⟨?_, fun x y hx hy => ⟨by rw [hn]; exact le_max_left _ _, ?_, ?_⟩⟩
    · have h1 : ‖σ (sh 1) - 1‖ ≤ ρ := by rw [← map_one σ, ← map_sub, hσ]; exact hNsh.1
      have h2 := approximateHom_norm_sub_le_max₂ hNfl (x := σ (sh 1)) (y := 1) (by rw [hσ]; exact hsh1 1 (by rw [norm_one]))
        (h1.trans hρ1.le)
      have e : fl (σ (sh 1)) - 1 = (fl (σ (sh 1)) - fl 1) + (fl 1 - 1) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2.trans (max_le h1 le_rfl)) hNfl.1)
    · obtain ⟨-, ha, -⟩ := hNsh.2 x y hx hy
      have hsx := hsh1 x hx
      have hsy := hsh1 y hy
      have h1 : ‖σ (sh (x + y)) - (σ (sh x) + σ (sh y))‖ ≤ ρ := by
        rw [← map_add, ← map_sub, hσ]; rw [sub_sub] at ha; exact ha
      have hxy1 : ‖σ (sh (x + y))‖ ≤ 1 := by
        rw [hσ]; exact hsh1 _ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy))
      have h2 := approximateHom_norm_sub_le_max₂ hNfl hxy1 (h1.trans hρ1.le)
      obtain ⟨-, hb, -⟩ := hNfl.2 (σ (sh x)) (σ (sh y)) (by rw [hσ]; exact hsx) (by rw [hσ]; exact hsy)
      have e : fl (σ (sh (x + y))) - fl (σ (sh x)) - fl (σ (sh y)) =
          (fl (σ (sh (x + y))) - fl (σ (sh x) + σ (sh y))) +
          (fl (σ (sh x) + σ (sh y)) - fl (σ (sh x)) - fl (σ (sh y))) := by ring
      show ‖fl (σ (sh (x + y))) - fl (σ (sh x)) - fl (σ (sh y))‖ ≤ ρ
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2.trans (max_le h1 le_rfl)) hb)
    · obtain ⟨-, -, hm⟩ := hNsh.2 x y hx hy
      have hsx := hsh1 x hx
      have hsy := hsh1 y hy
      have h1 : ‖σ (sh (x * y)) - σ (sh x) * σ (sh y)‖ ≤ ρ := by
        rw [← map_mul, ← map_sub, hσ]; exact hm
      have hxy1 : ‖σ (sh (x * y))‖ ≤ 1 := by
        rw [hσ]; exact hsh1 _ (by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy)
      have h2 := approximateHom_norm_sub_le_max₂ hNfl hxy1 (h1.trans hρ1.le)
      obtain ⟨-, -, hb⟩ := hNfl.2 (σ (sh x)) (σ (sh y)) (by rw [hσ]; exact hsx) (by rw [hσ]; exact hsy)
      have e : fl (σ (sh (x * y))) - fl (σ (sh x)) * fl (σ (sh y)) =
          (fl (σ (sh (x * y))) - fl (σ (sh x) * σ (sh y))) +
          (fl (σ (sh x) * σ (sh y)) - fl (σ (sh x)) * fl (σ (sh y))) := by ring
      show ‖fl (σ (sh (x * y))) - fl (σ (sh x)) * fl (σ (sh y))‖ ≤ ρ
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2.trans (max_le h1 le_rfl)) hb)
  exact exists_isometric_ringHom_approximating l hN hn hρ0.le hρ1

end PadicSections.G.LocalCurveModels
