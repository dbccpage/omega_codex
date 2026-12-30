import Gln.GaussianModel.FiniteCovers.Probes.Average

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

namespace Cost.Box
variable {ι κ : Type} [Finite ι] [Fintype κ] {J J₀ : L.Place → ℝ} {X X' Y Y' S : L.Sub ι} {v : L.Place} {a : ℝ}

structure Depth (J : L.Place → ℝ) : Prop where
  integrable : Integrable J
  ae : ∀ᵐ v, J v = 0 ∨ 0 < J v ∧ RegularPlace v

theorem excTo_red (r : RegularPlace v) (p : 0 < a) (X Y : L.Sub ι) : excessUpToDepth X Y v a = a * exc (redAt v a X) (redAt v a Y) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [excTo_eq x y _ p.le, ← r.rk_imAt p, imAt_sup, imAt_sheaf _ _ x, imAt_sheaf _ _ y, exc, Spec.rk_eq]
  ring

theorem excTo_eq_zero_mono (h : excessUpToDepth X Y v a = 0) (l : X' ≤ X) (k : Y ≤ Y') : excessUpToDepth X' Y' v a = 0 := by
  rcases le_total a 0 with p | p
  · exact excessUpToDepth_of_nonpos _ _ _ p
  · exact le_antisymm (by simpa [h, excess_eq_zero₂.2 l, excess_eq_zero₂.2 k] using excessUpToDepth_le X' Y' X Y v p) (excessUpToDepth_nonneg ..)

theorem excess_pi_eq_sum {Λ : Lin} [Ranked Λ] (X Y : κ → Λ.Sub ι) : exc (Lin.Sub.pi X) (Lin.Sub.pi Y) = ∑ i, exc (X i) (Y i) := by
  have : Lin.Sub.pi X ⊓ Lin.Sub.pi Y = Lin.Sub.pi fun i => X i ⊓ Y i := by ext; simp [forall_and]
  simp only [excess_eq_rank_sub_rank_inf₂, this, rk_pi, Finset.sum_sub_distrib]

theorem excTo_pi (r : RegularPlace v) (X Y : κ → L.Sub ι) (a) : excessUpToDepth (Lin.Sub.pi X) (Lin.Sub.pi Y) v a = ∑ i, excessUpToDepth (X i) (Y i) v a := by
  rcases le_or_gt a 0 with p | p
  · simp [excessUpToDepth_of_nonpos _ _ _ p]
  · simp only [excTo_red r p, Lax.map_pi, excess_pi_eq_sum, Finset.mul_sum]

namespace Depth
variable (h : Depth J)
include h

theorem nonneg : 0 ≤ᵐ[volume] J := h.ae.mono fun _ k => k.elim (·.ge) (·.1.le)

theorem excMod_pi (X Y : κ → L.Sub ι) : excMod J (Lin.Sub.pi X) (Lin.Sub.pi Y) = ∑ i, excMod J (X i) (Y i) := by
  unfold excMod
  rw [← integral_finsetSum _ fun i _ => integrable_excessUpToDepth _ _ h.integrable]
  exact integral_congr_ae (h.ae.mono fun v k => k.elim (fun e => by simp [e]) fun k => excTo_pi k.2 ..)

theorem step (h₀ : Depth J₀) (c : Coprime J₀ J) (x : Bdl X) (y : Bdl Y) (l : X ≤ S) (z : ∀ᵐ v, excessUpToDepth X Y v (J₀ v) = 0) :
    ((∫ v, J₀ v) + ∫ v, J v) * exc X Y + excMod J S (X ⊔ Y) + ht (X ⊔ Y) ≤ excMod J S Y + ht Y + ht X := by
  obtain ⟨δ, i, p, s, d⟩ := cost_lengthBound_sup x y
  have a := (h₀.integrable.fun_add h.integrable).mul_const (exc X Y)
  have b := (integrable_excessUpToDepth S · h.integrable)
  have := integral_mono_ae (a.fun_add (b (X ⊔ Y))) ((b Y).fun_add i) (by
    filter_upwards [p, d, c, z, h.ae, h₀.ae] with v p d c z k k₀
    have e (a) : rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) = exc X Y - exc (redAt v a X) (redAt v a Y) := by simp only [exc, Spec.rk_eq]; ring
    simp only [e] at d
    rcases k with k | ⟨k, r⟩
    · rcases k₀ with k₀ | ⟨k₀, r⟩
      · simpa [k, k₀]
      · rw [excTo_red r k₀] at z
        simp only [k, excessUpToDepth_zero]; linarith [d r _ k₀]
    · rw [c.resolve_right k.ne', excTo_red r k, excTo_red r k]
      have u := excess_mono₃ (le_refl (redAt v (J v) S)) ((redAt v (J v)).sup_le X Y)
      have : exc (redAt v (J v) S) (redAt v (J v) X ⊔ redAt v (J v) Y) = exc (redAt v (J v) S) (redAt v (J v) Y) - exc (redAt v (J v) X) (redAt v (J v) Y) := by
        simp only [exc, ← sup_assoc, sup_eq_left.2 ((redAt v (J v)).mono l)]; ring
      nlinarith [d r _ k])
  rw [integral_add a (b _), integral_add (b _) i, integral_mul_const, integral_add h₀.integrable h.integrable] at this
  unfold excMod; linarith [ht_nonneg (Bdl.inf x y)]

theorem count (h₀ : Depth J₀) (c : Coprime J₀ J) (y : Bdl Y) {X : ℝ → L.Sub ι} {q : ℝ → ℝ} {H s μ : ℝ} (p : 0 ≤ μ) (ls : μ < s)
    (x : ∀ t, Bdl (X t) ∧ X t ≤ S ∧ ht (X t) ≤ H) (z : ∀ t, ∀ᵐ v, excessUpToDepth (X t) Y v ((s + t) * J₀ v) = 0) (mono : Monotone q)
    (le : ∀ t, cork (X t ⊔ Y) ≤ q t) (top : q (-μ) ≤ 0) (m : ℕ) :
    ((s - μ / (m + 1)) * (∫ v, J₀ v) + ∫ v, J v) * cork Y ≤ ht Y + excMod J S Y + (m + 1) * H + (∫ v, J₀ v) * ∫ t in -μ..0, q t := by
  have e0 : 0 ≤ ∫ v, J₀ v := integral_nonneg_of_ae h₀.nonneg
  have one {t Y'} (l : -μ ≤ t) (y' : Bdl Y') (k : Y ≤ Y') : ((s + t) * (∫ v, J₀ v) + ∫ v, J v) * (cork Y' - cork (X t ⊔ Y')) +
      excMod J S (X t ⊔ Y') + ht (X t ⊔ Y') ≤ excMod J S Y' + ht Y' + H := by
    have := h.step (J₀ := fun v => (s + t) * J₀ v) ⟨h₀.integrable.const_mul _, h₀.ae.mono fun v k => k.imp (by simp +contextual) (And.imp_left (mul_pos (by linarith)))⟩
      (c.symm.smul (s + t)).symm (x t).1 y' (x t).2.1 ((z t).mono fun v e => excTo_eq_zero_mono e le_rfl k)
    rw [integral_const_mul, excess_eq_corank_sub] at this
    linarith [(x t).2.2]
  obtain ⟨η, eη⟩ : ∃ η, μ / (m + 1) = η := ⟨_, rfl⟩
  have η0 : 0 ≤ η := eη ▸ by positivity
  have key (k : ℕ) : ∀ Y', Bdl Y' → Y ≤ Y' → ((s + (-μ + k * η)) * (∫ v, J₀ v) + ∫ v, J v) * cork Y' ≤
      ht Y' + excMod J S Y' + (k + 1) * H + (∫ v, J₀ v) * ∫ t in -μ..-μ + (k + 1) * η, q t := by
    induction k with
    | zero =>
      intro Y' y' l
      have a := one le_rfl y' l
      rw [le_antisymm (((jetCorank_anti (sup_le_sup_left l _)).trans (le _)).trans top) (jetCorank_nonneg (X (-μ) ⊔ Y'))] at a
      have b := mul_nonneg e0 (intervalIntegral.integral_nonneg (μ := volume) (le_add_of_nonneg_right η0 : -μ ≤ _) fun t _ => (jetCorank_nonneg _).trans (le t))
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
      linarith [excMod_nonneg J S (X (-μ) ⊔ Y'), ht_nonneg (Bdl.sup (x (-μ)).1 y')]
    | succ k ih =>
      intro Y' y' l
      push_cast
      have a := one (t := -μ + (k + 1) * η) (by simp; positivity) y' l
      have b := ih _ (Bdl.sup (x (-μ + (k + 1) * η)).1 y') (le_sup_of_le_right l)
      have d := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -μ + (k + 1) * η ≤ -μ + (k + 1 + 1) * η) intervalIntegrable_const
        mono.intervalIntegrable fun t o => ((jetCorank_anti (sup_le_sup_left l _)).trans (le _)).trans (mono o.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at d
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := -μ + (k + 1) * η) mono.intervalIntegrable mono.intervalIntegrable]
      linarith [mul_le_mul_of_nonneg_left d e0]
  have e : μ = (m + 1) * η := by rw [← eη]; field_simp
  have := key m Y y le_rfl
  rwa [show -μ + (m + 1) * η = 0 by linarith, show s + (-μ + m * η) = s - μ / (m + 1) by linarith] at this

end Depth
end Cost.Box
end FiniteCoverTheory
