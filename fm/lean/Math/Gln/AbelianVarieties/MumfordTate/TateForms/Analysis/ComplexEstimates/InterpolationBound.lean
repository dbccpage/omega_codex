import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.InterpolationOneVariable

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem norm_fin_cons_le_max {d : ℕ} (a : ℂ) (w : Fin d → ℂ) :
    ‖(Fin.cons a w : Fin (d+1) → ℂ)‖ ≤ max ‖a‖ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.cons_succ]; exact (norm_le_pi_norm w j).trans (le_max_right _ _)

theorem differentiableAt_fin_cons_left {d : ℕ} (w : Fin d → ℂ) (a : ℂ) :
    DifferentiableAt ℂ (fun a : ℂ => (Fin.cons a w : Fin (d+1) → ℂ)) a := by
  refine differentiableAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact differentiableAt_id
  · simp only [Fin.cons_succ]; exact differentiableAt_const _

theorem differentiableAt_fin_cons_right {d : ℕ} (a : ℂ) (w : Fin d → ℂ) :
    DifferentiableAt ℂ (fun w : Fin d → ℂ => (Fin.cons a w : Fin (d+1) → ℂ)) w := by
  refine differentiableAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact differentiableAt_const _
  · simp only [Fin.cons_succ]; exact differentiableAt_apply j w

theorem interpolation_bound_several_variables (d : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (f : (Fin d → ℂ) → ℂ) (L : ℕ) (R M η : ℝ),
    1 ≤ L → 4 ≤ R → (∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M) →
    (∀ l : Fin d → Fin L, ‖f fun i => ((l i : ℕ) : ℂ) / L‖ ≤ η) →
    ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ A ^ L * (η + M / R ^ L) := by
  induction d with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro f L R M η hL hR hf hgrid z hz
    have hR0 : (0:ℝ) < R := by linarith
    have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0 (by rw [norm_zero]; linarith)).2
    have h0 : ‖f z‖ ≤ η := by
      have hz' : z = fun i => (((Fin.elim0 i : Fin L) : ℕ) : ℂ) / L := Subsingleton.elim _ _
      rw [hz']
      exact hgrid Fin.elim0
    have hY : 0 ≤ M / R ^ L := by positivity
    rw [one_pow, one_mul]
    linarith
  | succ d ih =>
    obtain ⟨A1, hA1, h1⟩ := interpolation_bound_one_variable
    obtain ⟨Ad, hAd, hd⟩ := ih
    refine ⟨2 * A1 * Ad, by nlinarith, ?_⟩
    intro f L R M η hL hR hf hgrid z hz
    have hR0 : (0:ℝ) < R := by linarith
    have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0 (by rw [norm_zero]; linarith)).2
    have hη : 0 ≤ η := (norm_nonneg _).trans (hgrid fun _ => ⟨0, by omega⟩)
    have hY : 0 ≤ M / R ^ L := by positivity
    have htz : ‖(Fin.tail z : Fin d → ℂ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      exact (norm_le_pi_norm z j.succ).trans hz
    have hz0 : ‖z 0‖ ≤ 1 := (norm_le_pi_norm z 0).trans hz
    set η' := Ad ^ L * (η + M / R ^ L) with hη'
    have hg : ∀ a : ℂ, ‖a‖ ≤ R →
        DifferentiableAt ℂ (fun a : ℂ => f (Fin.cons a (Fin.tail z))) a ∧
          ‖f (Fin.cons a (Fin.tail z))‖ ≤ M := by
      intro a ha
      have hn : ‖(Fin.cons a (Fin.tail z) : Fin (d+1) → ℂ)‖ ≤ R :=
        (norm_fin_cons_le_max a _).trans (max_le ha (htz.trans (by linarith)))
      exact ⟨(hf _ hn).1.comp a (differentiableAt_fin_cons_left _ a), (hf _ hn).2⟩
    have hnode : ∀ l : Fin L, ‖f (Fin.cons (((l:ℕ):ℂ) / L) (Fin.tail z))‖ ≤ η' := by
      intro l
      have hvl : ‖((l:ℕ):ℂ) / L‖ ≤ 1 := by
        rw [norm_div]
        simp only [Complex.norm_natCast]
        rw [div_le_one (by exact_mod_cast (show 0 < L by omega))]
        exact_mod_cast l.isLt.le
      refine hd (fun w => f (Fin.cons (((l:ℕ):ℂ) / L) w)) L R M η hL hR ?_ ?_ (Fin.tail z) htz
      · intro w hw
        have hn : ‖(Fin.cons (((l:ℕ):ℂ) / L) w : Fin (d+1) → ℂ)‖ ≤ R :=
          (norm_fin_cons_le_max _ _).trans (max_le (hvl.trans (by linarith)) hw)
        exact ⟨(hf _ hn).1.comp w (differentiableAt_fin_cons_right _ w), (hf _ hn).2⟩
      · intro l'
        have hc : (Fin.cons (((l:ℕ):ℂ) / L) (fun i => ((l' i : ℕ) : ℂ) / L) : Fin (d+1) → ℂ) =
            fun i => (((Fin.cons l l' : Fin (d+1) → Fin L) i : ℕ) : ℂ) / L := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        beta_reduce
        rw [hc]
        exact hgrid _
    have hgz := h1 (fun a => f (Fin.cons a (Fin.tail z))) L R M η' hL hR hg hnode (z 0) hz0
    simp only [Fin.cons_self_tail] at hgz
    have hS : 0 ≤ η + M / R ^ L := by linarith
    have hA1L : 1 ≤ A1 ^ L := one_le_pow₀ hA1
    have hAdL : 1 ≤ Ad ^ L := one_le_pow₀ hAd
    have h2L : (2:ℝ) ≤ 2 ^ L := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    have hY' : M / R ^ L ≤ Ad ^ L * (η + M / R ^ L) := by
      have := mul_le_mul_of_nonneg_right hAdL hS
      linarith
    have hP : 0 ≤ A1 ^ L * Ad ^ L * (η + M / R ^ L) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hS
    rw [mul_pow, mul_pow]
    calc ‖f z‖ ≤ A1 ^ L * (η' + M / R ^ L) := hgz
      _ ≤ A1 ^ L * (2 * (Ad ^ L * (η + M / R ^ L))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [hη']
          linarith
      _ = 2 * (A1 ^ L * Ad ^ L * (η + M / R ^ L)) := by ring
      _ ≤ 2 ^ L * (A1 ^ L * Ad ^ L * (η + M / R ^ L)) := mul_le_mul_of_nonneg_right h2L hP
      _ = 2 ^ L * A1 ^ L * Ad ^ L * (η + M / R ^ L) := by ring

theorem node_bound (ι : Type) [Fintype ι] : ∃ A : ℝ, 1 ≤ A ∧ ∀ (f : (ι → ℂ) → ℂ) (L : ℕ) (R M η : ℝ),
    1 ≤ L → 4 ≤ R → (∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M) →
    (∀ l : ι → Fin L, ‖f fun i => ((l i : ℕ) : ℂ) / L‖ ≤ η) →
    ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ A ^ L * (η + M / R ^ L) := by
  obtain ⟨A, hA, h⟩ := interpolation_bound_several_variables (Fintype.card ι)
  refine ⟨A, hA, ?_⟩
  intro f L R M η hL hR hf hgrid z hz
  let e := Fintype.equivFin ι
  have hcomp : ∀ w : Fin (Fintype.card ι) → ℂ, ‖(fun i => w (e i))‖ ≤ ‖w‖ := fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm w (e i)
  have hz' : ‖(fun j => z (e.symm j))‖ ≤ 1 :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm z (e.symm j)).trans hz
  have key := h (fun w => f (fun i => w (e i))) L R M η hL hR ?_ ?_ (fun j => z (e.symm j)) hz'
  · simpa using key
  · intro w hw
    have hn := (hcomp w).trans hw
    refine ⟨(hf _ hn).1.comp w ?_, (hf _ hn).2⟩
    exact differentiableAt_pi.2 fun i => differentiableAt_apply (e i) w
  · intro l
    exact hgrid fun i => l (e i)

end MumfordTateTateForms
