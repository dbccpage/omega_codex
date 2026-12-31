import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem v0k (k : Fin 2) : v0 k = 2 / 3 := by
  fin_cases k <;> simp [v0, dg]

private theorem exists_int_mul_eq_one {q : ℚ} (h : RationalScalarCondition q) (h0 : q ≠ 0) : ∃ m : ℤ, (m : ℝ) * (q : ℝ) = 1 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have : (m : ℚ) * q = 1 := by rw [← hm]; exact inv_mul_cancel₀ h0
  exact_mod_cast this

private theorem ok {K : Type} (ρ : K ↪ ℚ) (h : Adm ρ) (w : V) (hw : ¬ Lat 1 w) :
    IsAdmissibleTuple fun i => v0 + (ρ i : ℝ) • w := by
  refine ⟨fun i hl => hw fun k => ?_, fun i j hij => ⟨fun hl => hw fun k => ?_, fun hl => hw fun k => ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_int_mul_eq_one (h.1 i).2 (mul_ne_zero (by norm_num) (h.1 i).1)
    obtain ⟨a, ha⟩ := hl k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha
    refine ⟨3 * m * a - 2 * m, ?_⟩
    push_cast at hm ha ⊢
    linear_combination (-(w k)) * hm + 3 * m * ha
  · obtain ⟨m, hm⟩ := exists_int_mul_eq_one (h.2 i j).1 (sub_ne_zero.2 fun e => hij (ρ.injective e))
    obtain ⟨a, ha⟩ := hl k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha
    refine ⟨2 * m * a, ?_⟩
    push_cast at hm ha ⊢
    linear_combination (-(w k)) * hm + m * ha
  · obtain ⟨a, ha⟩ := hl k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha
    by_cases h0 : ρ i + ρ j = 0
    · exfalso
      have h1 : (ρ i : ℝ) + ρ j = 0 := by exact_mod_cast h0
      have h2 : (2 : ℝ) = 3 * a := by
        push_cast at ha
        linear_combination (3 / 2) * ha - (3 / 2) * w k * h1
      have h3 : (2 : ℤ) = 3 * a := by exact_mod_cast h2
      omega
    · obtain ⟨m, hm⟩ := exists_int_mul_eq_one (h.2 i j).2 (mul_ne_zero (by norm_num) h0)
      refine ⟨6 * m * a - 4 * m, ?_⟩
      push_cast at hm ha ⊢
      linear_combination (-(w k)) * hm + 3 * m * ha

theorem uniformizationBaseFact_of_baseFacts (l : BaseFacts) : UniformizationBaseFact := by
  intro e K _ ρ h
  refine ⟨⟨⟨fun z => ⟨(z.1.1, fun i => v0 + (ρ i : ℝ) • z.1.2 ()), ok ρ h _ (z.2.1 ())⟩, ?_⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩⟩, ?_, fun φ n hφ hn => ⟨⟨fun z z' => ⟨(hφ z).1, fun hz => ?_⟩, ?_⟩,
      ⟨fun z z' => ⟨rfl, id⟩, fun z z' g t _ hd => ((e.cov.fib _ _ _).2 ⟨g, 1, t, hd⟩).symm⟩⟩⟩
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · have := Fintype.ofFinite K
    refine ⟨∏ i, (ρ i).den, Finset.prod_pos fun i _ => (ρ i).den_pos, fun i => ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (ρ i).den) (Finset.mem_univ i)
    refine ⟨(ρ i).num * c, ?_⟩
    rw [hc]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  · funext i
    rw [(hφ z).2, (hφ z').2, hz]
  · intro z z' g t hc hd
    choose a ha using hn.2
    choose b hb using hc.1
    choose c hc using hc.2
    refine ((e.cov.fib _ _ _).2 ⟨g, 1, fun i k => -2 * n * (b 0 k + b 1 k) + 3 * a i * c k,
      hd.1, by rw [(hφ z).1, (hφ z').1]; exact hd.2.1, fun i => ?_⟩).symm
    rw [(hφ z).2, (hφ z').2, hd.2.2 ()]
    funext k
    have h1 : (ρ i : ℝ) * n = a i := by exact_mod_cast ha i
    have h2 : g.1 0 k + g.1 1 k = 1 + 6 * n * (b 0 k + b 1 k) := by
      have := hb 0 k
      have := hb 1 k
      have h3 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 k + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 k = 1 := by
        fin_cases k <;> rfl
      push_cast at *
      linarith
    have h2' : (g.1 0 k : ℝ) + g.1 1 k = 1 + 6 * n * (b 0 k + b 1 k) := by exact_mod_cast h2
    simp [rm, hc, v0k, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-2 / 3) * h2' + 6 * c k * h1
end R
end PadicSections.GrothendieckTeichmullerTheory
