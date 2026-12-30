import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.CramerInfinitePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CramerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

open GeneralLinearForms.Proofs₂.EisensteinFiniteSeries (blockUnipotent_zero₆ blockDiag_one_one blockUnipotent_mem_maximalCompact₂ map_uni map_blockDiagonal₃ map_blockWeylElement szv_uni_le_of_norm_le nm_uni_le_of_norm_le)

theorem one_le_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ j, 1 ≤ f j) : 1 ≤ ∏ j ∈ s, f j :=
  Finset.prod_induction f (fun x : ℝ => 1 ≤ x) (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun j _ => h j
theorem le_prod {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ j, 1 ≤ f j) (j : ι) : f j ≤ ∏ j, f j := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  exact le_mul_of_one_le_right (le_trans zero_le_one (h j)) (one_le_prod _ f h)
theorem finprod_bd {ι : Type} (x A s : ι → ℝ) (l : ℕ) (hx1 : ∀ v, 1 ≤ x v) (hs1 : ∀ v, 1 ≤ s v) (hle : ∀ v, x v ≤ A v * s v ^ l)
    (fA : (Function.mulSupport A).Finite) (fs : (Function.mulSupport s).Finite) : ∏ᶠ v, x v ≤ (∏ᶠ v, A v) * (∏ᶠ v, s v) ^ l := by
  have hA : Function.mulSupport A ⊆ ↑(fA.toFinset ∪ fs.toFinset) := fun v hv => by simp [hv]
  have hs : Function.mulSupport s ⊆ ↑(fA.toFinset ∪ fs.toFinset) := fun v hv => by simp [hv]
  have hx : Function.mulSupport x ⊆ ↑(fA.toFinset ∪ fs.toFinset) := by
    intro v hv
    by_contra hn
    have a1 : A v = 1 := by by_contra h; exact hn (hA h)
    have s1 : s v = 1 := by by_contra h; exact hn (hs h)
    have := hle v
    rw [a1, s1] at this
    exact hv (le_antisymm (by simpa using this) (hx1 v))
  rw [finprod_eq_prod_of_mulSupport_subset _ hA, finprod_eq_prod_of_mulSupport_subset _ hs, finprod_eq_prod_of_mulSupport_subset _ hx, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun v _ => le_trans zero_le_one (hx1 v)) fun v _ => hle v

variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}
theorem fin_a (hb : St_bas) (a : (Ad k)ˣ) : (Function.mulSupport fun v : Pl k => ‖pv v a.val‖).Finite := by
  have ev : ∀ᶠ v : Pl k in cofinite, ‖pv v a.val‖ = 1 := by
    filter_upwards [(hb k).ae a.val, (hb k).ae (a⁻¹).val] with v h1 h2
    have e : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    have := norm_nonneg (pv v a.val)
    nlinarith
  exact eventually_cofinite.1 ev
theorem fin_s (hc : St_cmp) (g : G k n) : (Function.mulSupport fun v : Pl k => localMatrixSize v (gv v g)).Finite := by
  have ev : ∀ᶠ v : Pl k in cofinite, localMatrixSize v (gv v g) = 1 := by
    filter_upwards [(hc k n).ae g] with v h
    have h' := ((hc k n).ko v _).1 h
    refine max_eq_left (max_le ?_ ?_) <;> rw [pi_norm_le_iff_of_nonneg zero_le_one] <;> intro p
    · exact (h' p.1 p.2).1
    · exact (h' p.1 p.2).2
  exact eventually_cofinite.1 ev
theorem mu_eq (i l : ℕ) (c1 γ : ℝ) : mu (fun m => (m : ℝ)) i l c1 γ = ((Finset.univ : Finset (Equiv.Perm (Fin l))).card * (((i + l : ℕ) : ℝ) * ((i + l : ℕ) : ℝ) * c1) ^ l) * γ ^ l := by
  unfold mu
  beta_reduce
  rw [mul_assoc (_ : ℝ) (_ ^ l) (γ ^ l), ← mul_pow]
  congr 2
  ring

end GeneralLinearForms.Proofs₂.CramerBound
