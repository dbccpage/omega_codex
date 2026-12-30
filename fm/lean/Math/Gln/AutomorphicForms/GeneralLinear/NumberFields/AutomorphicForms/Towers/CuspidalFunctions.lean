import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open MeasureTheory AutomorphicGLn.Statement FormsAsCovers.Close.Spectrum

noncomputable section
namespace GeneralLinearForms.Link.R
namespace CuspP
variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n : ℕ}

theorem global_mem_adelicGlobal (γ : GL (Fin n) k) : toG (RamanujanBound.Cusp.global γ) ∈ Adelic.global k n :=
  ⟨γ, Units.ext (Matrix.ext fun i j => by
    rw [toG_apply]
    exact (adeles_algebraMap _).symm)⟩

theorem exists_unipotent {r : ℕ} {u : Adelic.G k n} (hu : u ∈ Adelic.radical k n r) : ∃ y, toG (RamanujanBound.Statement.unipotent r y) = u := by
  refine ⟨fun i j => (adeles k).symm (u i j), Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [toG_apply, RamanujanBound.Cusp.unipotent_apply]
  by_cases h : i.1 < r ∧ r ≤ j.1
  · have e : i ≠ j := by
      rintro rfl
      omega
    simp [h, e]
  · rw [hu i j h]
    by_cases e : i = j <;> simp [h, e]

theorem constant_term {φ : Adelic.G k n → ℂ} (hφ : Adelic.IsCuspidal φ) {r : ℕ} (hr : r ∈ Set.Ioo 0 n) (g : RamanujanBound.Cusp.GA n k) :
    ∫ x, φ (toG (RamanujanBound.Statement.unipotent r x * g)) ∂ RamanujanBound.Cusp.box n k = 0 := by
  have hq := (AutomorphicGLn.Family.unimodular_radical k n r).1.isQuot_global
  have h0 := hφ.cuspidal r hr
  generalize Adelic.quot _ (Adelic.radical k n r) = μ at hq h0
  obtain ⟨C, -, hC, h⟩ := AutomorphicGLn.Family.exists_compact_Rad (k := k) (n := n) r
  have : IsFiniteMeasure μ := ⟨hq.measure_lt_top hC fun u _ hu => h u hu⟩
  have pos : 0 < μ .univ := hq.measure_pos isOpen_univ (fun _ _ _ => rfl) ⟨1, trivial, fun _ _ _ => rfl⟩
  obtain ⟨A, hA⟩ := hφ.bounded []
  have cont : Continuous fun p : Adelic.G k n × (Fin n → Fin n → GaussianFoundations.Ideles.Adele k) => φ (p.1 * toG (RamanujanBound.Statement.unipotent r p.2 * g)) :=
    (hφ.continuous []).comp (continuous_fst.mul (continuous_toG.comp ((RamanujanBound.Cusp.continuous_unipotent.comp continuous_snd).mul continuous_const)))
  have int : Integrable (Function.uncurry fun u x => φ (u * toG (RamanujanBound.Statement.unipotent r x * g))) (μ.prod (RamanujanBound.Cusp.box n k)) :=
    .of_bound cont.aestronglyMeasurable A (.of_forall fun _ => hA _)
  have swap := integral_integral_swap int
  simp only [h0, integral_zero] at swap
  have inner : ∀ᵐ u ∂μ, ∫ x, φ (u * toG (RamanujanBound.Statement.unipotent r x * g)) ∂ RamanujanBound.Cusp.box n k =
      ∫ x, φ (toG (RamanujanBound.Statement.unipotent r x * g)) ∂ RamanujanBound.Cusp.box n k := by
    filter_upwards [hq.ae_mem] with u hu
    obtain ⟨y, rfl⟩ := exists_unipotent hu
    rw [← Grand.Edge.integral_box_add (f := fun x => φ (toG (RamanujanBound.Statement.unipotent r x * g))) (fun a x => ?_) y]
    · simp only [add_comm _ y, RamanujanBound.Cusp.unipotent_add, map_mul, mul_assoc]
    · rw [RamanujanBound.Cusp.unipotent_add, ← Grand.Edge.global_unipotent, mul_assoc, map_mul, hφ.automorphic _ (global_mem_adelicGlobal _)]
  rw [integral_congr_ae inner, integral_const, smul_eq_zero] at swap
  exact swap.resolve_left (ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)).ne'

end CuspP

theorem s_cusp : St_cusp := by
  intro k _ _ _ n φ hφ h0
  have cont : Continuous fun g : RamanujanBound.Cusp.GA n k => φ (toG g) := (hφ.continuous []).comp continuous_toG
  have left (γ : GL (Fin n) k) (g : RamanujanBound.Cusp.GA n k) : φ (toG (RamanujanBound.Cusp.global γ * g)) = φ (toG g) := by
    rw [map_mul, hφ.automorphic _ (CuspP.global_mem_adelicGlobal γ)]
  refine ⟨fun h => h0 (funext fun g => ?_), cont, (hφ.bounded []).imp fun A hA g => hA _, left,
    (RamanujanBound.Cusp.isCuspidal_iff cont left).2 fun r h h' g => CuspP.constant_term hφ ⟨h, h'⟩ g⟩
  simpa [toG_ofG] using congrFun h (ofG g)

end GeneralLinearForms.Link.R
