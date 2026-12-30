import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem cont_entry (n : ℕ) (p : Fin n × Fin n) : Continuous fun g : GL (Fin n) ℝ => g.val p.1 p.2 :=
  Units.continuous_val.matrix_elem p.1 p.2

def ent (n : ℕ) (p : Fin n × Fin n) : C(GL (Fin n) ℝ, ℝ) := ⟨fun g => g.val p.1 p.2, cont_entry n p⟩

def EntryPolynomialSubalgebra (n : ℕ) : Subalgebra ℝ C(GL (Fin n) ℝ, ℝ) := (MvPolynomial.aeval (ent n)).range

theorem aeval_apply (n : ℕ) (P : MvPolynomial (Fin n × Fin n) ℝ) (g : GL (Fin n) ℝ) :
    (MvPolynomial.aeval (ent n) P : C(GL (Fin n) ℝ, ℝ)) g = MvPolynomial.eval (fun p => g.val p.1 p.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, ent]

theorem sep (n : ℕ) : (EntryPolynomialSubalgebra n).SeparatesPoints := by
  intro x y hxy
  have hv : x.val ≠ y.val := fun h => hxy (Units.ext h)
  obtain ⟨a, b, hab⟩ : ∃ a b, x.val a b ≠ y.val a b := by
    by_contra hc
    push Not at hc
    exact hv (Matrix.ext hc)
  refine ⟨_, ⟨ent n (a, b), ⟨MvPolynomial.X (a, b), by simp⟩, rfl⟩, ?_⟩
  simpa [ent] using hab

theorem evalMatrix_map_ofRealHom (n : ℕ) (P : MvPolynomial (Fin n × Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    evM (MvPolynomial.map Complex.ofRealHom P) x = ((MvPolynomial.eval (fun p => x p.1 p.2) P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evM]
  | add p q hp hq => simp only [map_add, evM] at *; rw [hp, hq]; push_cast; ring
  | mul_X p i hp => simp only [map_mul, evM, MvPolynomial.map_X, MvPolynomial.eval_X] at *; rw [hp]; push_cast; ring

theorem stoneWeierstrass_entryPolynomials (n : ℕ) (u : GL (Fin n) ℝ → ℂ) (hu : Continuous u) (K : Set (GL (Fin n) ℝ)) (hK : IsCompact K)
    (δ : ℝ) (hδ : 0 < δ) : ∃ P : Pol n, ∀ o ∈ K, ‖u o - evM P o.val‖ < δ := by
  obtain ⟨g1, ⟨P1, rfl⟩, h1⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (sep n) ⟨fun g => (u g).re, Complex.continuous_re.comp hu⟩ hK (half_pos hδ)
  obtain ⟨g2, ⟨P2, rfl⟩, h2⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (sep n) ⟨fun g => (u g).im, Complex.continuous_im.comp hu⟩ hK (half_pos hδ)
  refine ⟨MvPolynomial.map Complex.ofRealHom P1 + MvPolynomial.C I * MvPolynomial.map Complex.ofRealHom P2,
    fun o ho => ?_⟩
  have e1 := h1 o ho
  have e2 := h2 o ho
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply, ContinuousMap.coe_mk] at e1 e2
  have hev : evM (MvPolynomial.map Complex.ofRealHom P1 + MvPolynomial.C I * MvPolynomial.map Complex.ofRealHom P2) o.val =
      ((MvPolynomial.eval (fun p => o.val p.1 p.2) P1 : ℝ) : ℂ) + I * ((MvPolynomial.eval (fun p => o.val p.1 p.2) P2 : ℝ) : ℂ) := by
    rw [← evalMatrix_map_ofRealHom, ← evalMatrix_map_ofRealHom]; simp [evM]
  rw [hev]
  set a := MvPolynomial.eval (fun p => o.val p.1 p.2) P1
  set b := MvPolynomial.eval (fun p => o.val p.1 p.2) P2
  have hz : u o - ((a : ℂ) + I * b) = (((u o).re - a : ℝ) : ℂ) + I * (((u o).im - b : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hz]
  calc ‖(((u o).re - a : ℝ) : ℂ) + I * (((u o).im - b : ℝ) : ℂ)‖
      ≤ ‖(((u o).re - a : ℝ) : ℂ)‖ + ‖I * (((u o).im - b : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |(u o).re - a| + |(u o).im - b| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ < δ / 2 + δ / 2 := by
        apply add_lt_add
        · rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using e1
        · rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using e2
    _ = δ := by ring

end GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
