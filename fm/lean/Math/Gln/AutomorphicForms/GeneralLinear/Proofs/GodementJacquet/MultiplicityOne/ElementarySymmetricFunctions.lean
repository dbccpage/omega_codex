import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalityRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem unif_exists (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem q_pos (v : Pl k) : 0 < q v := by
  unfold q
  exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem multiset_eq_of_esymm_eq₁₂ (a b : Multiset ℂ) (hc : Multiset.card a = Multiset.card b)
    (h : ∀ i ≤ Multiset.card a, a.esymm i = b.esymm i) : a = b := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C a, ← Polynomial.roots_multiset_prod_X_sub_C b]
  congr 1
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

theorem hecke_conj₂ (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (F : G k n → ℂ) (g : G k n) :
    hecke v t (fun x => conj (F x)) g = conj (hecke v t F g) := by
  have e : ∀ z : ℂ, conj z = (starAddEquiv : ℂ ≃+ ℂ) z := fun _ => rfl
  unfold hecke
  simp only [e, AddEquivClass.map_finsum]

variable [AdeleTopologyProperties k]

theorem int_sq [IsFiniteMeasure (mu0 k n)] {F : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) :
    Integrable (fun g => ‖F g‖ ^ 2) (mu0 k n) := by
  obtain ⟨h1, ⟨B, hB⟩, -, -⟩ := h
  refine Integrable.of_bound (h1.norm.pow 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB g) 2

theorem ip_eq_zero_of_ip_self_eq_zero [IsFiniteMeasure (mu0 k n)] (φ : G k n → ℂ) {ψ : G k n → ℂ} (hψ : IsBoundedAutomorphicScalarFixed ψ) (h : ip ψ ψ = 0) :
    ip φ ψ = 0 := by
  have h1 : ∫ g, ‖ψ g‖ ^ 2 ∂mu0 k n = 0 := by
    have e : ip ψ ψ = ((∫ g, ‖ψ g‖ ^ 2 ∂mu0 k n : ℝ) : ℂ) := by
      rw [ip, ← integral_complex_ofReal]
      congr 1; funext g; rw [Complex.mul_conj']; push_cast; rfl
    exact_mod_cast e ▸ h
  have h2 := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg ‖ψ g‖) (int_sq hψ)).mp h1
  rw [ip]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h2] with g hg
  have : ψ g = 0 := by simpa using hg
  simp [this]

end GeneralLinearForms.GodementJacquet.OrthogonalityRelation
