import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.PlaceExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter GeneralLinearForms.Proofs₂.DirichletNormCharacter

variable {k : Type} [Field k] [NumberField k]

theorem val_main (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (hs : St_sa) (M j : ℕ) (hM2 : 2 ≤ M) (hj : 0 < j) (S : Finset (Pl k))
    (hEx : ∀ v, v ∈ S ↔ (M : 𝓞 k) ∈ v.asIdeal) (χ : DirichletCharacter ℂ (M ^ (2 * j))) (he : χ.Even) (t : ℤ)
    (ht : ∀ y : ℤ, χ (1 + M ^ j * y) = exp (2 * Real.pi * I * (t * y / M ^ j)))
    (χ' : (Ad k)ˣ →* ℂ) (hχ : IsChar χ') (hS : ∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v)) (ε : ℝ) (M' : (Ad k)ˣ) (hε : 0 < ε)
    (hM' : IsModulus₂ Set.univ M') (hN : ∀ y : G k 1, Near Set.univ ε M' y → ph χ' y = 1) (N a : (Ad k)ˣ)
    (hN1 : ∀ v, pv v N.val = if v ∈ S then algebraMap k (v.adicCompletion k) ((M : k) ^ j) else 1)
    (ha : ∀ v, pv v a.val = if v ∈ S then algebraMap k (v.adicCompletion k) ((t : k) / (M : k) ^ (2 * j)) else 1)
    (y : (Ad k)ˣ) (hy : ∀ v, ‖pv v y.val‖ = 1 ∧ ‖pv v (y.val - 1)‖ ≤ ‖pv v N.val‖) :
    χ' y = psi (fn a.val * (y.val - 1)) := by
  set μ : 𝓞 k := (M : 𝓞 k) ^ j with hμ
  have hμk : (μ : k) = (M : k) ^ j := by simp [hμ]
  have hMk : (M : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμS : ∀ v ∈ S, ‖algebraMap k (v.adicCompletion k) ((M : k) ^ j)‖ < 1 := fun v hv => by
    rw [← hμk]; exact int_lt hb v μ (Ideal.pow_mem_of_mem _ ((hEx v).mp hv) j hj)
  have hμS' : ∀ v ∉ S, ‖algebraMap k (v.adicCompletion k) ((M : k) ^ j)‖ = 1 := fun v hv => by
    rw [← hμk]; exact int_one hb v μ fun h => hv ((hEx v).mpr (v.isPrime.mem_of_pow_mem j h))
  have hNn : ∀ v, ‖pv v N.val‖ = ‖algebraMap k (v.adicCompletion k) ((M : k) ^ j)‖ := fun v => by
    rw [hN1]; split_ifs with h
    · rfl
    · rw [norm_one, hμS' v h]
  have hNle : ∀ v, ‖pv v N.val‖ ≤ 1 := fun v => by rw [hNn, ← hμk]; exact int_le hb μ v
  have hm : M ^ (2 * j) ≠ 0 := pow_ne_zero _ (by omega)
  have hSm : ∀ v : Pl k, ((M ^ (2 * j) : ℕ) : 𝓞 k) ∈ v.asIdeal → v ∈ S := fun v h => by
    rw [Nat.cast_pow] at h; exact (hEx v).mpr (v.isPrime.mem_of_pow_mem _ h)
  obtain ⟨v₀, hv₀⟩ := ex_place (k := k) M hM2
  obtain ⟨ξ, hξ, hval⟩ := fin_val hb hc hs _ hm χ he S ⟨v₀, (hEx v₀).mpr hv₀⟩ hSm χ' hχ hS ε M' hε hM' hN (N * N)
    (fun v => by rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (hNle v) (norm_nonneg _) (hNle v))
    (fun v hv => by
      rw [Units.val_mul, map_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (by rw [hNn]; exact hμS v hv) (hNle v))
    y (fun v => (hy v).1)
  have hξ' : ∀ v, ‖algebraMap k (v.adicCompletion k) (ξ : k) - pv v y.val‖ ≤ ‖pv v N.val‖ * ‖pv v N.val‖ := fun v => by
    have := hξ v; rwa [Units.val_mul, map_mul, norm_mul] at this
  have hpos : ∀ v : Pl k, 0 < ‖algebraMap k (v.adicCompletion k) ((M : k) ^ j)‖ := fun v => by
    rw [norm_pos_iff, Ne, map_eq_zero]; exact pow_ne_zero _ hMk
  have hw : IsIntegralAdele₂ (algebraMap k (Ad k) (((ξ : k) - 1) / (M : k) ^ j)) := fun v => by
    rw [(hb.alg _).2.1, map_div₀, norm_div, div_le_one (hpos v), ← hNn, map_sub, map_one]
    have : algebraMap k (v.adicCompletion k) (ξ : k) - 1 =
        (algebraMap k (v.adicCompletion k) (ξ : k) - pv v y.val) + (pv v y.val - 1) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((hξ' v).trans (mul_le_of_le_one_left (norm_nonneg _) (hNle v))) ?_)
    have := (hy v).2; rwa [map_sub, map_one] at this
  obtain ⟨w, hw'⟩ := (hb.alg _).2.2.1 hw
  have hξw : ξ = 1 + ((M : ℤ) ^ j) • w := by
    apply FaithfulSMul.algebraMap_injective (𝓞 k) k
    have hw'' : algebraMap (𝓞 k) k w = (algebraMap (𝓞 k) k ξ - 1) / (M : k) ^ j := hw'
    rw [map_add, map_one, map_zsmul, hw'', zsmul_eq_mul]
    push_cast
    field_simp
    ring
  set η : k := (t : k) / (M : k) ^ (2 * j) * ((ξ : k) - 1) with hη
  have hη2 : η = (t : k) * (w : k) / (M : k) ^ j := by
    rw [hη, hw', two_mul, pow_add]; field_simp
  have htle : ∀ v : Pl k, ‖algebraMap k (v.adicCompletion k) (t : k)‖ ≤ 1 := fun v => by
    have := int_le hb (t : 𝓞 k) v; simpa using this
  have hfn : ∀ v, pv v (fn a.val) = pv v a.val := fun v => by rw [fn, map_sub, (hb.infiniteEmbeddingComponents _).2 v, sub_zero]
  have h0 : pinf (fn a.val * (y.val - 1)) = 0 := by rw [map_mul, fn, map_sub, (hb.infiniteEmbeddingComponents _).1, sub_self, zero_mul]
  have hI : IsIntegralAdele₂ (fn a.val * (y.val - 1) - algebraMap k _ η) := fun v => by
    rw [map_sub, map_mul, hfn, ha, (hb.alg η).2.1, map_sub, map_one]
    split_ifs with hvS
    · have e1 : algebraMap k (v.adicCompletion k) ((t : k) / (M : k) ^ (2 * j)) * (pv v y.val - 1) -
          algebraMap k (v.adicCompletion k) η = algebraMap k (v.adicCompletion k) ((t : k) / (M : k) ^ (2 * j)) *
            (pv v y.val - algebraMap k (v.adicCompletion k) (ξ : k)) := by
        rw [hη, map_mul, map_sub, map_one]; ring
      rw [e1, norm_mul, norm_sub_rev]
      refine (mul_le_mul_of_nonneg_left (hξ' v) (norm_nonneg _)).trans ?_
      rw [hNn, ← norm_mul, ← norm_mul, ← map_mul, ← map_mul]
      have e2 : (t : k) / (M : k) ^ (2 * j) * ((M : k) ^ j * (M : k) ^ j) = t := by
        rw [two_mul, pow_add]; field_simp
      rw [e2]; exact htle v
    · rw [one_mul, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have := (hy v).2; rw [map_sub, map_one] at this; exact this.trans (hNle v)
      · rw [norm_neg, hη2, map_div₀, norm_div, hμS' v hvS, div_one, map_mul, norm_mul]
        exact mul_le_one₀ (htle v) (norm_nonneg _) (int_le hb w v)
  have htr : Algebra.trace ℚ k η = (t : ℚ) / (M : ℚ) ^ j * ((Algebra.trace ℤ (𝓞 k) w : ℤ) : ℚ) := by
    have : η = ((t : ℚ) / (M : ℚ) ^ j) • (w : k) := by
      rw [hη2, Algebra.smul_def]; simp; ring
    rw [this, map_smul, smul_eq_mul, Algebra.coe_trace_int]
  rw [hval, hξw, chi_val M j χ t ht w, psi_val hb _ η h0 hI, htr, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
