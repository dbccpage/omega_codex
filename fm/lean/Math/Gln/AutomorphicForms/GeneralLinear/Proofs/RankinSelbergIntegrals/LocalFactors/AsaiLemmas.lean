import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.AsaiDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.AsaiLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {n : ℕ}

theorem whittaker_value_at_one (X : Dat k k') (η : (Ad k')ˣ →* ℂ) (S : Finset (Pl k)) (A : Sys k') (a : G k n → ℂ) (v : Pl k)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (g : G k n) (φ : AdelicBoundedContinuous k' n)
    (ha : ∀ ϖ (l : Fin n → ℤ), Unif v ϖ → a (dg 1 * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) =
      if 0 ≤ lastEntry l ∨ n < n then co X.c 0 φ (dg 1 * X.j le_rfl (finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * X.j le_rfl g) else 0) :
    a (dg 1 * g) = co X.c 0 φ (dg 1 * X.j le_rfl g) := by
  have := ha ϖ 0 hϖ
  rw [diagonalGL_zpow_zero, map_one, map_one, mul_one, mul_one, lastEntry_zero₂, if_pos (Or.inl le_rfl)] at this
  exact this

theorem assemble (hP : TwistsAndConjugates.UniformiserAndDetCompatibility) (hM : St_mat) (X : Dat k k') (η : (Ad k')ˣ →* ℂ) (χ : (Ad k)ˣ →* ℂ) (S : Finset (Pl k))
    (A : Sys k') (e : ℂ) (a : G k n → ℂ) (hW : Whi X le_rfl η S A 1 1 a) (v : Pl k) (hv : v ∉ S) (hχ : IsUnramifiedWithValueAt χ v e)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (c₀ : (Fin n → ℤ) → ℂ)
    (hc : ∀ g, gv v g ∈ KO v n → ∀ φ : AdelicBoundedContinuous k' n, In η (placesOver₉ k' (S : Set (Pl k))) A φ → ∀ l : Fin n → ℤ,
      co X.c 0 φ (dg 1 * X.j le_rfl (finitePlaceEmbedding v (dg fun j => ϖ ^ l j)) * X.j le_rfl g) = c₀ l * co X.c 0 φ (dg 1 * X.j le_rfl g))
    (g : G k n) (l : Fin n → ℤ) (hg : gv v g ∈ KO v n) :
    a (dg 1 * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) * χ (GeneralLinearGroup.det (dg 1 * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) =
      ((if 0 ≤ lastEntry l then c₀ l else 0) * e ^ ∑ j, l j) * (a (dg 1 * g) * χ (GeneralLinearGroup.det (dg 1 * g))) := by
  obtain ⟨φ, hφ, ha⟩ := hW v hv g hg
  rw [whittaker_value_at_one X η S A a v ϖ hϖ g φ ha, ha ϖ l hϖ, hc g hg φ hφ l]
  simp only [map_mul, character_det_diagonalGL_uniformizer_zpow hP hM v χ e hχ ϖ hϖ l, lt_irrefl, or_false]
  split_ifs <;> ring

theorem nonzero (X : Dat k k') (η : (Ad k')ˣ →* ℂ) (S : Finset (Pl k))
    (A : Sys k') (a : G k n → ℂ) (hW : Whi X le_rfl η S A 1 1 a) (v : Pl k) (hv : v ∉ S)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (h1 : a 1 ≠ 0) :
    ∃ φ : AdelicBoundedContinuous k' n, In η (placesOver₉ k' (S : Set (Pl k))) A φ ∧ co X.c 0 φ (dg 1 * 1) ≠ 0 := by
  obtain ⟨φ, hφ, ha⟩ := hW v hv 1 (by rw [map_one]; exact one_mem _)
  refine ⟨φ, hφ, ?_⟩
  have := whittaker_value_at_one X η S A a v ϖ hϖ 1 φ ha
  rw [map_one] at this
  rw [← this, diagonalGL_one_eq_one, one_mul]
  exact h1

theorem localComponent_extensionEmbedding_mem_integralGL (X : Dat k k') (E : ExtensionEmbeddingProperties X.toExt (le_refl n)) (v : Pl k) (w : Pl k') (h : w.under (𝓞 k) = v) (g : G k n)
    (hg : gv v g ∈ KO v n) : gv w (X.j le_rfl g) ∈ KO w n := by
  rw [E.fin w v h]
  exact E.ko w v h _ hg

end GeneralLinearForms.Proofs₂.AsaiLocalFactors
