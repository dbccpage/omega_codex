import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiLocalElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem cont_det {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (m : ℕ) :
    Continuous (GeneralLinearGroup.det : GL (Fin m) B → Bˣ) := by
  have h1 : Continuous fun g : GL (Fin m) B => ((GeneralLinearGroup.det g : Bˣ) : B) := by
    simpa using (Units.continuous_val (M := Matrix (Fin m) (Fin m) B)).matrix_det
  have h2 : Continuous fun g : GL (Fin m) B => (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B) := by
    have : (fun g : GL (Fin m) B => (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B)) =
        fun g => ((g⁻¹ : GL (Fin m) B) : Matrix (Fin m) (Fin m) B).det := by
      funext g; rw [← map_inv]; simp
    rw [this]; exact (Units.continuous_coe_inv (M := Matrix (Fin m) (Fin m) B)).matrix_det
  exact Units.continuous_iff.mpr ⟨h1, h2⟩

theorem map_blockScalar₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (i : ℕ) (z : Aˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal i z : GL (Fin n) A) = blockScalarDiagonal i (Units.map f.toMonoidHom z) := by
  apply Units.ext; ext a b
  by_cases h : a = b
  · subst h; by_cases hi : a.val < i <;> simp [blockScalarDiagonal, hi]
  · simp [blockScalarDiagonal, h]

theorem det_dia_self_eq_pow {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal n z : GL (Fin n) A) = z ^ n := by
  apply Units.ext; simp [blockScalarDiagonal, det_diagonal]

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

def AsaiIntegrand (X : Ext k k') (φ : G k' n → ℂ) (χ : (Ad k)ˣ →* ℂ) (B : G k' n) : G k n → ℂ :=
  fun x => φ (X.j le_rfl x * B) * χ (GeneralLinearGroup.det x)

theorem FB_InvQ_norm_le_and_central_equivariance (hM : St_mat) (X : Ext k k') (hE : ExtensionEmbeddingProperties X (le_refl n)) (φ : AdelicBoundedContinuous k' n) (χ : (Ad k)ˣ →* ℂ) (u : ℝ)
    (hφ : IsInvariantRationalUnipotentFromRow n φ) (hχ : IsChar χ)
    (hz : ∀ y g, φ (blockScalarDiagonal n (X.ιu (zr k y)) * g) * χ (zr k y ^ n) = exp (-(n * u * y) * I) * φ g) (B : G k' n) :
    Continuous (AsaiIntegrand X φ χ B) ∧ IsInvariantRationalUnipotentFromRow n (AsaiIntegrand X φ χ B) ∧ (∀ g, ‖AsaiIntegrand X φ χ B g‖ ≤ ‖φ‖) ∧
      ∀ x g, AsaiIntegrand X φ χ B (blockScalarDiagonal n (zr k x) * g) = exp (-(n * u * x) * I) * AsaiIntegrand X φ χ B g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (φ.continuous.comp (hE.cont.mul continuous_const)).mul (hχ.cont.comp (cont_det n))
  · intro γ g _
    simp only [AsaiIntegrand, map_mul]
    rw [hE.rat, mul_assoc, hφ _ _ (((hM k' n).z0 _).2.2.2.2.1)]
    have hd : GeneralLinearGroup.det (rat γ : G k n) =
        Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
      unfold rat; exact GeneralLinearGroup.map_det _ _
    rw [hd, hχ.triv, one_mul]
  · intro g
    simp only [AsaiIntegrand, norm_mul, hχ.abs, mul_one]
    exact φ.norm_coe_le_norm _
  · intro x g
    simp only [AsaiIntegrand, map_mul]
    have hj : X.j (le_refl n) (blockScalarDiagonal n (zr k x) : G k n) = (blockScalarDiagonal n (X.ιu (zr k x)) : G k' n) := by
      show RankinSelbergDefinitions.up le_rfl (GeneralLinearGroup.map X.ι (blockScalarDiagonal n (zr k x) : G k n)) = _
      rw [(hM _ n).reductionTheoryField1.1, map_blockScalar₂]; rfl
    rw [hj, det_dia_self_eq_pow, mul_assoc (blockScalarDiagonal n _), ← mul_assoc, hz x (X.j le_rfl g * B), mul_assoc]
end

end GeneralLinearForms.Proofs₂.AsaiPeriod
