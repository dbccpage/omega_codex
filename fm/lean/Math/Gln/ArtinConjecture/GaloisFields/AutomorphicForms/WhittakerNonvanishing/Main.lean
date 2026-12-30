import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.ColumnMatrices
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerNonvanishing
open ArtinGalois.GlobalWhittakerIntegral

section step
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ)

theorem four_step (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (hnd : ∀ x : RamanujanSelberg.Ad K, (∀ y, Ψ (y * x) = 1) → x = 0) (hB : Basics)
    (hF : AdelicFourierUniqueness₂) (hφ : RamanujanSelberg.IsCuspForm φ) (m : ℕ) (hm : m + 1 < n) (h0 : ∀ h, PartialWhittakerIntegral Ψ φ (m + 1) h = 0)
    (g : RamanujanSelberg.G K n) : PartialWhittakerIntegral Ψ φ m g = 0 := by
  have hB' := hB
  obtain ⟨hS, hL, hI, hC⟩ := hB'
  have hj : (cj n m hm).val = n - 1 - m := rfl
  set j := cj n m hm with hjdef
  have hj0 : 0 < j.val := by omega
  have hW := continuous_partialWhittaker Ψ φ hΨ hφ.cont hI m
  have hinv := partialWhittaker_rational_mul Ψ φ hΨ hφ.cont hφ.inv hL hI m
  have hinvj : ∀ γ : GL (Fin n) K, R j.val γ → ∀ h,
      PartialWhittakerIntegral Ψ φ m (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h) = PartialWhittakerIntegral Ψ φ m h :=
    fun γ hγ h => hinv γ (by rw [← hj]; exact hγ) h
  let f : ({a : Fin n // a < j} → RamanujanSelberg.Ad K) → ℂ := fun x => PartialWhittakerIntegral Ψ φ m (columnUnipotent j x * g)
  have hfc : Continuous f := hW.comp ((continuous_columnUnipotent₂ j).mul continuous_const)
  have hfp : Per f := by
    intro q x
    simp only [f]
    rw [columnUnipotent_add₂, ← map_columnUnipotent (algebraMap K (RamanujanSelberg.Ad K)) j q, mul_assoc, hinvj _ (colM_R j q)]
  have hf0 := hF K Ψ hΨ hnd _ f hfc hfp (by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have e1 : (fun x : {a : Fin n // a < j} → RamanujanSelberg.Ad K =>
          f x * (Ψ (-∑ i, algebraMap K (RamanujanSelberg.Ad K) ((0 : {a : Fin n // a < j} → K) i) * x i) : ℂ)) = f := by
        funext x; simp
      rw [e1, Iq_comp_equiv hI (eCol j) f hfc]
      simp only [f, columnUnipotent_eq_blockUnipotent]
      exact ct Ψ φ hΨ hB hφ m j.val hj.symm j.val hj0 le_rfl g
    · let r : {a : Fin n // a < j} := ⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩
      obtain ⟨M, hMd, hMr⟩ := exM (K := K) r (fun a => by
        show a.1.val ≤ j.val - 1; have := a.2; rw [Fin.lt_def] at this; omega) ξ hξ
      obtain ⟨γ, hγR, hγM⟩ := exγ j M hMd
      let F : ({a : Fin n // a < j} → RamanujanSelberg.Ad K) → ℂ := fun y =>
        PartialWhittakerIntegral Ψ φ m (columnUnipotent j y * (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g)) * chC Ψ j y
      have hFc : Continuous F := (hW.comp ((continuous_columnUnipotent₂ j).mul continuous_const)).mul (continuous_columnCharacter Ψ hΨ j)
      have hlin := hL K _ M hMd F hFc (per_col Ψ hΨ _ j hinvj _)
      have e2' : (fun x : {a : Fin n // a < j} → RamanujanSelberg.Ad K =>
          f x * (Ψ (-∑ i, algebraMap K (RamanujanSelberg.Ad K) (ξ i) * x i) : ℂ)) =
          fun x => F (fun a => ∑ b, algebraMap K (RamanujanSelberg.Ad K) (M a b) * x b) := by
        funext x
        simp only [F, f]
        have ecol : (fun a : {a : Fin n // a < j} => ∑ b, algebraMap K (RamanujanSelberg.Ad K) (M a b) * x b) =
            fun a : {a : Fin n // a < j} => ∑ b : {a : Fin n // a < j}, algebraMap K (RamanujanSelberg.Ad K) (γ.val a b) * x b := by
          funext a; simp only [hγM]
        rw [ecol, ← mul_assoc, key_comm (algebraMap K (RamanujanSelberg.Ad K)) j γ hγR x, mul_assoc, hinvj γ hγR]
        congr 1
        rw [← ecol]
        unfold chC
        rw [dif_pos hj0]
        rw [show (∑ i, algebraMap K (RamanujanSelberg.Ad K) (ξ i) * x i) = ∑ b, algebraMap K (RamanujanSelberg.Ad K) (M r b) * x b from
          Finset.sum_congr rfl fun b _ => by rw [hMr b]]
      rw [e2', hlin, ← partialWhittaker_succ Ψ φ m hm]
      exact h0 _)
  have := congrFun hf0 0
  simpa [f, columnUnipotent_zero₄] using this

end step
end ArtinGaloisProofs.WhittakerNonvanishing

theorem ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds : ArtinGalois.GlobalWhittakerIntegral.WhittakerNeZeroOfFourierUniqueness := by
  unfold ArtinGalois.GlobalWhittakerIntegral.WhittakerNeZeroOfFourierUniqueness ArtinGalois.GlobalWhittakerIntegral.WhittakerCoefficientNeZero
  intro hB hF K _ _ Ψ hΨ hnd n φ hφ
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  have key : ∀ t, t ≤ n - 1 → ∀ g, ArtinGalois.GlobalWhittakerIntegral.PartialWhittakerIntegral Ψ φ (n - 1 - t) g = 0 := by
    intro t
    induction t with
    | zero => intro _ g; simpa using hcon g
    | succ t ih =>
      intro ht g
      have hm : n - 1 - (t + 1) + 1 < n := by omega
      have e : n - 1 - (t + 1) + 1 = n - 1 - t := by omega
      exact ArtinGaloisProofs.WhittakerNonvanishing.four_step Ψ φ hΨ hnd hB hF hφ (n - 1 - (t + 1)) hm
        (fun h => by rw [e]; exact ih (by omega) h) g
  have h0 : φ = 0 := funext fun g => by
    have := key (n - 1) le_rfl g
    rw [Nat.sub_self] at this
    exact this
  exact hφ.ne h0
