import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.BlockPositions
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerNonvanishing
open ArtinGalois.GlobalWhittakerIntegral

section ctm
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ)

theorem ct (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (hB : Basics) (hφ : RamanujanSelberg.IsCuspForm φ) : ∀ m k, k = n - 1 - m → ∀ i, 0 < i → i ≤ k →
    ∀ g, AdelicQuotientIntegral₂ K (fun w : E n i k → RamanujanSelberg.Ad K => PartialWhittakerIntegral Ψ φ m (uE w * g)) = 0 := by
  obtain ⟨hS, hL, hI, hC⟩ := hB
  intro m
  induction m with
  | zero => intro k hk i hi hik g; subst hk; exact ct0 hI hC φ hφ i hi hik g
  | succ m ih =>
    intro k hk i hi hik g
    by_cases hm : m + 1 < n
    · have hj : (cj n m hm).val = n - 1 - m := rfl
      set j := cj n m hm with hjdef
      have hij : i < j.val := by omega
      obtain rfl : k = j.val - 1 := by omega
      have e0 : (fun x : E n i (j.val - 1) → RamanujanSelberg.Ad K => PartialWhittakerIntegral Ψ φ (m + 1) (uE x * g)) =
          fun x => AdelicQuotientIntegral₂ K (fun y => PartialWhittakerIntegral Ψ φ m (columnUnipotent j y * (uE x * g)) * chC Ψ j y) :=
        funext fun x => partialWhittaker_succ Ψ φ m hm _
      rw [e0]
      have hW := continuous_partialWhittaker Ψ φ hΨ hφ.cont hI m
      let f : (E n i (j.val - 1) ⊕ {a : Fin n // a < j} → RamanujanSelberg.Ad K) → ℂ := fun z =>
        PartialWhittakerIntegral Ψ φ m (columnUnipotent j (fun a => z (.inr a)) * (uE (fun p => z (.inl p)) * g)) * chC Ψ j (fun a => z (.inr a))
      have hf : Continuous f :=
        (hW.comp (((continuous_columnUnipotent₂ j).comp (continuous_pi fun a => continuous_apply (Sum.inr a))).mul
          ((continuous_blockUnipotent.comp (continuous_pi fun p => continuous_apply (Sum.inl p))).mul continuous_const))).mul
          ((continuous_columnCharacter Ψ hΨ j).comp (continuous_pi fun a => (continuous_apply (Sum.inr a) :
            Continuous fun z : E n i (j.val - 1) ⊕ {a : Fin n // a < j} → RamanujanSelberg.Ad K => z (Sum.inr a))))
      have F1 := (hI K).2.2.1 _ _ _ (Equiv.refl _) f hf
      have F2 := (hI K).2.2.1 _ _ _ (eq2 j hij) f hf
      rw [show (fun x : E n i (j.val - 1) → RamanujanSelberg.Ad K => AdelicQuotientIntegral₂ K fun y => PartialWhittakerIntegral Ψ φ m (columnUnipotent j y * (uE x * g)) * chC Ψ j y) =
        fun x => AdelicQuotientIntegral₂ K fun y => f (fun t => Sum.elim x y (Equiv.refl _ t)) from rfl, ← F1, F2]
      have hinv := partialWhittaker_rational_mul Ψ φ hΨ hφ.cont hφ.inv hL hI m
      have inner : ∀ y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K,
          AdelicQuotientIntegral₂ K (fun w => f (fun t => Sum.elim y w (eq2 j hij t))) = 0 := by
        intro y
        have hfw : (fun w => f (fun t => Sum.elim y w (eq2 j hij t))) =
            fun w => PartialWhittakerIntegral Ψ φ m (uE (w + sh j w y) * (columnUnipotent j (ye j y) * g)) * chC Ψ j (ye j y) := by
          funext w
          show PartialWhittakerIntegral Ψ φ m (columnUnipotent j (fun a => Sum.elim y w (eq2 j hij (Sum.inr a))) *
              (uE (fun p => Sum.elim y w (eq2 j hij (Sum.inl p))) * g)) *
              chC Ψ j (fun a => Sum.elim y w (eq2 j hij (Sum.inr a))) = _
          rw [eq2_inl, eq2_inr, ← mul_assoc, step_id j hij, mul_assoc, columnCharacter_modified_eq j hij]
        rw [hfw]
        letI := columnRowLexOrder (n := n) i j.val
        have hsh := hS K (E n i j.val) (fun w => PartialWhittakerIntegral Ψ φ m (uE w * (columnUnipotent j (ye j y) * g)) * chC Ψ j (ye j y))
          (fun p w => sh j w y p) (hW.comp (continuous_blockUnipotent.mul continuous_const) |>.mul continuous_const)
          (periodic_blockUnipotent_mul (W := PartialWhittakerIntegral Ψ φ m) (le_of_lt hij) (fun γ hγ h => hinv γ (by rw [← hj]; exact hγ) h) _ _)
          (fun p => cont_sh j y p) (fun p w w' h => dep_sh j y p w w' (fun q hq => h q hq))
        refine hsh.trans ?_
        rw [Iq_mul_const_eq, ih j.val hj.symm i hi (le_of_lt hij), zero_mul]
      rw [show (fun y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K =>
          AdelicQuotientIntegral₂ K (fun w => f (fun t => Sum.elim y w (eq2 j hij t)))) = fun _ => 0 from funext inner]
      exact Iq_const_zero _
    · exfalso; omega

end ctm
end ArtinGaloisProofs.WhittakerNonvanishing
