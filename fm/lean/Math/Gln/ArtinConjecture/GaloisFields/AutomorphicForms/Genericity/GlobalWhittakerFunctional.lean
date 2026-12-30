import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.GlobalWhittakerFunctional
open ArtinGalois.GlobalWhittakerIntegral
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem whittakerCoeff_succ (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ) (m : ℕ) (hm : m + 1 < n) :
    PartialWhittakerIntegral Ψ φ (m + 1) = fun g => AdelicQuotientIntegral₂ K (fun x : {i : Fin n // i < cj n m hm} → RamanujanSelberg.Ad K =>
      PartialWhittakerIntegral Ψ φ m (columnUnipotent (cj n m hm) x * g) * chC Ψ (cj n m hm) x) := by
  funext g; simp only [PartialWhittakerIntegral, dif_pos hm]

theorem Wc_succ_of_not_lt (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ) (m : ℕ) (hm : ¬ m + 1 < n) :
    PartialWhittakerIntegral Ψ φ (m + 1) = PartialWhittakerIntegral Ψ φ m := by
  funext g; simp only [PartialWhittakerIntegral, dif_neg hm]

theorem whittakerCoeff_mul_right (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (φ : RamanujanSelberg.G K n → ℂ) (h : RamanujanSelberg.G K n) :
    ∀ m g, PartialWhittakerIntegral Ψ (fun x => φ (x * h)) m g = PartialWhittakerIntegral Ψ φ m (g * h)
  | 0, g => rfl
  | m + 1, g => by
    by_cases hm : m + 1 < n
    · rw [whittakerCoeff_succ _ _ _ hm, whittakerCoeff_succ _ _ _ hm]
      simp only [whittakerCoeff_mul_right Ψ φ h m, mul_assoc]
    · rw [Wc_succ_of_not_lt _ _ _ hm, Wc_succ_of_not_lt _ _ _ hm]
      exact whittakerCoeff_mul_right Ψ φ h m g

theorem continuous_colX (j : Fin n) : Continuous (strictUpperColumn (R := RamanujanSelberg.Ad K) j) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [strictUpperColumn, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_colM₂ (j : Fin n) : Continuous (columnUnipotent (R := RamanujanSelberg.Ad K) j) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_const.add (continuous_colX j)
  · exact continuous_const.sub (continuous_colX j)

theorem continuous_chC (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (hΨ : Continuous Ψ) (j : Fin n) : Continuous (chC Ψ j) := by
  unfold chC
  split_ifs
  · exact continuous_subtype_val.comp (hΨ.comp (continuous_apply _).neg)
  · exact continuous_const

theorem continuous_whittakerCoeff₂ (hI : AdelicQuotientIntegralBasics) (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (hΨ : Continuous Ψ) (φ : RamanujanSelberg.G K n → ℂ)
    (hφ : Continuous φ) : ∀ m, Continuous (PartialWhittakerIntegral Ψ φ m)
  | 0 => hφ
  | m + 1 => by
    have ih := continuous_whittakerCoeff₂ hI Ψ hΨ φ hφ m
    by_cases hm : m + 1 < n
    · rw [whittakerCoeff_succ _ _ _ hm]
      exact (hI K).1 _ (RamanujanSelberg.G K n) (fun x g => PartialWhittakerIntegral Ψ φ m (columnUnipotent (cj n m hm) x * g) * chC Ψ (cj n m hm) x)
        ((ih.comp (((continuous_colM₂ _).comp continuous_fst).mul continuous_snd)).mul ((continuous_chC Ψ hΨ _).comp continuous_fst))
    · rw [Wc_succ_of_not_lt _ _ _ hm]; exact ih

theorem whittakerCoeff_add₃ (hI : AdelicQuotientIntegralBasics) (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (hΨ : Continuous Ψ) (φ ψ : RamanujanSelberg.G K n → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) : ∀ m g, PartialWhittakerIntegral Ψ (fun x => φ x + ψ x) m g = PartialWhittakerIntegral Ψ φ m g + PartialWhittakerIntegral Ψ ψ m g
  | 0, g => rfl
  | m + 1, g => by
    by_cases hm : m + 1 < n
    · rw [whittakerCoeff_succ _ _ _ hm, whittakerCoeff_succ _ _ _ hm, whittakerCoeff_succ _ _ _ hm]
      simp only [whittakerCoeff_add₃ hI Ψ hΨ φ ψ hφ hψ m, add_mul]
      exact (hI K).2.1 _ _ _
        (((continuous_whittakerCoeff₂ hI Ψ hΨ φ hφ m).comp ((continuous_colM₂ _).mul continuous_const)).mul (continuous_chC Ψ hΨ _))
        (((continuous_whittakerCoeff₂ hI Ψ hΨ ψ hψ m).comp ((continuous_colM₂ _).mul continuous_const)).mul (continuous_chC Ψ hΨ _))
    · rw [Wc_succ_of_not_lt _ _ _ hm, Wc_succ_of_not_lt _ _ _ hm, Wc_succ_of_not_lt _ _ _ hm]
      exact whittakerCoeff_add₃ hI Ψ hΨ φ ψ hφ hψ m g

theorem whittakerCoeff_smul₅ (Ψ : AddChar (RamanujanSelberg.Ad K) Circle) (c : ℂ) (φ : RamanujanSelberg.G K n → ℂ) :
    ∀ m g, PartialWhittakerIntegral Ψ (fun x => c * φ x) m g = c * PartialWhittakerIntegral Ψ φ m g
  | 0, g => rfl
  | m + 1, g => by
    by_cases hm : m + 1 < n
    · rw [whittakerCoeff_succ _ _ _ hm, whittakerCoeff_succ _ _ _ hm]
      simp only [whittakerCoeff_smul₅ Ψ c φ m, mul_assoc]
      exact integral_const_mul _ _
    · rw [Wc_succ_of_not_lt _ _ _ hm, Wc_succ_of_not_lt _ _ _ hm]
      exact whittakerCoeff_smul₅ Ψ c φ m g

theorem glob_of (h1 : NonDeg) (h2 : AdelicFourierUniqueness₂) (hB : Basics) (h4 : EqOf) (h5 : WhittakerNeZeroOfFourierUniqueness) : ArtinGalois.F3G.ShalikaGlobalWhittakerNonzero := by
  intro K _ _ n Ψ hG hne
  have nd := h1 K Ψ hG hne
  have hE := h4 hB K Ψ hG n
  have hN := h5 hB h2 K Ψ hG nd n
  have hI := hB.2.2.1
  let V : Submodule ℂ (RamanujanSelberg.G K n → ℂ) :=
    { carrier := {φ | Continuous φ}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := continuous_const
      smul_mem' := fun c _ h => h.const_smul c }
  let ℓ : V →ₗ[ℂ] ℂ :=
    { toFun := fun φ => PartialWhittakerIntegral Ψ φ.1 (n - 1) 1
      map_add' := fun a b => whittakerCoeff_add₃ hI Ψ hG.1 a.1 b.1 a.2 b.2 (n - 1) 1
      map_smul' := fun c a => whittakerCoeff_smul₅ Ψ c a.1 (n - 1) 1 }
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend ℓ
  have key : ∀ φ : RamanujanSelberg.G K n → ℂ, Continuous φ → Λ φ = PartialWhittakerIntegral Ψ φ (n - 1) 1 := fun φ hφ =>
    LinearMap.congr_fun hΛ ⟨φ, hφ⟩
  refine ⟨Λ, fun φ hc hi u hu => ?_, fun φ hφ => ?_⟩
  · have c1 : Continuous fun x => φ (x * u) := hc.comp (continuous_id.mul continuous_const)
    rw [key _ c1, key φ hc, whittakerCoeff_mul_right, one_mul, ← (hE φ hc hi).2 u hu 1, mul_one]
  · obtain ⟨g, hg⟩ := hN φ hφ
    refine ⟨g, ?_⟩
    have c1 : Continuous fun x => φ (x * g) := hφ.cont.comp (continuous_id.mul continuous_const)
    rw [key _ c1, whittakerCoeff_mul_right, one_mul]
    exact hg
end ArtinGaloisProofs.GlobalWhittakerFunctional

theorem ArtinGalois.GlobalWhittakerIntegral.globalWhittakerOfFourier_holds : ArtinGalois.GlobalWhittakerIntegral.GlobalWhittakerOfFourier := by
  unfold ArtinGalois.GlobalWhittakerIntegral.GlobalWhittakerOfFourier
  exact ArtinGaloisProofs.GlobalWhittakerFunctional.glob_of
