import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.BorelSection
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St

theorem countable_finitePlaces (F : Type) [Field F] [NumberField F] : Countable (RamanujanSelberg.Pl F) := by
  have : Countable (𝓞 F) := (Module.Free.chooseBasis ℤ (𝓞 F)).equivFun.toEquiv.injective.countable
  have : Countable (Ideal (𝓞 F)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F)))
      fun I => (IsNoetherian.noetherian I)
  exact Function.Injective.countable (f := fun v : RamanujanSelberg.Pl F => v.asIdeal) fun _ _ h => HeightOneSpectrum.ext h

variable {k : Fld} [NumberField k] [IsCMField k]

theorem configurationDatum_perm {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (t : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    configurationDatum Sg (π ∘ ⇑e) (t ∘ ⇑e) = configurationDatum Sg π t := by
  funext v j
  by_cases hv : v ∈ Sg
  · simp only [configurationDatum, hv, ↓reduceIte]
  · by_cases hj : j = 0
    · simp only [configurationDatum, hv, hj, ↓reduceIte, Function.comp_apply]
      exact congrArg _ (Equiv.sum_comp e (fun a => (π a).out.1.n))
    · simp only [configurationDatum, hv, hj, ↓reduceIte, Function.comp_apply]
      exact Equiv.sum_comp e (fun a => ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j)

theorem isUnramifiedConfiguration_perm {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) :
    IsUnramifiedConfiguration Sg (π ∘ ⇑e) ↔ IsUnramifiedConfiguration Sg π := by
  constructor
  · intro h v hv a
    have := h v hv (e.symm a)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this
  · intro h v hv a
    exact h v hv (e a)

theorem continuous_configurationDatum {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) : Continuous (configurationDatum Sg π) := by
  refine continuous_pi fun v => continuous_pi fun j => ?_
  by_cases hv : v ∈ Sg
  · simp only [configurationDatum, hv, ↓reduceIte]; exact continuous_const
  · by_cases hj : j = 0
    · simp only [configurationDatum, hv, hj, ↓reduceIte]; exact continuous_const
    · simp only [configurationDatum, hv, hj, ↓reduceIte]
      refine continuous_finset_sum _ fun a _ => Continuous.mul ?_ continuous_const
      refine Continuous.const_cpow ?_ (Or.inl ?_)
      · exact (((Complex.continuous_ofReal.comp (continuous_apply a)).mul continuous_const).mul continuous_const).neg
      · have : (0 : ℝ) < RamanujanSelberg.q v := lt_of_lt_of_le one_pos (q_one_le v)
        exact_mod_cast this.ne'

def configurationStabiliser {m : ℕ} (π : Fin m → Form k) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {e | π ∘ ⇑e = π}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ha, hb]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]

theorem mem_configurationStabiliser {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) : e ∈ configurationStabiliser π ↔ π ∘ ⇑e = π := Iff.rfl

def ConfigurationMultiplicityOneOff (Sg : Finset (RamanujanSelberg.Pl k)) : Prop := ∀ {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) (t : Fin m → ℝ)
  (t' : Fin m' → ℝ), IsUnramifiedConfiguration Sg π → IsUnramifiedConfiguration Sg π' → configurationDatum Sg π t = configurationDatum Sg π' t' → ∃ e : Fin m ≃ Fin m', π' ∘ e = π ∧ t' ∘ e = t

theorem fib_iff {Sg : Finset (RamanujanSelberg.Pl k)} (hF : ConfigurationMultiplicityOneOff Sg) {m : ℕ} (π : Fin m → Form k) (hπ : IsUnramifiedConfiguration Sg π)
    (t t' : Fin m → ℝ) : configurationDatum Sg π t = configurationDatum Sg π t' ↔ ∃ e ∈ configurationStabiliser π, t' = t ∘ ⇑e := by
  constructor
  · intro h
    obtain ⟨e, he1, he2⟩ := hF π π t t' hπ hπ h
    refine ⟨e.symm, ?_, ?_⟩
    · show π ∘ ⇑e.symm = π
      conv_lhs => rw [← he1]
      funext a; simp
    · funext a; rw [← he2]; simp
  · rintro ⟨e, he, rfl⟩
    have he' : π ∘ ⇑e = π := he
    have := configurationDatum_perm Sg π t e
    rw [he'] at this
    exact this.symm
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
