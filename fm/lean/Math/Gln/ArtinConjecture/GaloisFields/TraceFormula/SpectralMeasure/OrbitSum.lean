import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.ConfigurationMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k]

theorem isUnramifiedConfiguration_rep {Sg : Finset (RamanujanSelberg.Pl k)} {m : ℕ} (π : Fin m → Form k) (hπ : IsUnramifiedConfiguration Sg π) : IsUnramifiedConfiguration Sg (rep π) := by
  have h := hπ
  rw [eq_rep_comp_eP π] at h
  exact (isUnramifiedConfiguration_perm Sg _ _).1 h

theorem range_rep (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) :
    Set.range (configurationDatum Sg π) = Set.range (configurationDatum Sg (rep π)) := by
  ext y; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t ∘ ⇑(eP π)⁻¹, ?_⟩
    calc configurationDatum Sg (rep π) (t ∘ ⇑(eP π)⁻¹) = configurationDatum Sg (rep π ∘ ⇑(eP π)) ((t ∘ ⇑(eP π)⁻¹) ∘ ⇑(eP π)) :=
          (configurationDatum_perm Sg _ _ _).symm
      _ = configurationDatum Sg π t := by
          rw [← eq_rep_comp_eP π]; congr 1; funext a; simp
  · rintro ⟨t, rfl⟩
    refine ⟨t ∘ ⇑(eP π), ?_⟩
    calc configurationDatum Sg π (t ∘ ⇑(eP π)) = configurationDatum Sg (rep π ∘ ⇑(eP π)) (t ∘ ⇑(eP π)) := by rw [← eq_rep_comp_eP π]
      _ = _ := configurationDatum_perm Sg _ _ _

variable {Sg : Finset (RamanujanSelberg.Pl k)} {ν : Measure (ArtinGalois.Pair.Dat k)}
  {s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ}

theorem configurationDatum_section (hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y)
    {m : ℕ} (π : Fin m → Form k) (hπ : IsUnramifiedConfiguration Sg π) (g : Equiv.Perm (Fin m)) (hg : g ∈ ConfigurationStabiliserFinset (rep π))
    (y : ArtinGalois.Pair.Dat k) (hy : y ∈ Set.range (configurationDatum Sg (rep π))) : configurationDatum Sg π ((s (rep π) y ∘ ⇑g) ∘ ⇑(eP π)) = y := by
  calc configurationDatum Sg π ((s (rep π) y ∘ ⇑g) ∘ ⇑(eP π))
        = configurationDatum Sg (rep π ∘ ⇑(eP π)) ((s (rep π) y ∘ ⇑g) ∘ ⇑(eP π)) := by rw [← eq_rep_comp_eP π]
    _ = configurationDatum Sg (rep π) (s (rep π) y ∘ ⇑g) := configurationDatum_perm Sg _ _ _
    _ = configurationDatum Sg (rep π ∘ ⇑g) (s (rep π) y ∘ ⇑g) := by rw [(mem_configurationStabiliserFinset _ _).1 hg]
    _ = configurationDatum Sg (rep π) (s (rep π) y) := configurationDatum_perm Sg _ _ _
    _ = y := hsec _ (isUnramifiedConfiguration_rep π hπ) y hy

theorem int_L (hs : ∀ {m : ℕ} (R : Fin m → Form k), Measurable (s R))
    (hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y)
    (hAm : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → MeasurableSet (Set.range (configurationDatum Sg R)))
    [IsFiniteMeasure ν] {m : ℕ} (π : Fin m → Form k) (hπ : IsUnramifiedConfiguration Sg π) (F : (Fin m → ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ t, ‖F t‖ ≤ B) (d : ArtinGalois.Pair.Dat k → ℂ) (hd : Measurable d) (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    ∫ t, F t * d (configurationDatum Sg π t) ∂(Lν Sg ν s π) = ∫ y in Set.range (configurationDatum Sg (rep π)),
      (∑ g ∈ ConfigurationStabiliserFinset (rep π), F ((s (rep π) y ∘ ⇑g) ∘ ⇑(eP π))) * d y ∂ν := by
  have := countable_finitePlaces k
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hmg : ∀ g : Equiv.Perm (Fin m), Measurable fun y => (s (rep π) y ∘ ⇑g) ∘ ⇑(eP π) := fun g =>
    (meas_perm (eP π)).comp ((meas_perm g).comp (hs (rep π)))
  have hbd : ∀ (a : ℂ) (b : ℂ), ‖a‖ ≤ B → ‖b‖ ≤ 1 → ‖a * b‖ ≤ B := fun a b ha hb => by
    rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]
  simp only [Lν, hπ, ↓reduceIte]
  rw [integral_finset_sum_measure (f := fun t => F t * d (configurationDatum Sg π t)) (fun g _ => Integrable.mono' (integrable_const B)
    (hF.mul (hd.comp (continuous_configurationDatum Sg π).measurable)).aestronglyMeasurable (ae_of_all _ fun t => hbd _ _ (hB t) (hd1 _)))]
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum (ConfigurationStabiliserFinset (rep π)) (f := fun g y => F ((s (rep π) y ∘ ⇑g) ∘ ⇑(eP π)) * d y) (fun g _ => Integrable.mono' (integrable_const B)
    ((hF.comp (hmg g)).mul hd).aestronglyMeasurable (ae_of_all _ fun y => hbd _ _ (hB _) (hd1 _)))]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [integral_map (f := fun t => F t * d (configurationDatum Sg π t)) (hmg g).aemeasurable (hF.mul (hd.comp (continuous_configurationDatum Sg π).measurable)).aestronglyMeasurable]
  exact setIntegral_congr_fun (hAm _ (isUnramifiedConfiguration_rep π hπ)) fun y hy => by
    simp only [configurationDatum_section hsec π hπ g hg y hy]

theorem card_fib {m : ℕ} (π : Fin m → Form k) (t₀ : Fin m → ℝ) (h₁ : Equiv.Perm (Fin m)) (hh₁ : h₁ ∈ ConfigurationStabiliserFinset π) :
    Nat.card {e : Equiv.Perm (Fin m) // π ∘ ⇑e = π ∧ (t₀ ∘ ⇑h₁) ∘ ⇑e = t₀ ∘ ⇑h₁} =
      ((ConfigurationStabiliserFinset π).filter fun h : Equiv.Perm (Fin m) => t₀ ∘ ⇑h = t₀ ∘ ⇑h₁).card := by
  have hh₁' : π ∘ ⇑h₁ = π := (mem_configurationStabiliserFinset _ _).1 hh₁
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_nbij' (fun e => h₁ * e) (fun h => h₁⁻¹ * h) ?_ ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.1 he).2
    exact Finset.mem_filter.2 ⟨(mem_configurationStabiliserFinset _ _).2 (by rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hh₁', he'.1]),
      by rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, he'.2]⟩
  · intro h hh
    have hh' := Finset.mem_filter.1 hh
    have hh1 : π ∘ ⇑h = π := (mem_configurationStabiliserFinset _ _).1 hh'.1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (configurationStabiliser π).mul_mem ((configurationStabiliser π).inv_mem hh₁') hh1, ?_⟩
    funext a
    have := congrFun hh'.2 a
    simpa [Equiv.Perm.mul_apply] using this
  · intro e _; simp
  · intro h _; simp

theorem orbit_sum {m : ℕ} (π : Fin m → Form k) (t₀ : Fin m → ℝ) (F : (Fin m → ℝ) → ℂ) :
    ∑ᶠ t ∈ {t : Fin m → ℝ | ∃ h ∈ configurationStabiliser π, t = t₀ ∘ ⇑h},
      (Nat.card {e : Equiv.Perm (Fin m) // π ∘ ⇑e = π ∧ t ∘ ⇑e = t} : ℂ) * F t = ∑ h ∈ ConfigurationStabiliserFinset π, F (t₀ ∘ ⇑h) := by
  have hS : {t : Fin m → ℝ | ∃ h ∈ configurationStabiliser π, t = t₀ ∘ ⇑h} = ↑((ConfigurationStabiliserFinset π).image fun h : Equiv.Perm (Fin m) => t₀ ∘ ⇑h) := by
    ext t; simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_configurationStabiliserFinset, mem_configurationStabiliser]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  rw [hS, finsum_mem_coe_finset]
  rw [← Finset.sum_fiberwise_of_maps_to (s := ConfigurationStabiliserFinset π) (t := (ConfigurationStabiliserFinset π).image fun h : Equiv.Perm (Fin m) => t₀ ∘ ⇑h) (g := fun h : Equiv.Perm (Fin m) => t₀ ∘ ⇑h)
    (fun h hh => Finset.mem_image_of_mem _ hh)]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.1 ht
  rw [Finset.sum_congr rfl (fun h (hh : h ∈ (ConfigurationStabiliserFinset π).filter fun h : Equiv.Perm (Fin m) => t₀ ∘ ⇑h = t₀ ∘ ⇑h₁) =>
    show F (t₀ ∘ ⇑h) = F (t₀ ∘ ⇑h₁) from by rw [(Finset.mem_filter.1 hh).2]), Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_fib π t₀ h₁ hh₁
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
