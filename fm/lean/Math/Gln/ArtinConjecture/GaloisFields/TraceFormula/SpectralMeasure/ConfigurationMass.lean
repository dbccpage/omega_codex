import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.LiftsOfOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {Sg : Finset (RamanujanSelberg.Pl k)}
  {s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ}
  {r : ℕ} {m₀ : ℕ} {π₀ : Fin m₀ → Form k}

theorem notin (hm₀ : m₀ < r + 1) (hr₀ : ∑ a, (π₀ a).out.1.n = r) (hF : ConfigurationMultiplicityOneOff Sg) (hπ₀ : IsUnramifiedConfiguration Sg π₀) (t₀ : Fin m₀ → ℝ) (x : ArtinGalois.Pair.Dat k) (hx : x = configurationDatum Sg π₀ t₀)
    (c : CfK k r) (hc : c ∉ (Finset.univ : Finset (Equiv.Perm (Fin m₀))).image (emb r π₀ hm₀ hr₀)) :
    ¬ (IsUnramifiedConfiguration Sg c.2.1 ∧ x ∈ Set.range (configurationDatum Sg c.2.1)) := by
  rintro ⟨hu, t, ht⟩
  obtain ⟨⟨m, hm⟩, ⟨π, hπ⟩⟩ := c
  obtain ⟨e, he1, he2⟩ := hF π π₀ t t₀ hu hπ₀ (ht.trans hx)
  have hmm : m = m₀ := Fin.equiv_iff_eq.1 ⟨e⟩
  subst hmm
  exact hc (Finset.mem_image.2 ⟨e, Finset.mem_univ _, Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext he1))⟩)

theorem in_img (hπ₀ : IsUnramifiedConfiguration Sg π₀) (t₀ : Fin m₀ → ℝ) (x : ArtinGalois.Pair.Dat k) (hx : x = configurationDatum Sg π₀ t₀)
    (e : Equiv.Perm (Fin m₀)) : IsUnramifiedConfiguration Sg (π₀ ∘ ⇑e) ∧ x ∈ Set.range (configurationDatum Sg (π₀ ∘ ⇑e)) :=
  ⟨(isUnramifiedConfiguration_perm Sg π₀ e).2 hπ₀, ⟨t₀ ∘ ⇑e, by rw [configurationDatum_perm, hx]⟩⟩

theorem x_facts {m₁ : ℕ} (π₁ : Fin m₁ → Form k) (t₁ : Fin m₁ → ℝ) (hr : ∑ a, (π₁ a).out.1.n = r) (x : ArtinGalois.Pair.Dat k)
    (hx : x = configurationDatum Sg π₁ t₁) : (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, x v 0 = (r : ℂ) := by
  subst hx
  refine ⟨fun v hv => funext fun j => by simp [configurationDatum, hv], fun v hv => by simp [configurationDatum, hv, hr]⟩

set_option maxHeartbeats 800000 in
theorem pt_sum (hm₀ : m₀ < r + 1) (hr₀ : ∑ a, (π₀ a).out.1.n = r) (hF : ConfigurationMultiplicityOneOff Sg)
    (hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y)
    (hπ₀ : IsUnramifiedConfiguration Sg π₀) (t₀ : Fin m₀ → ℝ) (x : ArtinGalois.Pair.Dat k) (hx : x = configurationDatum Sg π₀ t₀) :
    HasSum (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x) 1 := by
  obtain ⟨hx0, hx1⟩ := x_facts π₀ t₀ hr₀ x hx
  have hl : ∀ c : CfK k r, ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x =
      if IsUnramifiedConfiguration Sg c.2.1 ∧ x ∈ Set.range (configurationDatum Sg c.2.1) then ((ConfigurationStabiliserFinset c.2.1).card : ℂ) else 0 := fun c =>
    lift_one (s := s) hF hsec c.2.1 x hx0 (fun v hv => by rw [c.2.2]; exact hx1 v hv)
  set S := (Finset.univ : Finset (Equiv.Perm (Fin m₀))).image (emb r π₀ hm₀ hr₀) with hS
  have hz : ∀ c ∉ S, ((c.1.val.factorial : ℂ))⁻¹ * ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x = 0 := by
    intro c hc
    rw [hl, if_neg (notin hm₀ hr₀ hF hπ₀ t₀ x hx c hc), mul_zero]
  have hsum : ∑ c ∈ S, ((c.1.val.factorial : ℂ))⁻¹ * ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (fun _ => (1 : ℂ)) x = 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => ((m₀.factorial : ℂ))⁻¹ * ((ConfigurationStabiliserFinset π₀).card : ℂ)) (fun c hc => by
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
      rw [hl]
      show ((m₀.factorial : ℂ))⁻¹ * (if IsUnramifiedConfiguration Sg (π₀ ∘ ⇑e) ∧ x ∈ Set.range (configurationDatum Sg (π₀ ∘ ⇑e))
        then ((ConfigurationStabiliserFinset (π₀ ∘ ⇑e)).card : ℂ) else 0) = _
      rw [if_pos (in_img hπ₀ t₀ x hx e), card_configurationStabiliserFinset_perm])]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (S.card : ℂ), mul_assoc]
    have h := card_image_mul (r := r) (π₀ := π₀) (hm₀ := hm₀) (hr₀ := hr₀)
    rw [← hS] at h
    have hf : (m₀.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [show (S.card : ℂ) * ((ConfigurationStabiliserFinset π₀).card : ℂ) = m₀.factorial by exact_mod_cast h, inv_mul_cancel₀ hf]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) hz
  rwa [hsum] at h

theorem pt_mass (hm₀ : m₀ < r + 1) (hr₀ : ∑ a, (π₀ a).out.1.n = r) (hF : ConfigurationMultiplicityOneOff Sg) (hπ₀ : IsUnramifiedConfiguration Sg π₀) (t₀ : Fin m₀ → ℝ) (x : ArtinGalois.Pair.Dat k) (hx : x = configurationDatum Sg π₀ t₀) :
    ∑' c : CfK k r, (if IsUnramifiedConfiguration Sg c.2.1 ∧ x ∈ Set.range (configurationDatum Sg c.2.1) then ((ConfigurationStabiliserFinset c.2.1).card : ENNReal) else 0) =
      (m₀.factorial : ENNReal) := by
  set S := (Finset.univ : Finset (Equiv.Perm (Fin m₀))).image (emb r π₀ hm₀ hr₀) with hS
  rw [tsum_eq_sum (s := S) (fun c hc => if_neg (notin hm₀ hr₀ hF hπ₀ t₀ x hx c hc))]
  rw [Finset.sum_congr rfl (g := fun _ => ((ConfigurationStabiliserFinset π₀).card : ENNReal)) (fun c hc => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    show (if IsUnramifiedConfiguration Sg (π₀ ∘ ⇑e) ∧ x ∈ Set.range (configurationDatum Sg (π₀ ∘ ⇑e))
      then ((ConfigurationStabiliserFinset (π₀ ∘ ⇑e)).card : ENNReal) else 0) = _
    rw [if_pos (in_img hπ₀ t₀ x hx e), card_configurationStabiliserFinset_perm])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := card_image_mul (r := r) (π₀ := π₀) (hm₀ := hm₀) (hr₀ := hr₀)
  rw [← hS] at h
  exact_mod_cast h

theorem Lν_univ (hs : ∀ {m : ℕ} (R : Fin m → Form k), Measurable (s R))
    (hAm : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → MeasurableSet (Set.range (configurationDatum Sg R)))
    (ν : Measure (ArtinGalois.Pair.Dat k)) {m : ℕ} (π : Fin m → Form k) :
    Lν Sg ν s π Set.univ = ∫⁻ x, (if IsUnramifiedConfiguration Sg π ∧ x ∈ Set.range (configurationDatum Sg π) then ((ConfigurationStabiliserFinset π).card : ENNReal) else 0) ∂ν := by
  by_cases hπ : IsUnramifiedConfiguration Sg π
  · have hA := hAm _ (isUnramifiedConfiguration_rep π hπ)
    rw [← range_rep] at hA
    have hfun : (fun x => if IsUnramifiedConfiguration Sg π ∧ x ∈ Set.range (configurationDatum Sg π) then ((ConfigurationStabiliserFinset π).card : ENNReal) else 0) =
        (Set.range (configurationDatum Sg π)).indicator (fun _ => ((ConfigurationStabiliserFinset π).card : ENNReal)) := by
      funext x; simp [Set.indicator_apply, hπ]
    rw [hfun, lintegral_indicator_const hA]
    simp only [Lν, hπ, ↓reduceIte]
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_congr rfl (g := fun _ => ν (Set.range (configurationDatum Sg (rep π)))) (fun g _ => by
      have hmg : Measurable fun y => (s (rep π) y ∘ ⇑g) ∘ ⇑(eP π) :=
        (meas_perm (eP π)).comp ((meas_perm g).comp (hs (rep π)))
      rw [Measure.map_apply hmg MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ])]
    rw [Finset.sum_const, nsmul_eq_mul, card_configurationStabiliserFinset_rep, ← range_rep]
  · simp [Lν, hπ]
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
