import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.SliceMeasure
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

theorem card_configurationStabiliserFinset_perm {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) : (ConfigurationStabiliserFinset (π ∘ ⇑e)).card = (ConfigurationStabiliserFinset π).card := by
  refine Finset.card_nbij' (fun h => e * h * e⁻¹) (fun g => e⁻¹ * g * e) ?_ ?_ ?_ ?_
  · intro h hh
    have hh' : ∀ b, π (e (h b)) = π (e b) := congrFun ((mem_configurationStabiliserFinset _ _).1 hh)
    refine (mem_configurationStabiliserFinset _ _).2 (funext fun a => ?_)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hh']; simp
  · intro g hg
    have hg' : ∀ b, π (g b) = π b := congrFun ((mem_configurationStabiliserFinset _ _).1 hg)
    refine (mem_configurationStabiliserFinset _ _).2 (funext fun a => ?_)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    simp [hg']
  · intro h _; simp [mul_assoc]
  · intro g _; simp [mul_assoc]

theorem card_configurationStabiliserFinset_rep {m : ℕ} (π : Fin m → Form k) : (ConfigurationStabiliserFinset (rep π)).card = (ConfigurationStabiliserFinset π).card := by
  conv_rhs => rw [eq_rep_comp_eP π]
  exact (card_configurationStabiliserFinset_perm _ _).symm

theorem lift_one (hF : ConfigurationMultiplicityOneOff Sg)
    (hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y)
    {m : ℕ} (π : Fin m → Form k) (x : ArtinGalois.Pair.Dat k) (hx0 : ∀ v ∈ Sg, x v = 0)
    (hx1 : ∀ v ∉ Sg, x v 0 = ((∑ a, (π a).out.1.n : ℕ) : ℂ)) :
    ArtinGalois.SliceCentralCharacter.lift Sg π (fun _ => (1 : ℂ)) x =
      if IsUnramifiedConfiguration Sg π ∧ x ∈ Set.range (configurationDatum Sg π) then ((ConfigurationStabiliserFinset π).card : ℂ) else 0 := by
  by_cases hπ : IsUnramifiedConfiguration Sg π
  · rw [lift_eq (s := s) hF hsec π hπ _ x hx0 hx1, ← range_rep]
    by_cases hx : x ∈ Set.range (configurationDatum Sg π)
    · rw [Set.indicator_of_mem hx, if_pos ⟨hπ, hx⟩, Finset.sum_const, nsmul_eq_mul, mul_one, card_configurationStabiliserFinset_rep]
    · rw [Set.indicator_of_notMem hx, if_neg fun h => hx h.2]
  · rw [lift_zero π hπ, if_neg fun h => hπ h.1]

def emb (r : ℕ) {m₀ : ℕ} (π₀ : Fin m₀ → Form k) (hm₀ : m₀ < r + 1) (hr₀ : ∑ a, (π₀ a).out.1.n = r)
    (e : Equiv.Perm (Fin m₀)) : CfK k r :=
  ⟨⟨m₀, hm₀⟩, ⟨π₀ ∘ ⇑e, (Equiv.sum_comp e (fun a => (π₀ a).out.1.n)).trans hr₀⟩⟩

variable {r : ℕ} {m₀ : ℕ} {π₀ : Fin m₀ → Form k} {hm₀ : m₀ < r + 1} {hr₀ : ∑ a, (π₀ a).out.1.n = r}

theorem emb_eq (e e₁ : Equiv.Perm (Fin m₀)) : emb r π₀ hm₀ hr₀ e = emb r π₀ hm₀ hr₀ e₁ ↔ π₀ ∘ ⇑e = π₀ ∘ ⇑e₁ := by
  constructor
  · intro h
    have := (Sigma.mk.inj_iff.1 h).2
    exact congrArg Subtype.val (eq_of_heq this)
  · intro h
    unfold emb
    congr 1
    exact Subtype.ext h

theorem card_image_mul : ((Finset.univ : Finset (Equiv.Perm (Fin m₀))).image (emb r π₀ hm₀ hr₀)).card * (ConfigurationStabiliserFinset π₀).card =
    m₀.factorial := by
  have h := Finset.card_eq_sum_card_image (emb r π₀ hm₀ hr₀) (Finset.univ : Finset (Equiv.Perm (Fin m₀)))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h, ← Finset.sum_const_nat]
  intro c hc
  obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.1 hc
  refine Finset.card_nbij' (fun e => e * e₁⁻¹) (fun h => h * e₁) ?_ ?_ ?_ ?_
  · intro e he
    have he' : π₀ ∘ ⇑e = π₀ ∘ ⇑e₁ := (emb_eq e e₁).1 (Finset.mem_filter.1 he).2
    refine (mem_configurationStabiliserFinset _ _).2 ?_
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, he', Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel,
      Equiv.Perm.coe_one, Function.comp_id]
  · intro h hh
    have hh' : π₀ ∘ ⇑h = π₀ := (mem_configurationStabiliserFinset _ _).1 hh
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (emb_eq _ _).2 ?_⟩
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hh']
  · intro e _; simp
  · intro h _; simp
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
