import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.OrbitSum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.SliceCentralCharacter

variable {k : Fld} [NumberField k] [IsCMField k] {Sg : Finset (RamanujanSelberg.Pl k)}
  {s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ}

theorem lift_zero {m : ℕ} (π : Fin m → Form k) (hπ : ¬ IsUnramifiedConfiguration Sg π) (F : (Fin m → ℝ) → ℂ) (x : ArtinGalois.Pair.Dat k) :
    ArtinGalois.SliceCentralCharacter.lift Sg π F x = 0 := by
  unfold ArtinGalois.SliceCentralCharacter.lift
  have hE : {t : Fin m → ℝ | ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht => hπ fun v hv => (ht v hv).1
  rw [hE, finsum_mem_empty]

theorem lift_set {m : ℕ} (π : Fin m → Form k) (hπ : IsUnramifiedConfiguration Sg π) (x : ArtinGalois.Pair.Dat k) (hx0 : ∀ v ∈ Sg, x v = 0)
    (hx1 : ∀ v ∉ Sg, x v 0 = ((∑ a, (π a).out.1.n : ℕ) : ℂ)) :
    {t : Fin m → ℝ | ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j} = {t | configurationDatum Sg π t = x} := by
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    funext v j
    by_cases hv : v ∈ Sg
    · simp only [configurationDatum, hv, ↓reduceIte]; rw [hx0 v hv]; rfl
    · by_cases hj : j = 0
      · subst hj; simp only [configurationDatum, hv, ↓reduceIte]; rw [hx1 v hv]
      · simp only [configurationDatum, hv, hj, ↓reduceIte]; exact ((h v hv).2 j (Nat.pos_of_ne_zero hj)).symm
  · intro h v hv
    refine ⟨hπ v hv, fun j hj => ?_⟩
    have := congrFun (congrFun h v) j
    simp only [configurationDatum, hv, Nat.pos_iff_ne_zero.1 hj, ↓reduceIte] at this
    exact this.symm

theorem lift_eq (hF : ConfigurationMultiplicityOneOff Sg)
    (hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y)
    {m : ℕ} (π : Fin m → Form k) (hπ : IsUnramifiedConfiguration Sg π) (F : (Fin m → ℝ) → ℂ) (x : ArtinGalois.Pair.Dat k)
    (hx0 : ∀ v ∈ Sg, x v = 0) (hx1 : ∀ v ∉ Sg, x v 0 = ((∑ a, (π a).out.1.n : ℕ) : ℂ)) :
    ArtinGalois.SliceCentralCharacter.lift Sg π F x = (Set.range (configurationDatum Sg (rep π))).indicator
      (fun y => ∑ g ∈ ConfigurationStabiliserFinset (rep π), F ((s (rep π) y ∘ ⇑g) ∘ ⇑(eP π))) x := by
  unfold ArtinGalois.SliceCentralCharacter.lift
  rw [lift_set π hπ x hx0 hx1]
  by_cases hx : x ∈ Set.range (configurationDatum Sg (rep π))
  · rw [Set.indicator_of_mem hx]
    have h1 : (1 : Equiv.Perm (Fin m)) ∈ ConfigurationStabiliserFinset (rep π) := (mem_configurationStabiliserFinset _ _).2 (by simp)
    have ht₀ : configurationDatum Sg π (s (rep π) x ∘ ⇑(eP π)) = x := by
      have := configurationDatum_section hsec π hπ 1 h1 x hx
      simpa using this
    have hset2 : {t : Fin m → ℝ | configurationDatum Sg π t = x} =
        {t | ∃ h ∈ configurationStabiliser π, t = (s (rep π) x ∘ ⇑(eP π)) ∘ ⇑h} := by
      ext t
      simp only [Set.mem_setOf_eq]
      conv_lhs => rw [← ht₀, eq_comm]
      exact fib_iff hF π hπ _ t
    rw [hset2, orbit_sum]
    have key : ∀ b, rep π (eP π b) = π b := fun b => (congrFun (eq_rep_comp_eP π) b).symm
    have hinv : ∀ b, eP π ((eP π)⁻¹ b) = b := fun b => by simp
    refine Finset.sum_nbij' (fun h => eP π * h * (eP π)⁻¹) (fun g => (eP π)⁻¹ * g * eP π) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      have hh' : ∀ b, π (h b) = π b := congrFun ((mem_configurationStabiliserFinset _ _).1 hh)
      refine (mem_configurationStabiliserFinset _ _).2 (funext fun a => ?_)
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      rw [key, hh', ← key, hinv]
    · intro g hg
      have hg' : ∀ b, rep π (g b) = rep π b := congrFun ((mem_configurationStabiliserFinset _ _).1 hg)
      refine (mem_configurationStabiliserFinset _ _).2 (funext fun a => ?_)
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      rw [← key, hinv, hg', key]
    · intro h _; simp [mul_assoc]
    · intro g _; simp [mul_assoc]
    · intro h _
      congr 1
      funext a
      simp [Equiv.Perm.mul_apply]
  · rw [Set.indicator_of_notMem hx]
    have : {t : Fin m → ℝ | configurationDatum Sg π t = x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hx (range_rep Sg π ▸ ⟨t, ht⟩)
    rw [this, finsum_mem_empty]
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
