import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.ConfigurationStabiliser
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k]

def configurationPermSetoid (m : ℕ) : Setoid (Fin m → Form k) where
  r π π' := ∃ e : Equiv.Perm (Fin m), π' = π ∘ ⇑e
  iseqv := ⟨fun π => ⟨1, rfl⟩, fun ⟨e, he⟩ => ⟨e⁻¹, by rw [he]; funext a; simp⟩,
    fun ⟨e, he⟩ ⟨e', he'⟩ => ⟨e * e', by rw [he', he]; rfl⟩⟩

def rep {m : ℕ} (π : Fin m → Form k) : Fin m → Form k := @Quotient.out _ (configurationPermSetoid m) (Quotient.mk (configurationPermSetoid m) π)

theorem rep_spec {m : ℕ} (π : Fin m → Form k) : ∃ e : Equiv.Perm (Fin m), π = rep π ∘ ⇑e :=
  @Quotient.mk_out _ (configurationPermSetoid m) π

def eP {m : ℕ} (π : Fin m → Form k) : Equiv.Perm (Fin m) := Classical.choose (rep_spec π)

theorem eq_rep_comp_eP {m : ℕ} (π : Fin m → Form k) : π = rep π ∘ ⇑(eP π) := Classical.choose_spec (rep_spec π)

theorem rep_perm {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) : rep (π ∘ ⇑e) = rep π := by
  unfold rep
  rw [@Quotient.sound _ (configurationPermSetoid m) π (π ∘ ⇑e) ⟨e, rfl⟩]

def ConfigurationStabiliserFinset {m : ℕ} (π : Fin m → Form k) : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (· ∈ configurationStabiliser π)

theorem mem_configurationStabiliserFinset {m : ℕ} (π : Fin m → Form k) (g : Equiv.Perm (Fin m)) : g ∈ ConfigurationStabiliserFinset π ↔ π ∘ ⇑g = π := by
  simp [ConfigurationStabiliserFinset, mem_configurationStabiliser]

theorem sum_configurationStabiliserFinset_mul_right {m : ℕ} {π : Fin m → Form k} {c : Equiv.Perm (Fin m)} (hc : c ∈ configurationStabiliser π) {M : Type*}
    [AddCommMonoid M] (f : Equiv.Perm (Fin m) → M) : ∑ g ∈ ConfigurationStabiliserFinset π, f (g * c) = ∑ g ∈ ConfigurationStabiliserFinset π, f g := by
  refine Finset.sum_nbij' (fun g => g * c) (fun g => g * c⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro g hg; simp only [ConfigurationStabiliserFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact (configurationStabiliser π).mul_mem hg hc
  · intro g hg; simp only [ConfigurationStabiliserFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact (configurationStabiliser π).mul_mem hg ((configurationStabiliser π).inv_mem hc)
  · intro g _; simp
  · intro g _; simp
  · intro g _; rfl

theorem measure_map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : Finset ι) (μ : ι → Measure α)
    {f : α → β} (hf : Measurable f) : (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

theorem meas_perm {m : ℕ} (e : Equiv.Perm (Fin m)) : Measurable fun t : Fin m → ℝ => t ∘ ⇑e :=
  CompatibilityTheory.measurable_pi_lambda _ fun a => measurable_pi_apply (e a)

variable (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k))
  (s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ)

def Lν {m : ℕ} (π : Fin m → Form k) : Measure (Fin m → ℝ) :=
  if IsUnramifiedConfiguration Sg π then ∑ g ∈ ConfigurationStabiliserFinset (rep π), (ν.restrict (Set.range (configurationDatum Sg (rep π)))).map
    (fun y => (s (rep π) y ∘ ⇑g) ∘ ⇑(eP π)) else 0

variable {Sg ν s}

theorem Lν_sym (hs : ∀ {m : ℕ} (R : Fin m → Form k), Measurable (s R)) {m : ℕ} (π : Fin m → Form k)
    (e : Equiv.Perm (Fin m)) : Lν Sg ν s (π ∘ ⇑e) = (Lν Sg ν s π).map (· ∘ ⇑e) := by
  by_cases hπ : IsUnramifiedConfiguration Sg π
  · have hπ' : IsUnramifiedConfiguration Sg (π ∘ ⇑e) := (isUnramifiedConfiguration_perm Sg π e).2 hπ
    simp only [Lν, hπ, hπ', ↓reduceIte]
    rw [measure_map_finset_sum _ _ (meas_perm e)]
    set R := rep π with hR
    have hRe : rep (π ∘ ⇑e) = R := rep_perm π e
    simp only [hRe]
    have hm : ∀ g : Equiv.Perm (Fin m), Measurable fun y => (s R y ∘ ⇑g) ∘ ⇑(eP π) := fun g =>
      (meas_perm (eP π)).comp ((meas_perm g).comp (hs R))
    simp only [Measure.map_map (meas_perm e) (hm _)]
    set c : Equiv.Perm (Fin m) := (eP π * e) * (eP (π ∘ ⇑e))⁻¹ with hc
    have h1 : R ∘ ⇑(eP π * e) = R ∘ ⇑(eP (π ∘ ⇑e)) := by
      have a1 := eq_rep_comp_eP π
      have a2 := eq_rep_comp_eP (π ∘ ⇑e)
      rw [hRe] at a2
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← a2, show R ∘ ⇑(eP π) = π by rw [hR]; exact a1.symm]
    have hcm : c ∈ configurationStabiliser R := by
      show R ∘ ⇑c = R
      rw [hc, Equiv.Perm.coe_mul, ← Function.comp_assoc, h1, Function.comp_assoc, ← Equiv.Perm.coe_mul,
        mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]
    rw [← sum_configurationStabiliserFinset_mul_right hcm (fun g => (ν.restrict (Set.range (configurationDatum Sg R))).map (fun y => (s R y ∘ ⇑g) ∘ ⇑(eP (π ∘ ⇑e))))]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    funext y a
    simp [hc, Equiv.Perm.mul_apply]
  · have hπ' : ¬ IsUnramifiedConfiguration Sg (π ∘ ⇑e) := fun h => hπ ((isUnramifiedConfiguration_perm Sg π e).1 h)
    simp [Lν, hπ, hπ']
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
