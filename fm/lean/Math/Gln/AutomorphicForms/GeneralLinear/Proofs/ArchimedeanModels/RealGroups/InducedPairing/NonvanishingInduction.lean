import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.NonvanishingStep

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {ι : Type}
  {R : ι → GL (Fin n) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

theorem act_update_of_notMem {i : ι} (l : List ι) (hi : i ∉ l) (o : ι → GL (Fin n) 𝕜) (t : GL (Fin n) 𝕜) (v : X) :
    act R l (Function.update o i t) v = act R l o v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj : j ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    show R j (Function.update o i t j) (act R l (Function.update o i t) v) = R j (o j) (act R l o v)
    rw [Function.update_of_ne hj, ih fun h => hi (List.mem_cons_of_mem _ h)]

theorem continuous_and_bounded_prod_conj (l : List ι) (ψ : ι → GL (Fin n) 𝕜 → ℂ) (h : ∀ j ∈ l, Continuous (ψ j) ∧ ∃ C : ℝ, ∀ g, IsUnitaryGL g → ‖ψ j g‖ ≤ C) :
    Measurable (fun o : ι → GL (Fin n) 𝕜 => (l.map fun j => conj (ψ j (o j))).prod) ∧
      ∃ C : ℝ, ∀ o : ι → GL (Fin n) 𝕜, (∀ i, IsUnitaryGL (o i)) → ‖(l.map fun j => conj (ψ j (o j))).prod‖ ≤ C := by
  induction l with
  | nil => exact ⟨by simp, 1, fun o _ => by simp⟩
  | cons j l ih =>
    obtain ⟨m, C, hC⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨cj, Cj, hCj⟩ := h j List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    refine ⟨((continuous_conj.comp cj).measurable.comp (measurable_pi_apply j)).mul m, Cj * C, fun o ho => ?_⟩
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hCj _ (ho j)) (hC o ho) (norm_nonneg _) ((norm_nonneg _).trans (hCj _ (ho j)))

theorem ae_forall_unitary [Fintype ι] (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) :
    ∀ᵐ o : ι → GL (Fin n) 𝕜 ∂(Measure.pi fun _ => ν), ∀ i, IsUnitaryGL (o i) := by
  have hp : IsProbabilityMeasure ν := hν.1
  exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : ι => ν) i).ae hν.2.1

theorem int_gen [Fintype ι] [Nonempty ι] (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (l l' : List ι)
    {τ : X →ₗ[ℂ] ℂ} (hτ : Ctv 𝔑 𝒱 τ) {v : X} (hv : v ∈ 𝒱) (ψ : ι → GL (Fin n) 𝕜 → ℂ)
    (h : ∀ j ∈ l', Continuous (ψ j) ∧ ∃ C : ℝ, ∀ g, IsUnitaryGL g → ‖ψ j g‖ ≤ C) :
    Integrable (fun o : ι → GL (Fin n) 𝕜 => τ (act R l o v) * (l'.map fun j => conj (ψ j (o j))).prod) (Measure.pi fun _ => ν) := by
  have hp : IsProbabilityMeasure ν := hν.1
  obtain ⟨m, C, hC⟩ := continuous_and_bounded_prod_conj l' ψ h
  obtain ⟨C', hC'⟩ := exists_bound_form_act_unitary hR l hτ hv
  refine Integrable.of_bound ((meas hR l τ hτ v hv).mul m).aestronglyMeasurable (C' * C) ?_
  filter_upwards [ae_forall_unitary ν hν] with o ho
  rw [norm_mul]
  exact mul_le_mul (hC' o ho) (hC o ho) (norm_nonneg _) ((norm_nonneg _).trans (hC' o ho))

theorem core [Fintype ι] (hres : St_res) (hR : ∀ i, SmoothVectorSpace (R i) 𝒱 𝔑) (hc : ∀ i j, i ≠ j → ∀ g h v, R i g (R j h v) = R j h (R i g v))
    (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (x : ι → List CharacterEntry) :
    ∀ l : List ι, l.Nodup → ∀ τ : X →ₗ[ℂ] ℂ, Ctv 𝔑 𝒱 τ → (∃ v ∈ 𝒱, τ v ≠ 0) → (∀ i ∈ l, Law (R i) 𝒱 (x i) τ) →
      ∃ φ : ι → GL (Fin n) 𝕜 → ℂ, (∀ i ∈ l, φ i ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (mir (x i)) ∧ ∃ C : ℝ, ∀ g, IsUnitaryGL g → ‖φ i g‖ ≤ C) ∧
        ∃ v ∈ 𝒱, ∫ o : ι → GL (Fin n) 𝕜, τ (act R l o v) * (l.map fun i => conj (φ i (o i))).prod ∂(Measure.pi fun _ => ν) ≠ 0 := by
  have hp : IsProbabilityMeasure ν := hν.1
  intro l
  induction l with
  | nil =>
    intro _ τ _ ⟨v, hv, hn⟩ _
    exact ⟨fun _ _ => 0, by simp, v, hv, by simpa [act] using hn⟩
  | cons i l ih =>
    intro hnd τ hτ hne hlaw
    haveI : Nonempty ι := ⟨i⟩
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨φi, hφi, hφb, τ', hτ', hne', hf⟩ := step hres hR ν hν i (x i) hτ hne (hlaw i List.mem_cons_self)
    have hlaw' : ∀ j ∈ l, Law (R j) 𝒱 (x j) τ' := fun j hj =>
      law_keep hR (hc i j (by rintro rfl; exact hi hj)) (hlaw j (List.mem_cons_of_mem _ hj)) hf
    obtain ⟨φ, hφ, v, hv, hn⟩ := ih hl τ' hτ' hne' hlaw'
    have hφ' : ∀ j ∈ i :: l, Function.update φ i φi j ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (mir (x j)) ∧ ∃ C : ℝ, ∀ g, IsUnitaryGL g → ‖Function.update φ i φi j g‖ ≤ C := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact ⟨hφi, hφb⟩
      · rw [Function.update_of_ne hji]; exact hφ j ((List.mem_cons.1 hj).resolve_left hji)
    refine ⟨Function.update φ i φi, hφ', v, hv, ?_⟩
    have hK := int_gen hR ν hν (i :: l) (i :: l) hτ hv (Function.update φ i φi)
      fun j hj => ⟨GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL (hφ' j hj).1.1, (hφ' j hj).2⟩
    have hg := int_gen hR ν hν l l hτ' hv φ fun j hj => ⟨GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL (hφ j hj).1.1, (hφ j hj).2⟩
    have hs := GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation.slice ν i _ _ hK hg 1 1 (fun Y => by
      have e1 : ∀ t, (l.map fun j => conj (Function.update φ i φi j (Function.update Y i t j))).prod = (l.map fun j => conj (φ j (Y j))).prod := fun t => by
        rw [List.map_congr_left]
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
      have e2 : ∀ t, (l.map fun j => conj (φ j (Function.update Y i t j))).prod = (l.map fun j => conj (φ j (Y j))).prod := fun t => by
        rw [List.map_congr_left]
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [Function.update_of_ne hji]
      have e3 : ∀ t, τ (act R (i :: l) (Function.update Y i t) v) * ((i :: l).map fun j => conj (Function.update φ i φi j (Function.update Y i t j))).prod
          = τ (R i t (act R l Y v)) * conj (φi t) * (l.map fun j => conj (φ j (Y j))).prod := fun t => by
        rw [List.map_cons, List.prod_cons, e1 t, Function.update_self, Function.update_self]
        show τ (R i (Function.update Y i t i) (act R l (Function.update Y i t) v)) * _ = _
        rw [Function.update_self, act_update_of_notMem l hi, mul_assoc]
      simp only [e3, e2, act_update_of_notMem l hi, integral_mul_const, integral_const, probReal_univ, one_smul]
      rw [hf _ (act_mem hR l Y hv)])
    rw [one_mul, one_mul] at hs
    rw [hs]; exact hn

end GeneralLinearForms.Proofs₂.CommutingActionsContinuousFunctional
