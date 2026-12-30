import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Statement
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.ComplexMeasureSum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem card_le_rank {k : Fld} [NumberField k] [IsCMField k] {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k) :
    m ≤ ∑ a, (π a).out.1.n := by
  calc m = ∑ _a : Fin m, 1 := by simp
    _ ≤ ∑ a, (π a).out.1.n := Finset.sum_le_sum fun a _ => (π a).out.1.pos

theorem rank_perm {k : Fld} [NumberField k] [IsCMField k] {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k)
    (e : Equiv.Perm (Fin m)) : ∑ a, ((π ∘ e) a).out.1.n = ∑ a, (π a).out.1.n :=
  Equiv.sum_comp e (fun a => (π a).out.1.n)

theorem meas_comp {m : ℕ} (e : Equiv.Perm (Fin m)) : Measurable (fun x : Fin m → ℝ => x ∘ e) :=
  measurable_pi_iff.mpr fun a => measurable_pi_apply (e a)


theorem glue : Glue := by
  intro k _ _ r ι Λt E Et hE hEt hfin
  set w : ι → ENNReal := fun t => ∑' c : CfK k r, (Λt t).ν c.2.1 Set.univ with hw
  have hcount : (Function.support w).Countable := Summable.countable_support_ennreal hfin.ne
  have : Countable (Function.support w) := hcount.to_subtype
  have hle : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ t, (Λt t).ν π Set.univ ≤ w t := by
    intro m π hπ t
    have hm : m < r + 1 := Nat.lt_succ_of_le (hπ ▸ card_le_rank π)
    exact ENNReal.le_tsum (f := fun c : CfK k r => (Λt t).ν c.2.1 Set.univ) ⟨⟨m, hm⟩, ⟨π, hπ⟩⟩
  have hzero : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ t, t ∉ Function.support w →
      (Λt t).ν π = 0 := by
    intro m π hπ t ht
    rw [Function.notMem_support] at ht
    have := hle π hπ t
    rw [ht] at this
    exact Measure.measure_univ_eq_zero.mp (le_antisymm this (zero_le))
  have hsub : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r →
      ∑' t : Function.support w, (Λt t).ν π Set.univ ≠ ⊤ := by
    intro m π hπ
    apply ne_top_of_le_ne_top hfin.ne
    calc ∑' t : Function.support w, (Λt t).ν π Set.univ ≤ ∑' t, (Λt t).ν π Set.univ :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun t => (Λt t).ν π Set.univ)
      _ ≤ ∑' t, w t := ENNReal.tsum_le_tsum fun t => hle π hπ t
  have hg1 : ∀ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k), ∃ d : (Fin m → ℝ) → ℂ, Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧
      (∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ x, ‖F x‖ ≤ B) →
        HasSum (fun t : Function.support w => ∫ x, F x * (Λt t).d π x ∂(Λt t).ν π)
          (∫ x, F x * d x ∂(Measure.sum fun t : Function.support w => (Λt t).ν π))) := by
    intro m π
    by_cases hπ : ∑ a, (π a).out.1.n = r
    · obtain ⟨d, h1, h2, h3⟩ := g1 (fun t : Function.support w => (Λt t).ν π) (fun t => (Λt t).d π)
        (fun t => ((Λt t).fin m π).1) (fun t => ((Λt t).fin m π).2.1) (fun t => ((Λt t).fin m π).2.2) (hsub π hπ)
      exact ⟨d, h1, h2, fun _ => h3⟩
    · exact ⟨0, measurable_const, fun x => by simp, fun h => absurd h hπ⟩
  choose d0 hd0m hd0b hd0 using hg1
  have hsupp : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ (F : (Fin m → ℝ) → ℂ),
      Function.support (fun t => ∫ x, F x * (Λt t).d π x ∂(Λt t).ν π) ⊆ Function.support w := by
    intro m π hπ F t ht
    by_contra h
    apply ht
    simp only [hzero π hπ t h, integral_zero_measure]
  let νΛ : ∀ {m : ℕ}, (Fin m → ArtinGalois.PW.Form k) → Measure (Fin m → ℝ) := fun {m} π =>
    if ∑ a, (π a).out.1.n = r then Measure.sum (fun t : Function.support w => (Λt t).ν π) else 0
  let dΛ : ∀ {m : ℕ}, (Fin m → ArtinGalois.PW.Form k) → (Fin m → ℝ) → ℂ := fun {m} π x =>
    ((m.factorial : ℂ))⁻¹ * ∑ e : Equiv.Perm (Fin m), d0 m (π ∘ e) (x ∘ e)
  have hfact : ∀ m : ℕ, (Fintype.card (Equiv.Perm (Fin m)) : ℂ) = m.factorial := by
    intro m; rw [Fintype.card_perm, Fintype.card_fin]
  have hfin' : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k), IsFiniteMeasure (νΛ π) := by
    intro m π
    by_cases hπ : ∑ a, (π a).out.1.n = r
    · refine ⟨?_⟩
      simp only [νΛ, hπ, if_true]
      rw [Measure.sum_apply _ MeasurableSet.univ]
      exact lt_top_iff_ne_top.mpr (hsub π hπ)
    · simp only [νΛ, hπ, if_false]; infer_instance
  have hdm : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k), Measurable (dΛ π) := by
    intro m π
    exact measurable_const.mul (Finset.measurable_sum _ fun e _ => (hd0m m (π ∘ e)).comp (meas_comp e))
  have hdb : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k) x, ‖dΛ π x‖ ≤ 1 := by
    intro m π x
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    simp only [dΛ, norm_mul, norm_inv, Complex.norm_natCast]
    calc ((m.factorial : ℝ))⁻¹ * ‖∑ e : Equiv.Perm (Fin m), d0 m (π ∘ e) (x ∘ e)‖
        ≤ ((m.factorial : ℝ))⁻¹ * ∑ e : Equiv.Perm (Fin m), (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => hd0b m (π ∘ e) (x ∘ e))
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp
  have hνsym : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k) (e : Equiv.Perm (Fin m)),
      νΛ (π ∘ e) = (νΛ π).map (· ∘ e) := by
    intro m π e
    by_cases hπ : ∑ a, (π a).out.1.n = r
    · have hπe : ∑ a, ((π ∘ e) a).out.1.n = r := (rank_perm π e).trans hπ
      simp only [νΛ, hπ, hπe, if_true]
      rw [Measure.map_sum (meas_comp e).aemeasurable]
      congr 1; funext t; exact ((Λt t).sym m π e).1
    · have hπe : ¬ ∑ a, ((π ∘ e) a).out.1.n = r := fun h => hπ ((rank_perm π e).symm.trans h)
      simp only [νΛ, hπ, hπe, if_false, Measure.map_zero]
  have hdsym : ∀ {m : ℕ} (π : Fin m → ArtinGalois.PW.Form k) (e : Equiv.Perm (Fin m)) t, dΛ (π ∘ e) (t ∘ e) = dΛ π t := by
    intro m π e t
    simp only [dΛ]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft e) (fun e' => d0 m (π ∘ e') (t ∘ e'))
  let Λ : ConfigurationMeasure k := ConfigurationMeasure.mk (fun {m} π => νΛ π) (fun {m} π => dΛ π) (fun m π => ⟨hfin' π, hdm π, hdb π⟩) (fun m π e => ⟨hνsym π e, hdsym π e⟩)
  have hid : ∀ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
      (∃ B, ∀ s, ‖F s‖ ≤ B) → HasSum (fun t => ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π) (∫ s, F s * dΛ π s ∂νΛ π) := by
    intro m π hπ F hF ⟨B, hB⟩
    have := hfin' π
    have hνπ : νΛ π = Measure.sum (fun t : Function.support w => (Λt t).ν π) := by simp only [νΛ, hπ, if_true]
    have hone : ∀ e : Equiv.Perm (Fin m), HasSum (fun t : Function.support w => ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π)
        (∫ x, F x * d0 m (π ∘ e) (x ∘ e) ∂νΛ π) := by
      intro e
      have hπe : ∑ a, ((π ∘ e) a).out.1.n = r := (rank_perm π e).trans hπ
      have hinv : ∀ x : Fin m → ℝ, (x ∘ e) ∘ e.symm = x := fun x => by funext a; simp
      have h := hd0 m (π ∘ e) hπe (fun y => F (y ∘ e.symm)) (hF.comp (meas_comp e.symm)) ⟨B, fun y => hB _⟩
      have hsum : (Measure.sum fun t : Function.support w => (Λt t).ν (π ∘ e)) = (νΛ π).map (· ∘ e) := by
        rw [← hνsym π e]; simp only [νΛ, hπe, if_true]
      have hm1 : ∫ y, F (y ∘ e.symm) * d0 m (π ∘ e) y ∂((νΛ π).map (· ∘ e)) =
          ∫ x, F x * d0 m (π ∘ e) (x ∘ e) ∂νΛ π := by
        rw [integral_map (meas_comp e).aemeasurable]
        · simp only [hinv]
        · exact ((hF.comp (meas_comp e.symm)).mul (hd0m m _)).aestronglyMeasurable
      rw [hsum, hm1] at h
      convert h using 1
      funext t
      have hm2 : ∫ y, F (y ∘ e.symm) * (Λt t).d (π ∘ e) y ∂(((Λt t).ν π).map (· ∘ e)) =
          ∫ x, F x * (Λt t).d π x ∂(Λt t).ν π := by
        rw [integral_map (meas_comp e).aemeasurable]
        · simp only [hinv, ((Λt t).sym m π e).2]
        · exact ((hF.comp (meas_comp e.symm)).mul ((Λt t).fin m (π ∘ e)).2.1).aestronglyMeasurable
      rw [((Λt t).sym m π e).1, hm2]
    have hall := hasSum_sum (s := Finset.univ) fun e (_ : e ∈ Finset.univ) => hone e
    have hm0 : ((m.factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hsub' : HasSum (fun t : Function.support w => ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π) (∫ s, F s * dΛ π s ∂νΛ π) := by
      have h2 := hall.mul_left ((m.factorial : ℂ))⁻¹
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hfact] at h2
      have h3 : (fun t : Function.support w => ((m.factorial : ℂ))⁻¹ * (m.factorial * ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π)) =
          fun t : Function.support w => ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π := by
        funext t; field_simp
      rw [h3] at h2
      have hint : ∀ e : Equiv.Perm (Fin m), Integrable (fun x => F x * d0 m (π ∘ e) (x ∘ e)) (νΛ π) := fun e =>
        Integrable.of_bound ((hF.mul ((hd0m m (π ∘ e)).comp (meas_comp e))).aestronglyMeasurable) B
          (Eventually.of_forall fun x => by
            rw [norm_mul]
            have h1 := hd0b m (π ∘ e) (x ∘ e)
            have h2 := hB x
            have := norm_nonneg (F x)
            have := norm_nonneg (d0 m (π ∘ e) (x ∘ e))
            nlinarith)
      have heq : ∫ s, F s * dΛ π s ∂νΛ π =
          ((m.factorial : ℂ))⁻¹ * ∑ e : Equiv.Perm (Fin m), ∫ x, F x * d0 m (π ∘ e) (x ∘ e) ∂νΛ π := by
        rw [← integral_finset_sum _ (fun e _ => hint e), ← integral_const_mul]
        congr 1; funext x
        simp only [dΛ]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1; funext e; ring
      rw [heq]; exact h2
    exact (hasSum_subtype_iff_of_support_subset (hsupp π hπ F)).mp hsub'
  refine ⟨Λ, hid, ?_, ?_⟩
  ·
    set g : ι → CfK k r → ℂ := fun t c => ((c.1.val.factorial : ℂ))⁻¹ * ∫ s, (Λt t).d c.2.1 s ∂(Λt t).ν c.2.1 with hg
    have hbd : ∀ t (c : CfK k r), ‖g t c‖ ≤ ((Λt t).ν c.2.1 Set.univ).toReal := by
      intro t c
      have := ((Λt t).fin c.1 c.2.1).1
      have h1 : ‖∫ s, (Λt t).d c.2.1 s ∂(Λt t).ν c.2.1‖ ≤ 1 * ((Λt t).ν c.2.1).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun s => ((Λt t).fin c.1 c.2.1).2.2 s)
      have h2 : ‖((c.1.val.factorial : ℂ))⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      simp only [hg, norm_mul]
      rw [one_mul] at h1
      calc ‖((c.1.val.factorial : ℂ))⁻¹‖ * ‖∫ s, (Λt t).d c.2.1 s ∂(Λt t).ν c.2.1‖ ≤ 1 * ((Λt t).ν c.2.1).real Set.univ :=
            mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
        _ = _ := by rw [one_mul, measureReal_def]
    have hS : Summable (fun p : ι × CfK k r => g p.1 p.2) := by
      apply Summable.of_norm_bounded (g := fun p : ι × CfK k r => ((Λt p.1).ν p.2.2.1 Set.univ).toReal)
      · apply ENNReal.summable_toReal
        rw [ENNReal.tsum_prod']
        exact hfin.ne
      · intro p; exact hbd p.1 p.2
    have hP := hS.hasSum
    have hEt' := hP.prod_fiberwise (fun t => hE t)
    have heq := hEt'.unique hEt
    rw [heq] at hP
    have hP' : HasSum (fun p : CfK k r × ι => g p.2 p.1) Et := by
      have := (Equiv.prodComm (CfK k r) ι).hasSum_iff (f := fun p : ι × CfK k r => g p.1 p.2) (a := Et)
      exact this.mpr hP
    apply hP'.prod_fiberwise
    intro c
    obtain ⟨⟨m, hm⟩, ⟨π, hπ⟩⟩ := c
    have h := (hid m π hπ (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩).mul_left ((m.factorial : ℂ))⁻¹
    simp only [one_mul] at h
    exact h
  · calc ∑' c : CfK k r, Λ.ν c.2.1 Set.univ ≤ ∑' c : CfK k r, ∑' t, (Λt t).ν c.2.1 Set.univ := by
          apply ENNReal.tsum_le_tsum
          intro c
          show νΛ c.2.1 Set.univ ≤ _
          simp only [νΛ, c.2.2, if_true]
          rw [Measure.sum_apply _ MeasurableSet.univ]
          exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun t => (Λt t).ν c.2.1 Set.univ)
      _ = ∑' t, w t := ENNReal.tsum_comm
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
