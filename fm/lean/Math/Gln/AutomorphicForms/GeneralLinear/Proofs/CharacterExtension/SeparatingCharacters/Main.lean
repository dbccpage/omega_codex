import Gln.AutomorphicForms.GeneralLinear.Proofs.CharacterExtension.SeparatingCharacters.OperatorPowers

open Filter Complex Set MeasureTheory
open scoped Classical Topology NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparatingCharacters₂
open GeneralLinearForms.Rx

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem bump (g : G) (hg : g ≠ 1) : ∃ r : C(G, ℝ), r 1 = 1 ∧ (∀ y, 0 ≤ r y) ∧ (∀ y, r y⁻¹ = r y) ∧ ∀ y, r y * r (y * g) = 0 := by
  have hm : Continuous fun p : G × G => p.1⁻¹ * p.2 := by fun_prop
  have hO : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' {g}ᶜ ∈ 𝓝 ((1 : G), (1 : G)) :=
    (isOpen_compl_singleton.preimage hm).mem_nhds (by simpa using hg.symm)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hO
  set V := interior (u ∩ v) with hV
  have h1V : (1 : G) ∈ V := mem_interior_iff_mem_nhds.2 (inter_mem hu hv)
  have hVg : ∀ y, y ∈ V → y * g ∈ V → False := by
    intro y hy hyg
    have h1 := huv (mk_mem_prod (interior_subset hy).1 (interior_subset hyg).2)
    simp at h1
  obtain ⟨f₀, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed (isOpen_interior (s := u ∩ v)).isClosed_compl
    (isClosed_singleton (x := (1 : G))) (by
      rw [Set.disjoint_singleton_right]; exact fun h => h h1V)
  refine ⟨⟨fun x => f₀ x * f₀ x⁻¹, by fun_prop⟩, ?_, fun y => mul_nonneg (hf01 _).1 (hf01 _).1, fun y => ?_, fun y => ?_⟩
  · have : f₀ 1 = 1 := hf1 rfl
    simp [this]
  · show f₀ y⁻¹ * f₀ y⁻¹⁻¹ = f₀ y * f₀ y⁻¹
    rw [inv_inv, mul_comm]
  · show f₀ y * f₀ y⁻¹ * (f₀ (y * g) * f₀ (y * g)⁻¹) = 0
    by_cases h1 : y ∈ V
    · by_cases h2 : y * g ∈ V
      · exact (hVg y h1 h2).elim
      · have : f₀ (y * g) = 0 := hf0 h2
        rw [this]; ring
    · have : f₀ y = 0 := hf0 h1
      rw [this]; ring

theorem main : St_gr := by
  intro G _ _ _ _ _ g hg
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨r, hr1, hr0, hrs, hrg⟩ := bump g hg
  let φ : C(G, ℂ) := ⟨fun x => (r x : ℂ), by fun_prop⟩
  have hφ : ∀ y, φ y = (r y : ℂ) := fun _ => rfl
  have hrg' : ∀ y, r y * r (y * g⁻¹) = 0 := fun y => by
    have := hrg (y * g⁻¹)
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    rw [mul_comm]; exact this
  have hcomm : AA μ φ * DD g = DD g * AA μ φ := by
    simp only [DD, mul_sub, sub_mul, AA_mul_U_comm, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hsym : Sym μ (AA μ φ * DD g) :=
    sym_mul μ (symmetric_averagingOperator μ φ (fun y => by rw [hφ, conj_ofReal]) (fun y => by rw [hφ, hφ, hrs])) (symmetric_DD μ g) hcomm
  have hne : (AA μ φ * DD g) φ ≠ 0 := by
    intro h0
    have h1 : (AA μ φ (DD g φ)) 1 = 0 := by
      have := congrArg (fun f : C(G, ℂ) => f 1) h0
      simpa using this
    rw [AA_apply_eq_integral] at h1
    have h2 : ∀ y, φ y * (DD g φ) (1 * y) = ((2 * r y ^ 2 : ℝ) : ℂ) := by
      intro y
      have e : (DD g φ) (1 * y) = 2 * φ y - φ (y * g) - φ (y * g⁻¹) := by
        rw [one_mul]; rfl
      rw [e, hφ, hφ, hφ]
      have a1 : ((r y : ℂ)) * (r (y * g) : ℂ) = 0 := by exact_mod_cast hrg y
      have a2 : ((r y : ℂ)) * (r (y * g⁻¹) : ℂ) = 0 := by exact_mod_cast hrg' y
      push_cast
      linear_combination -a1 - a2
    simp only [h2] at h1
    rw [integral_complex_ofReal] at h1
    have h3 : 0 < ∫ y, 2 * r y ^ 2 ∂μ :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (HasCompactSupport.of_compactSpace _)
        (fun y => by positivity) (by simp [hr1])
    exact h3.ne' (by exact_mod_cast h1)
  obtain ⟨K, c, hK, hc, hpow⟩ := pow_bound μ hsym φ hne
  set S : Set (C(G, ℂ) →L[ℂ] C(G, ℂ)) := Set.range U ∪ {AA μ φ} with hS
  have hScomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro x (⟨h, rfl⟩ | rfl) y (⟨h', rfl⟩ | rfl)
    · exact U_comm h h'
    · exact (AA_mul_U_comm μ φ h).symm
    · exact AA_mul_U_comm μ φ h'
    · rfl
  let u : G → dc S := fun h => ⟨U h, subset_doubleCommutant S (Or.inl ⟨h, rfl⟩)⟩
  let α : dc S := ⟨AA μ φ, subset_doubleCommutant S (Or.inr rfl)⟩
  let a' : dc S := α * ((2 : ℂ) • 1 - u g - u g⁻¹)
  haveI : Nontrivial C(G, ℂ) := ⟨⟨φ, 0, fun h => hne (by rw [h, map_zero])⟩⟩
  obtain ⟨ω, hωn, hωa⟩ := exists_char S hScomm a' K c hK hc hpow
  have hu1 : u 1 = 1 := Subtype.ext U_one
  have humul : ∀ h h', u (h * h') = u h * u h' := fun h h' => Subtype.ext (U_mul h h').symm
  let χ : G →* ℂ := { toFun := fun h => ω (u h), map_one' := by rw [hu1, map_one], map_mul' := fun h h' => by rw [humul, map_mul] }
  have hχ : ∀ h, χ h = ω (u h) := fun _ => rfl
  have hle : ∀ h, ‖χ h‖ ≤ 1 := fun h =>
    (hωn (u h)).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact U_norm h f)
  have hωa' : ω a' = ω α * (2 - χ g - χ g⁻¹) := by
    have e2 : ω ((2 : ℂ) • (1 : dc S)) = 2 := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact ω.commutes 2
    show ω (α * ((2 : ℂ) • 1 - u g - u g⁻¹)) = _
    rw [map_mul, map_sub, map_sub, e2, hχ, hχ]
  have hα : ω α ≠ 0 := fun h => hωa (by rw [hωa', h, zero_mul])
  refine ⟨χ, ?_, fun x => ?_, fun h1 => ?_⟩
  · have hωc : Continuous ω := AddMonoidHomClass.continuous_of_bound ω 1 fun x => by rw [one_mul]; exact hωn x
    have h1 : Continuous fun h : G => (u h * α : dc S) := by
      refine Continuous.subtype_mk ?_ _
      show Continuous fun h : G => U h * AA μ φ
      simp only [translate_mul_averagingOperator]
      exact (AA μ).continuous.comp ((U_cont φ).comp continuous_inv)
    have h2 : ∀ h, χ h = ω (u h * α) / ω α := fun h => by rw [map_mul, mul_div_assoc, div_self hα, mul_one, hχ]
    show Continuous fun h => χ h
    simp only [h2]
    exact (hωc.comp h1).div_const _
  · refine le_antisymm (hle x) ?_
    have h1 : χ x * χ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : ‖χ x‖ * ‖χ x⁻¹‖ = 1 := by rw [← norm_mul, h1, norm_one]
    nlinarith [hle x⁻¹, norm_nonneg (χ x), norm_nonneg (χ x⁻¹)]
  · have h2 : χ g⁻¹ = 1 := by
      have : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rwa [h1, one_mul] at this
    apply hωa
    rw [hωa', h1, h2]
    ring

end GeneralLinearForms.Proofs₂.SeparatingCharacters₂
