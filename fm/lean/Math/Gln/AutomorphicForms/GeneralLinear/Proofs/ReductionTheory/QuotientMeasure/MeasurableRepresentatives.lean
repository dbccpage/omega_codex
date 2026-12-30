import Mathlib

open Set Filter Topology

namespace GeneralLinearForms.Proofs₂.QuotientFundamentalDomain

theorem exists_fd {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H)
    (hU : ∃ U ∈ 𝓝 (1 : H), ∀ γ ∈ Γ, γ ∈ U → γ = 1) :
    ∃ D : Set H, MeasurableSet D ∧ ∀ g, ∃! γ : Γ, γ.1 * g ∈ D := by
  obtain ⟨U, hU1, hUΓ⟩ := hU
  obtain ⟨V, hV1, hVU⟩ := exists_nhds_split_inv hU1
  set V0 := interior V with hV0
  have hV0o : IsOpen V0 := isOpen_interior
  have hV01 : (1 : H) ∈ V0 := mem_interior_iff_mem_nhds.2 hV1
  have hV0V : V0 ⊆ V := interior_subset
  let s : H → Set H := fun x => (fun y => y * x⁻¹) ⁻¹' V0
  have hso : ∀ x, IsOpen (s x) := fun x => hV0o.preimage (continuous_mul_const _)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable s hso
  have hcov : ⋃ x, s x = univ := by
    apply eq_univ_of_forall; intro y; exact mem_iUnion.2 ⟨y, by simp [s, hV01]⟩
  have hTn : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : (1 : H) ∈ ⋃ x ∈ T, s x := by rw [hTU, hcov]; trivial
    simp [h] at this
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTn
  let W : ℕ → Set H := fun i => s (f i)
  have hWo : ∀ i, IsOpen (W i) := fun i => hso _
  have hWc : ∀ y, ∃ i, y ∈ W i := by
    intro y
    have : y ∈ ⋃ x ∈ T, s x := by rw [hTU, hcov]; trivial
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 this
    rw [hf] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, hy⟩
  have hWs : ∀ i, ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ g, a * g ∈ W i → b * g ∈ W i → a = b := by
    intro i a ha b hb g h1 h2
    have h3 : a * g * (f i)⁻¹ / (b * g * (f i)⁻¹) ∈ U := hVU _ (hV0V h1) _ (hV0V h2)
    have e : a * g * (f i)⁻¹ / (b * g * (f i)⁻¹) = a * b⁻¹ := by simp [div_eq_mul_inv, mul_assoc]
    rw [e] at h3
    have := hUΓ _ (Γ.mul_mem ha (Γ.inv_mem hb)) h3
    exact mul_inv_eq_one.1 this
  let O : ℕ → Set H := fun j => ⋃ γ : Γ, (fun y => γ.1⁻¹ * y) ⁻¹' W j
  have hOo : ∀ j, IsOpen (O j) := fun j => isOpen_iUnion fun γ => (hWo j).preimage (continuous_const_mul _)
  have hmemO : ∀ j y, y ∈ O j ↔ ∃ γ ∈ Γ, γ⁻¹ * y ∈ W j := by
    intro j y; simp only [O, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨γ, h⟩ => ⟨γ.1, γ.2, h⟩, fun ⟨γ, hγ, h⟩ => ⟨⟨γ, hγ⟩, h⟩⟩
  let D : Set H := ⋃ i, (W i ∩ ⋂ j, ⋂ (_ : j < i), (O j)ᶜ)
  have hmemD : ∀ y, y ∈ D ↔ ∃ i, y ∈ W i ∧ ∀ j < i, y ∉ O j := by
    intro y; simp [D]
  refine ⟨D, MeasurableSet.iUnion fun i => (hWo i).measurableSet.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hOo j).measurableSet.compl), ?_⟩
  intro g
  have hex : ∃ i, ∃ γ ∈ Γ, γ * g ∈ W i := by
    obtain ⟨i, hi⟩ := hWc g; exact ⟨i, 1, Γ.one_mem, by simpa using hi⟩
  classical
  obtain ⟨γ, hγ, hγW⟩ := Nat.find_spec hex
  have hγD : γ * g ∈ D := by
    rw [hmemD]
    refine ⟨Nat.find hex, hγW, fun j hj hO => ?_⟩
    obtain ⟨δ, hδ, hδW⟩ := (hmemO j _).1 hO
    exact Nat.find_min hex hj ⟨δ⁻¹ * γ, Γ.mul_mem (Γ.inv_mem hδ) hγ, by rw [mul_assoc]; exact hδW⟩
  refine ⟨⟨γ, hγ⟩, hγD, ?_⟩
  rintro ⟨γ', hγ'⟩ hD'
  apply Subtype.ext
  simp only
  obtain ⟨i, hi, hi'⟩ := (hmemD _).1 hγD
  obtain ⟨i', hj, hj'⟩ := (hmemD _).1 hD'
  rcases lt_trichotomy i i' with h | h | h
  · exfalso
    apply hj' i h
    rw [hmemO]
    refine ⟨γ' * γ⁻¹, Γ.mul_mem hγ' (Γ.inv_mem hγ), ?_⟩
    have e : (γ' * γ⁻¹)⁻¹ * (γ' * g) = γ * g := by group
    rw [e]; exact hi
  · subst h
    exact hWs i _ hγ' _ hγ g hj hi
  · exfalso
    apply hi' i' h
    rw [hmemO]
    refine ⟨γ * γ'⁻¹, Γ.mul_mem hγ (Γ.inv_mem hγ'), ?_⟩
    have e : (γ * γ'⁻¹)⁻¹ * (γ * g) = γ' * g := by group
    rw [e]; exact hj

end GeneralLinearForms.Proofs₂.QuotientFundamentalDomain
