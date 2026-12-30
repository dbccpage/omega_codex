import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.exists_reps [Finite σ] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (w₀ : ι₀ → Place p) (τ φ : ι₀ → D.k.toSubgroup), DeepRepresentatives D Z v w₀ τ φ := by
  classical
  have memk : ∀ g : 𝔾 p, g ∈ (D.k : Subgroup (𝔾 p)) ↔
      g ∈ (D.F : Subgroup (𝔾 p)) ∧ g ∈ (D.E.E : Subgroup (𝔾 p)) := fun g => by simp [Setting.k]
  have kF : ∀ g ∈ (D.k : Subgroup (𝔾 p)), g ∈ (D.F : Subgroup (𝔾 p)) := fun g hg => ((memk g).1 hg).1
  have hcF : complexConjugation p ∈ (D.F : Subgroup (𝔾 p)) := by simpa using D.real 1
  have hcE : complexConjugation p ∉ (D.E.E : Subgroup (𝔾 p)) := by simpa using D.E.complex 1
  have hnE := Subgroup.normal_of_index_eq_two D.E.index_eq
  have hDE : ∀ w ∈ pPlaces p, w.D ≤ (D.E.E : Subgroup (𝔾 p)) := by
    intro w hw y hy
    obtain ⟨a, rfl⟩ := Place.char_eq_iff.1 (Eq.trans D.E.v_mem (Eq.symm hw))
    have h1 := hnE.conj_mem _ (D.E.split (Place.mem_D_smul.1 hy)) a
    simpa [mul_assoc] using h1
  have key : ∀ i j, ∀ g ∈ (D.k : Subgroup (𝔾 p)), g • v i ≠ complexConjugation p • v j := by
    intro i j g hg h
    have h1 : ((complexConjugation p)⁻¹ * g) • v i = v j := by rw [mul_smul, h, inv_smul_smul]
    obtain rfl := H.hv.inj i j _ (mul_mem (inv_mem hcF) (kF g hg)) h1
    have h2 : (complexConjugation p)⁻¹ * g ∈ (D.E.E : Subgroup (𝔾 p)) := hDE _ (H.hv.mem i) (Place.mem_D.2 h1)
    have h3 : (complexConjugation p)⁻¹ ∈ (D.E.E : Subgroup (𝔾 p)) := by
      simpa using mul_mem h2 (inv_mem ((memk g).1 hg).2)
    exact hcE (inv_mem_iff.1 h3)
  have hpn : ∀ {w w' : Place p} (g : 𝔾 p), w ∈ pPlaces p → w' ∉ pPlaces p → g • w ≠ w' := by
    intro w w' g hw hw' h
    rw [← h] at hw'
    exact hw' (Place.smul_mem_pPlaces.2 hw)
  have hnp : ∀ {w w' : Place p} (g : 𝔾 p), w ∉ pPlaces p → w' ∈ pPlaces p → g • w ≠ w' := by
    intro w w' g hw hw' h
    rw [← h] at hw'
    exact hw (Place.smul_mem_pPlaces.1 hw')
  have hcv : ∀ i, complexConjugation p • v i ∈ pPlaces p := fun i => Place.smul_mem_pPlaces.2 (H.hv.mem i)
  have hPS : IsPrimeSet ((D.k : LimitField p) : Subgroup (𝔾 p)) Z := by
    refine ⟨?_, H.hZ.finite⟩
    intro g hg w hw
    exact H.hZF g (kF g hg) w hw
  obtain ⟨N, u, hu⟩ := ArtinSoluble.IsPrimeSet.exists_reps (K := D.k) hPS
  let ι₀ := {i // u i ∉ pPlaces p}
  have hmv : ∀ i : ι₀, (u i.1).IsMoving ∧ (u i.1).D ≤ D.Γ := fun i =>
    (H.hZA _ (hu.mem i.1)).resolve_left i.2
  choose τ hτ using fun i : ι₀ => Place.exists_isTau D.k i.2
  choose φ hφ using fun i : ι₀ => Place.exists_isFrob D.k (u i.1)
  refine ⟨ι₀, Fintype.ofFinite ι₀, fun i => u i.1, fun i => ⟨τ i, (hτ i).1.2⟩, fun i => ⟨φ i, (hφ i).1⟩,
    ⟨⟨?_, ?_, ?_⟩, fun i => ⟨⟨(hmv i).1, hτ i, hφ i⟩, (hmv i).1, ?_⟩, fun i => (hmv i).2⟩⟩
  · rintro (i | i | i)
    · exact H.hZ.pPlaces_subset (H.hv.mem i)
    · exact H.hZF _ hcF _ (H.hZ.pPlaces_subset (H.hv.mem i))
    · exact hu.mem i.1
  · intro w hw
    rcases H.hZA w hw with hwp | ⟨hwm, -⟩
    · obtain ⟨i, g, hg, rfl⟩ := H.hv.surj w hwp
      by_cases hgE : g ∈ (D.E.E : Subgroup (𝔾 p))
      · exact ⟨Sum.inl i, g, (memk g).2 ⟨hg, hgE⟩, rfl⟩
      · refine ⟨Sum.inr (Sum.inl i), g * (complexConjugation p)⁻¹, (memk _).2 ⟨mul_mem hg (inv_mem hcF), ?_⟩, ?_⟩
        · exact (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2
            (iff_of_false hgE fun h => hcE (inv_mem_iff.1 h))
        · show (g * (complexConjugation p)⁻¹) • complexConjugation p • v i = g • v i
          rw [smul_smul, inv_mul_cancel_right]
    · obtain ⟨i, g, hg, rfl⟩ := hu.surj w hw
      have hi : u i ∉ pPlaces p := fun h => hwm.not_mem_pPlaces (Place.smul_mem_pPlaces.2 h)
      exact ⟨Sum.inr (Sum.inr ⟨i, hi⟩), g, hg, rfl⟩
  · rintro (i | i | i) (j | j | j) g hg h <;> simp only [W, Sum.elim_inl, Sum.elim_inr] at h
    · rw [H.hv.inj i j g (kF g hg) h]
    · exact (key i j g hg h).elim
    · exact (hpn g (H.hv.mem i) j.2 h).elim
    · exact (key j i g⁻¹ (inv_mem hg) (by rw [← h, inv_smul_smul])).elim
    · have h1 : ((complexConjugation p)⁻¹ * g * complexConjugation p) • v i = v j := by rw [mul_smul, mul_smul, h, inv_smul_smul]
      rw [H.hv.inj i j _ (mul_mem (mul_mem (inv_mem hcF) (kF g hg)) hcF) h1]
    · exact (hpn g (hcv i) j.2 h).elim
    · exact (hnp g i.2 (H.hv.mem j) h).elim
    · exact (hnp g i.2 (hcv j) h).elim
    · rw [Subtype.ext (hu.inj _ _ g hg h)]
  · intro y hy
    have h1 := (hmv i).2 (Subgroup.mem_inf.1 hy).1
    simp only [Setting.Γ, Subgroup.mem_inf] at h1
    exact h1.2

end ArtinAllFieldsProofs.OrderLiftingStep
