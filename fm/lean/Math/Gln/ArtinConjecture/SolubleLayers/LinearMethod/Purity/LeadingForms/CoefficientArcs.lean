import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.LeadingForm
noncomputable section
namespace ArtinSoluble.L.Purity₂.Site
variable {p : ℕ} [Fact p.Prime] {C ι κ : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [Fintype ι] [DecidableEq ι] {Z : Sys p C} {E : Site Z ι} {L : Subgroup (𝔾 p)} {χ : 𝔾 p → Cˣ}
  [Fintype κ] [DecidableEq κ] {w : κ → Marked p}

theorem exists_corners (f : E.Fld L) (t : E.Thru χ) (r : E.Reps L w) (sp : ∀ i, (w i).φ ∈ L) {x} (hx : Inv L x) : ∃ A, E.IsLead L χ w x A ∧
    ∀ (J : Finset κ) (y : 𝔾 p → ℤ_[p]), IsHom L E.T y → TrivAt L (pPlaces p) y → (∀ i, y (w i).τ = if i ∈ J then 1 else 0) →
      (∀ i, y (w i).φ = if i ∈ J then 0 else -1) → Crys.Lead (fun ξ => Z.z L E.T (χ * tw y ξ) x) (Fintype.card κ) (A J) := by
  obtain ⟨A, k⟩ := (f.fac t).exists_form r (.refl κ) (fun _ _ _ _ => rfl) hx (d := 1) fun i => by
    obtain ⟨d, dv, h⟩ := f.deg (r.mem i)
    rwa [Nat.dvd_one.1 ((dv 1).1 (pow_mem (sp i) 1))] at h
  refine ⟨A, fun y a => ?_, fun J y a b τ φ => ?_⟩
  · simpa [G.ev] using k y ⟨a.hom, a.triv⟩ 1 fun i => by simpa using a.frob _ (r.mem i) 1 (pow_mem (sp i) 1)
  have e (P : Prop) [Decidable P] : algebraMap ℚ_[p] C (if P then 1 else 0 : ℤ_[p]) = if P then 1 else 0 := by split_ifs <;> simp
  have := k y ⟨a, b⟩ (fun i => if i ∈ Jᶜ then 1 else 0) fun i => by by_cases h : i ∈ J <;> simp [φ, h]
  simp only [Function.Embedding.refl_apply, τ, e, Finset.prod_boole, ite_zero_mul_ite_zero, ← Finset.subset_iff, Finset.compl_subset_compl,
    ← subset_antisymm_iff] at this
  simpa using this

end ArtinSoluble.L.Purity₂.Site
