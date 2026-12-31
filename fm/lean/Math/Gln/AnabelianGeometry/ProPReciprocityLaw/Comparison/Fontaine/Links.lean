import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Parts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix Family ProP.Count

variable {g p e : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ}

variable (ι) in
theorem Parts.keeps_iff {r : ℕ} (R : Summand Ω r) (f : Mat (g + g) ℂ) (X : Mat r ℂ) :
    R.Keeps f X ↔ ∀ v, ((firstKind f).map ι * R.incl.map ι) *ᵥ v = 0 →
      ((firstKind f).map ι * R.incl.map ι * X.map ι) *ᵥ v = 0 := by
  rw [ι.surjective.comp_left.forall]
  simp only [Summand.Keeps, funext_iff, mulVec, dotProduct, Matrix.mul_apply, map_apply,
    Function.comp_apply, Pi.zero_apply, ← _root_.map_mul, ← map_sum, ι.map_eq_zero_iff]

theorem HasPeriodMatrices.compares (h : HasPeriodMatrices ι Ω e f τ) (hp : p ≠ 2)
    (hΩ : IsPeriodMatrix Ω) (hτ : IsLocal ι τ)
    (hf : ∀ k ≤ e, ∃ c : ℂ_[p], c ≠ 0 ∧
      ((f k).map ι)ᵀ * riemannForm ℂ_[p] g * (f k).map ι = c • riemannForm ℂ_[p] g) :
    Compares ι Ω τ e f := by
  intro r R R' i i' hr full link
  have := Fin.nontrivial_iff_two_le.2 hr
  have hR := (hτ.normalises.isFull_shift i).1 (link.symm.isFull full)
  have hR' := (hτ.normalises.isFull_shift i').1 full
  obtain ⟨F, hF⟩ := link
  obtain ⟨S, hS, span⟩ := Parts.exists_finset R
  obtain ⟨S', hS', span'⟩ := Parts.exists_finset R'
  obtain ⟨H, B, _, _, P, W, M, hH, hN, hM⟩ := h _ hF (S ∪ S') (Finset.forall_mem_union.2 ⟨hS, hS'⟩)
  obtain ⟨_, _, hA⟩ := Parts.exists_arePeriods R hp hΩ hM hH hf hR
    (Submodule.span_mono (Set.image_mono (by simp)) span)
  obtain ⟨_, _, hA'⟩ := Parts.exists_arePeriods R' hp hΩ hM hH hf hR'
    (Submodule.span_mono (Set.image_mono (by simp)) span')
  obtain ⟨_, _, hA⟩ := hA.conjugate i
  obtain ⟨_, _, hA'⟩ := hA'.conjugate i'
  obtain ⟨u, hu⟩ := hA.exists_keeps hA' (f := F) fun σ hσ => hN hσ
  let κ : Mat r ℂ ≃+ Mat r ℂ_[p] := ι.toAddEquiv.mapMatrix
  have hκ (c : ℂ) (X) : κ (c • X) = ι c • κ X := Matrix.ext fun _ _ => ι.map_mul _ _
  refine ⟨(κ.trans (u.toAddEquiv.trans κ.symm)).toLinearEquiv fun c X => κ.injective (by simp [hκ]),
    fun k hk hk' X hX => (Parts.keeps_iff ι _ _ _).2 ?_⟩
  have := hu k hk hk' (κ X) ((Parts.keeps_iff ι _ _ _).1 hX)
  rwa [← κ.apply_symm_apply (u (κ X))] at this

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
