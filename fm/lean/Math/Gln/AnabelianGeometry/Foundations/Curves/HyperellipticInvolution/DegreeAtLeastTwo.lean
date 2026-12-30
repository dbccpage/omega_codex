import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.BoundStatement
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusTwo

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace PoleDegreeBound

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_transcendental_of_two_le_finrank_riemannRochSpace (hF : IsFunField k F) (D : HDiv k F) (hL : 2 ≤ Module.finrank k (LSp D))
    [FiniteDimensional k (LSp D)] : ∃ φ : F, InL D φ ∧ Transcendental k φ := by
  by_contra h
  push Not at h
  have hle : LSp D ≤ Submodule.span k {(1 : F)} := by
    intro f hf
    have hc := hF.2.2 f (by
      by_contra ht
      exact h f ((K.mem_riemannRochSpace_iff_inL₇ D f).1 hf) ht)
    obtain ⟨c, rfl⟩ := hc
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank k (Submodule.span k {(1 : F)}) = 1 := finrank_span_singleton one_ne_zero
  omega

theorem pole_le (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {φ : F} {D Dφ : HDiv k F}
    (hD : 0 ≤ D) (hφ : InL D φ) (hDφ : IsDivOf k F φ Dφ) : O.DivisorPolePart₂ Dφ ≤ D := by
  intro V
  have h1 := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hDφ D).1 hφ V
  have h2 := hD V
  simp only [O.DivisorPolePart₂, Finsupp.mapRange_apply]
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
  omega

theorem deg_bound [IsAlgClosed k] (hF : IsFunField k F) {φ : F} {D : HDiv k F} (hD : 0 ≤ D)
    (hφ : InL D φ) (ht : Transcendental k φ) :
    FiniteDimensional (IntermediateField.adjoin k {φ}) F ∧
      (Module.finrank (IntermediateField.adjoin k {φ}) F : ℤ) ≤ D.deg := by
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨⟨Dφ, hDφ⟩, h⟩ := K.poleDegreeEqFieldDegree_holds k F hF φ ht
  obtain ⟨hfd, heq⟩ := h Dφ hDφ
  exact ⟨hfd, heq ▸ deg_mono (pole_le hu hD hφ hDφ)⟩

theorem two_le (hM : MCa) [IsAlgClosed k] (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g)
    (h1 : 1 ≤ g) {x : F} (hx : Transcendental k x) :
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
      2 ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨⟨Dx, hDx⟩, h⟩ := K.poleDegreeEqFieldDegree_holds k F hF x hx
  obtain ⟨hfd, heq⟩ := h Dx hDx
  refine ⟨hfd, ?_⟩
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {x}) F := Module.finrank_pos
  by_contra hlt
  have h1' : Module.finrank (IntermediateField.adjoin k {x}) F = 1 := by omega
  obtain ⟨n, hn⟩ := GenusExistsTwo.genEx k F inferInstance hF
  have e := GenusAscent.genus_unique hg hn
  subst e
  have hP0 : 0 ≤ O.DivisorPolePart₂ Dx := by
    intro V
    simp only [O.DivisorPolePart₂, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hxP : x ∈ LSp (O.DivisorPolePart₂ Dx) := by
    rw [K.mem_riemannRochSpace_iff_inL₇, ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hDx]
    intro V
    simp only [O.DivisorPolePart₂, Finsupp.mapRange_apply]
    omega
  have h1P : (1 : F) ∈ LSp (O.DivisorPolePart₂ Dx) := by
    rw [K.mem_riemannRochSpace_iff_inL₇]; exact inL_one hP0
  have hdeg : (O.DivisorPolePart₂ Dx).deg = ((1 : ℕ) : ℤ) := by rw [← heq, h1']
  have hli : LinearIndependent k (fun a : ℕ × Fin 1 => x ^ a.1 * (1 : F) ^ (a.2 : ℕ)) := by
    have e : (fun a : ℕ × Fin 1 => x ^ a.1 * (1 : F) ^ (a.2 : ℕ)) =
        (fun i : ℕ => x ^ i) ∘ (Equiv.prodUnique ℕ (Fin 1)) := by
      funext a; simp [Equiv.prodUnique]
    rw [e]
    exact (lin_pow hx).comp _ (Equiv.prodUnique ℕ (Fin 1)).injective
  have := hM k F inferInstance hF n 1 x 1 _ _ hn le_rfl hP0 hP0 hdeg hdeg hxP h1P hli
  simp at this
  omega

end PoleDegreeBound

end PadicSections.G.Mv
