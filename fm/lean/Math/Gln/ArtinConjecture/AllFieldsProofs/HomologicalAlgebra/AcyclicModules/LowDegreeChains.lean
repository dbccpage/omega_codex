import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.NakayamaRimLemma

open CategoryTheory Limits Finsupp

variable {G : Type} [Group G] {A B K : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup K]

noncomputable def D1 (ρ : Representation ℤ G A) : (G →₀ A) →ₗ[ℤ] A :=
  Finsupp.lsum ℕ fun g => ρ g⁻¹ - LinearMap.id

noncomputable def D2 (ρ : Representation ℤ G A) : (G × G →₀ A) →ₗ[ℤ] (G →₀ A) :=
  Finsupp.lsum ℕ fun g => lsingle g.2 ∘ₗ ρ g.1⁻¹ - lsingle (g.1 * g.2) + lsingle g.1

noncomputable def D3 (ρ : Representation ℤ G A) : (G × G × G →₀ A) →ₗ[ℤ] (G × G →₀ A) :=
  Finsupp.lsum ℕ fun g => lsingle (g.2.1, g.2.2) ∘ₗ ρ g.1⁻¹ - lsingle (g.1 * g.2.1, g.2.2)
    + lsingle (g.1, g.2.1 * g.2.2) - lsingle (g.1, g.2.1)

def ExactInDegreeOne (ρ : Representation ℤ G A) : Prop := ∀ c, D1 ρ c = 0 → ∃ z, D2 ρ z = c

def ExactInDegreeTwo (ρ : Representation ℤ G A) : Prop := ∀ c, D2 ρ c = 0 → ∃ z, D3 ρ z = c

theorem d1_eq (ρ : Representation ℤ G A) :
    D1 ρ = (groupHomology.d₁₀ (Rep.of ρ)).hom := by
  refine Finsupp.lhom_ext fun g a => ?_
  simp [D1, groupHomology.d₁₀]

theorem d2_eq (ρ : Representation ℤ G A) :
    D2 ρ = (groupHomology.d₂₁ (Rep.of ρ)).hom := by
  refine Finsupp.lhom_ext fun g a => ?_
  simp [D2, groupHomology.d₂₁]

theorem d3_eq (ρ : Representation ℤ G A) :
    D3 ρ = (groupHomology.d₃₂ (Rep.of ρ)).hom := by
  refine Finsupp.lhom_ext fun g a => ?_
  simp [D3, groupHomology.d₃₂]

theorem exactInDegreeOne_of_vanishes (ρ : Representation ℤ G A) (h : ArtinAllFieldsProofs.Dim.Vanishes ρ 0) : ExactInDegreeOne ρ := by
  intro c hc
  have hmem : c ∈ groupHomology.cycles₁ (Rep.of ρ) := by
    rw [d1_eq] at hc
    exact hc
  haveI := ModuleCat.subsingleton_of_isZero (h 1 one_pos)
  obtain ⟨z, hz⟩ :=
    (groupHomology.H1π_eq_zero_iff (A := Rep.of ρ) ⟨c, hmem⟩).1 (Subsingleton.elim _ _)
  exact ⟨z, by rw [d2_eq]; exact hz⟩

theorem exactInDegreeTwo_of_vanishes (ρ : Representation ℤ G A) (h : ArtinAllFieldsProofs.Dim.Vanishes ρ 0) : ExactInDegreeTwo ρ := by
  intro c hc
  have hmem : c ∈ groupHomology.cycles₂ (Rep.of ρ) := by
    rw [d2_eq] at hc
    exact hc
  haveI := ModuleCat.subsingleton_of_isZero (h 2 two_pos)
  obtain ⟨z, hz⟩ :=
    (groupHomology.H2π_eq_zero_iff (A := Rep.of ρ) ⟨c, hmem⟩).1 (Subsingleton.elim _ _)
  exact ⟨z, by rw [d3_eq]; exact hz⟩

noncomputable abbrev mr {α : Type} (f : A →ₗ[ℤ] B) : (α →₀ A) →ₗ[ℤ] (α →₀ B) :=
  Finsupp.mapRange.linearMap f

variable {ρA : Representation ℤ G A} {ρB : Representation ℤ G B} {ρK : Representation ℤ G K}

theorem d1_nat (f : A →ₗ[ℤ] B) (hf : ∀ g x, f (ρA g x) = ρB g (f x)) (c : G →₀ A) :
    D1 ρB (mr f c) = f (D1 ρA c) := by
  suffices h : D1 ρB ∘ₗ mr f = f ∘ₗ D1 ρA from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext fun g a => ?_
  simp [D1, hf]

theorem d2_nat (f : A →ₗ[ℤ] B) (hf : ∀ g x, f (ρA g x) = ρB g (f x)) (c : G × G →₀ A) :
    D2 ρB (mr f c) = mr f (D2 ρA c) := by
  suffices h : D2 ρB ∘ₗ mr f = mr f ∘ₗ D2 ρA from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext fun g a => ?_
  simp only [LinearMap.comp_apply, D2, D3, Finsupp.lsum_single,
    LinearMap.add_apply, LinearMap.sub_apply, lsingle_apply, map_add, map_sub]
  simp [hf]

theorem d3_nat (f : A →ₗ[ℤ] B) (hf : ∀ g x, f (ρA g x) = ρB g (f x)) (c : G × G × G →₀ A) :
    D3 ρB (mr f c) = mr f (D3 ρA c) := by
  suffices h : D3 ρB ∘ₗ mr f = mr f ∘ₗ D3 ρA from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext fun g a => ?_
  simp only [LinearMap.comp_apply, D2, D3, Finsupp.lsum_single,
    LinearMap.add_apply, LinearMap.sub_apply, lsingle_apply, map_add, map_sub]
  simp [hf]

theorem d1_d2 (ρ : Representation ℤ G A) (c : G × G →₀ A) : D1 ρ (D2 ρ c) = 0 := by
  suffices h : D1 ρ ∘ₗ D2 ρ = 0 from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext fun g a => ?_
  simp only [LinearMap.comp_apply, D1, D2, Finsupp.lsum_single, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, lsingle_apply, map_add, map_sub, LinearMap.zero_apply,
    mul_inv_rev, map_mul, Module.End.mul_apply]
  abel

theorem d2_d3 (ρ : Representation ℤ G A) (c : G × G × G →₀ A) : D2 ρ (D3 ρ c) = 0 := by
  suffices h : D2 ρ ∘ₗ D3 ρ = 0 from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext fun g a => ?_
  simp only [LinearMap.comp_apply, D2, D3, Finsupp.lsum_single, LinearMap.add_apply,
    LinearMap.sub_apply, lsingle_apply, map_add, map_sub, LinearMap.zero_apply,
    mul_inv_rev, map_mul, Module.End.mul_apply, mul_assoc]
  abel

theorem mr_mr_of_section {α : Type} (e : B →ₗ[ℤ] A) (s : A →ₗ[ℤ] B) (hs : ∀ a, e (s a) = a)
    (c : α →₀ A) : mr e (mr s c) = c := by
  ext x
  simp [hs]

theorem boundary_mem_of_map_eq_zero (hA : ExactInDegreeOne ρA) (e : B →ₗ[ℤ] A) (he : ∀ g x, e (ρB g x) = ρA g (e x))
    (s : A →ₗ[ℤ] B) (hs : ∀ a, e (s a) = a) (L : Submodule ℤ B)
    (hL : ∀ g x, e x = 0 → ρB g x - x ∈ L) (y : G →₀ B) (hy : e (D1 ρB y) = 0) :
    D1 ρB y ∈ L := by
  obtain ⟨z, hz⟩ := hA (mr e y) (by rw [d1_nat e he]; exact hy)
  have h0 : mr e (y - D2 ρB (mr s z)) = 0 := by
    rw [map_sub, ← d2_nat e he, mr_mr_of_section e s hs, hz, sub_self]
  have h1 : D1 ρB y = D1 ρB (y - D2 ρB (mr s z)) := by
    rw [map_sub, d1_d2, sub_zero]
  rw [h1, D1, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun g _ => ?_
  have h2 : e ((y - D2 ρB (mr s z)) g) = 0 := by simpa using DFunLike.congr_fun h0 g
  simpa using hL g⁻¹ _ h2

theorem exactInDegreeOne_ker (hB : ExactInDegreeOne ρB) (hA : ExactInDegreeTwo ρA) (e : B →ₗ[ℤ] A)
    (he : ∀ g x, e (ρB g x) = ρA g (e x)) (s : A →ₗ[ℤ] B) (hs : ∀ a, e (s a) = a)
    (i : K →ₗ[ℤ] B) (hi : ∀ g x, i (ρK g x) = ρB g (i x)) (r : B →ₗ[ℤ] K)
    (hei : ∀ k, e (i k) = 0) (hri : ∀ k, r (i k) = k) (hir : ∀ b, e b = 0 → i (r b) = b) :
    ExactInDegreeOne ρK := by
  intro c hc
  obtain ⟨z, hz⟩ := hB (mr i c) (by rw [d1_nat i hi, hc, map_zero])
  obtain ⟨w, hw⟩ := hA (mr e z) (by
    rw [d2_nat e he, hz]
    ext g
    simp [hei])
  have h0 : mr e (z - D3 ρB (mr s w)) = 0 := by
    rw [map_sub, ← d3_nat e he, mr_mr_of_section e s hs, hw, sub_self]
  have h2 : mr i (mr r (z - D3 ρB (mr s w))) = z - D3 ρB (mr s w) := by
    ext g
    have h3 : e ((z - D3 ρB (mr s w)) g) = 0 := by simpa using DFunLike.congr_fun h0 g
    simpa using hir _ h3
  refine ⟨mr r (z - D3 ρB (mr s w)), ?_⟩
  have h4 : mr i (D2 ρK (mr r (z - D3 ρB (mr s w)))) = mr i c := by
    rw [← d2_nat i hi, h2, map_sub, d2_d3, sub_zero, hz]
  ext g
  have h5 := congrArg r (DFunLike.congr_fun h4 g)
  simpa [hri] using h5

end ArtinAllFieldsLemmas.NakayamaRimLemma
