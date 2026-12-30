import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.AnticyclotomicElement
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.EigenvalueComplexConjugation

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionsMain
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23 ArtinGaloisProofs.ReflectionExistence

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem pick (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c' : AbsGaloisRat} (hc'F : c' ∈ Gal d9.F) :
    ∃ r ∈ Gal (d9.K ⊔ d10.Ω), c' * r ∈ Gal d9.F ∧ d2.ω (c' * r) = -1 := by
  by_cases h : c' (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ)
  · obtain ⟨r, hrF, hr, hω⟩ := refl_exists d9 d10
    refine ⟨r, hr, mul_mem hc'F hrF, ?_⟩
    unfold I2.ω quad at hω ⊢
    refine if_neg fun e => ?_
    have e2 : r (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) :=
      c'.injective (by rw [h]; exact e)
    rw [if_pos e2] at hω
    norm_num at hω
  · refine ⟨1, one_mem _, by simpa using hc'F, ?_⟩
    unfold I2.ω quad
    rw [mul_one, if_neg h]

end ArtinGaloisProofs.ReflectionsMain

open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.ReflectionExistence ArtinGaloisProofs.b1_b23 ArtinGaloisProofs.ReflectionsMain

theorem ArtinGalois.BNodes28.largeImageOddComplexConjugation_holds : ArtinGalois.BNodes28.LargeImageOddComplexConjugation := by
  unfold ArtinGalois.BNodes28.LargeImageOddComplexConjugation
  intro LE IA EC _ AC R1 _ p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  unfold PropB2_4
  intro c hc Pv hPv dW a haW tt htt
  refine ⟨IA p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc Pv hPv dW a haW tt htt,
    ⟨refl_exists d9 d10, fun g hg hgen => gen_open R1 d9 d10 g hg hgen,
      fun O hO hne => gen_dense R1 d9 d10 hc O hO hne⟩, ?_⟩
  intro c' hc'
  have hcF := hc.1
  have hc'Ω : c' ∈ Gal d10.Ω := gal_mem.mpr fun x hx => d10.hΩ.2.2.1 c' hc' x hx
  have hc'F : c' ∈ Gal d9.F := gal_anti d10.hΩ.1 hc'Ω
  obtain ⟨lam, haddK, hcontK, hinvK, hc'inv, h1, hh1, hne1⟩ := LE p d1 d2 d3 d4 d5 d6 d7 d8 d9 c hc c' hc'
  have hKA : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have hnz : ∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let L : AbsGaloisRat → Ql p := fun x => algebraMap ℚ_[p] (Ql p) (lam x)
    have hl : ∀ x ∈ Gal (d9.K ⊔ d6.Mt), ∀ y ∈ Gal (d9.K ⊔ d6.Mt), L (x * y) = L x + L y := by
      intro x hx y hy
      simp only [L, haddK x (gal_anti hKA hx) y (gal_anti hKA hy), map_add]
    have hinvF := inv_of_vanish (p := p) (F_le d9) d10.hΩ.1 d10.hΩ.2.2.2.2.1 d10.hΩ.2.1
      (fun g hg h hh => conj_mem_gal_sup_dihedralField d9 hg hh) hl ⊤ (by simp) (fun h hh => by simp [L, hcon h hh.2])
    have hzero : ∀ h ∈ Gal (d9.K ⊔ d6.Mt), lam h = 0 := by
      intro h hh
      have e1 := hinvF c hcF h hh
      simp only [L, hinvK h (gal_anti hKA hh), map_neg] at e1
      have : (2 : Ql p) * algebraMap ℚ_[p] (Ql p) (lam h) = 0 := by linear_combination -e1
      have e2 := (mul_eq_zero.mp this).resolve_left two_ne_zero
      exact (map_eq_zero_iff _ (algebraMap ℚ_[p] (Ql p)).injective).mp e2
    have := finiteDimensional_sup_dihedralField d9
    have hop := IntermediateField.fixingSubgroup_isOpen (d9.K ⊔ d6.Mt)
    have := Subgroup.quotient_finite_of_isOpen (Gal (d9.K ⊔ d6.Mt)) hop
    have := Subgroup.finiteIndex_of_finite_quotient (H := Gal (d9.K ⊔ d6.Mt))
    obtain ⟨n, hn0, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (H := Gal (d9.K ⊔ d6.Mt)) Subgroup.FiniteIndex.index_ne_zero h1
    have := hzero _ hmem
    rw [additive_on_gal_pow haddK hh1] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hn0.ne' (by exact_mod_cast h)
    · exact hne1 h
  obtain ⟨r, hr, hgF, hω⟩ := pick d9 d10 hc'F
  obtain ⟨hrK, -⟩ := gal_sup.mp hr
  have hg0 : ∀ x ∈ d9.K ⊔ d10.Ω, (c' * r) x = c' x := fun x hx => by
    show c' (r x) = c' x
    rw [gal_mem.mp hr x hx]
  have hginv : ∀ h ∈ Gal d9.K, lam (c' * r * h * (c' * r)⁻¹) = lam h := fun h hh => by
    have e : c' * r * h * (c' * r)⁻¹ = c' * (r * h * r⁻¹) * c'⁻¹ := by group
    rw [e, hc'inv _ (mul_mem (mul_mem hrK hh) (inv_mem hrK)), additive_on_gal_conj haddK hrK hh]
  obtain ⟨h, hH, hlam, hr0, hV⟩ := EC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc Pv hPv dW a haW tt htt c' (c' * r) hc' hgF hω
    hg0 lam haddK hcontK hinvK hginv hnz
  obtain ⟨hHA, hHΩ⟩ := gal_sup.mp hH
  have hc'sq : c' * c' = 1 := by
    ext z
    exact cc_invol hc' z
  have hk : c'⁻¹ * h * c' ∈ Gal (d9.K ⊔ d10.Ω) := by
    have hkA : c'⁻¹ * h * c' ∈ Gal (d9.K ⊔ d6.Mt) := by
      simpa using conj_mem_gal_sup_dihedralField d9 (inv_mem hc'F) hHA
    have hkΩ : c'⁻¹ * h * c' ∈ Gal d10.Ω := mul_mem (mul_mem (inv_mem hc'Ω) hHΩ) hc'Ω
    exact gal_sup.mpr ⟨gal_anti hKA hkA, hkΩ⟩
  have hk2 : c'⁻¹ * h * c' * r ∈ Gal (d9.K ⊔ d10.Ω) := mul_mem hk hr
  have hsqK : (h * (c' * r)) ^ 2 ∈ Gal d9.K := by
    have hK2 := (gal_sup.mp hk2).1
    have e : (h * (c' * r)) ^ 2 =
        c' * (c'⁻¹ * h * c' * r) * c'⁻¹ * (c' * c') * (c'⁻¹ * h * c' * r) := by rw [pow_two]; group
    rw [e, hc'sq, mul_one]
    exact mul_mem (K_conj d9 hc'F hK2) hK2
  refine ⟨h * (c' * r), mul_mem (gal_anti ((F_le d9).trans le_sup_left) hH) hgF, fun x hx => ?_,
    good_of d9 hcF haddK hcontK hinvK hsqK hlam, hr0, hV⟩
  have e : h * (c' * r) = c' * (c'⁻¹ * h * c' * r) := by group
  rw [e]
  show c' ((c'⁻¹ * h * c' * r) x) = c' x
  rw [gal_mem.mp hk2 x hx]
