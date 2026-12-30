import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.SquareFormula
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ReflectionFixedIndex
open scoped Classical
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem dense_v (hR : ArtinGalois.BNodes18.ConjDistinctR0) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c' g₀ : AbsGaloisRat}
    (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hg₀F : g₀ ∈ Gal d9.F) (hg₀ : ∀ x ∈ d9.K ⊔ d10.Ω, g₀ x = c' x) (hω : d2.ω g₀ = -1)
    {tt : Fin p → AbsGaloisRat} (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {a : Fin p}
    (hfix : ∀ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), ∀ b,
      c'⁻¹ * (tt a)⁻¹ * (h * g₀) * tt b ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) → b ≠ a) :
    ∀ O : Set AbsGaloisRat, IsOpen O → (O ∩ (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat)).Nonempty →
      ∃ h ∈ O ∩ (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat), ArtinGaloisProofs.HodgeTateWeightRelation.v d8 (tt a) ((h * g₀) * (h * g₀)) ≠ 1 := by
  rintro O hO ⟨h0, hO0, hS0⟩
  by_cases hv : ArtinGaloisProofs.HodgeTateWeightRelation.v d8 (tt a) ((h0 * g₀) * (h0 * g₀)) ≠ 1
  · exact ⟨h0, ⟨hO0, hS0⟩, hv⟩
  have hv := not_not.mp hv
  obtain ⟨E, hE, hEO⟩ := nbhd_basis hO hO0
  obtain ⟨hGF, -, -, hGK, hGG⟩ := G_facts d9 d10 hc' hg₀F hg₀ hω hS0
  have hεG : c'⁻¹ * (h0 * g₀) ∈ Gal (d2.k ⊔ d9.F) := gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.kF_le_K d9) (c'invG d9 hGK)
  obtain ⟨b, hb⟩ := perm_ex d9 (cc_F d9 d10 hc') hεG htt a
  have hba := hfix h0 hS0 b hb
  obtain ⟨u, hu, hne⟩ := hR p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 tt htt a b (Ne.symm hba) E hE
  obtain ⟨huE, huS⟩ := Subgroup.mem_inf.mp hu
  refine ⟨h0 * u, ⟨hEO u huE, mul_mem hS0 huS⟩, ?_⟩
  have h0KM := (gal_sup.mp hS0).1
  have huKM := (gal_sup.mp huS).1
  have hA : h0 * u * h0⁻¹ ∈ Gal (d9.K ⊔ d6.Mt) := mul_mem (mul_mem h0KM huKM) (inv_mem h0KM)
  have hB : (h0 * g₀) * (h0 * u * h0⁻¹) * (h0 * g₀)⁻¹ ∈ Gal (d9.K ⊔ d6.Mt) := conj_mem_gal_sup_dihedralField d9 hGF hA
  rw [sq_split, ArtinGaloisProofs.HodgeTateWeightRelation.v_mul d9 (htt.1 a) (mul_mem hA hB) hGG, ArtinGaloisProofs.HodgeTateWeightRelation.v_mul d9 (htt.1 a) hA hB,
    v_conj_self d9 (htt.1 a) h0KM huKM, v_rel d9 hc' (gal_anti (ArtinGaloisProofs.HodgeTateWeightRelation.compositum_le_base_sup_auxiliaryField_sup d9) hb) (htt.1 b) hA,
    v_conj_self d9 (htt.1 b) h0KM huKM, hv, mul_one]
  intro h1
  apply hne
  apply ArtinGaloisProofs.InducedMonomialMatrix.psi_ext
  exact (mul_inv_eq_one₀ (ArtinGaloisProofs.InducedMonomialMatrix.psi_ne _)).mp h1

theorem exists_mem_open_conj_sq_ne_zero (hWd : ArtinGalois.BNodes18.ConjDistinctW) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c c' g₀ : AbsGaloisRat}
    (hc : d9.IsAdaptedConjugation c) {Pv : Ideal Zb} (hPv : SmallV d8 Pv) {dW : ℕ} {aw : AbsGaloisRat → Fin dW → ℤ_[p]}
    (hW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW aw)
    (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (hg₀F : g₀ ∈ Gal d9.F) (hg₀ : ∀ x ∈ d9.K ⊔ d10.Ω, g₀ x = c' x) (hω : d2.ω g₀ = -1)
    {tt : Fin p → AbsGaloisRat} (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {a : Fin p}
    (hfix : ∀ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), ∀ b,
      c⁻¹ * (tt a)⁻¹ * (h * g₀) * tt b ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) → b ≠ a) :
    ∀ O : Set AbsGaloisRat, IsOpen O → (O ∩ (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat)).Nonempty →
      ∃ h ∈ O ∩ (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat), aw ((tt a)⁻¹ * ((h * g₀) * (h * g₀)) * tt a) ≠ 0 := by
  rintro O hO ⟨h0, hO0, hS0⟩
  by_cases hv : aw ((tt a)⁻¹ * ((h0 * g₀) * (h0 * g₀)) * tt a) ≠ 0
  · exact ⟨h0, ⟨hO0, hS0⟩, hv⟩
  have hv := not_not.mp hv
  obtain ⟨E, hE, hEO⟩ := nbhd_basis hO hO0
  obtain ⟨hGF, -, -, hGK, hGG⟩ := G_facts d9 d10 hc' hg₀F hg₀ hω hS0
  have hεG : c⁻¹ * (h0 * g₀) ∈ Gal (d2.k ⊔ d9.F) := inv_conj_mul_mem_gal_sup d9 hc hc' hGF hGK
  obtain ⟨b, hb⟩ := perm_ex d9 hc.1 hεG htt a
  have hba := hfix h0 hS0 b hb
  obtain ⟨u, hu, hne⟩ := hWd p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c Pv dW aw tt hc hPv hW htt a b (Ne.symm hba) E hE
  obtain ⟨huE, huS⟩ := Subgroup.mem_inf.mp hu
  refine ⟨h0 * u, ⟨hEO u huE, mul_mem hS0 huS⟩, ?_⟩
  have h0KM := (gal_sup.mp hS0).1
  have huKM := (gal_sup.mp huS).1
  have hA : h0 * u * h0⁻¹ ∈ Gal (d9.K ⊔ d6.Mt) := mul_mem (mul_mem h0KM huKM) (inv_mem h0KM)
  have hB : (h0 * g₀) * (h0 * u * h0⁻¹) * (h0 * g₀)⁻¹ ∈ Gal (d9.K ⊔ d6.Mt) := conj_mem_gal_sup_dihedralField d9 hGF hA
  rw [sq_split, aw_conj_mul_three d9 hW (htt.1 a) hA hB hGG, aw_conj_invariant d9 hW (htt.1 a) h0KM huKM,
    aw_conj_eq_neg d9 hW hb (htt.1 b) hA, aw_conj_invariant d9 hW (htt.1 b) h0KM huKM, hv, add_zero, ← sub_eq_add_neg]
  intro h1
  exact hne (sub_eq_zero.mp h1)

theorem rootMultiplicity_one_charpoly_diagonal {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (d : Fin n → R) (i0 : Fin n) (h0 : d i0 = 1)
    (h1 : ∀ i, i ≠ i0 → d i ≠ 1) : (Matrix.diagonal d).charpoly.rootMultiplicity 1 = 1 := by
  rw [Matrix.charpoly_diagonal]
  have e : (∏ i, (Polynomial.X - Polynomial.C (d i)) : Polynomial R) =
      ((Finset.univ.val.map d).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [e, ← Polynomial.count_roots, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_map]
  have hs : Multiset.filter (fun a => 1 = d a) (Finset.univ : Finset (Fin n)).val = ({i0} : Finset (Fin n)).val := by
    rw [← Finset.filter_val]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_contra hne; exact h1 i hne h.symm
    · rintro rfl; exact h0.symm
  rw [hs]
  simp

theorem Xs_at_zero {d : ℕ} : ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (p := p) (0 : Fin d → ℤ_[p]) = 1 := by
  have h := ArtinGaloisProofs.InducedMonomialMatrix.binomialProductSeriesModP_add (p := p) (0 : Fin d → ℤ_[p]) 0
  rw [add_zero] at h
  have h2 : ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (p := p) (0 : Fin d → ℤ_[p]) * 1 =
      ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (p := p) (0 : Fin d → ℤ_[p]) * ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (p := p) 0 := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ (ArtinGaloisProofs.InducedMonomialMatrix.universalCharacter_Xs_ne_zero _) h2).symm

theorem Xs_ne_one_of_ne_zero {d : ℕ} {w : Fin d → ℤ_[p]} (hw : w ≠ 0) : ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (p := p) w ≠ 1 := fun h =>
  hw (ArtinGaloisProofs.InducedMonomialMatrix.eq_of_Xs_eq (h.trans Xs_at_zero.symm))

end ArtinGaloisProofs.ReflectionFixedIndex
