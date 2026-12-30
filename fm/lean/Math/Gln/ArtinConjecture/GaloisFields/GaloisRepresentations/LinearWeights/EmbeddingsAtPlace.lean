import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.VertexLabels

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup gal_le mem_gal_sqrtField_iff₃ same_smul)

noncomputable section
namespace ArtinGaloisProofs.VertexWeightTable

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma sqrt_generator_ne_zero : sqrtPrimeProduct d2 ≠ 0 := ArtinGaloisProofs.DecompositionGroupSplitting.sq_ne
  (mul_ne_zero (Nat.cast_ne_zero.2 d2.prime.2.2.1.ne_zero) (Nat.cast_ne_zero.2 d2.prime.2.2.2.ne_zero))

lemma embedding_sqrt_eq_or_eq_neg (d3 : I3 p d1 d2) (σ : Qb →+* Ql p) :
    σ (sqrtPrimeProduct d2) = d3.j (sqrtPrimeProduct d2) ∨ σ (sqrtPrimeProduct d2) = -d3.j (sqrtPrimeProduct d2) := by
  have h1 : σ (sqrtPrimeProduct d2) ^ 2 = d3.j (sqrtPrimeProduct d2) ^ 2 := by
    rw [← map_pow, ← map_pow, ArtinGaloisProofs.b1_i3inf.sq_sq, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h1

lemma j_ne (d3 : I3 p d1 d2) : d3.j (sqrtPrimeProduct d2) ≠ -d3.j (sqrtPrimeProduct d2) := by
  intro h
  have h2 : (2 : Ql p) * d3.j (sqrtPrimeProduct d2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · exact sqrt_generator_ne_zero ((map_eq_zero_iff d3.j d3.j.injective).1 h3)

lemma ee_comp_eq_of_fix_sqt {σ : Qb →+* Ql p} {g : AbsGaloisRat} (hg : g (sqrtPrimeProduct d2) = sqrtPrimeProduct d2) :
    ee d2 d3 (σ.comp (g : Qb →+* Qb)) = ee d2 d3 σ := by
  show decide (σ (g (sqrtPrimeProduct d2)) = _) = _
  rw [hg]; rfl

lemma embeddingSign_comp_of_neg {σ : Qb →+* Ql p} {g : AbsGaloisRat} (hg : g (sqrtPrimeProduct d2) = -sqrtPrimeProduct d2) :
    ee d2 d3 (σ.comp (g : Qb →+* Qb)) = !ee d2 d3 σ := by
  show decide (σ (g (sqrtPrimeProduct d2)) = _) = !decide (σ (sqrtPrimeProduct d2) = _)
  rw [hg, map_neg]
  rcases embedding_sqrt_eq_or_eq_neg d3 σ with h | h <;> rw [h] <;> simp [j_ne d3, (j_ne d3).symm]

lemma key {σ : Qb →+* Ql p} {g : AbsGaloisRat} (hg : g ∈ Gal (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))))
    (hne : ∃ x ∈ d2.k, σ x ≠ σ (g x)) : g (sqrtPrimeProduct d2) = -sqrtPrimeProduct d2 := by
  rcases ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg g ((d2.l1 : ℚ) * d2.l2) with h | h
  · exfalso
    obtain ⟨x, hx, hx'⟩ := hne
    have hk : g ∈ Gal d2.k := by
      show g ∈ Gal (d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2))
      exact gal_sup.2 ⟨hg, mem_gal_sqrtField_iff₃.2 h⟩
    exact hx' (by rw [gal_iff.1 hk x hx])
  · exact h

lemma split_gal (d3 : I3 p d1 d2) {P : Ideal Zb} (hP : Over p P) {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt P) :
    g ∈ Gal (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) :=
  gal_iff.2 fun x hx => by simpa using d3.split P hP.1 hP.2 g hg 1 x hx

lemma sup_sqrtField_neg_q2_le : d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ≤ d2.k := le_sup_left

lemma E_le_k : d2.E ≤ d2.k := le_sup_left.trans sup_sqrtField_neg_q2_le

lemma ee_eq_not_of_ne (d3 : I3 p d1 d2) {σ σ' : Qb →+* Ql p} {P P' : Ideal Zb} (hσ : Ind σ P) (hσ' : Ind σ' P') {h : AbsGaloisRat}
    (hh : h ∈ Gal d2.k) (hhP : h • P = P') (hne : ∃ x ∈ d2.k, σ x ≠ σ' x) : ee d2 d3 σ' = !ee d2 d3 σ := by
  have h1 : Ind (σ.comp ((h⁻¹ : AbsGaloisRat) : Qb →+* Qb)) P' := by
    have := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hσ h⁻¹
    rwa [inv_inv, hhP] at this
  obtain ⟨g, rfl⟩ := ArtinGaloisProofs.DescendedFormWeight.exists_aut (σ.comp ((h⁻¹ : AbsGaloisRat) : Qb →+* Qb)) σ'
  have h2 : g⁻¹ • P' = P' := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_uniq (ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp h1 g) hσ'
  have hgD : g ∈ DecompositionGroupAt P' := by
    show g • P' = P'
    conv_lhs => rw [← h2]
    rw [smul_inv_smul]
  have hP' : Over p P' := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hσ'
  have hgE := split_gal d3 hP' hgD
  have hhE : h⁻¹ ∈ Gal (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) := gal_le sup_sqrtField_neg_q2_le (inv_mem hh)
  have e : (σ.comp ((h⁻¹ : AbsGaloisRat) : Qb →+* Qb)).comp (g : Qb →+* Qb) = σ.comp ((h⁻¹ * g : AbsGaloisRat) : Qb →+* Qb) :=
    RingHom.ext fun _ => rfl
  rw [e] at hne ⊢
  exact embeddingSign_comp_of_neg (key (mul_mem hhE hgE) hne)

lemma exists_flip (d3 : I3 p d1 d2) {u : Ideal Zb} (hu : Over p u) : ∃ g ∈ DecompositionGroupAt u, g (sqrtPrimeProduct d2) = -sqrtPrimeProduct d2 := by
  have h1 := d2.prime.2.2.1
  have h2 := d2.prime.2.2.2
  have h12 : d2.l1 ≠ d2.l2 := by
    have h := d2.distinct
    simp at h
    omega
  have nsqQ : ¬ IsSquare ((d2.l1 : ℚ) * d2.l2) := by
    intro hs
    rw [← Nat.cast_mul, Rat.isSquare_natCast_iff] at hs
    exact ArtinGaloisProofs.b1_i3inf.not_sq_prime_mul h1 (fun h => h12 ((Nat.prime_dvd_prime_iff_eq h1 h2).1 h)) hs
  obtain ⟨σ, hσ⟩ : ∃ σ : AbsGaloisRat, σ (sqrtPrimeProduct d2) ≠ sqrtPrimeProduct d2 := by
    by_contra hc
    push Not at hc
    exact nsqQ (ArtinGaloisProofs.b1_i3inf.isSquare_of_fixed hc (ArtinGaloisProofs.b1_i3inf.sq_sq _))
  obtain ⟨g, hg, hgt⟩ := d3.inert.2 u hu.1 hu.2 σ
  exact ⟨g, hg, by rw [hgt _ ArtinGaloisProofs.DihedralCocycleKernel.sq_mem]; exact (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg σ _).resolve_left hσ⟩

lemma exists_ind (d3 : I3 p d1 d2) {u : Ideal Zb} (hu : Over p u)
    (h : LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) : ∃ τ : Qb →+* Ql p, Ind τ u := by
  have hPj : Over p d3.P := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind d3.hP
  have hE : LieOverSamePlace d2.E d3.P u := by
    rcases h with h | h
    · exact (d3.e0.symm.trans (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono E_le_k h).symm)
    · exact (d3.e1.symm.trans (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono E_le_k h).symm)
  obtain ⟨g, _, hg⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds d2.E inferInstance d3.P u hPj.1 hu.1 hE
  refine ⟨d3.j.comp ((g⁻¹ : AbsGaloisRat) : Qb →+* Qb), ?_⟩
  have := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp d3.hP g⁻¹
  rwa [inv_inv, hg] at this

end ArtinGaloisProofs.VertexWeightTable
