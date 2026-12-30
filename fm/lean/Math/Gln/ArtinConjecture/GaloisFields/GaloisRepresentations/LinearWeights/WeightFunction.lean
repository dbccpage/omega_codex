import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.EmbeddingsAtPlace

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup gal_le mem_gal_sqrtField_iff₃ same_smul)

noncomputable section
namespace ArtinGaloisProofs.VertexWeightTable

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma baseField_le_compositum {d6 : I6 d5} (d7 : I7 d6) : d2.k ≤ d7.frakKCompositumM := (baseField_le_extensionField d7).trans le_sup_left

lemma subfieldM_le_compositum {d6 : I6 d5} (d7 : I7 d6) : d6.M ≤ d7.frakKCompositumM := le_sup_right

lemma wf_M (d6 : I6 d5) (d7 : I7 d6) (σ σ' : Qb →+* Ql p) (h : ∀ x ∈ d7.frakKCompositumM, σ x = σ' x) :
    wf d6 σ = wf d6 σ' := by
  obtain ⟨P, hP⟩ := ind_ex σ
  obtain ⟨g, rfl⟩ := ArtinGaloisProofs.DescendedFormWeight.exists_aut σ σ'
  have hg : g ∈ Gal d7.frakKCompositumM := gal_iff.2 fun x hx => σ.injective (h x hx).symm
  have hgi : g⁻¹ ∈ Gal d7.frakKCompositumM := inv_mem hg
  have hP' := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hP g
  rw [wf_eq d6 hP, wf_eq d6 hP']
  have hk : g⁻¹ ∈ Gal d2.k := gal_le (baseField_le_compositum d7) hgi
  have hM : g⁻¹ ∈ Gal d6.M := gal_le (subfieldM_le_compositum d7) hgi
  have e1 : LieOverSamePlace d2.k (g⁻¹ • P) P := same_smul hk P
  have hee : ee d2 d3 (σ.comp (g : Qb →+* Qb)) = ee d2 d3 σ :=
    ee_comp_eq_of_fix_sqt (gal_iff.1 hg _ (baseField_le_compositum d7 ArtinGaloisProofs.DecompositionGroupSplitting.sqrt_l1_mul_l2_mem))
  rw [hee]
  have hPo := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hP
  have c0 : LieOverSamePlace d2.k (g⁻¹ • P) d3.v0 ↔ LieOverSamePlace d2.k P d3.v0 := by
    unfold LieOverSamePlace at e1 ⊢; rw [e1]
  have c1 : LieOverSamePlace d2.k (g⁻¹ • P) d3.v1 ↔ LieOverSamePlace d2.k P d3.v1 := by
    unfold LieOverSamePlace at e1 ⊢; rw [e1]
  by_cases h0 : LieOverSamePlace d2.k P d3.v0
  · obtain ⟨g0, hg0, hg0P⟩ := exists_g d3.o0 hPo h0
    rw [if_pos h0, if_pos (c0.2 h0), label_smul₃ d6 d3.o0 hg0 hg0P hM]
  · rw [if_neg h0, if_neg (mt c0.1 h0)]
    by_cases h1 : LieOverSamePlace d2.k P d3.v1
    · obtain ⟨g0, hg0, hg0P⟩ := exists_g d3.o1 hPo h1
      rw [if_pos h1, if_pos (c1.2 h1), label_smul₃ d6 d3.o1 hg0 hg0P hM]
    · rw [if_neg h1, if_neg (mt c1.1 h1)]

lemma weightFunction_comp_eq_weightZero (d6 : I6 d5) (d7 : I7 d6) {u : Ideal Zb} (hu : LieOverSamePlace d2.k u d3.v0) {τ : Qb →+* Ql p}
    (hτ : Ind τ u) {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hgu : g • u = d3.v0) {s : AbsGaloisRat} (hs : s ∈ Gal d7.kk) :
    wf d6 (τ.comp (s : Qb →+* Qb)) =
      wt0 d3.b d4.κ (ee d2 d3 τ) (toFin (d6.c g + (d2.ω g : ZMod p) * d6.c s)) := by
  have hP := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hτ s
  rw [wf_eq d6 hP]
  have hsk : s⁻¹ ∈ Gal d2.k := gal_le (baseField_le_extensionField d7) (inv_mem hs)
  have e1 : LieOverSamePlace d2.k (s⁻¹ • u) u := same_smul hsk u
  rw [if_pos (show LieOverSamePlace d2.k (s⁻¹ • u) d3.v0 from e1.trans hu), vert d6 d7 d3.o0 hg hgu hs,
    ee_comp_eq_of_fix_sqt (gal_iff.1 hs _ (baseField_le_extensionField d7 ArtinGaloisProofs.DecompositionGroupSplitting.sqrt_l1_mul_l2_mem))]

lemma weightFunction_comp_eq_weightOne (d6 : I6 d5) (d7 : I7 d6) {u : Ideal Zb} (hu : LieOverSamePlace d2.k u d3.v1) {τ : Qb →+* Ql p}
    (hτ : Ind τ u) {g : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hgu : g • u = d3.v1) {s : AbsGaloisRat} (hs : s ∈ Gal d7.kk) :
    wf d6 (τ.comp (s : Qb →+* Qb)) =
      wt1 d3.b d4.κ (ee d2 d3 τ) (toFin (d6.c g + (d2.ω g : ZMod p) * d6.c s)) := by
  have hP := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hτ s
  rw [wf_eq d6 hP]
  have hsk : s⁻¹ ∈ Gal d2.k := gal_le (baseField_le_extensionField d7) (inv_mem hs)
  have e1 : LieOverSamePlace d2.k (s⁻¹ • u) u := same_smul hsk u
  have n0 : ¬ LieOverSamePlace d2.k (s⁻¹ • u) d3.v0 := fun h => d3.ne (h.symm.trans (e1.trans hu))
  rw [if_neg n0, if_pos (show LieOverSamePlace d2.k (s⁻¹ • u) d3.v1 from e1.trans hu), vert d6 d7 d3.o1 hg hgu hs,
    ee_comp_eq_of_fix_sqt (gal_iff.1 hs _ (baseField_le_extensionField d7 ArtinGaloisProofs.DecompositionGroupSplitting.sqrt_l1_mul_l2_mem))]

lemma map_perm {f : Fin p → ℤ} {π : Fin p → Fin p} (hπ : Function.Injective π) :
    Finset.univ.val.map (fun a => f (π a)) = Finset.univ.val.map f := by
  have h1 : Finset.univ.map ⟨π, hπ⟩ = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  have e : Finset.univ.val.map (fun a => f (π a)) = (Finset.univ.map ⟨π, hπ⟩).val.map f := by
    rw [Finset.map_val, Multiset.map_map]; rfl
  rw [e, h1]

lemma omega_cast_eq_one_or_neg_one (g : AbsGaloisRat) : (d2.ω g : ZMod p) = 1 ∨ (d2.ω g : ZMod p) = -1 := by
  unfold I2.ω ArtinGalois.Data.quad
  split_ifs <;> simp

lemma omega_sq (g : AbsGaloisRat) : (d2.ω g : ZMod p) * (d2.ω g : ZMod p) = 1 := by
  rcases omega_cast_eq_one_or_neg_one (d2 := d2) (p := p) g with h | h <;> rw [h] <;> ring

lemma toFin_add_omega_mul_injective (c0 : ZMod p) (g : AbsGaloisRat) :
    Function.Injective fun a : Fin p => toFin (c0 + (d2.ω g : ZMod p) * ((a : ℕ) : ZMod p)) := by
  intro a b h
  have h1 := toFin_inj h
  have h2 : (d2.ω g : ZMod p) * ((a : ℕ) : ZMod p) = (d2.ω g : ZMod p) * ((b : ℕ) : ZMod p) := add_left_cancel h1
  have h3 : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) := by
    have := congrArg (fun z => (d2.ω g : ZMod p) * z) h2
    simp only [← mul_assoc, omega_sq, one_mul] at this
    exact this
  rw [ZMod.natCast_eq_natCast_iff'] at h3
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h3)

end ArtinGaloisProofs.VertexWeightTable
