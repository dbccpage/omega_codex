import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.WeightFunction
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.LinearDataChebotarev

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8 Cosets IsCMSubfield UnrIn SplitIn stepWeights)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup gal_le mem_gal_sqrtField_iff₃ same_smul)

noncomputable section
namespace ArtinGaloisProofs.VertexWeightTable

def PieceA : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), IsCMSubfield d7.frakKCompositumM ∧ UnrIn d7.frakKCompositumM p

def PieceC : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), ∃ s : Fin p → AbsGaloisRat, Cosets d7.kk d7.frakKCompositumM s ∧ ∀ a : Fin p, d6.c (s a) = ((a : ℕ) : ZMod p)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma map_weightFunction_eq_stepWeights (d6 : I6 d5) (d7 : I7 d6) (s : Fin p → AbsGaloisRat) (hs : ∀ a, s a ∈ Gal d7.kk)
    (hc : ∀ a : Fin p, d6.c (s a) = ((a : ℕ) : ZMod p)) (u : Ideal Zb) (hu : Over p u)
    (h : LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) (τ : Qb →+* Ql p) (hτ : Ind τ u) :
    (Finset.univ.val.map fun a => wf d6 (τ.comp (s a : Qb →+* Qb))) = stepWeights d3.b d4.κ := by
  rcases h with h | h
  · obtain ⟨g, hg, hgu⟩ := exists_g d3.o0 hu h
    have e : (fun a => wf d6 (τ.comp (s a : Qb →+* Qb))) =
        fun a : Fin p => wt0 d3.b d4.κ (ee d2 d3 τ) (toFin (d6.c g + (d2.ω g : ZMod p) * ((a : ℕ) : ZMod p))) := by
      funext a; rw [weightFunction_comp_eq_weightZero d6 d7 h hτ hg hgu (hs a), hc a]
    rw [e]
    exact (map_perm (f := wt0 d3.b d4.κ (ee d2 d3 τ)) (toFin_add_omega_mul_injective (d2 := d2) (d6.c g) g)).trans
      (map_weightZero_eq_Icc d3.hb _ _)
  · obtain ⟨g, hg, hgu⟩ := exists_g d3.o1 hu h
    have e : (fun a => wf d6 (τ.comp (s a : Qb →+* Qb))) =
        fun a : Fin p => wt1 d3.b d4.κ (ee d2 d3 τ) (toFin (d6.c g + (d2.ω g : ZMod p) * ((a : ℕ) : ZMod p))) := by
      funext a; rw [weightFunction_comp_eq_weightOne d6 d7 h hτ hg hgu (hs a), hc a]
    rw [e]
    exact (map_perm (f := wt1 d3.b d4.κ (ee d2 d3 τ)) (toFin_add_omega_mul_injective (d2 := d2) (d6.c g) g)).trans
      (map_weightOne_eq_Icc d3.hb _ _)

lemma exists_place_weightFunction_eq_neg (d6 : I6 d5) (d7 : I7 d6) (s : Fin p → AbsGaloisRat) (hs : ∀ a, s a ∈ Gal d7.kk)
    (hc : ∀ a : Fin p, d6.c (s a) = ((a : ℕ) : ZMod p)) (u : Ideal Zb) (hu : Over p u)
    (h0 : LieOverSamePlace d2.k u d3.v0) :
    ∃ Pv : Ideal Zb, Over p Pv ∧ LieOverSamePlace d7.kk Pv u ∧
      (∀ σ : Qb →+* Ql p, ∀ P, Ind σ P → LieOverSamePlace d7.frakKCompositumM P Pv → wf d6 σ = -(d3.b * d4.κ : ℤ)) := by
  obtain ⟨τ, hτ⟩ := exists_ind d3 hu (Or.inl h0)
  obtain ⟨g, hg, hgu⟩ := exists_g d3.o0 hu h0
  set a0 : Fin p := toFin (-(d2.ω g : ZMod p) * d6.c g)
  have hPv := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hτ (s a0)
  have hPvo : Over p ((s a0)⁻¹ • u) := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hPv
  have hsk : (s a0)⁻¹ ∈ Gal d7.kk := inv_mem (hs a0)
  have hskp : s a0 ∈ Gal d2.kp := gal_le (ArtinGaloisProofs.InducedRepresentationBreaks.plusField_le_extensionField d7) (hs a0)
  have hlab : lab d6 d3.v0 ((s a0)⁻¹ • u) = 0 := by
    rw [vert d6 d7 d3.o0 hg hgu (hs a0), hc a0, toFin_cast]
    linear_combination (-(d6.c g)) * (omega_sq (d2 := d2) (p := p) g)
  refine ⟨(s a0)⁻¹ • u, hPvo, same_smul hsk u, ?_⟩
  intro σ P hσ hPPv
  have hPo := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hσ
  obtain ⟨h, hh, hhP⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds d7.frakKCompositumM (ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_compositum d7) ((s a0)⁻¹ • u) P
    hPvo.1 hPo.1 hPPv.symm
  rw [wf_eq d6 hσ]
  have hPk : LieOverSamePlace d2.k P d3.v0 := Eq.trans (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono (baseField_le_compositum d7) hPPv)
    (Eq.trans (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono (baseField_le_extensionField d7) (same_smul hsk u)) h0)
  rw [if_pos hPk, ← hhP, label_smul₃ d6 d3.o0 (g := g * s a0) (mul_mem hg hskp)
    (by rw [mul_smul, smul_inv_smul, hgu]) (gal_le (subfieldM_le_compositum d7) hh), hlab]
  exact weightZero_of_eq_zero _ _ _ _ toFin_zero

lemma exists_embedding_wf_lt (d6 : I6 d5) (d7 : I7 d6) (s : Fin p → AbsGaloisRat) (hs : ∀ a, s a ∈ Gal d7.kk)
    (hc : ∀ a : Fin p, d6.c (s a) = ((a : ℕ) : ZMod p)) (u : Ideal Zb) (hu : Over p u)
    (h : LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) (I : Finset (Fin p))
    (hI0 : LieOverSamePlace d2.k u d3.v0 → 1 < I.card) (hI1 : 0 < I.card) (hI2 : I.card < p) :
    ∃ τ : Qb →+* Ql p, Ind τ u ∧ ∃ a ∈ I, ∃ a' ∉ I,
      wf d6 (τ.comp (s a' : Qb →+* Qb)) < wf d6 (τ.comp (s a : Qb →+* Qb)) := by
  obtain ⟨τ0, hτ0⟩ := exists_ind d3 hu h
  obtain ⟨dd, hdd, hddt⟩ := exists_flip d3 hu
  have hτ1 : Ind (τ0.comp (dd : Qb →+* Qb)) u := by
    have := ArtinGaloisProofs.CharacterHodgeTateWeights.ind_comp hτ0 dd
    rwa [inv_smul_eq_iff.2 (MulAction.mem_stabilizer_iff.1 hdd).symm] at this
  have hee1 : ee d2 d3 (τ0.comp (dd : Qb →+* Qb)) = !ee d2 d3 τ0 := embeddingSign_comp_of_neg hddt
  have pick : ∀ e : Bool, ∃ τ, Ind τ u ∧ ee d2 d3 τ = e := by
    intro e
    by_cases he : ee d2 d3 τ0 = e
    · exact ⟨τ0, hτ0, he⟩
    · refine ⟨_, hτ1, ?_⟩
      rw [hee1]
      cases e <;> simp_all
  have hb1 : 1 ≤ d3.b := by have := d3.hb; have := d3.ge7; omega
  rcases h with h0 | h1
  · obtain ⟨g, hg, hgu⟩ := exists_g d3.o0 hu h0
    have hπ := toFin_add_omega_mul_injective (d2 := d2) (d6.c g) g
    obtain ⟨e, x, hx, x', hx', hlt⟩ := exists_weightZero_lt d3.hb hb1 d4.pos (I.map ⟨_, hπ⟩)
      (by rw [Finset.card_map]; exact hI0 h0) (by rw [Finset.card_map]; exact hI2)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨a', rfl⟩ := (Finite.injective_iff_surjective.1 hπ) x'
    obtain ⟨τ, hτ, hτe⟩ := pick e
    refine ⟨τ, hτ, a, ha, a', fun ha' => hx' (Finset.mem_map_of_mem _ ha'), ?_⟩
    rw [weightFunction_comp_eq_weightZero d6 d7 h0 hτ hg hgu (hs a), weightFunction_comp_eq_weightZero d6 d7 h0 hτ hg hgu (hs a'), hc, hc, hτe]
    exact hlt
  · obtain ⟨g, hg, hgu⟩ := exists_g d3.o1 hu h1
    have hπ := toFin_add_omega_mul_injective (d2 := d2) (d6.c g) g
    obtain ⟨e, x, hx, x', hx', hlt⟩ := exists_weightOne_lt (b := d3.b) d4.pos (I.map ⟨_, hπ⟩)
      (by rw [Finset.card_map]; exact hI1) (by rw [Finset.card_map]; exact hI2)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨a', rfl⟩ := (Finite.injective_iff_surjective.1 hπ) x'
    obtain ⟨τ, hτ, hτe⟩ := pick e
    refine ⟨τ, hτ, a, ha, a', fun ha' => hx' (Finset.mem_map_of_mem _ ha'), ?_⟩
    rw [weightFunction_comp_eq_weightOne d6 d7 h1 hτ hg hgu (hs a), weightFunction_comp_eq_weightOne d6 d7 h1 hτ hg hgu (hs a'), hc, hc, hτe]
    exact hlt

end ArtinGaloisProofs.VertexWeightTable
