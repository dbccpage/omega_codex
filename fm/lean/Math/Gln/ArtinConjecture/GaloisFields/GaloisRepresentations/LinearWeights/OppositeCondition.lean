import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LinearWeights.WeightConditions

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8 Cosets IsCMSubfield UnrIn SplitIn stepWeights)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_sup gal_le mem_gal_sqrtField_iff₃ same_smul)

noncomputable section
namespace ArtinGaloisProofs.VertexWeightTable

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma wf_add_wf_opposite_condition (d6 : I6 d5) (σ σ' : Qb →+* Ql p) (P P' : Ideal Zb) (hσ : Ind σ P) (hσ' : Ind σ' P')
    (hPP : LieOverSamePlace (d2.k ⊔ d6.M) P P') (hne : ∃ x ∈ d2.k, σ x ≠ σ' x) :
    (LieOverSamePlace d2.k P d3.v1 → wf d6 σ + wf d6 σ' = 0) ∧
    (LieOverSamePlace d2.k P d3.v0 → wf d6 σ + wf d6 σ' = d4.κ ∨ (wf d6 σ = -(d3.b * d4.κ : ℤ) ∧ wf d6 σ' = wf d6 σ)) := by
  have hPo := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hσ
  have hPo' := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hσ'
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
  obtain ⟨h, hh, hhP⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds (d2.k ⊔ d6.M) inferInstance P P' hPo.1 hPo'.1 hPP
  have hk : h ∈ Gal d2.k := (gal_sup.1 hh).1
  have hM : h ∈ Gal d6.M := (gal_sup.1 hh).2
  have hee := ee_eq_not_of_ne d3 hσ hσ' hk hhP hne
  have e1 : LieOverSamePlace d2.k P' P := by rw [← hhP]; exact same_smul hk P
  rw [wf_eq d6 hσ, wf_eq d6 hσ', hee]
  constructor
  · intro h1
    have n0 : ¬ LieOverSamePlace d2.k P d3.v0 := fun h0 => d3.ne (Eq.trans h0.symm h1)
    have h1' : LieOverSamePlace d2.k P' d3.v1 := Eq.trans e1 h1
    have n0' : ¬ LieOverSamePlace d2.k P' d3.v0 := fun h0 => d3.ne (Eq.trans h0.symm h1')
    obtain ⟨g0, hg0, hg0P⟩ := exists_g d3.o1 hPo h1
    rw [if_neg n0, if_pos h1, if_neg n0', if_pos h1', ← hhP, label_smul₃ d6 d3.o1 hg0 hg0P hM]
    generalize ee d2 d3 σ = e
    cases e
    · rw [add_comm]; exact weightOne_true_add_false _ _ _
    · exact weightOne_true_add_false _ _ _
  · intro h0
    have h0' : LieOverSamePlace d2.k P' d3.v0 := Eq.trans e1 h0
    obtain ⟨g0, hg0, hg0P⟩ := exists_g d3.o0 hPo h0
    rw [if_pos h0, if_pos h0', ← hhP, label_smul₃ d6 d3.o0 hg0 hg0P hM]
    generalize ee d2 d3 σ = e
    cases e
    · rcases weightZero_true_add_false d3.b d4.κ (toFin (lab d6 d3.v0 P)) with h2 | ⟨h2, h3⟩
      · left; rw [add_comm]; exact h2
      · right; exact ⟨h3.trans h2, h3.symm⟩
    · exact weightZero_true_add_false _ _ _

theorem build (hB : ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven) (d6 : I6 d5) (hone : ArtinGalois.BNodes15.One d6) (d7 : I7 d6)
    (hA : IsCMSubfield d7.frakKCompositumM ∧ UnrIn d7.frakKCompositumM p)
    (hC : ∃ s : Fin p → AbsGaloisRat, Cosets d7.kk d7.frakKCompositumM s ∧ ∀ a : Fin p, d6.c (s a) = ((a : ℕ) : ZMod p)) :
    ∃ d8 : I8 d7, ArtinSoluble.L.Linear d8 := by
  obtain ⟨s, hcos, hc⟩ := hC
  have hs : ∀ a, s a ∈ Gal d7.kk := hcos.1
  have hsplit : SplitIn d2.E p := fun P hP hp g hg σ x hx => d3.split P hP hp g hg σ x
    ((le_sup_left : d2.E ≤ d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) hx)
  have hEkM : d2.E ≤ d7.frakKCompositumM := E_le_k.trans (baseField_le_compositum d7)
  have hq : (0 : ℚ) < d2.q1 := Nat.cast_pos.2 d2.prime.1.pos
  obtain ⟨ψ, hψ⟩ := hB p d2.E d3.j d3.ge7 ⟨-(d2.q1 : ℚ), by linarith, rfl, by
      rintro ⟨b, hb⟩; nlinarith [sq_nonneg b]⟩ hsplit d7.frakKCompositumM hEkM (ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_compositum d7) hA.1 hA.2
    (wf d6) (wf_M d6 d7)
  obtain ⟨Pv, hPv⟩ := exists_place_weightFunction_eq_neg d6 d7 s hs hc d7.fv d7.hfv.1 d7.hfv.2
  exact ⟨ArtinGalois.Data.I8.mk (wf d6) (wf_M d6 d7) s hcos
      (fun u hu h τ hτ => map_weightFunction_eq_stepWeights d6 d7 s hs hc u hu h τ hτ)
      (fun u hu h0 => exists_place_weightFunction_eq_neg d6 d7 s hs hc u hu h0)
      (fun u hu h I h0 h1 h2 => exists_embedding_wf_lt d6 d7 s hs hc u hu h I h0 h1 h2) Pv hPv ψ hψ,
    ⟨hone, fun σ σ' P P' hσ hσ' hPP hne => wf_add_wf_opposite_condition d6 σ σ' P P' hσ hσ' hPP hne⟩⟩

theorem i8LinEx_of (hA : PieceA) (hC : PieceC) : ArtinGalois.BNodes15.I8LinEx := by
  unfold ArtinGalois.BNodes15.I8LinEx
  intro hB p _ d1 d2 d3 d4 d5 d6 hone d7
  exact build hB d6 hone d7 (hA p d1 d2 d3 d4 d5 d6 d7) (hC p d1 d2 d3 d4 d5 d6 d7)

end ArtinGaloisProofs.VertexWeightTable
