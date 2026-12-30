import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.Reindexing
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

section
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
  {bb a : Fr mt}
variable (h : Hy W c i M π S mt bb a)
include h

theorem PM_insert_update : IsReachedMatchingState W c i M π (insert bb.1 S) (Function.update mt bb.1 (some a.1)) := by
  obtain ⟨⟨m1, m2⟩, p2, p3⟩ := h.pm
  have upd : ∀ x y : Fin m, Function.update mt bb.1 (some a.1) y = some x → (y = bb.1 ∧ x = a.1) ∨ (y ≠ bb.1 ∧ mt y = some x) := by
    intro x y hy
    by_cases e : y = bb.1
    · subst e; simp at hy; exact Or.inl ⟨rfl, hy.symm⟩
    · rw [Function.update_of_ne e] at hy; exact Or.inr ⟨e, hy⟩
  refine ⟨⟨fun x y hy => ?_, fun x y y' hy hy' => ?_⟩, fun y hy => ?_, fun x y hy => ?_⟩
  · rcases upd x y hy with ⟨rfl, rfl⟩ | ⟨-, hy⟩
    · exact ⟨h.bbM, h.hz⟩
    · exact m1 x y hy
  · rcases upd x y hy with ⟨e1, e2⟩ | ⟨e, hy1⟩ <;> rcases upd x y' hy' with ⟨e1', e2'⟩ | ⟨e', hy1'⟩
    · rw [e1, e1']
    · rw [e2] at hy1'; exact absurd hy1' (h.ha _)
    · rw [e2'] at hy1; exact absurd hy1 (h.ha _)
    · exact m2 x y y' hy1 hy1'
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h.bbM
    · exact p2 y hy
  · rcases upd x y hy with ⟨rfl, -⟩ | ⟨-, hy⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (p3 x y hy)

theorem card_fr : Fintype.card (Fr mt) = Fintype.card (Fr (Function.update mt bb.1 (some a.1))) + 1 := by
  rw [← Fintype.card_congr (othersEquivUnmatched bb a), ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe bb).symm

theorem one {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b)
    (hInt : IntegrableOn (fun t => MatchingStateIntegrand W c i (fun l => Φ (l.flatMap kindPointMembers)) π (Function.update mt bb.1 (some a.1))
      (xs W i (insert bb.1 S) (Function.update mt bb.1 (some a.1)) t)) (Box W c i π (Function.update mt bb.1 (some a.1)))) :
    IntegrableOn (fun t => if a ∈ CrossedPoleIndices W c i π bb t then CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a else 0)
        (Box' W c i π bb) ∧
      ((2 * Real.pi : ℂ) ^ Fintype.card (Fr mt))⁻¹ * (-(2 * Real.pi : ℂ)) *
          ∫ t in Box' W c i π bb, (if a ∈ CrossedPoleIndices W c i π bb t then CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a else 0) =
        Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π (insert bb.1 S) (Function.update mt bb.1 (some a.1)) := by
  set g : (Fr (Function.update mt bb.1 (some a.1)) → ℝ) → ℂ := fun t => MatchingStateIntegrand W c i (fun l => Φ (l.flatMap kindPointMembers)) π
    (Function.update mt bb.1 (some a.1)) (xs W i (insert bb.1 S) (Function.update mt bb.1 (some a.1)) t) with hg
  set A := Tm bb a ⁻¹' Box W c i π (Function.update mt bb.1 (some a.1)) with hAdef
  have hB'm : MeasurableSet (Box' W c i π bb) := MeasurableSet.univ_pi fun u => rng_meas _
  have hBm : MeasurableSet (Box W c i π (Function.update mt bb.1 (some a.1))) := MeasurableSet.univ_pi fun d => rng_meas _
  have hAm : MeasurableSet A := (Tm bb a).measurable hBm
  have hAsub : A ⊆ Box' W c i π bb := fun t ht => ((mem_box_iff h t).1 ht).1
  have mp : MeasurePreserving (Tm bb a) volume volume := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (othersEquivUnmatched bb a)
  have hN := gen_null (a' h) ({0, -(zc W c i (π a.1) (π bb.1)).im} : Finset ℝ)
  have hae : (fun t => if a ∈ CrossedPoleIndices W c i π bb t then CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a else 0)
      =ᵐ[volume.restrict (Box' W c i π bb)] A.indicator (fun t => -(g (Tm bb a t))) := by
    have h1 := ae_restrict_of_ae (μ := volume) (s := Box' W c i π bb) (measure_eq_zero_iff_ae_notMem.1 hN)
    filter_upwards [h1, ae_restrict_mem hB'm] with t hNt ht
    by_cases hA : t ∈ A
    · have hcr : a ∈ CrossedPoleIndices W c i π bb t := (mem_crossing_iff_abs_sub_im_le h t).2 ((mem_box_iff h t).1 hA).2
      rw [if_pos hcr, Set.indicator_of_mem hA]
      have hgen : ∀ j, mt j = none → j ≠ bb.1 → j ≠ a.1 →
          τ bb t j - τ bb t a.1 ≠ 0 ∧ τ bb t j - τ bb t a.1 ≠ -(zc W c i (π a.1) (π bb.1)).im := by
        intro j hj hjb hja
        have hjb' : (⟨j, hj⟩ : Fr mt) ≠ bb := fun e => hjb (congrArg Subtype.val e)
        let u : OtherUnmatchedIndex bb := ⟨⟨j, hj⟩, hjb'⟩
        have hu : u ≠ a' h := fun e => hja (congrArg (fun v : OtherUnmatchedIndex bb => v.1.1) e)
        have tj : τ bb t j = t u := by unfold τ; rw [dif_pos ⟨hj, hjb⟩]
        have ta : τ bb t a.1 = t (a' h) := by unfold τ; rw [dif_pos ⟨a.2, val_ne_of_simplePole_indices h⟩]; rfl
        rw [tj, ta]
        by_contra hc
        apply hNt
        refine ⟨u, hu, ?_⟩
        rw [not_and_or, not_not, not_not] at hc
        rcases hc with hc | hc <;> simp [hc]
      rw [point h hΦ t ht hgen, hg]
      simp only [xs_insert_update_eq_P]
    · have hcr : a ∉ CrossedPoleIndices W c i π bb t := fun hc => hA ((mem_box_iff h t).2 ⟨ht, (mem_crossing_iff_abs_sub_im_le h t).1 hc⟩)
      rw [if_neg hcr, Set.indicator_of_notMem hA]
  have hgA : IntegrableOn (fun t => -(g (Tm bb a t))) A :=
    ((mp.integrableOn_comp_preimage (Tm bb a).measurableEmbedding).2 hInt).neg
  have hind : Integrable (A.indicator (fun t => -(g (Tm bb a t)))) := (integrable_indicator_iff hAm).2 hgA
  refine ⟨(hind.integrableOn).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, setIntegral_indicator hAm, Set.inter_eq_right.2 hAsub,
    mp.setIntegral_preimage_emb (Tm bb a).measurableEmbedding (fun t => -(g t)), integral_neg]
  have hIst : Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π (insert bb.1 S) (Function.update mt bb.1 (some a.1)) =
      ((2 * Real.pi : ℂ) ^ Fintype.card (Fr (Function.update mt bb.1 (some a.1))))⁻¹ *
        ∫ t in Box W c i π (Function.update mt bb.1 (some a.1)), g t := rfl
  rw [hIst, card_fr h, pow_succ]
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  field_simp

end
end ArtinGaloisProofs.ContourResidueLimit
