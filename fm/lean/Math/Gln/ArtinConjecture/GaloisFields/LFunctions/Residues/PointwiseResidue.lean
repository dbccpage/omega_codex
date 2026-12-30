import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.UpdatedIntegrand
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

theorem point {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb)
    (hgen : ∀ j, mt j = none → j ≠ bb.1 → j ≠ a.1 →
      τ bb t j - τ bb t a.1 ≠ 0 ∧ τ bb t j - τ bb t a.1 ≠ -(zc W c i (π a.1) (π bb.1)).im) :
    CrossedPoleResidue W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t a =
      -(MatchingStateIntegrand W c i (fun l => Φ (l.flatMap kindPointMembers)) π (Function.update mt bb.1 (some a.1)) (fun d => P W i S bb t d.1)) := by
  have hxa : xs W i S mt (ext bb t) a = P W i S bb t a.1 :=
    xs_ext_eq_P_of_ne h t a (fun e => val_ne_of_simplePole_indices h (congrArg Subtype.val e))
  unfold CrossedPoleResidue
  rw [hxa]
  have hz := z_re h
  have hzi := z_im h
  have := h.E.dl0; have := h.E.dl2; have := h.E.L2ϑ; have := h.E.L5; have := h.E.H0
  have hϑ := theta_pos' c
  have e : 0 + P W i S bb t a.1 - (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) = zc W c i (π a.1) (π bb.1) := by ring
  have hAn := h.ax.a4.hol (π a.1) (π bb.1) (h.pool _).1 (h.pool _).1 (zc W c i (π a.1) (π bb.1))
    (show -c.ϑ ≤ (zc W c i (π a.1) (π bb.1)).re by linarith)
  have h1 : HasDerivAt (fun s => 0 + P W i S bb t a.1 - s) (-1) (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) :=
    (hasDerivAt_id' _).const_sub _
  have h2 : HasDerivAt (W.DD (π a.1) (π bb.1)) (deriv (W.DD (π a.1) (π bb.1)) (zc W c i (π a.1) (π bb.1)))
      (0 + P W i S bb t a.1 - (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1))) := by
    rw [e]; exact hAn.differentiableAt.hasDerivAt
  have hD := h2.comp _ h1
  have h0 : W.DD (π a.1) (π bb.1) (0 + P W i S bb t a.1 - (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1))) = 0 := by
    rw [e]; exact (hzc h).2.2.2.1
  have hz0 := (hzc h).2.2.2.1
  have hd : deriv (W.DD (π a.1) (π bb.1)) (zc W c i (π a.1) (π bb.1)) * -1 ≠ 0 := by
    refine mul_ne_zero ?_ (by norm_num)
    exact (h.E.zero (π a.1) (π bb.1) (π bb.1) _ _ (h.pool _) (h.pool _) (h.pool _) (by linarith) (by linarith)
      (by linarith) (by linarith) hz0 hz0).2.2
  have hs0 := s0_bd h t
  have hι := ι_pos h.E
  have hsm := h.E.small
  have hg : ∀ᶠ s in 𝓝 (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)),
      gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb t s =
        IntegrandTimesSimpleZero W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb a t s * (W.DD (π a.1) (π bb.1) (0 + P W i S bb t a.1 - s))⁻¹ := by
    have hopen : {s : ℂ | |s.re| < c.ϑ / 2} ∈ 𝓝 (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds
        (show |(P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)).re| < c.ϑ / 2 from abs_lt.2 ⟨by linarith, by linarith⟩)
    filter_upwards [hopen] with s hs
    exact integrand_eq_integrandTimesSimpleZero_mul_inv h t s (le_of_lt hs)
  rw [res_lim hD h0 hd (continuousAt_Rf h hΦ t ht hgen) hg, new_eq h hΦ t, mul_neg_one, inv_neg, mul_neg]

end
end ArtinGaloisProofs.ContourResidueLimit
