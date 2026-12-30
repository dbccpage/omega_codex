import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.SimplePole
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

theorem continuousAt_Rf {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb)
    (hgen : ∀ j, mt j = none → j ≠ bb.1 → j ≠ a.1 →
      τ bb t j - τ bb t a.1 ≠ 0 ∧ τ bb t j - τ bb t a.1 ≠ -(zc W c i (π a.1) (π bb.1)).im) :
    ContinuousAt (IntegrandTimesSimpleZero W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb a t)
      (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) := by
  unfold IntegrandTimesSimpleZero
  refine (((continuousAt_const.mul (tendsto_finsetProd _ fun j hj => continuousAt_groupPairFactor_inl fun u hu => ?_)).mul
    (continuousAt_pairRegularPart h t)).mul (continuousAt_const.mul (continuousAt_weight_inl h (s0_bd h t)))).mul (continuousAt_apply_flatMap_members h hΦ t (s0_bd h t))
  have hja := Finset.ne_of_mem_erase hj
  have hj2 := Finset.mem_of_mem_erase hj
  exact pairFactor_ca_mem h t ht hgen j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj2)).2
    (Finset.ne_of_mem_erase hj2) hja u hu

theorem rank_le_and_abs_re_le_of_mem_double (t : OtherUnmatchedIndex bb → ℝ) :
    ∀ u ∈ kindPointMembers (.inr (π a.1, π bb.1, zc W c i (π a.1) (π bb.1)), P W i S bb t a.1),
      B.rank u.1 ≤ c.R ∧ |u.2.re| ≤ c.ϑ / 2 := by
  intro u hu
  have hP := P_re_bd (bb := bb) h.E S t a.1
  have hz := z_re h
  have hι := ι_pos h.E
  have := h.E.small; have := theta_pos' c; have := h.E.L5
  simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨(h.pool _).1, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine ⟨(h.pool _).1, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [Complex.sub_re] <;> linarith

theorem wt_double (t : OtherUnmatchedIndex bb → ℝ) :
    wt W c i (.inr (π a.1, π bb.1, zc W c i (π a.1) (π bb.1)), P W i S bb t a.1) =
      wt W c i (.inl (π a.1), P W i S bb t a.1) *
        wt W c i (.inl (π bb.1), P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) *
        PairRegularPart W (π a.1) (π bb.1) (P W i S bb t a.1) (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) *
        (deriv (W.DD (π a.1) (π bb.1)) (zc W c i (π a.1) (π bb.1)))⁻¹ := by
  simp only [wt, PairRegularPart]
  rw [show (0 : ℂ) - P W i S bb t a.1 - (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) =
      -P W i S bb t a.1 - (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) by ring,
    show (0 : ℂ) + P W i S bb t a.1 + (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) =
      P W i S bb t a.1 + (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) by ring,
    show (0 : ℂ) + (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) - P W i S bb t a.1 =
      -zc W c i (π a.1) (π bb.1) by ring]
  ring

end
end ArtinGaloisProofs.ContourResidueLimit
