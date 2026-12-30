import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.WeightContinuity
set_option autoImplicit false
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

theorem s0_bd (t : OtherUnmatchedIndex bb → ℝ) :
    W.ι i ≤ (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)).re ∧
      (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)).re ≤ W.ι i + dl W i + W.𝓛 i ^ (-5 : ℝ) := by
  have hP := P_re_bd (bb := bb) h.E S t a.1
  have hz := z_re h
  simp only [Complex.sub_re]
  constructor <;> linarith [hP.1, hP.2, hz.1, hz.2]

theorem pairFactor_ca_mem (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb)
    (hgen : ∀ j, mt j = none → j ≠ bb.1 → j ≠ a.1 →
      τ bb t j - τ bb t a.1 ≠ 0 ∧ τ bb t j - τ bb t a.1 ≠ -(zc W c i (π a.1) (π bb.1)).im)
    (j : Fin m) (hj : mt j = none) (hjb : j ≠ bb.1) (hja : j ≠ a.1) (u : Ptc B)
    (hu : u ∈ kindPointMembers (Kx W c i π mt j, P W i S bb t j)) :
    ContinuousAt (fun s => W.pf 0 u (π bb.1, s)) (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) := by
  set z := zc W c i (π a.1) (π bb.1) with hzdef
  obtain ⟨hp, ⟨r1, r2⟩, him, hA, hB⟩ := mem_facts h t j hj u hu
  obtain ⟨g1, g2⟩ := hgen j hj hjb hja
  have hs0 := s0_bd h t
  have hτj := abs_le.1 (tau_bd h.E t ht j)
  have hτa := abs_le.1 (tau_bd h.E t ht a.1)
  have hzi := abs_le.1 (z_im h)
  have hz := z_re h
  have hu2 := abs_le.1 him
  have hι := ι_pos h.E
  have := h.E.dl0; have := h.E.dl2; have := h.E.L2ϑ; have := h.E.small; have := h.E.L5; have := h.E.H0
  have hϑ := theta_pos' c
  set s0 := P W i S bb t a.1 - z with hyp482
  have hsZeroIm : s0.im = τ bb t a.1 - z.im := by simp [hyp482, P_im]
  have hshiftRe : (0 + u.2 - s0).re = u.2.re - s0.re := by simp
  have hshiftIm : (0 + u.2 - s0).im = u.2.im - s0.im := by simp
  have w2re : (0 + s0 - u.2).re = s0.re - u.2.re := by simp
  have hreverseShiftIm : (0 + s0 - u.2).im = s0.im - u.2.im := by simp
  have hIm1 : |(0 + u.2 - s0).im| ≤ 30 * W.H c i := by
    rw [hshiftIm, hsZeroIm, abs_le]; constructor <;> linarith
  have hIm2 : |(0 + s0 - u.2).im| ≤ 30 * W.H c i := by
    rw [hreverseShiftIm, hsZeroIm, abs_le]; constructor <;> linarith
  have hRe1 : -(W.𝓛 i ^ (-2 : ℝ)) ≤ (0 + u.2 - s0).re := by rw [hshiftRe]; linarith [hs0.2]
  have hRe2 : -(W.𝓛 i ^ (-2 : ℝ)) ≤ (0 + s0 - u.2).re := by rw [w2re]; linarith [hs0.1]
  have imne : u.1 = π bb.1 → (0 + u.2 - s0).im ≠ 0 := by
    intro e
    rw [hshiftIm, hsZeroIm]
    rcases hB e with e2 | e2 <;> rw [e2]
    · simp only [P_im]; intro h0; exact g2 (by linarith)
    · simp only [Complex.sub_im, P_im]; intro h0; exact g1 (by linarith)
  have ne01 : ∀ w : ℂ, w.im ≠ 0 → w ≠ 0 ∧ w ≠ -1 := fun w hw =>
    ⟨fun e => hw (by rw [e]; simp), fun e => hw (by rw [e]; simp)⟩
  have D1 : W.DD u.1 (π bb.1) (0 + u.2 - s0) ≠ 0 := by
    intro h0
    obtain ⟨e1, e2⟩ := zero_bb' h hp hIm1 hRe1 h0
    have e3 := hA e1
    have := congrArg Complex.im e2
    rw [hshiftIm, hsZeroIm, e3, P_im] at this
    exact g1 (by linarith)
  have D2 : W.DD (π bb.1) u.1 (0 + s0 - u.2) ≠ 0 := by
    intro h0
    obtain ⟨e1, e2⟩ := eq_and_eq_conj_of_DD_eq_zero h hp hIm2 hRe2 h0
    have e3 := hA e1
    have := congrArg Complex.im e2
    rw [hreverseShiftIm, hsZeroIm, e3, P_im, Complex.conj_im] at this
    exact g1 (by linarith)
  refine continuousAt_pairFactor h.ax (hp.1) (h.pool _).1 ?_ ?_ ?_ ?_ (by rw [hshiftRe]; linarith)
    (DL_ne_zero_of_DD_ne_zero D1 fun e => ne01 _ (imne e)) (fun e => (ne01 _ (imne e)).1) (by rw [w2re]; linarith)
    (DL_ne_zero_of_DD_ne_zero D2 fun e => ne01 _ (by rw [hreverseShiftIm, ← neg_sub, ← hshiftIm]; exact neg_ne_zero.2 (imne e.symm)))
    (fun e => (ne01 _ (by rw [hreverseShiftIm, ← neg_sub, ← hshiftIm]; exact neg_ne_zero.2 (imne e.symm))).1)
  · simp only [Complex.sub_re, Complex.zero_re]; linarith [hs0.2]
  · intro e; have := congrArg Complex.re e; simp only [Complex.sub_re, Complex.zero_re] at this; linarith [hs0.1]
  · simp only [Complex.add_re, Complex.zero_re]; linarith [hs0.1]
  · intro e; have := congrArg Complex.re e; simp only [Complex.add_re, Complex.zero_re] at this; linarith [hs0.1]

def PairRegularPart (W : TowerWithFamilies B) (p q : B.Form) (x s : ℂ) : ℂ :=
  W.DL (B.star p) q (0 - x - s) * W.DL p (B.star q) (0 + x + s) * (W.DL q p (0 + s - x))⁻¹

theorem continuousAt_pairRegularPart (t : OtherUnmatchedIndex bb → ℝ) :
    ContinuousAt (fun s => PairRegularPart W (π a.1) (π bb.1) (P W i S bb t a.1) s) (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) := by
  have hs0 := s0_bd h t
  have hP := P_re_bd (bb := bb) h.E S t a.1
  have hz := z_re h
  have hι := ι_pos h.E
  have := h.E.dl0; have := h.E.small; have := h.E.L5
  have hϑ := theta_pos' c
  have ra := (h.pool a.1).1
  have rb := (h.pool bb.1).1
  have hsa : B.rank (B.star (π a.1)) ≤ c.R := (h.ax.a4.star _).2.1.le.trans ra
  have hsb : B.rank (B.star (π bb.1)) ≤ c.R := (h.ax.a4.star _).2.1.le.trans rb
  have hne : π bb.1 ≠ π a.1 := fun e => (hzc h).1 e.symm
  have e3 : 0 + (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) - P W i S bb t a.1 = -zc W c i (π a.1) (π bb.1) := by ring
  unfold PairRegularPart
  refine ((continuousAt_DL_comp h.ax hsa rb (f := fun s => 0 - P W i S bb t a.1 - s) (by fun_prop) ?_ ?_).mul
    (continuousAt_DL_comp h.ax ra hsb (f := fun s => 0 + P W i S bb t a.1 + s) (by fun_prop) ?_ ?_)).mul
    ((continuousAt_DL_comp h.ax rb ra (f := fun s => 0 + s - P W i S bb t a.1) (by fun_prop) ?_ ?_).inv₀ ?_)
  · simp only [Complex.sub_re, Complex.zero_re]; linarith [hs0.2]
  · intro _ e; have := congrArg Complex.re e; simp only [Complex.sub_re, Complex.zero_re] at this; linarith [hs0.1]
  · simp only [Complex.add_re, Complex.zero_re]; linarith [hs0.1]
  · intro _ e; have := congrArg Complex.re e; simp only [Complex.add_re, Complex.zero_re] at this; linarith [hs0.1]
  · simp only [e3, Complex.neg_re]; linarith
  · intro e; exact absurd e hne
  · simp only [e3, TowerWithFamilies.DL, if_neg hne]; exact DD_neg_zc_ne_zero h

end
end ArtinGaloisProofs.ContourResidueLimit
