import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.MajorantProduct
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq inv_le DL_eq_DD_of_ne diag3 norm_inv_pairL_diag_le_of_re_eq_zero free cancel couple_facts)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {Q : ℝ} {M : Set B.Form}

lemma sep (g : Gd W c i Q) {π π₁ : B.Form} (p : W.Pool c i π) (p₁ : W.Pool c i π₁) (ne : π ≠ π₁) {u : ℂ}
    (hr : |u.re| ≤ qq W i) (hi : |u.im| ≤ 7 * W.H c i) (hz : ∀ w, IsZeroInRegion W c i π π₁ w → 1 ≤ Q * ‖u - w‖) :
    ‖(W.DL π π₁ u)⁻¹‖ ≤ Q ^ 2 := by
  have Q1 := g.Q1
  have Q0 := g.Q0
  by_cases h : ∀ w, ¬IsZeroInRegion W c i π π₁ w
  · exact (free g p p₁ ne h hr hi).trans (le_self_pow₀ Q1 (by norm_num))
  push Not at h
  obtain ⟨w, hw⟩ := h
  rw [DL_eq_DD_of_ne ne]
  have hm : Q⁻¹ ≤ min 1 ‖u - w‖ := by
    refine le_min (inv_le_one_of_one_le₀ Q1) ?_
    rw [inv_le_iff_one_le_mul₀' Q0]; exact hz w hw
  have hQ : 0 < Q⁻¹ := inv_pos.2 Q0
  refine (inv_le g hQ (hm.trans (g.low1 _ _ p p₁ w hw u hr (by linarith [g.big])))).trans (le_of_eq ?_)
  field_simp

def IsCoupledForm (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (π : B.Form) : Prop := ∃ ρ z, Couple W c i π ρ z ∨ Couple W c i ρ π z

lemma isCoupledForm_of_mem_choice (hM : Choice W c i M) {π : B.Form} (h : π ∈ M) : IsCoupledForm W c i π := by
  obtain ⟨ρ, z, hc⟩ := hM.2 π h; exact ⟨ρ, z, Or.inr hc⟩

lemma not_zero_diag_of_isCoupledForm (g : Gd W c i Q) {π : B.Form} (p : W.Pool c i π) (h : IsCoupledForm W c i π) : ∀ w, ¬IsZeroInRegion W c i π π w := by
  obtain ⟨ρ, z, hc | hc⟩ := h
  · intro w hw
    exact hc.1 (g.uniq _ _ _ _ _ p p hc.2.2.1 hw (g.coupleIsZeroInRegion _ _ _ hc)).1
  · intro w hw
    have h2 := g.flip _ _ _ hc.2.1 p (g.coupleIsZeroInRegion _ _ _ hc)
    exact hc.1 (g.uniq _ _ _ _ _ p p hc.2.1 hw h2).1.symm

lemma not_isCoupledForm_of_zero_re_lt (g : Gd W c i Q) {π π₁ : B.Form} (p : W.Pool c i π) (p₁ : W.Pool c i π₁) {w : ℂ}
    (hw : IsZeroInRegion W c i π π₁ w) (hr : w.re < -ee W i) : ¬IsCoupledForm W c i π ∧ ¬IsCoupledForm W c i π₁ := by
  have key : ∀ {a b : B.Form} {v : ℂ}, W.Pool c i a → W.Pool c i b → IsZeroInRegion W c i a b v → v.re < -ee W i →
      ¬IsCoupledForm W c i a := by
    intro a b v pa pb hv hvr hcp
    obtain ⟨ρ, z, hc⟩ := hcp
    rcases hc with hc | hc
    · have := (g.uniq _ _ _ _ _ pa pb hc.2.2.1 hv (g.coupleIsZeroInRegion _ _ _ hc)).2
      rw [this] at hvr; unfold ArtinGaloisProofs.ContourWeightMass.ee at hvr; linarith [hc.2.2.2.2.1]
    · have h2 := g.flip _ _ _ hc.2.1 pa (g.coupleIsZeroInRegion _ _ _ hc)
      have := (g.uniq _ _ _ _ _ pa pb hc.2.1 hv h2).2
      rw [this, Complex.conj_re] at hvr; unfold ArtinGaloisProofs.ContourWeightMass.ee at hvr; linarith [hc.2.2.2.2.1]
  exact ⟨key p p₁ hw hr, key p₁ p (g.flip _ _ _ p p₁ hw) (by simpa using hr)⟩

lemma zero_far_or_couple_or_uncoupled (g : Gd W c i Q) {π π₁ : B.Form} (p : W.Pool c i π) (p₁ : W.Pool c i π₁) (ne : π ≠ π₁)
    {w : ℂ} (hw : IsZeroInRegion W c i π π₁ w) :
    7 * W.H c i < |w.im| ∨ Couple W c i π π₁ w ∨ (w.re < -ee W i ∧ ¬IsCoupledForm W c i π ∧ ¬IsCoupledForm W c i π₁) := by
  by_cases h1 : 7 * W.H c i < |w.im|
  · exact Or.inl h1
  by_cases h2 : w.re < -ee W i
  · exact Or.inr (Or.inr ⟨h2, not_isCoupledForm_of_zero_re_lt g p p₁ hw h2⟩)
  push Not at h1 h2
  exact Or.inr (Or.inl ⟨ne, p, p₁, hw.2.2, h2, h1⟩)


def shiftedLinePoint (W : TowerWithFamilies B) (i : W.Fam) (e t : ℝ) : ℂ := ((W.ι i + e : ℝ) : ℂ) + (t : ℂ) * I

lemma up_Q (g : Gd W c i Q) {u w : ℂ} {r : ℝ} (h1 : r ≤ ‖u - w‖) (h2 : 1 ≤ Q * r) : 1 ≤ Q * ‖u - w‖ :=
  h2.trans (mul_le_mul_of_nonneg_left h1 g.Q0.le)

lemma far_im (g : Gd W c i Q) {u w : ℂ} (hu : |u.im| ≤ 6 * W.H c i) (hw : 7 * W.H c i < |w.im|) :
    1 ≤ Q * ‖u - w‖ := by
  refine up_Q g (r := 1) ?_ (by linarith [g.Q1])
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im]
  have := abs_sub_abs_le_abs_sub w.im u.im
  rw [abs_sub_comm] at this
  linarith [g.H1]

lemma far_re (g : Gd W c i Q) {u w : ℂ} {r : ℝ} (h : r ≤ |u.re - w.re|) (h2 : 1 ≤ Q * r) :
    1 ≤ Q * ‖u - w‖ :=
  up_Q g (h.trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)) h2

lemma inv_oo' (g : Gd W c i Q) (hM : Choice W c i M)
    (heps : ∀ π π' z, Couple W c i π π' z → 1 ≤ Q * (-z.re)) {ρ ρ₁ : B.Form}
    (p : W.Pool c i ρ) (p₁ : W.Pool c i ρ₁) {e e₁ t t₁ : ℝ} (he : e = 0 ∨ (e = dl W i ∧ ρ ∈ M))
    (he₁ : e₁ = 0 ∨ (e₁ = dl W i ∧ ρ₁ ∈ M)) (ht : |t| ≤ 3 * W.H c i) (ht₁ : |t₁| ≤ 3 * W.H c i) :
    ‖(W.DL ρ ρ₁ (shiftedLinePoint W i e t - shiftedLinePoint W i e₁ t₁))⁻¹‖ ≤ Q ^ 2 := by
  have e0 := g.e0
  have eb := g.eb
  have bq := g.bq
  have ba := g.ba
  have a1 := g.a1
  have H1 := g.H1
  have e1 := g.e1
  have Q1 := g.Q1
  rw [← dl_eq_bb] at eb bq ba
  set u := shiftedLinePoint W i e t - shiftedLinePoint W i e₁ t₁ with hu
  have ure : u.re = e - e₁ := by simp [u, shiftedLinePoint]
  have uim : u.im = t - t₁ := by simp [u, shiftedLinePoint]
  have hd : 0 ≤ dl W i := by linarith
  have hee : |e - e₁| = 0 ∨ |e - e₁| = dl W i := by
    rcases he with h | ⟨h, -⟩ <;> rcases he₁ with h' | ⟨h', -⟩ <;> rw [h, h']
    · left; simp
    · right; rw [zero_sub, abs_neg, abs_of_nonneg hd]
    · right; rw [sub_zero, abs_of_nonneg hd]
    · left; simp
  have hr : |u.re| ≤ qq W i := by rw [ure]; rcases hee with h | h <;> rw [h] <;> linarith
  have hr2 : |u.re| ≤ 1 / 2 := by rw [ure]; rcases hee with h | h <;> rw [h] <;> linarith
  have hi6 : |u.im| ≤ 6 * W.H c i := by
    rw [uim, abs_le]; have := abs_le.1 ht; have := abs_le.1 ht₁; constructor <;> linarith
  have hi : |u.im| ≤ 7 * W.H c i := by linarith
  by_cases hρ : ρ = ρ₁
  · subst hρ
    by_cases hq : e = e₁
    · exact (norm_inv_pairL_diag_le_of_re_eq_zero g p (by rw [ure, hq, sub_self]) hi).trans (le_self_pow₀ Q1 (by norm_num))
    · have hc : ρ ∈ M := by
        rcases he with h | ⟨-, h⟩
        · rcases he₁ with h' | ⟨-, h'⟩
          · exact absurd (h.trans h'.symm) hq
          · exact h'
        · exact h
      exact diag3 g p (not_zero_diag_of_isCoupledForm g p (isCoupledForm_of_mem_choice hM hc)) hr hr2 hi
  refine sep g p p₁ hρ hr hi fun w hw => ?_
  rcases zero_far_or_couple_or_uncoupled g p p₁ hρ hw with h | h | ⟨hwr, n1, n2⟩
  · exact far_im g hi6 h
  · have hw0 := heps _ _ _ h
    have hwe : -ee W i ≤ w.re := h.2.2.2.2.1
    rcases hee with h0 | h0
    · have : e - e₁ = 0 := abs_eq_zero.1 h0
      refine far_re g (r := -w.re) ?_ hw0
      rw [ure, this, zero_sub, abs_neg]; exact neg_le_abs w.re
    · refine far_re g (r := ee W i) ?_ (by linarith)
      rw [ure]
      have := abs_sub_abs_le_abs_sub (e - e₁) w.re
      have hwn : |w.re| ≤ ee W i := abs_le.2 ⟨hwe, by linarith [g.neg _ _ _ p p₁ hw]⟩
      linarith
  · have z1 : e = 0 := by rcases he with h | ⟨-, h⟩; exact h; exact absurd (isCoupledForm_of_mem_choice hM h) n1
    have z2 : e₁ = 0 := by rcases he₁ with h | ⟨-, h⟩; exact h; exact absurd (isCoupledForm_of_mem_choice hM h) n2
    refine far_re g (r := ee W i) ?_ (by linarith)
    rw [ure, z1, z2, sub_zero, zero_sub, abs_neg]
    exact le_trans (by linarith) (le_abs_self (-w.re)) |>.trans (by rw [abs_neg])


lemma inv_do' (g : Gd W c i Q) (hM : Choice W c i M)
    (heps : ∀ π π' z, Couple W c i π π' z → 1 ≤ Q * (-z.re)) {p p' ρ : B.Form} {w : ℂ}
    (hk : IsAdmissibleKind W c i M (.inr (p, p', w))) (pρ : W.Pool c i ρ) {e t t₁ : ℝ}
    (he : e = 0 ∨ (e = dl W i ∧ ρ ∈ M)) (ht : |t| ≤ 3 * W.H c i)
    (hg : |t - w.im| ≤ 3 * W.H c i) (ht₁ : |t₁| ≤ 3 * W.H c i) :
    ‖(W.DL p ρ (shiftedLinePoint W i 0 t - shiftedLinePoint W i e t₁))⁻¹‖ * ‖(W.DL p' ρ (shiftedLinePoint W i 0 t - w - shiftedLinePoint W i e t₁))⁻¹‖ ≤ Q ^ 4 ∧
    ‖(W.DL ρ p (shiftedLinePoint W i e t₁ - shiftedLinePoint W i 0 t))⁻¹‖ * ‖(W.DL ρ p' (shiftedLinePoint W i e t₁ - (shiftedLinePoint W i 0 t - w)))⁻¹‖ ≤ Q ^ 4 := by
  obtain ⟨hp, hp', ne, hm', hm, hz, hz', hn, hwe, up, up', fp, fp'⟩ := couple_facts g hM hk
  have weps := heps _ _ _ hk.1
  have e0 := g.e0
  have eb := g.eb
  have bq := g.bq
  have ba := g.ba
  have a1 := g.a1
  have H1 := g.H1
  have e1 := g.e1
  have Q1 := g.Q1
  have Q0 := g.Q0
  have big := g.big
  rw [← dl_eq_bb] at eb bq ba
  have hd : 0 ≤ dl W i := by linarith
  have he' : 0 ≤ e ∧ e ≤ dl W i := by rcases he with h | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
  have a2 := abs_le.1 ht
  have a3 := abs_le.1 hg
  have a4 := abs_le.1 ht₁
  have hq2 : Q ≤ Q ^ 2 := le_self_pow₀ Q1 (by norm_num)
  have hq4 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ Q1 (by norm_num)
  set u1 := shiftedLinePoint W i 0 t - shiftedLinePoint W i e t₁ with hu1
  set u2 := shiftedLinePoint W i 0 t - w - shiftedLinePoint W i e t₁ with hu2
  set v1 := shiftedLinePoint W i e t₁ - shiftedLinePoint W i 0 t with hv1
  set v2 := shiftedLinePoint W i e t₁ - (shiftedLinePoint W i 0 t - w) with hv2
  have r1 : u1.re = -e := by simp [u1, shiftedLinePoint]
  have r2 : u2.re = -w.re - e := by simp [u2, shiftedLinePoint] <;> ring
  have r3 : v1.re = e := by simp [v1, shiftedLinePoint]
  have r4 : v2.re = e + w.re := by simp [v2, shiftedLinePoint] <;> ring
  have i1 : |u1.im| ≤ 7 * W.H c i := by simp only [u1, shiftedLinePoint]; simp; rw [abs_le]; constructor <;> linarith
  have i2 : |u2.im| ≤ 7 * W.H c i := by simp only [u2, shiftedLinePoint]; simp; rw [abs_le]; constructor <;> linarith
  have i3 : |v1.im| ≤ 7 * W.H c i := by simp only [v1, shiftedLinePoint]; simp; rw [abs_le]; constructor <;> linarith
  have i4 : |v2.im| ≤ 7 * W.H c i := by simp only [v2, shiftedLinePoint]; simp; rw [abs_le]; constructor <;> linarith
  have q1 : |u1.re| ≤ qq W i := by rw [r1, abs_le]; constructor <;> linarith
  have q2 : |u2.re| ≤ qq W i := by rw [r2, abs_le]; constructor <;> linarith
  have q3 : |v1.re| ≤ qq W i := by rw [r3, abs_le]; constructor <;> linarith
  have q4 : |v2.re| ≤ qq W i := by rw [r4, abs_le]; constructor <;> linarith
  have s2 : |u2.re| ≤ 1 / 2 := by rw [r2, abs_le]; constructor <;> linarith
  have s4 : |v2.re| ≤ 1 / 2 := by rw [r4, abs_le]; constructor <;> linarith
  by_cases h1 : ρ = p
  · subst h1
    have e00 : e = 0 := by rcases he with h | ⟨-, h⟩; exact h; exact absurd h hm
    have z0 : ∀ v, ¬IsZeroInRegion W c i ρ ρ v := fun v h => ne (up _ _ hp h).1
    constructor
    · have f1 : ‖(W.DL ρ ρ u1)⁻¹‖ ≤ Q := norm_inv_pairL_diag_le_of_re_eq_zero g hp (by rw [r1, e00, neg_zero]) i1
      have f2 : ‖(W.DL p' ρ u2)⁻¹‖ ≤ Q ^ 2 := by
        refine sep g hp' hp (Ne.symm ne) q2 i2 fun v hv => ?_
        rw [(up' _ _ hp hv).2]
        refine far_re g (r := -w.re) ?_ weps
        rw [r2, Complex.conj_re, e00]
        rw [show -w.re - 0 - w.re = -(2 * w.re) by ring, abs_neg, abs_of_neg (by linarith)]; linarith
      calc _ ≤ Q * Q ^ 2 := mul_le_mul f1 f2 (norm_nonneg _) Q0.le
        _ ≤ Q ^ 4 := by rw [← pow_succ']; exact pow_le_pow_right₀ Q1 (by norm_num)
    · refine (cancel g hp hp hp' ne z0 hz ?_ ?_ ?_ ?_ ?_).trans hq4
      · rw [r3, e00]
      · exact i3
      · exact q4
      · linarith
      · apply le_of_eq; congr 1; simp only [v1, v2]; ring
  by_cases h2' : ρ = p'
  · subst h2'
    have z0 : ∀ v, ¬IsZeroInRegion W c i ρ ρ v := not_zero_diag_of_isCoupledForm g hp' (isCoupledForm_of_mem_choice hM hm')
    constructor
    · have f1 : ‖(W.DL p ρ u1)⁻¹‖ ≤ Q ^ 2 := by
        refine sep g hp hp' ne q1 i1 fun v hv => ?_
        rw [(up _ _ hp' hv).2]
        rcases he with h | ⟨h, -⟩
        · refine far_re g (r := -w.re) ?_ weps
          rw [r1, h, neg_zero, zero_sub, abs_neg]; exact neg_le_abs w.re
        · refine far_re g (r := ee W i) ?_ (by linarith)
          rw [r1, h, abs_of_neg (by linarith)]; linarith
      have f2 : ‖(W.DL ρ ρ u2)⁻¹‖ ≤ Q ^ 2 := diag3 g hp' z0 q2 s2 i2
      calc _ ≤ Q ^ 2 * Q ^ 2 := mul_le_mul f1 f2 (norm_nonneg _) (by positivity)
        _ = Q ^ 4 := by ring
    · have f1 : ‖(W.DL ρ p v1)⁻¹‖ ≤ Q ^ 2 := by
        refine sep g hp' hp (Ne.symm ne) q3 i3 fun v hv => ?_
        rw [(up' _ _ hp hv).2]
        refine far_re g (r := -w.re) ?_ weps
        rw [r3, Complex.conj_re, abs_of_pos (by linarith)]; linarith
      have f2 : ‖(W.DL ρ ρ v2)⁻¹‖ ≤ Q ^ 2 := diag3 g hp' z0 q4 s4 i4
      calc _ ≤ Q ^ 2 * Q ^ 2 := mul_le_mul f1 f2 (norm_nonneg _) (by positivity)
        _ = Q ^ 4 := by ring
  constructor
  · have f1 := free g hp pρ (Ne.symm h1) (fun v h => h2' (up _ _ pρ h).1) q1 i1
    have f2 := free g hp' pρ (Ne.symm h2') (fun v h => h1 (up' _ _ pρ h).1) q2 i2
    calc _ ≤ Q * Q := mul_le_mul f1 f2 (norm_nonneg _) Q0.le
      _ ≤ Q ^ 4 := by rw [← sq]; exact hq4
  · have f1 := free g pρ hp h1 (fun v h => h2' (fp _ _ pρ h)) q3 i3
    have f2 := free g pρ hp' h2' (fun v h => h1 (fp' _ _ pρ h)) q4 i4
    calc _ ≤ Q * Q := mul_le_mul f1 f2 (norm_nonneg _) Q0.le
      _ ≤ Q ^ 4 := by rw [← sq]; exact hq4

end ArtinGaloisProofs.HorizontalEndsEstimate
