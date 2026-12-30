import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.PairSymmetry
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Hy (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m))
    (mt : Fin m → Option (Fin m)) (bb a : Fr mt) : Prop where
  ax : W.Ax c
  hS : ArtinGalois.A6.Symm
  E : Env W c i
  ch : Choice W c i M
  pm : IsReachedMatchingState W c i M π S mt
  pool : ∀ j, W.Pool c i (π j)
  rk : ∑ j, B.rank (π j) ≤ c.R
  bbS : bb.1 ∉ S
  bbM : π bb.1 ∈ M
  ha : ∀ b', mt b' ≠ some a.1
  hz : ∃ z, Couple W c i (π a.1) (π bb.1) z

def τ {m : ℕ} {mt : Fin m → Option (Fin m)} (bb : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) : ℝ :=
  if h : mt j = none ∧ j ≠ bb.1 then t ⟨⟨j, h.1⟩, fun e => h.2 (congrArg Subtype.val e)⟩ else 0

def P (W : TowerWithFamilies B) (i : W.Fam) {m : ℕ} (S : Finset (Fin m)) {mt : Fin m → Option (Fin m)} (bb : Fr mt)
    (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) : ℂ :=
  ((W.ι i + (if j ∈ S then dl W i else 0) : ℝ) : ℂ) + (τ bb t j : ℂ) * I

section
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
  {bb a : Fr mt}

theorem P_re (S : Finset (Fin m)) (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) :
    (P W i S bb t j).re = W.ι i + (if j ∈ S then dl W i else 0) := by simp [P]

theorem P_im (S : Finset (Fin m)) (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) : (P W i S bb t j).im = τ bb t j := by simp [P]

theorem ι_pos (E : Env W c i) : 0 < W.ι i := by
  have := E.L2; unfold TowerWithFamilies.ι; positivity

theorem P_re_bd (E : Env W c i) (S : Finset (Fin m)) (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) :
    W.ι i ≤ (P W i S bb t j).re ∧ (P W i S bb t j).re ≤ W.ι i + dl W i := by
  rw [P_re]; have := E.dl0; split_ifs <;> constructor <;> linarith

theorem tau_bd (E : Env W c i) (t : OtherUnmatchedIndex bb → ℝ) (ht : t ∈ Box' W c i π bb) (j : Fin m) :
    |τ bb t j| ≤ 3 * W.H c i := by
  unfold τ
  split_ifs with h
  · have := Set.mem_univ_pi.1 ht ⟨⟨j, h.1⟩, fun e => h.2 (congrArg Subtype.val e)⟩
    generalize kindOf W c i π mt _ = κ at this
    rcases κ with p | ⟨p, p', w⟩
    · simp only [rng, Set.mem_Icc] at this
      exact abs_le.2 ⟨by linarith [this.1], this.2⟩
    · exact this.1
  · simp; linarith [E.H0]

variable (h : Hy W c i M π S mt bb a)
include h

theorem hzc : Couple W c i (π a.1) (π bb.1) (zc W c i (π a.1) (π bb.1)) := couple_zc h.hz

theorem a_notM : π a.1 ∉ M := fun hm => ((h.ch.1 _ _ _ (hzc h)).1 hm) h.bbM

theorem z_re : -(W.𝓛 i ^ (-5 : ℝ)) ≤ (zc W c i (π a.1) (π bb.1)).re ∧ (zc W c i (π a.1) (π bb.1)).re ≤ 0 :=
  ⟨(hzc h).2.2.2.2.1, couple_re h.ax (hzc h)⟩

theorem z_im : |(zc W c i (π a.1) (π bb.1)).im| ≤ 7 * W.H c i := (hzc h).2.2.2.2.2

theorem z_re_ne : (zc W c i (π a.1) (π bb.1)).re ≠ 0 := by
  intro h0
  obtain ⟨K, hK, hb⟩ := h.ax.a4.brumleyBound₂
  have hc := hzc h
  have hb' := hb (π a.1) (π bb.1) (h.pool _).1 (h.pool _).1 (zc W c i (π a.1) (π bb.1)).im
  have e : (((zc W c i (π a.1) (π bb.1)).im : ℝ) : ℂ) * I = zc W c i (π a.1) (π bb.1) :=
    Complex.ext (by simp [h0]) (by simp)
  rw [e, hc.2.2.2.1, norm_zero] at hb'
  have c1 := (h.ax.a4.rank (π a.1)).2
  have c2 := (h.ax.a4.rank (π bb.1)).2
  have : 0 < K * (B.cond (π a.1) * B.cond (π bb.1) * (1 + |(zc W c i (π a.1) (π bb.1)).im|)) ^ (-c.C) :=
    mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  linarith

theorem pairing_conj_coupledZero_eq_zero : W.DD (π bb.1) (π a.1) (conj (zc W c i (π a.1) (π bb.1))) = 0 :=
  (h.E.ch _ _ _ _ _ (hzc h) (hzc h)).2.2.2.2.2.1

theorem eq_and_eq_conj_of_DD_eq_zero {π₂ : B.Form} {w : ℂ} (hp : W.Pool c i π₂) (him : |w.im| ≤ 30 * W.H c i)
    (hre : -(W.𝓛 i ^ (-2 : ℝ)) ≤ w.re) (h0 : W.DD (π bb.1) π₂ w = 0) :
    π₂ = π a.1 ∧ w = conj (zc W c i (π a.1) (π bb.1)) := by
  have hz1 := z_re h
  have hz2 := z_im h
  have := h.E.dl2; have := h.E.dl0; have := h.E.H0
  obtain ⟨e1, e2, -⟩ := h.E.zero (π bb.1) π₂ (π a.1) w _ (h.pool _) hp (h.pool _) him
    (by rw [Complex.conj_im, abs_neg]; linarith) hre (by rw [Complex.conj_re]; linarith) h0 (pairing_conj_coupledZero_eq_zero h)
  exact ⟨e1, e2⟩

theorem zero_bb' {π₂ : B.Form} {w : ℂ} (hp : W.Pool c i π₂) (him : |w.im| ≤ 30 * W.H c i)
    (hre : -(W.𝓛 i ^ (-2 : ℝ)) ≤ w.re) (h0 : W.DD π₂ (π bb.1) w = 0) :
    π₂ = π a.1 ∧ w = zc W c i (π a.1) (π bb.1) := by
  have := h.E.L2ϑ
  have hs := (h.hS B c W h.ax.a4 π₂ (π bb.1) hp.1 (h.pool _).1 w (by have := theta_pos' c; linarith)).1
  rw [h0, map_zero] at hs
  obtain ⟨e1, e2⟩ := eq_and_eq_conj_of_DD_eq_zero h hp (by rwa [Complex.conj_im, abs_neg]) (by rwa [Complex.conj_re]) hs
  refine ⟨e1, ?_⟩
  have := congrArg conj e2
  simpa using this

theorem DD_neg_zc_ne_zero : W.DD (π bb.1) (π a.1) (-(zc W c i (π a.1) (π bb.1))) ≠ 0 := by
  intro h0
  have hz1 := z_re h
  have hz2 := z_im h
  have := h.E.dl2; have := h.E.L5; have := h.E.H0; have := h.E.dl0
  obtain ⟨-, e⟩ := eq_and_eq_conj_of_DD_eq_zero h (h.pool _) (by rw [Complex.neg_im, abs_neg]; linarith)
    (by rw [Complex.neg_re]; linarith) h0
  have := congrArg Complex.re e
  simp only [Complex.neg_re, Complex.conj_re] at this
  exact z_re_ne h (by linarith)

theorem mem_facts (t : OtherUnmatchedIndex bb → ℝ) (j : Fin m) (hj : mt j = none) (u : Ptc B)
    (hu : u ∈ kindPointMembers (Kx W c i π mt j, P W i S bb t j)) :
    W.Pool c i u.1 ∧ (W.ι i ≤ u.2.re ∧ u.2.re ≤ W.ι i + dl W i + W.𝓛 i ^ (-5 : ℝ)) ∧
      |u.2.im - τ bb t j| ≤ 7 * W.H c i ∧ (u.1 = π a.1 → u.2 = P W i S bb t j) ∧
      (u.1 = π bb.1 → u.2 = P W i S bb t j ∨ u.2 = P W i S bb t j - zc W c i (π a.1) (π bb.1)) := by
  have hP := P_re_bd (bb := bb) h.E S t j
  have := h.E.L5; have := h.E.H0
  rcases Kx_eq_inl_or_couple h.pm j hj with hk | ⟨p', zz, hk, hc, hp'⟩ <;> rw [hk] at hu <;> simp only [kindPointMembers, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  · subst hu
    refine ⟨h.pool j, ⟨hP.1, by linarith [hP.2]⟩, by simp [P_im]; linarith, fun _ => rfl, fun _ => Or.inl rfl⟩
  · rcases hu with hu | hu <;> subst hu
    · refine ⟨h.pool j, ⟨hP.1, by linarith [hP.2]⟩, by simp [P_im]; linarith, fun _ => rfl, fun _ => Or.inl rfl⟩
    · have hz0 := couple_re h.ax hc
      have hz1 := hc.2.2.2.2.1
      have hz2 := hc.2.2.2.2.2
      refine ⟨hc.2.2.1, ⟨?_, ?_⟩, ?_, fun e => absurd (e ▸ hp') (a_notM h), fun e => Or.inr ?_⟩
      · simp only [Complex.sub_re]; linarith [hP.1]
      · simp only [Complex.sub_re]; linarith [hP.2]
      · simp only [Complex.sub_im, P_im]; rw [show τ bb t j - zz.im - τ bb t j = -zz.im by ring, abs_neg]; exact hz2
      · simp only at e ⊢
        subst e
        have c1 := (h.E.ch _ _ _ _ _ hc hc).2.2
        have c2 := (h.E.ch _ _ _ _ _ (hzc h) (hzc h)).2.2
        obtain ⟨-, e2, -⟩ := h.E.ch _ _ _ _ _ c1 c2
        have := congrArg conj e2
        simp only [RCLike.conj_conj, Complex.conj_conj] at this
        rw [this]

end
end ArtinGaloisProofs.ContourResidueLimit
