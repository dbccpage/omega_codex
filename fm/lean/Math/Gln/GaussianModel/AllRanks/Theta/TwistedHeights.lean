import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight
namespace Grand.Theta
open GaussianFoundations Lin.Sub Maass
variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {D D' E E' : L.Div} {R B X : L.Sub (ι ⊕ κ)} {S : L.Sub (κ ⊕ μ)}

noncomputable def twistHt (D : L.Div) (R : L.Sub (ι ⊕ κ)) : ℝ := -deg (Sum.elim (fun _ => 0) fun _ => -D) R

theorem deg_elim (E E' : L.Div) (R : L.Sub (ι ⊕ κ)) :
    deg (Sum.elim (fun _ => E) fun _ => E') R = rk R * ddeg E - twistHt (E - E') R := by
  rw [twistHt, sub_neg_eq_add, add_comm, ← deg_add_const]
  congr 1; ext1 (i | i) <;> simp

@[simp] theorem twistHt_zero (R : L.Sub (ι ⊕ κ)) : twistHt 0 R = ht R := by simp [twistHt]

theorem deg_const_nonpos (z : ddeg D = 0) {X : L.Sub ι} (b : Bdl X) : deg (fun _ => -D) X ≤ 0 := by simpa [z] using ht_nonneg b

theorem deg_le_fst (E E' : L.Div) (b : Bdl R) :
    deg (Sum.elim (fun _ => E) fun _ => E') R ≤ rk (R.map .fst) * ddeg E + (rk R - rk (R.map .fst)) * ddeg E' := by
  have k : Bdl (R ⊓ ker .fst) := by in_class
  have i : ∀ x ∈ R ⊓ ker .fst, Mat.snd.app x = 0 → x = 0 := fun x m e => by
    have := m.2; simp_all [funext_iff]
  have h₁ := deg_exact (Mat.Integral.fst (D := fun _ : ι => E) (E := fun _ : κ => E')) b
  have h₂ := deg_le_map (Mat.Integral.snd (D := fun _ : ι => E) (E := fun _ : κ => E')) k i
  rw [deg_const] at h₁ h₂
  rw [rk_map_eq i] at h₂
  rw [← rk_exact .fst R, add_sub_cancel_right]
  linarith [ht_nonneg (Bdl.map (f := .fst) b), ht_nonneg (Bdl.map (f := .snd) k)]

theorem deg_relSymm (E E' : L.Div) (b : Bdl R) :
    deg (Sum.elim (fun _ => E') fun _ => E) R.relSymm = deg (Sum.elim (fun _ => E) fun _ => E') R := by
  have : R.relSymm = R.reindex (Equiv.sumComm ι κ) := by
    ext x; simp only [relSymm, mem_comap, mem_reindex]; congr! 1; ext (i | i) <;> simp
  rw [this, deg_reindex _ _ b]; congr 1; ext1 (i | i) <;> rfl

theorem deg_le_snd (E E' : L.Div) (b : Bdl R) :
    deg (Sum.elim (fun _ => E) fun _ => E') R ≤ rk (R.map .snd) * ddeg E' + (rk R - rk (R.map .snd)) * ddeg E := by
  simpa only [deg_relSymm _ _ b, rk_relSymm, ← relPreimage_top, relPreimage_relSymm, relImage_top] using deg_le_fst E' E (Bdl.relSymm b)

theorem twistHt_nonneg (z : ddeg D = 0) (b : Bdl R) : 0 ≤ twistHt D R := by simpa [z, twistHt] using deg_le_fst 0 (-D) b

theorem twistHt_relSymm (z : ddeg D = 0) (b : Bdl R) : twistHt (-D) R.relSymm = twistHt D R := by
  simpa [deg_elim, z] using deg_relSymm D 0 b

theorem twistHt_inf_le (z : ddeg D = 0) (b : Bdl R) (c : Bdl B) : twistHt D (R ⊓ B) ≤ twistHt D R + twistHt D B := by
  have := twistHt_nonneg z (Bdl.sup b c)
  unfold twistHt at *
  linarith [deg_sup_add_inf (Sum.elim (fun _ => 0) fun _ => -D) b c]

theorem twistHt_top (z : ddeg D = 0) : twistHt D (⊤ : L.Sub (ι ⊕ κ)) = 0 := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  simp [twistHt, deg_top, z]

theorem twistHt_relComp (z : ddeg D = 0) (b : Bdl R) (c : Bdl S) : twistHt (D' + D) (S.relComp R) ≤ twistHt D' S + twistHt D R := by
  let F := Sum.elim (Sum.elim (fun _ : ι => 0) fun _ : κ => -D) (Sum.elim (fun _ : κ => -D) fun _ : μ => -(D' + D))
  let p : Mat ((ι ⊕ κ) ⊕ κ ⊕ μ) κ := Mat.snd.comp .fst
  let f : Mat ((ι ⊕ κ) ⊕ κ ⊕ μ) κ := p - Mat.fst.comp .snd
  let g : Mat ((ι ⊕ κ) ⊕ κ ⊕ μ) (ι ⊕ μ) := .pair (Mat.fst.comp .fst) (Mat.snd.comp .snd)
  have ip : p.Integral F fun _ => -D := Mat.Integral.snd.comp .fst
  have jf : f.Integral F fun _ => -D := ip.sub (Mat.Integral.fst.comp .snd)
  have ig : g.Integral F (Sum.elim (fun _ => 0) fun _ => -(D' + D)) := (Mat.Integral.fst.comp .fst).pair (Mat.Integral.snd.comp .snd)
  have k : Bdl (R.prod S) := Bdl.prod b c
  have k₁ : Bdl (R.prod S ⊓ ker f) := by in_class
  have k₂ : Bdl (R.prod S ⊓ ker f ⊓ ker g) := by in_class
  have e : (R.prod S ⊓ ker f).map g = S.relComp R := rel_ext fun x w => by
    rw [rel_relComp, Lin.Sub.Rel, mem_map]
    constructor
    · rintro ⟨u, ⟨m, n⟩, e⟩
      obtain ⟨m, m'⟩ := mem_prod.1 m
      rw [mem_iff_rel] at m m'
      simp [f, p, g, funext_iff, sub_eq_zero] at n e
      exact ⟨_, by simpa only [e] using m, by simpa only [e, n] using m'⟩
    · rintro ⟨y, m, m'⟩
      exact ⟨Sum.elim (Sum.elim x y) (Sum.elim y w), mem_inf.2 ⟨mem_prod.2 ⟨m, m'⟩, by simp [f, p]⟩, by simp [g]⟩
  have h₁ := deg_exact jf k
  have h₂ := deg_exact ig k₁
  have h₃ := deg_le_map ip k₂ fun u m e => by
    have n := m.1.2; have o := m.2
    simp [f, p, g, funext_iff, sub_eq_zero] at n e o
    simp [funext_iff, o, ← n, e]
  rw [deg_prod _ _ b c, deg_elim (-D), show -D - -(D' + D) = D' by abel, map_neg, z] at h₁
  rw [e] at h₂
  rw [twistHt, twistHt.eq_1 D]
  linarith [deg_const_nonpos z (Bdl.map (f := f) k), deg_const_nonpos z (Bdl.map (f := p) k₂)]

theorem twistHt_perm (g) (b : Bdl R) : twistHt D (perm g R) = twistHt D R := by rw [twistHt, deg_perm _ _ b, twistHt]

theorem twistHt_le_add (D D' : L.Div) (R : L.Sub (ι ⊕ κ)) : twistHt D' R ≤ twistHt D R + Nat.card κ * ddeg |D - D'| := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have := neg_le_of_abs_le (abs_vol_sub_vol_le_sum (Sum.elim (fun _ => 0) fun _ => -D) (Sum.elim (fun _ => 0) fun _ => -D') R)
  simp [neg_add_eq_sub] at this
  simp only [twistHt, deg, Nat.card_eq_fintype_card]; linarith

theorem twistHt_inf_pow {Q : L.Sub Unit} (b : Bdl R) (n : Neutral Q) (i : Indep R Q) : twistHt D (R ⊓ Q.pow _) = rk Q * twistHt D R := by
  have e : R ⊓ Q.pow _ = (R.tens Q).reindex (Equiv.prodPUnit _) := by ext; simp
  have := deg_tens (Sum.elim (fun _ => 0) fun _ => -D) 0 b n.1 i
  rw [twistHt, e, deg_reindex _ _ (Bdl.tens b n.1), twistHt]
  simpa [n.2] using this

section
variable (e : 0 ≤ E) (e' : 0 ≤ E') (z : ddeg E = ddeg E')
include e e' z

theorem twistHt_sub_le (R B : L.Sub (ι ⊕ κ)) : twistHt (E - E') R - ht R ≤ twistHt (E - E') B - ht B + ddeg E * dist R B := by
  have := vol_sub_le (U := -E) (V := E') (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -(E - E')) (by simp [e, e']) (by simp [e, e']) B R
  rw [map_neg, ← z] at this
  simp only [twistHt, deg, dist_eq_excess_add_excess]; linarith

omit z in
theorem ht_le_twistHt (R : L.Sub (ι ⊕ κ)) : ht R ≤ twistHt (E - E') R + rk R * ddeg E' := by
  have := deg_mono (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -(E - E')) (D' := fun _ => E') (by simp [e, e']) R
  rw [deg_const] at this; rw [twistHt]; linarith

theorem le_ht_of_disjoint (d : E ⊓ E' = 0) (b : Bdl R) :
    ddeg E * (rk (R.map .fst) + rk (R.map .snd) - rk R) ≤ ht R + twistHt (E - E') R := by
  have h₁ := deg_le_snd 0 (-E) b
  have h₂ := deg_le_fst (-E') 0 b
  have h₃ := vol_add_of_disjoint (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -E) (D' := Sum.elim (fun _ => -E') fun _ => 0)
    (by simp [e, abs_of_nonneg e]) (by simp [e', abs_of_nonneg e']) d R
  have h₄ := deg_elim (-E') (-E) R
  rw [show (Sum.elim (fun _ : ι => 0) fun _ : κ => -E) + Sum.elim (fun _ => -E') (fun _ => 0) = Sum.elim (fun _ => -E') fun _ => -E by
    ext1 (i | i) <;> simp] at h₃
  simp only [deg, map_neg, map_zero, neg_sub_neg, ← z] at h₁ h₂ h₄
  linarith

end
end Grand.Theta
