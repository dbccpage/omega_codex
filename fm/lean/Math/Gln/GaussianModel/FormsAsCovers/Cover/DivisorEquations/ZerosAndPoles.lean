import Gln.GaussianModel.FormsAsCovers.Cover.Defs

noncomputable section

namespace FormsAsCovers.Cover.Eqns
open GaussianFoundations Lin.Sub Sheaf Places Graphs MeasureTheory Grand.Theta GaussianFoundations.Motives.GaloisCurveConstruction FormsAsCovers.Powers.Bands
open Grand (link rel_link link_mem)
open Maass (GraphIso)

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {K K' N : L.Sub ι} {Φ Ψ : L.Sub (ι ⊕ Unit)} {δ ε : ℝ}

theorem le_deg_link {K X Y : L.Sub ι} (D E : L.Div) (k : Bdl K) (x : Neutral X) (y : Neutral Y) :
    (rk X + rk K) * ddeg D + (rk Y + rk K) * ddeg E - ht K - lenAt D (.fst + .snd) (X.prod K) - lenAt E (.fst + .snd) (Y.prod K) ≤
      deg (Sum.elim (fun _ => D) fun _ => E) (link K X Y) := by
  let P (X : L.Sub ι) : L.Sub ((ι ⊕ ι) ⊕ ι) := (X.prod K).map (.pair (1 : Mat (ι ⊕ ι) (ι ⊕ ι)) (.fst + .snd))
  have bdl {X} (x : Neutral X) : Bdl (P X) := Bdl.map (Bdl.prod x.1 k)
  have dP {X} (x : Neutral X) (D : L.Div) : deg (Sum.elim (fun _ => D) fun _ => 0) (P X) = (rk X + rk K) * ddeg D - ht K - lenAt D (.fst + .snd) (X.prod K) := by
    have r : rk (P X) = rk X + rk K := (rk_map_eq fun u _ e => funext fun i => by simpa using congrFun e (.inl i)).trans (rk_prod ..)
    rw [deg_elim, sub_zero, twistHt, deg, r, lenAt, ht_graph _ (Bdl.prod x.1 k), Degrees.ht_prod x.1 k, x.2]; ring
  have mem {X u} : u ∈ P X ↔ (fun i => u (.inl (.inl i))) ∈ X ∧ (fun i => u (.inl (.inr i))) ∈ K ∧ ∀ i, u (.inr i) = u (.inl (.inl i)) + u (.inl (.inr i)) := by
    simp only [P, mem_map, mem_prod]
    constructor
    · rintro ⟨v, ⟨a, b⟩, rfl⟩; exact ⟨by simpa using a, by simpa using b, by simp⟩
    · rintro ⟨a, b, e⟩; exact ⟨u ∘ .inl, ⟨a, b⟩, by ext (i | i) <;> simp [e]⟩
  let F := Sum.elim (Sum.elim (fun _ : ι ⊕ ι => D) fun _ : ι => 0) (Sum.elim (fun _ : ι ⊕ ι => E) fun _ : ι => 0)
  let p : Mat (((ι ⊕ ι) ⊕ ι) ⊕ (ι ⊕ ι) ⊕ ι) ι := .pull fun i => .inl (.inr i)
  let f := p - .pull fun i => .inr (.inr i)
  let g : Mat (((ι ⊕ ι) ⊕ ι) ⊕ (ι ⊕ ι) ⊕ ι) (ι ⊕ ι) := .pull (Sum.map (fun i => .inl (.inl i)) fun i => .inl (.inl i))
  have pull {κ : Type} [Finite κ] (s : κ → _) {G : κ → L.Div} (e : ∀ i, F (s i) = G i) : (Mat.pull s).Integral F G := fun i u h => by simpa using h _ (e i).le
  have ip : p.Integral F fun _ => 0 := pull _ fun _ => rfl
  have jf : f.Integral F fun _ => 0 := ip.sub (pull _ fun _ => rfl)
  have ig : g.Integral F (Sum.elim (fun _ => D) fun _ => E) := pull _ (by rintro (i | i) <;> rfl)
  have k₀ : Bdl ((P X).prod (P Y)) := Bdl.prod (bdl x) (bdl y)
  have k₁ : Bdl ((P X).prod (P Y) ⊓ ker f) := Bdl.inf k₀ (by in_class)
  have k₂ : Bdl ((P X).prod (P Y) ⊓ ker f ⊓ ker g) := Bdl.inf k₁ (by in_class)
  have mU {u} : u ∈ (P X).prod (P Y) ⊓ ker f ↔ ((fun i => u (.inl i)) ∈ P X ∧ (fun i => u (.inr i)) ∈ P Y) ∧ ∀ i, u (.inl (.inr i)) = u (.inr (.inr i)) := by
    rw [mem_inf, mem_prod]; exact and_congr .rfl (by simp [f, p, funext_iff, sub_eq_zero])
  simp only [mem] at mU
  have e₁ : ((P X).prod (P Y) ⊓ ker f).map g = link K X Y := rel_ext fun a b => by
    rw [rel_link, Lin.Sub.Rel, mem_map]
    constructor
    · rintro ⟨u, m, e⟩
      obtain ⟨⟨⟨m₁, m₂, m₃⟩, n₁, n₂, n₃⟩, o⟩ := mU.1 m
      obtain rfl : (fun i => u (.inl (.inl (.inl i)))) = a := funext fun i => by simpa [g] using congrFun e (.inl i)
      obtain rfl : (fun i => u (.inr (.inl (.inl i)))) = b := funext fun i => by simpa [g] using congrFun e (.inr i)
      refine ⟨⟨m₁, n₁⟩, ?_⟩
      convert sub_mem n₂ m₂ using 1; ext i
      simp only [Pi.sub_apply, sub_eq_sub_iff_add_eq_add]; rw [← m₃, o, n₃, add_comm]
    · rintro ⟨⟨m, n⟩, o⟩
      exact ⟨Sum.elim (Sum.elim (Sum.elim a 0) a) (Sum.elim (Sum.elim b (a - b)) a), mU.2 ⟨⟨⟨m, zero_mem _, by simp⟩, n, o, by simp⟩, by simp⟩,
        by ext (i | i) <;> simp [g]⟩
  have mg {u} : u ∈ (ker g : L.Sub _) ↔ (∀ i, u (.inl (.inl (.inl i))) = 0) ∧ ∀ i, u (.inr (.inl (.inl i))) = 0 := by simp [g, funext_iff]
  have e₂ : ((P X).prod (P Y) ⊓ ker f ⊓ ker g).map p = K := by
    ext t; rw [mem_map]
    constructor
    · rintro ⟨u, m, rfl⟩
      obtain ⟨⟨⟨-, m₂, m₃⟩, -⟩, -⟩ := mU.1 m.1
      convert m₂ using 1; ext i; simp [p, m₃, (mg.1 m.2).1]
    · exact fun m => ⟨Sum.elim (Sum.elim (Sum.elim 0 t) t) (Sum.elim (Sum.elim 0 t) t),
        mem_inf.2 ⟨mU.2 ⟨⟨⟨zero_mem _, m, by simp⟩, zero_mem _, m, by simp⟩, by simp⟩, mg.2 (by simp)⟩, by ext; simp [p]⟩
  have h₁ := deg_exact jf k₀
  have h₂ := deg_exact ig k₁
  have h₃ := deg_le_map ip k₂ fun u m e => by
    obtain ⟨⟨⟨-, -, m₃⟩, -, -, n₃⟩, o⟩ := mU.1 m.1
    obtain ⟨a, b⟩ := mg.1 m.2
    have z (i) : u (.inl (.inr i)) = 0 := by simpa [p] using congrFun e i
    simp only [← o, z, a, b, zero_add] at m₃ n₃
    simp [funext_iff, a, b, ← o, z, ← m₃, ← n₃]
  rw [deg_prod _ _ (bdl x) (bdl y), dP x, dP y, deg_const] at h₁
  rw [e₁] at h₂
  rw [e₂, deg_const] at h₃
  simp only [map_zero] at h₁ h₃
  linarith [ht_nonneg (Bdl.map (f := f) k₀)]

theorem rk_image (k : Φ.comap .inl = ⊥) (t : Φ.map .snd = ⊤) (X) : rk (Φ.relImage X) = 1 - exc (Φ.map .fst) X := by
  have e := (rk_map_fst_add (R := Φ)).trans (rk_map_snd_add (R := Φ)).symm
  simp only [k, t, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at e
  rw [rk_relImage, k, inf_bot_eq, rk_bot, excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith

theorem rk_ratio (k : Φ.comap .inl = ⊥) (t : Φ.map .snd = ⊤) (q : GraphIso Ψ ⊥ N ⊥ ⊤) (r : rk K = Nat.card ι - 1) (a : 1 - ε ≤ exc N K) :
    1 - ε ≤ rk ((ratio K Φ Ψ).map .fst) ∧ rk ((ratio K Φ Ψ).comap .inr) ≤ ε := by
  have l₁ : (ratio K Φ Ψ).comap .inr ≤ Ψ.relImage K := fun x m => by
    obtain ⟨u, v, h, i, j⟩ := rel_ratio.1 (show (ratio K Φ Ψ).Rel 0 x by simpa [Lin.Sub.Rel] using m)
    obtain rfl : u = 0 := mem_bot.1 (k.le (by simpa [Lin.Sub.Rel] using h))
    exact mem_relImage.2 ⟨v, by simpa using j, i⟩
  have l₂ : Φ.relImage (N ⊔ K) ≤ (ratio K Φ Ψ).map .fst := fun x m => by
    obtain ⟨_, m, h⟩ := mem_relImage.1 m
    obtain ⟨v, k, w, n, rfl⟩ := Lin.Sub.mem_sup.1 m
    obtain ⟨u, o, rfl⟩ := Lin.Sub.mem_map.1 (q.source.ge k)
    exact Lin.Sub.mem_map.2 ⟨_, rel_ratio.2 ⟨_, _, h, mem_iff_rel.1 o, by simpa using n⟩, by simp⟩
  replace l₁ := rk_mono l₁; replace l₂ := rk_mono l₂
  rw [rk_image q.kernel q.target, q.source] at l₁; rw [rk_image k t, exc] at l₂
  exact ⟨by rw [exc] at a; linarith [rk_le_card (Φ.map .fst ⊔ (N ⊔ K))], by linarith⟩

theorem twistHt_ratio {D E : L.Div} (k : Bdl K') (p : Neutral Φ) (q : Neutral Ψ) (iso : GraphIso Ψ ⊥ (Ψ.map .fst) ⊥ ⊤) (l : K' ≤ K)
    (l' : (Φ.map .fst ⊔ Ψ.map .fst) ⊓ K ≤ K') : Bdl (ratio K Φ Ψ) ∧ twistHt (D - E) (ratio K Φ Ψ) ≤ twistHt (D - E) (link K' (Φ.map .fst) (Ψ.map .fst)) := by
  have b := link_mem k (Class.map Bdl (f := .fst) p.1) (Class.map Bdl (f := .fst) q.1)
  have p' : Neutral Φ.relSymm := Class.relSymm _ p; have q' : Neutral Ψ.relSymm := Class.relSymm _ q
  have s := Class.relComp _ b p'.1
  have h₁ := twistHt_relComp (D := 0) (D' := D - E) (by simp) p'.1 b
  rw [ratio_eq_link l l']
  have sub {x y} (h : ((link K' (Φ.map .fst) (Ψ.map .fst)).relComp Φ.relSymm).Rel x y) : y ∈ Ψ.map .fst := (rel_link.1 (rel_relComp.1 h).choose_spec.2).1.2
  generalize (link K' (Φ.map .fst) (Ψ.map .fst)).relComp Φ.relSymm = S at *
  have h₂ := twistHt_relComp (D := 0) (D' := E - D) (by simp) q'.1 (Class.relSymm _ s)
  have e₁ := deg_relSymm D E s; have e₂ := deg_relSymm D E (Class.relComp _ q.1 s)
  have r : rk (Ψ.relComp S) = rk S := by
    have dom {κ : Type} [Finite κ] {μ : Type} [Finite μ] {T : L.Sub (κ ⊕ μ)} {x} : x ∈ T.map .fst ↔ ∃ y, T.Rel x y :=
      ⟨fun h => let ⟨u, m, e⟩ := mem_map.1 h; ⟨fun k => u (.inr k), by subst e; simpa using mem_iff_rel.1 m⟩, fun ⟨_, h⟩ => mem_map.2 ⟨_, h, by simp⟩⟩
    have sl {κ : Type} [Finite κ] {T : L.Sub (Unit ⊕ κ)} {x} : x ∈ T.comap .inr ↔ T.Rel 0 x := by simp [Lin.Sub.Rel]
    have a : (Ψ.relComp S).map .fst = S.map .fst := by ext; simp only [dom, rel_relComp] at sub ⊢; grind
    have b : (Ψ.relComp S).comap .inr = Ψ.relImage (S.comap .inr) := by ext; simp only [sl, rel_relComp, mem_relImage]
    rw [← rk_map_fst_add, ← rk_map_fst_add (R := S), a, b, rk_relImage, iso.kernel, iso.slack, inf_eq_left.2 fun _ m => sub (sl.1 m)]; simp
  rw [show (Ψ.relComp S).relSymm = S.relSymm.relComp Ψ.relSymm from rel_ext (by simp [and_comm])] at e₂
  have r' : rk (S.relSymm.relComp Ψ.relSymm) = rk S := by
    rw [← r, ← rk_relSymm (R := Ψ.relComp S)]; exact congrArg rk (rel_ext (by simp [and_comm]))
  simp only [deg_elim, rk_relSymm, r, r', add_zero, twistHt_zero, p'.2, q'.2] at h₁ h₂ e₁ e₂
  exact ⟨Class.relComp _ q.1 s, by linarith⟩

variable [Sheaves L] [Places L] {J J' E E' D D' : L.Place → ℝ} {A : L.Sub (ι ⊕ Unit)}

theorem twist_ratio_le (j : Divisible J) (j' : Divisible J') (k : Bdl K') (p : Neutral Φ) (q : Neutral Ψ) (iso : GraphIso Ψ ⊥ (Ψ.map .fst) ⊥ ⊤) (l : K' ≤ K)
    (l' : (Φ.map .fst ⊔ Ψ.map .fst) ⊓ K ≤ K') (onto : 1 - ε ≤ exc (Ψ.map .fst) K) : Bdl (ratio K Φ Ψ) ∧
      twist J J' (ratio K Φ Ψ) ≤ ht K' + ε * (∫ v, J v) - (∫ v, J' v) + excMod J (Φ.map .fst) K' + excMod J' (Ψ.map .fst) K' := by
  have x : Neutral (Φ.map .fst) := Class.map _ p
  have y : Neutral (Ψ.map .fst) := Class.map _ q
  have len {J} (j : Divisible J) {X : L.Sub ι} (x : Bdl X) : lenAt (L := Wide L) (wide j) (.fst + .snd) (X.prod K') = excMod J X K' + rk K' * ∫ v, J v := by
    have := newVol_graph j (.fst + .snd) (Bdl.prod x k) zero_le_one
    rw [one_smul, one_smul] at this
    rw [excMod_eq j.regular.integrable j.regular.nonneg x k, sub_add_cancel, Lin.Sub.sup_eq_map, ← sheaf_prod x k]; exact this
  rw [twist_eq j j']
  refine (@twistHt_ratio (Wide L) instWorldWide _ _ _ _ _ _ (wide j) (wide j') k p q iso l l').imp_right fun h => h.trans ?_
  have d := @le_deg_link (Wide L) instWorldWide _ _ _ _ _ (wide j) (wide j') k x y
  have d' : (rk (Φ.map .fst) + rk K') * ddeg (wide j) + (rk (Ψ.map .fst) + rk K') * ddeg (wide j') - ht K' -
      lenAt (L := Wide L) (wide j) (.fst + .snd) ((Φ.map .fst).prod K') - lenAt (L := Wide L) (wide j') (.fst + .snd) ((Ψ.map .fst).prod K') ≤
        rk (link K' (Φ.map .fst) (Ψ.map .fst)) * ddeg (wide j) - twistHt (L := Wide L) (wide j - wide j') (link K' (Φ.map .fst) (Ψ.map .fst)) :=
    d.trans_eq (deg_elim (L := Wide L) ..)
  have one := rk_image iso.kernel iso.target ⊥
  rw [rk_relImage, iso.slack] at one
  simp only [bot_inf_eq, rk_bot, excess_bot₂] at one
  refine (le_sub_comm.1 d').trans ?_
  rw [len j x.1, len j' y.1, ddeg_wide_eq_integral, ddeg_wide_eq_integral, rk_link, show rk (Ψ.map .fst) = 1 by linarith]
  linarith [mul_le_mul_of_nonneg_right (onto.trans (excess_mono₃ (le_sup_right (a := Φ.map .fst)) l)) (integral_nonneg_of_ae j.regular.nonneg)]

theorem twist_le_add (j : Divisible J) (j' : Divisible J') (e : Divisible E) (e' : Divisible E') (A : L.Sub (ι ⊕ Unit)) :
    twist E E' A ≤ twist J J' A + ∫ v, |J v - J' v - (E v - E' v)| := by
  have d : ddeg |wide j - wide j' - (wide e - wide e')| = ∫ v, |J v - J' v - (E v - E' v)| :=
    integral_congr_ae ((names_self_value (L := L) (show (Wide L).Div from |wide j - wide j' - (wide e - wide e')|)).unique (.self fun v => |J v - J' v - (E v - E' v)|))
  rw [twist_eq j j', twist_eq e e', ← d]
  exact (twistHt_le_add (L := Wide L) (wide j - wide j') _ A).trans (by simp)

def Nearly (D : L.Place → ℝ) (A : L.Sub (ι ⊕ Unit)) (ε : ℝ) : Prop :=
  Bdl A ∧ Integrable D ∧ ∃ J J', Divisible J ∧ Divisible J' ∧ ∫ v, |D v - (J v - J' v)| ≤ ε ∧ twist J J' A ≤ ε

namespace Nearly

theorem mono (h : Nearly D A δ) (l : δ ≤ ε) : Nearly D A ε := let ⟨b, i, J, J', j, j', x, y⟩ := h; ⟨b, i, J, J', j, j', x.trans l, y.trans l⟩

theorem add (h : Nearly D A δ) (e : Integrable E) : Nearly (D + E) A (δ + ∫ v, |E v|) := by
  obtain ⟨b, i, J, J', j, j', x, y⟩ := h
  exact ⟨b, i.add e, J, J', j, j', (HasDiv.integral_abs_le (i.sub (j.regular.integrable.sub j'.regular.integrable)) e fun v => by simp; ring).trans
    (add_le_add x le_rfl), le_add_of_le_of_nonneg y (by positivity)⟩

theorem above (h : Nearly D A δ) (i' : Integrable D') (l : D' ≤ᵐ[volume] D) : Above D' A (2 * δ) := by
  obtain ⟨b, i, J, J', j, j', x, y⟩ := h
  have : ∫ v, max (D' v - (J v - J' v)) 0 ≤ ∫ v, |D v - (J v - J' v)| := integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..)
    (i.sub (j.regular.integrable.sub j'.regular.integrable)).abs (l.mono fun v l => by dsimp only; grind)
  exact ⟨b, i', J, J', j, j', by linarith⟩

theorem hasDiv (h : Nearly D A δ) (z : ∫ v, D v = 0) : HasDiv D A (4 * δ) := by
  obtain ⟨b, i, J, J', j, j', x, y⟩ := h
  have int {J} (j : Divisible (L := L) J) := j.regular.integrable
  have gap : |(∫ v, J v) - ∫ v, J' v| ≤ δ := le_trans (by rw [integral_sub i (by exact (int j).sub (int j')), integral_sub (int j) (int j'), z, zero_sub, abs_neg])
    (abs_integral_le_integral_abs.trans x)
  have cut {J J' : L.Place → ℝ} (j : Divisible J) (j' : Divisible J') (l : ∫ v, J' v ≤ ∫ v, J v) :
      ∃ E, Divisible E ∧ ∫ v, E v = ∫ v, J' v ∧ ∫ v, |J v - E v| = (∫ v, J v) - ∫ v, J' v := by
    have p := integral_nonneg_of_ae j'.regular.nonneg
    have e := j.smul (div_nonneg p (p.trans l))
    have d : ∫ v, (((∫ v, J' v) / ∫ v, J v) • J) v = ∫ v, J' v := (integral_const_mul ..).trans (div_mul_cancel_of_imp fun _ => by linarith)
    refine ⟨_, e, d, .trans (integral_congr_ae (j.regular.nonneg.mono fun v n => ?_)) ((integral_sub (int j) (int e)).trans (by rw [d]))⟩
    exact abs_of_nonneg (sub_nonneg.2 (mul_le_of_le_one_left n (div_le_one_of_le₀ l (p.trans l))))
  obtain ⟨E, E', e, e', same, near⟩ : ∃ E E', Divisible E ∧ Divisible E' ∧ ∫ v, E v = ∫ v, E' v ∧ ∫ v, |J v - J' v - (E v - E' v)| ≤ δ := by
    rw [abs_le] at gap
    obtain l | l := le_total (∫ v, J' v) (∫ v, J v)
    · obtain ⟨E, e, d, n⟩ := cut j j' l
      exact ⟨E, J', e, j', d, by simp only [sub_sub_sub_cancel_right]; linarith⟩
    · obtain ⟨E, e, d, n⟩ := cut j' j l
      exact ⟨J, E, j, e, d.symm, by simp only [sub_sub_sub_cancel_left, abs_sub_comm (E _)]; linarith⟩
  have := HasDiv.integral_abs_le (f := fun v => D v - (E v - E' v)) (i.sub ((int j).sub (int j'))) (((int j).sub (int j')).sub ((int e).sub (int e'))) (by simp)
  simp only [Pi.sub_apply] at this
  exact ⟨b, i, E, E', e, e', same, by linarith [twist_le_add j j' e e' A]⟩

end Nearly
end FormsAsCovers.Cover.Eqns
