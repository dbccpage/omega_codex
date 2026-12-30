import Gln.GaussianModel.AllRanks.Theta.RatioDivisor
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularTwists
import Gln.GaussianModel.Foundations.Graphs.Excess
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Lin.Sub Sheaf Places Graphs MeasureTheory Grand.Theta GaussianFoundations.Motives.GaloisCurveConstruction
open Grand (link rel_link link_mem)
variable {L Ω Ω' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def ratio (K : Ω.Sub ι) (Φ Ψ : Ω.Sub (ι ⊕ Unit)) : Ω.Sub (Unit ⊕ Unit) := Ψ.relComp ((K.comap (.fst - .snd)).relComp Φ.relSymm)

theorem rel_ratio {K : Ω.Sub ι} {Φ Ψ x y} : (ratio K Φ Ψ).Rel x y ↔ ∃ a b, Φ.Rel a x ∧ Ψ.Rel b y ∧ a - b ∈ K := by
  have e (a b) : (K.comap (.fst - .snd)).Rel a b ↔ a - b ∈ K := by simp [Lin.Sub.Rel]
  simp only [ratio, rel_relComp, rel_relSymm, e]; grind

theorem ratio_eq_link {K K' : Ω.Sub ι} {Φ Ψ : Ω.Sub (ι ⊕ Unit)} (l : K' ≤ K) (e : (Φ.map .fst ⊔ Ψ.map .fst) ⊓ K ≤ K') :
    ratio K Φ Ψ = Ψ.relComp ((link K' (Φ.map .fst) (Ψ.map .fst)).relComp Φ.relSymm) := by
  have m {Φ : Ω.Sub (ι ⊕ Unit)} {a x} (h : Φ.Rel a x) : a ∈ Φ.map .fst := mem_map.2 ⟨_, h, by simp⟩
  refine rel_ext fun x y => ?_
  simp only [rel_ratio, rel_relComp, rel_relSymm, rel_link]
  exact ⟨fun ⟨a, b, p, q, k⟩ => ⟨b, ⟨a, p, ⟨m p, m q⟩, e (mem_inf.2 ⟨sub_mem (le_sup_left (a := Φ.map .fst) (m p)) (le_sup_right (a := Φ.map .fst) (m q)), k⟩)⟩, q⟩,
    fun ⟨b, ⟨a, p, _, k⟩, q⟩ => ⟨a, b, p, q, l k⟩⟩

theorem rk_link [Ranked Ω] (K X Y : Ω.Sub ι) : rk (link K X Y) = rk X + rk Y - exc (X ⊔ Y) K := by
  have e : (X.prod Y).map (.fst - .snd) = X ⊔ Y := by
    ext z; simp only [mem_map, mem_sup, mem_prod]
    exact ⟨fun ⟨u, ⟨a, b⟩, e⟩ => ⟨_, a, _, neg_mem b, by simpa [sub_eq_add_neg] using e⟩, fun ⟨a, p, b, q, e⟩ => ⟨Sum.elim a (-b), ⟨p, neg_mem q⟩, by rw [← e]; ext; simp⟩⟩
  rw [link, Reduction.rk_inf_comap, e, rk_prod]

section
variable [World L]

theorem twistHt_link {K X Y : L.Sub ι} {D E : L.Div} (k : Bdl K) (x : Neutral X) (y : Neutral Y) (e : ddeg D = ddeg E) :
    twistHt (D - E) (link K X Y) ≤ ht K - (exc (X ⊔ Y) K + 2 * rk K) * ddeg D + lenAt D (.fst + .snd) (X.prod K) + lenAt E (.fst + .snd) (Y.prod K) := by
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
  rw [deg_prod _ _ (bdl x) (bdl y), dP x, dP y, deg_const, ← e] at h₁
  rw [e₁, deg_elim, rk_link] at h₂
  rw [e₂, deg_const] at h₃
  simp only [map_zero] at h₁ h₃
  linarith [ht_nonneg (Bdl.map (f := f) k₀)]

theorem twistHt_conj {R : L.Sub (ι ⊕ ι)} {Φ Ψ : L.Sub (ι ⊕ Unit)} {D : L.Div} (z : ddeg D = 0) (b : Bdl R) (p : Neutral Φ) (q : Neutral Ψ) :
    twistHt D (Ψ.relComp (R.relComp Φ.relSymm)) ≤ twistHt D R := by
  have p' : Neutral Φ.relSymm := Class.relSymm _ p
  have h₁ := twistHt_relComp (D' := 0) z (Class.relComp _ b p'.1) q.1
  have h₂ := twistHt_relComp (D := 0) (D' := D) (by simp) p'.1 b
  simp only [zero_add, add_zero, twistHt_zero, p'.2, q.2] at h₁ h₂
  exact h₁.trans h₂
end

variable [World L] [Sheaves L] [Places L] {J J' D D' : L.Place → ℝ} {R : L.Sub (ι ⊕ κ)} {S : L.Sub (κ ⊕ μ)} {δ ε : ℝ}

def twist (J J' : L.Place → ℝ) (R : L.Sub (ι ⊕ κ)) : ℝ := ht R + colength (Sum.elim (fun _ => J') fun _ => J) R - rk R * ∫ v, J' v

def HasDiv (D : L.Place → ℝ) (R : L.Sub (ι ⊕ κ)) (ε : ℝ) : Prop :=
  Bdl R ∧ Integrable D ∧ ∃ J J', Divisible J ∧ Divisible J' ∧ ∫ v, J v = ∫ v, J' v ∧ (∫ v, |D v - (J v - J' v)|) + twist J J' R ≤ ε

def Wide (L : Lin) : Lin := L
instance instWorldWide : World (Wide L) := regularTwistWorld L

def wide (j : Divisible J) : (Wide L).Div := newDiv j

theorem ddeg_wide_eq_integral (j : Divisible J) : ddeg (wide j) = ∫ v, J v := integral_congr_ae ((names_self_value (newDiv j)).unique (.self J))

theorem twist_eq (j : Divisible J) (j' : Divisible J') (R : L.Sub (ι ⊕ κ)) : twist J J' R = twistHt (L := Wide L) (wide j - wide j') R := by
  have s : Splits (Sum.elim (fun _ : ι => 0) fun _ : κ => -(newDiv j - newDiv j')) J' (Sum.elim (fun _ => J') fun _ => J) := by
    refine ⟨j'.regular, Sum.forall.2 ⟨fun _ => j'.regular, fun _ => j.regular⟩, Sum.forall.2 ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · simpa using (names_self_value (0 : named L)).unique (.self 0)
    · simpa using (names_self_value (-(newDiv j - newDiv j'))).unique (.self (-(J - J')))
  change _ = -(newVol (Sum.elim (fun _ : ι => 0) fun _ : κ => -(newDiv j - newDiv j')) R - ht R)
  rw [s.vol_eq, twist]; ring

theorem twist_nonneg (j : Divisible J) (j' : Divisible J') (e : ∫ v, J v = ∫ v, J' v) (b : Bdl R) : 0 ≤ twist J J' R :=
  twist_eq j j' R ▸ twistHt_nonneg (L := Wide L) (by simp [ddeg_wide_eq_integral, e]) b

theorem twist_ratio {K K' : L.Sub ι} {Φ Ψ : L.Sub (ι ⊕ Unit)} (j : Divisible J) (j' : Divisible J') (e : ∫ v, J v = ∫ v, J' v) (k : Bdl K') (p : Neutral Φ)
    (q : Neutral Ψ) (l : K' ≤ K) (l' : (Φ.map .fst ⊔ Ψ.map .fst) ⊓ K ≤ K') : Bdl (ratio K Φ Ψ) ∧
    twist J J' (ratio K Φ Ψ) ≤ ht K' - exc (Φ.map .fst) K * (∫ v, J v) + excMod J (Φ.map .fst) K' + excMod J' (Ψ.map .fst) K' := by
  have x : Neutral (Φ.map .fst) := Class.map _ p
  have y : Neutral (Ψ.map .fst) := Class.map _ q
  have b := link_mem k x.1 y.1
  have len {J} (j : Divisible J) {X : L.Sub ι} (x : Bdl X) : lenAt (L := Wide L) (wide j) (.fst + .snd) (X.prod K') = excMod J X K' + rk K' * ∫ v, J v := by
    have := newVol_graph j (.fst + .snd) (Bdl.prod x k) zero_le_one
    rw [one_smul, one_smul] at this
    rw [excMod_eq j.regular.integrable j.regular.nonneg x k, sub_add_cancel, Lin.Sub.sup_eq_map, ← sheaf_prod x k]; exact this
  rw [ratio_eq_link l l', twist_eq j j']
  refine ⟨Class.relComp _ q.1 (Class.relComp _ b (Class.relSymm _ p.1)), le_trans (@twistHt_conj (Wide L) _ _ instWorldWide _ _ _ (wide j - wide j') (by simp [ddeg_wide_eq_integral, e]) b p q) ?_⟩
  have h := @twistHt_link (Wide L) _ _ instWorldWide _ _ _ (wide j) (wide j') k x y (by simp [ddeg_wide_eq_integral, e])
  have h₁ := len j x.1
  have h₂ := len j' y.1
  refine h.trans (le_trans (le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl h₁) h₂)) ?_)
  rw [ddeg_wide_eq_integral, ← e]
  change ht K' - (exc (Φ.map .fst ⊔ Ψ.map .fst) K' + 2 * rk K') * _ + _ + _ ≤ _
  linarith [mul_le_mul_of_nonneg_right (show exc (Φ.map .fst) K ≤ exc (Φ.map .fst ⊔ Ψ.map .fst) K' by gcongr; exact le_sup_left)
    (integral_nonneg_of_ae j.regular.nonneg)]

namespace HasDiv
theorem mono (h : HasDiv D R δ) (l : δ ≤ ε) : HasDiv D R ε :=
  let ⟨b, i, J, J', j, j', e, h⟩ := h; ⟨b, i, J, J', j, j', e, h.trans l⟩

protected theorem perm (h : HasDiv D R δ) (g) : HasDiv D (perm g R) δ := by
  obtain ⟨b, i, J, J', j, j', e, h⟩ := h
  refine ⟨Invariant.bdl_perm g b, i, J, J', j, j', e, le_trans (le_of_eq ?_) h⟩
  rw [twist_eq j j', twist_eq j j']; exact congrArg _ (twistHt_perm (L := Wide L) g b)

protected theorem relSymm (h : HasDiv D R δ) : HasDiv (-D) R.relSymm δ := by
  obtain ⟨b, i, J, J', j, j', e, h⟩ := h
  refine ⟨Class.relSymm _ b, i.neg, J', J, j', j, e.symm, le_trans (le_of_eq (congrArg₂ _ ?_ ?_)) h⟩
  · congr 1; ext v; rw [← abs_neg]; congr 1; simp; ring
  · rw [twist_eq j j', twist_eq j' j, ← neg_sub]; exact twistHt_relSymm (L := Wide L) (by simp [ddeg_wide_eq_integral, e]) b

theorem integral_abs_le {α : Type*} [MeasureSpace α] {f g h : α → ℝ} (i : Integrable g) (j : Integrable h) (e : ∀ v, f v = g v + h v) :
    ∫ v, |f v| ≤ (∫ v, |g v|) + ∫ v, |h v| := by
  rw [← integral_add i.abs j.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.abs.add j.abs) (.of_forall fun v => (congrArg abs (e v)).trans_le (abs_add_le ..))

protected theorem relComp (k : HasDiv D' S ε) (h : HasDiv D R δ) : HasDiv (D' + D) (S.relComp R) (ε + δ) := by
  obtain ⟨b, i, J, J', j, j', e, h⟩ := h
  obtain ⟨b', i', E, E', m, m', e', k⟩ := k
  have int {J} (j : Divisible (L := L) J) := j.regular.integrable
  refine ⟨Class.relComp _ b' b, i'.add i, _, _, m.add j, m'.add j', by rw [integral_add' (int m) (int j), integral_add' (int m') (int j'), e, e'], ?_⟩
  have h₁ : twist (E + J) (E' + J') (S.relComp R) ≤ twist E E' S + twist J J' R := by
    rw [twist_eq j j', twist_eq m m', twist_eq (m.add j) (m'.add j'), show wide (m.add j) - wide (m'.add j') = wide m - wide m' + (wide j - wide j') from
      add_sub_add_comm (wide m) (wide j) (wide m') (wide j')]
    exact twistHt_relComp (L := Wide L) (by simp [ddeg_wide_eq_integral, e]) b b'
  have h₂ := integral_abs_le (f := fun v => (D' + D) v - ((E + J) v - (E' + J') v)) (i'.sub ((int m).sub (int m'))) (i.sub ((int j).sub (int j'))) fun v => by simp; ring
  simp only [Pi.sub_apply] at h₂
  linarith

theorem change (h : HasDiv D R δ) (i' : Integrable D') : HasDiv D' R (δ + ∫ v, |D' v - D v|) := by
  obtain ⟨b, i, J, J', j, j', e, h⟩ := h
  have := integral_abs_le (f := fun v => D' v - (J v - J' v)) (i'.sub i) (i.sub (j.regular.integrable.sub j'.regular.integrable)) fun v => by simp
  simp only [Pi.sub_apply] at this
  exact ⟨b, i', J, J', j, j', e, by linarith⟩

theorem ht_le {R : L.Sub (ι ⊕ Unit)} (h : HasDiv 0 R δ) : ht R ≤ δ := by
  obtain ⟨b, i, J, J', j, j', e, h⟩ := h
  have k := twistHt_le_add (L := Wide L) (wide j - wide j') 0 R
  have d : ddeg |wide j - wide j'| = ∫ v, |J v - J' v| :=
    integral_congr_ae ((names_self_value (L := L) (show (Wide L).Div from |wide j - wide j'|)).unique (.self fun v => |J v - J' v|))
  replace k : ht R ≤ twist J J' R + _ := (twistHt_zero (L := Wide L) R).ge.trans (k.trans (add_le_add (twist_eq j j' R).ge le_rfl))
  rw [sub_zero, d] at k
  simp only [Pi.zero_apply, zero_sub, abs_neg] at h
  exact k.trans (by simpa [add_comm] using h)
end HasDiv
end FormsAsCovers.Powers.Bands
