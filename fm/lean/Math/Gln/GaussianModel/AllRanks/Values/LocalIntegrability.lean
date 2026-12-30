import Gln.GaussianModel.AllRanks.Values.ElementaryDivisors
import Gln.GaussianModel.AllRanks.Weight.LatticeLaw
import Gln.GaussianModel.AllRanks.Weight.Points.Basic
import Gln.GaussianModel.AllRanks.Line.Defs

noncomputable section

namespace Grand.FunField
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory Value
open Maass (HaarGroup Profile Divisor IsBox thin)
open scoped ENNReal

variable {E E' : Type} [VField E] [VField E'] {G : HaarGroup} {F : FunField (lin E) G} {T T' : Maass.Frame F.K G F.P} {X Y : (lin E).Sub Unit}
  {α α' β : Profile G} {s t r : ℝ}

theorem _root_.Grand.Value.apart_of_on {S S' : Set Site} {X Y X' Y' : (lin E).Sub Unit} (d : Disjoint S S') (a : On S X) (b : On S Y) (a' : On S' X') (b' : On S' Y') :
    (X, Y) ⫫ (X', Y') := by
  rw [Grand.on_iff_lies] at a b a' b'
  exact (lies_prod.2 ⟨a, b⟩).apart (lies_prod.2 ⟨a', b'⟩) d

def Space.excess (x : F.Space) (t : ℝ) (B : F.K.Sub Unit) (X : (lin E).Sub Unit) : ℝ≥0∞ :=
  ∫⁻ s in Ioi t, .ofReal (1 - rk B - x.rksQuot s B (.mk _ (exists_int_idem X).choose_spec.1))

namespace VPoint
variable (y : F.VPoint E')

theorem gap_emb {e : E} (h : 0 ≤ v e) (i : e * e = e) (s B) : gap s (y.pt B) (y.pt (F.emb (ran e))) = 1 - rk B - rksQuot s (y.pt B) (y.hom e) := by
  rw [y.pt_emb, linEmb_ran, ValuedFieldHom.coe_toOpHom, gap_eq (by simpa) (by rw [← map_mul, i])]; simp

theorem excess_space (t B X) : y.space.excess t B X = excess t (y.pt B) (y.pt (F.emb X)) := by
  obtain ⟨a, b, c⟩ := (exists_int_idem X).choose_spec
  refine lintegral_congr fun s => ?_
  have := y.gap_emb a b s B
  rw [c] at this
  rw [this, rksQuot_space]; rfl

theorem eventually_gap_le {B} (n : ¬y.pt (F.emb X) ≤ y.pt B) : ∃ c, ∃ ε > 0, ∀ᶠ x in 𝓝 y.space, ∀ (L : Type) [VField L] (z : F.VPoint L), z.space = x →
    ε ≤ 1 - rk (z.pt B) - gap c (z.pt B) (z.pt (F.emb X)) := by
  obtain ⟨e, h, i, rfl⟩ := exists_int_idem X
  obtain ⟨ε, p, l⟩ := exists_between ((exc_nonneg ..).lt_of_ne' (mt excess_eq_zero₂.1 n))
  rw [y.pt_emb, linEmb_ran] at l
  obtain ⟨c, c0, l⟩ := ((eventually_ge_atTop 0).and ((tendsto_rksQuot ..).eventually_const_lt l)).exists
  have k {L : Type} [VField L] (Y) (a : L) : lenQuot (c + 1) Y a - lenQuot c Y a ∈ Icc (rksQuot c Y a) (rksQuot (c + 1) Y a) := by
    have m {s t} : IntervalIntegrable (rksQuot · Y a) volume s t := (monotone_rksQuot Y a).intervalIntegrable
    rw [lenQuot, lenQuot, ← intervalIntegral.integral_of_le c0, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_interval_sub_left m m]
    exact ⟨le_trans (by simp) (intervalIntegral.integral_mono_on (by simp) intervalIntegrable_const m fun _ h => rksQuot_mono Y a h.1),
      (intervalIntegral.integral_mono_on (by simp) m intervalIntegrable_const fun _ h => rksQuot_mono Y a h.2).trans (by simp)⟩
  have : Continuous fun x : F.Space => x.lenQuot (c + 1) B (.mk e h) - x.lenQuot c B (.mk e h) := by fun_prop
  refine ⟨c + 1, ε, p, ((this.tendsto y.space).eventually_const_lt (l.trans_le (k ..).1)).mono ?_⟩
  rintro _ l L _ z rfl
  simpa [-pt_emb, z.gap_emb h i] using l.le.trans (k ..).2

theorem on_emb {S} (o : On S X) : On S (y.pt (F.emb X)) := y.pt.on (F.emb.on o)

theorem pt_le_sup {Z A B} (d : Disjoint T.sites T'.sites) (l : Z ≤ T.box T' A B) : y.pt Z ≤ y.pt (T.K A) ⊔ y.pt (T'.K B) :=
  (y.pt.mono (l.trans (sup_le_sup inf_le_left inf_le_right))).trans_eq (y.pt.map_sup_of_indep (On.indep (T.on_K A) (T'.on_K B) d))

theorem tendsto_excess (d : Disjoint T.sites T'.sites) (o : On T.sites X) (o' : On T'.sites Y) {D} (h : Spans X D Y) (l : F.emb D ≤ T.D T' β)
    {A B} (b : IsBox β A B) (n : ¬y.pt (F.emb Y) ≤ y.pt (T'.K B)) :
    Tendsto (fun p : ℝ × F.Space => p.2.excess p.1 (T.K A) X) (atTop ×ˢ 𝓝 y.space) (𝓝 0) := by
  obtain ⟨c, ε, q, k⟩ := y.eventually_gap_le n
  obtain ⟨p, h, f⟩ := h
  have t := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal ε)⁻¹) ((tendsto_poleAt_atBot f).comp
    (tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (tendsto_fst (g := 𝓝 y.space))))) (.inr (by simpa))
  rw [mul_zero] at t
  refine tendsto_nhds_bot_mono t (((eventually_ge_atTop 0).prod_mk k).mono fun ⟨t, x⟩ ⟨t0, k⟩ => ?_)
  obtain ⟨L, _, z, rfl⟩ := x.exists_point
  have u := h.map z.hom
  simp only [← z.pt_emb] at u
  dsimp only [Function.comp]
  rw [← sub_eq_add_neg, z.excess_space, excess_comm t0, ← ENNReal.mul_le_iff_le_inv (by simpa) (by simp)]
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (k L z rfl)) le_rfl).trans (u.excess_le (apart_of_on d (z.on_emb o) (z.pt.on (T.on_K A)) (z.pt.on (T'.on_K B)) (z.on_emb o'))
    (z.pt_le_sup d (l.trans (T.D_le_box T' b))) t c) |>.trans_eq (by simp)

variable [F.curve.IsAdditive] (m : T ∈ F.curve.frames) (m' : T' ∈ F.curve.frames) (d : Disjoint T.sites T'.sites)
  (u : T.unit * T.width = 1) (u' : T'.unit * T'.width = 1) {Z : (lin E').Sub Unit} (o : On T.sites Z) (z : rk Z = T.unit * β.mass) {g : E'}
include m m' d u u' o z

theorem layer {A B C : Divisor G F.P} (b : IsBox β B A) (w : A.mass + C.mass + β.mass ≤ T'.width)
    (h : Splitting (Z ⊔ y.pt (T'.K (A + C))) (y.pt (T.D T' β) ⊔ y.pt (T'.K (A + C))) g) (t) :
    ∃ g', Splitting (Z ⊔ y.pt (T'.K C)) (y.pt (T.D T' β) ⊔ y.pt (T'.K C)) g' ∧
      .ofReal (T'.unit * A.mass) * excess t Z (y.pt (T.K B)) + poleAt (-t) g' ≤ poleAt (-t) g := by
  have := A.mass_nonneg; have := β.mass_nonneg; have := C.mass_nonneg
  have e : T.D (T'.sub C) β = T.D T' β ⊓ (T.K 0 ⊓ T'.K C) := by simpa using Maass.Curve.D_sub m m' d 0 C β
  have le := y.pt.mono (e.trans_le (inf_le_right.trans inf_le_right))
  have k : y.pt (T.D (T'.sub C) β) = (Z ⊔ y.pt (T'.K C)) ⊓ y.pt (T.D T' β) := by
    refine eq_of_le_of_rk_le (le_inf (le_sup_of_le_right le) (y.pt.mono (e.trans_le inf_le_left))) ?_
    have a := rk_sup_add_inf (Z ⊔ y.pt (T'.K C)) (y.pt (T.D T' β))
    have l := y.pt.mono (T'.K_anti (le_add_self : C ≤ A + C))
    have c : β.mass ≤ T.width := le_of_mul_le_mul_left (by simpa [z, u] using rk_mono (le_top : Z ≤ ⊤)) T.unit_pos
    rw [show Z ⊔ y.pt (T'.K C) ⊔ y.pt (T.D T' β) = ⊤ by have := h.sup; order, (On.indep o (y.pt.on (T'.on_K C)) d).rk_sup] at a
    simp only [y.pt.rk_eq, Maass.Curve.IsAdditive.rk_D m m' d, Maass.Curve.IsAdditive.rk_D m (F.curve.sub_mem m' C) d, T'.rk_K, z,
      Maass.Frame.sub_unit, Maass.Frame.sub_width] at a ⊢
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at a ⊢
    rw [max_eq_left (by linarith), show rk (⊤ : (lin E').Sub Unit) = 1 by simp] at a
    exact le_of_eq (by linear_combination a + (1 - T.unit * β.mass) * u' + T'.unit * C.mass * u)
  convert h.layer (Y := y.pt (T.K B)) (apart_of_on d o (y.pt.on (T.on_K B)) (y.pt.on (T'.on_K C)) (y.pt.on (T'.on_K _)))
    (y.pt.mono (T'.K_anti le_add_self)) (k ▸ le_inf le (add_comm C A ▸ y.pt_le_sup (T' := T'.sub C) d (T.D_le_box _ b))) t using 7
  rw [y.pt.rk_eq, y.pt.rk_eq, T'.rk_K_of_le (by linarith), T'.rk_K_of_le (by simp; linarith), Divisor.mass_add]; ring

theorem layers {I : Type} {A B : I → Divisor G F.P} (b : ∀ i, IsBox β (B i) (A i)) (s : Finset I) (w : (∑ i ∈ s, A i).mass + β.mass ≤ T'.width)
    (h : Splitting (Z ⊔ y.pt (T'.K (∑ i ∈ s, A i))) (y.pt (T.D T' β) ⊔ y.pt (T'.K (∑ i ∈ s, A i))) g) (t) :
    ∑ i ∈ s, .ofReal (T'.unit * (A i).mass) * excess t Z (y.pt (T.K (B i))) ≤ poleAt (-t) g := by
  induction s using Finset.cons_induction generalizing g with
  | empty => simp
  | cons i s _ k =>
    rw [Finset.sum_cons] at w h ⊢
    rw [Divisor.mass_add] at w
    obtain ⟨g', h', l⟩ := y.layer m m' d u u' o z (b i) w h t
    exact le_trans (by gcongr; exact k (by linarith [(A i).mass_nonneg]) h') l

theorem integral_gap_le (w : α.mass + β.mass ≤ T'.width) (h : Splitting (Z ⊔ y.K T' α) (y.pt (T.D T' β) ⊔ y.K T' α) g) (t0 : 0 ≤ t) (l : t ≤ r)
    {ε : ℝ} (p : 0 ≤ ε) (le : poleAt (-t) g ≤ .ofReal (T'.unit * ε)) : ∫ a, α a * ∫ s in t..r, gap s (y.K T (β.about a)) Z ≤ ε := by
  refine ge_of_tendsto (f := fun δ => ε + α.mass * ((r - t) * (T.unit * (β.mass - (β.lower δ).mass)))) (x := 𝓝[>] 0) (.mono_left
    (by simpa using ((((β.tendsto_mass_lower.const_sub β.mass).const_mul T.unit).const_mul (r - t)).const_mul α.mass).const_add ε) nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun δ q => ?_)
  obtain ⟨n, γ, x, b, rfl⟩ := α.exists_cells (Divisor.thin_isBox (P := F.P) β q)
  have e : (∑ i, (γ i).about (x i)).about F.var.pt = ∑ i, (γ i).about (x i • F.var.pt) := by simp [Divisor.about_sum, Divisor.about_about]
  have k := (y.layers m m' d u u' o z (fun i => (b i).1 (x i • F.var.pt)) .univ (by simpa using w) (e ▸ h) t).trans le
  have int {X : (lin E').Sub Unit} : IntervalIntegrable (gap · X Z) volume t r := (antitone_gap X Z).intervalIntegrable
  have pos {X : (lin E').Sub Unit} : 0 ≤ ∫ s in t..r, gap s X Z := intervalIntegral.integral_nonneg l (by simp)
  let f i := ∫ s in t..r, gap s (y.pt (T.K ((β.lower δ).about (x i • F.var.pt)))) Z
  have sum : ∑ i, (γ i).mass * f i ≤ ε := by
    have := T'.unit_pos
    refine le_of_mul_le_mul_left ?_ this
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (f := fun i => T'.unit * ((γ i).mass * f i)) fun i _ => mul_nonneg this.le (mul_nonneg (γ i).mass_nonneg pos)]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) k
    rw [← mul_assoc, ENNReal.ofReal_mul' pos, excess_comm t0, intervalIntegral.integral_of_le l, ofReal_integral_eq_lintegral_ofReal int.1 (.of_forall fun _ => gap_nonneg ..)]
    exact mul_le_mul' (by rw [Divisor.mass_about]) (lintegral_mono_set (t := Ioi t) fun _ m => m.1)
  set c := (r - t) * (T.unit * (β.mass - (β.lower δ).mass))
  have j (i : Fin n) (_ : i ∈ Finset.univ) := (Divisor.integrable ((γ i).about (x i))).mul_const (f i + c)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun a => by exact mul_nonneg (Divisor.nonneg ..) pos) (integrable_finsetSum _ j) (.of_forall fun a => ?_)) ?_
  · simp only [Divisor.sum_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain e | q := (((γ i).about (x i)).nonneg a).eq_or_lt'
    · simp only [e, zero_mul, le_rfl]
    have q' : 0 < (γ i).about (x i • F.var.pt) (a • F.var.pt) := by rw [← Divisor.about_about]; exact q.trans_le (Divisor.le_about ..)
    have sub : (β.lower δ).about (x i • F.var.pt) ≤ (β.about a).about F.var.pt := Divisor.le_def.2 fun z => by
      obtain e | n := (((β.lower δ).about (x i • F.var.pt)).nonneg z).eq_or_lt'
      exacts [e.trans_le (by simp), by rw [Divisor.about_about]; linarith [(b i).1 _ z _ n q']]
    have c : β.mass ≤ T.width := le_of_mul_le_mul_left (by simpa [z, u] using rk_mono (le_top : Z ≤ ⊤)) T.unit_pos
    gcongr
    refine (intervalIntegral.integral_mono l int (int.add intervalIntegrable_const) fun s => gap_le_of_le (y.pt.mono (T.K_anti sub)) s Z).trans_eq ?_
    rw [intervalIntegral.integral_add int intervalIntegrable_const, y.pt.rk_eq, y.pt.rk_eq, T.rk_K_of_le ((Divisor.mass_mono sub).trans (by simpa)),
      T.rk_K_of_le (by simpa)]
    simp +zetaDelta only [Divisor.mass_about, intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [integral_finsetSum _ j]
    simp only [integral_mul_const, ← Divisor.mass_eq_integral]
    simpa [mul_add, Finset.sum_add_distrib, Finset.sum_mul] using sum

end VPoint
end Grand.FunField
