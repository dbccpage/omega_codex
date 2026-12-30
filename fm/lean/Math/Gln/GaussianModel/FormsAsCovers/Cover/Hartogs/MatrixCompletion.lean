import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.Poles
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.FormulaSlices

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter MeasureTheory Grand.Theta FormsAsCovers.Powers.Bands GaussianFoundations.Motives.GaloisCurveConstruction

variable {L : Lin} [World L] {ι : Type} [Finite ι] {a b : L.Sub (Unit ⊕ Unit)} {δ ε : ℝ}

theorem isMatrix_iff_rk {Ω : Lin} [Ranked Ω] {a : Ω.Sub (Unit ⊕ Unit)} : IsMatrix a ↔ rk a = 1 ∧ rk (a.comap .inr) = 0 :=
  ⟨fun h => by simp [h.rk_eq, h.2], fun h => ⟨eq_of_le_of_rk_le le_top (by simp; linarith [rk_map_fst_add (R := a), h.1, h.2]), by simpa using h.2⟩⟩

theorem poles_sub_le {D : L.Div} (pos : 0 ≤ D) (a b) : poles D a - ht a ≤ poles D b - ht b + ddeg D * dist a b := by
  have := (abs_le.1 (abs_vol_sub_le (D := Sum.elim (fun _ : Unit => 0) fun _ : Unit => D) (V := D) (by simp [pos, abs_of_nonneg]) a b)).1
  simp only [poles, deg]; linarith

theorem poles_of_near {D : L.Div} (z : ddeg D = 0) (x : Bdl a) (y : Bdl b) (m : IsMatrix b) (n : NearIso a ε) (t : twistHt D a ≤ ε) (h : ht b ≤ ht a)
    (d : dist a b ≤ 3 * ε) (one : ddeg D⁻ ≤ 1) : poles D⁻ b ≤ 4 * ε ∧ ddeg D⁻ ≤ ht b + 8 * ε := by
  have pos := divisor_degree_nonneg (negPart_nonneg D); have e0 := (rk_nonneg _).trans n.2.1
  have p : poles D⁻ a ≤ ε := (poles_anti (neg_le_negPart D)).trans (by rwa [poles_eq, neg_neg])
  have same : ddeg D⁺ = ddeg D⁻ := by rw [← sub_eq_zero, ← map_sub, posPart_sub_negPart, z]
  have l := le_ht_of_disjoint (posPart_nonneg D) (negPart_nonneg D) same (posPart_inf_negPart_eq_zero D) x
  rw [posPart_sub_negPart, same] at l
  have r := mul_le_mul_of_nonneg_left (show 1 - 3 * ε ≤ rk (a.map .fst) + rk (a.map .snd) - rk a by
    linarith [rk_map_fst_add (R := a), rk_map_snd_add (R := a), n.1, n.2.1, n.2.2]) pos
  have u := poles_sub_le (negPart_nonneg D) a b; have v := poles_sub_le (negPart_nonneg D) b a
  rw [dist_comm] at v
  constructor <;> linarith [mul_le_of_le_one_left e0 one, mul_le_of_le_one_left (dist_nonneg (x := a) (y := b)) one, ht_graph_le y y m le_rfl (negPart_nonneg D)]

variable [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {X Y : L.Place → ℝ}

def orders (D : (Wide L).Div) : L.Place → ℝ := value (L := L) D

section
variable (D E : (Wide L).Div)

theorem integrable_orders : Integrable (orders D) := integrable_of_signed (value_mem _)
theorem degree_eq₂ : ddeg D = ∫ v, orders D v := rfl
theorem orders_add : ∀ᵐ v, orders (D + E) v = orders D v + orders E v := value_add (L := L) D E
theorem orders_smul (t : ℝ) : ∀ᵐ v, orders (t • D) v = t * orders D v := value_smul (L := L) t D
theorem orders_neg : ∀ᵐ v, orders (-D) v = -orders D v := by simpa only [neg_one_smul ℝ D, neg_one_mul] using orders_smul D (-1)
theorem orders_sub : ∀ᵐ v, orders (D - E) v = orders D v - orders E v := (orders_add (D - E) E).mono fun _ e => by rw [sub_add_cancel] at e; linarith
theorem orders_sup : ∀ᵐ v, orders (D ⊔ E) v = max (orders D v) (orders E v) := 
  have h := (names_self_value (L := L) D).sup (names_self_value (L := L) E); (names_self_value (L := L) (show (Wide L).Div from D ⊔ E)).unique h

theorem orders_posPart : ∀ᵐ v, orders D⁺ v = max (orders D v) 0 := by
  filter_upwards [orders_sup D 0, orders_smul D 0] with v a b
  rw [zero_smul, zero_mul] at b; rwa [b] at a

end

theorem orders_wide {J J' : L.Place → ℝ} (j : Divisible J) (j' : Divisible J') : ∀ᵐ v, orders (wide j - wide j') v = J v - J' v :=
  (names_self_value (L := L) (wide j - wide j')).unique (.self (J - J'))

structure Vanishes (X : L.Place → ℝ) (a : L.Sub (Unit ⊕ Unit)) (ε : ℝ) : Prop where
  bdl : Bdl a
  le (D : (Wide L).Div) {g : L.Place → ℝ} : Integrable g → 0 ≤ g → (∀ᵐ v, orders D v ≤ X v + g v) → twistHt (L := Wide L) D a ≤ ε + ∫ v, g v

theorem vanishes_of {E : (Wide L).Div} {f : L.Place → ℝ} (b : Bdl a) (i : Integrable f) (pos : 0 ≤ f) (l : ∀ᵐ v, X v ≤ orders E v + f v)
    (t : (∫ v, f v) + twistHt (L := Wide L) E a ≤ ε) : Vanishes X a ε := ⟨b, fun D g j p le => by
  have h := twistHt_le_add (L := Wide L) E (E + (D - E)⁺) a
  have k := poles_anti (L := Wide L) (a := a) (neg_le_neg (sub_le_iff_le_add'.1 (le_posPart (D - E))))
  have d : ddeg (D - E)⁺ ≤ _ := (integral_mono_ae (integrable_orders _) (i.add j) (by
    filter_upwards [orders_posPart (D - E), orders_sub D E, l, le] with v a b l le
    rw [a, b]; exact max_le (by simp only [Pi.add_apply]; linarith) (add_nonneg (pos v) (p v)))).trans_eq (integral_add' i j)
  rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (posPart_nonneg _), Nat.card_unique, Nat.cast_one, one_mul] at h
  exact k.trans (h.trans (by linarith))⟩

theorem Above.vanishes : Above X a ε → Vanishes X a ε := fun ⟨b, i, _, _, j, j', h⟩ =>
  vanishes_of b (i.sub (j.regular.integrable.sub j'.regular.integrable)).pos_part (fun _ => le_max_right ..)
    ((orders_wide j j').mono fun _ e => by rw [e]; exact sub_le_iff_le_add'.1 (le_max_left ..)) (twist_eq j j' a ▸ h)

theorem exists_wide : HasDiv X a ε → ∃ D : (Wide L).Div, ddeg D = 0 ∧ Integrable (fun v => |X v - orders D v|) ∧ (∫ v, |X v - orders D v|) ≤ ε ∧
    twistHt (L := Wide L) D a ≤ ε := fun ⟨b, i, J, J', j, j', e, h⟩ => by
  refine ⟨wide j - wide j', by simp [ddeg_wide_eq_integral, e], (i.sub (integrable_orders _)).abs, ?_, (twist_eq j j' a).ge.trans (le_of_add_le_of_nonneg_right h (by positivity))⟩
  exact (integral_congr_ae ((orders_wide j j').mono fun _ e => by simp only [e])).trans_le (le_of_add_le_of_nonneg_left h (twist_nonneg j j' e b))

theorem hasDiv_vanishes (h : HasDiv X a ε) : Vanishes X a (ε + ε) :=
  let ⟨_, _, i, l, t⟩ := exists_wide h; vanishes_of h.1 i (fun _ => abs_nonneg _) (.of_forall fun _ => sub_le_iff_le_add'.1 (le_abs_self _)) (add_le_add l t)

theorem Vanishes.mono (h : Vanishes X a δ) (l : Y ≤ᵐ[volume] X) (e : δ ≤ ε) : Vanishes Y a ε :=
  ⟨h.1, fun D _ i p k => (h.2 D i p (by filter_upwards [k, l] with v k l; linarith)).trans (by linarith)⟩

theorem Vanishes.relComp (h : Vanishes Y b δ) (k : HasDiv X a ε) : Vanishes (Y + X) (b.relComp a) (δ + 2 * ε) := ⟨Class.relComp _ h.1 k.1, fun D g j p le => by
  obtain ⟨E, z, i, l, t⟩ := exists_wide k
  have u := h.2 (D - E) (j.add i) (add_nonneg p fun _ => abs_nonneg _) (by
    filter_upwards [le, orders_sub D E] with v a b
    simp only [Pi.add_apply] at *; linarith [le_abs_self (X v - orders E v)])
  have w := twistHt_relComp (L := Wide L) (D' := D - E) z k.1 h.1
  rw [sub_add_cancel] at w
  rw [integral_add' j i] at u
  exact w.trans ((add_le_add u t).trans (by linarith))⟩

section
open Formula (left first second eval const)
variable (rich : (consts c).Rich)
include rich

theorem _root_.FormsAsCovers.Cover.Formula.exists_compl (f : Formula c ι) : ∃ C, c.C C ∧ ∀ᶠ y in c.generic, IsCompl (f.first y) C := by
  obtain ⟨r, e⟩ := f.exists_rk
  obtain ⟨x, ex, val⟩ := (e.and f.excess_value_le).exists
  have a := (f.mem x).2.1
  obtain ⟨p, le, d⟩ := ((rk_inf_le_value a).and (c.eventually_dom a)).exists
  obtain ⟨C, k, h⟩ := exists_const_compl rich (p.const (f.second x))
  rw [isCompl_iff_rk, p.emb.rk_eq d] at h
  refine ⟨C, k, ?_⟩
  filter_upwards [e, val, c.eventually_dom a, c.eventually_dom (c.alg_of_const k)] with y e val d d'
  have eq := y.emb.exc_apply_apply d' d
  rw [y.map_const k] at eq
  replace val := eq ▸ val C k
  simp only [exc, sup_comm C] at val
  refine isCompl_iff_rk.2 ⟨le_antisymm ?_ (rk_nonneg _), by linarith [e.1, ex.2, h.2]⟩
  linarith [le C k, h.1, rk_sup_add_inf (f.first y) C, rk_sup_add_inf (f.second x) C]

theorem _root_.FormsAsCovers.Cover.Formula.exists_matrix (f : Formula c (Unit ⊕ Unit)) (h : ∀ᶠ y in c.generic, 1 - ε ≤ rk (f.first y) ∧ rk ((f.first y).comap .inr) ≤ ε) :
    ∃ g : Formula c (Unit ⊕ Unit), ∀ᶠ y in c.generic, (IsMatrix (g.first y) ∧ ht (g.first y) ≤ ht (f.first y) ∧ dist (f.first y) (g.first y) ≤ 3 * ε) ∧
      IsMatrix (g.second y) ∧ ht (g.second y) ≤ ht (f.second y) ∧ dist (f.second y) (g.second y) ≤ 3 * ε := by
  obtain ⟨B, b, hB⟩ := (f.comap .inr).exists_compl rich
  let f' := f.inf (const (B.comap .snd) (Class.comap _ b))
  obtain ⟨C, k, hC⟩ := (f'.map .fst).exists_compl rich
  let g := f'.sup (const (C.prod ⊥) (Class.prod _ k (Class.bot _)))
  have low {a : L.Sub (Unit ⊕ Unit)} {X Y} (b : Bdl a) (x : c.C X) (y : c.C Y) : ht (a ⊓ X ⊔ Y) ≤ ht a :=
    (ht_sup_neutral (Bdl.inf b (c.finiteHeight_of_const x)) (c.C.neutral y)).trans (ht_inf_neutral b (c.C.neutral x))
  refine ⟨g, ?_⟩
  filter_upwards [h, hB, hC, f.exists_rk.choose_spec, g.exists_rk.choose_spec, (g.comap .inr).exists_rk.choose_spec, (f.exists_excess_slices_eq g).choose_spec]
    with y h (hB : IsCompl ((f.first y).comap .inr) B) (hC : IsCompl ((f'.first y).map .fst) C) r₁ r₂ r₃ r₄
  have m : IsMatrix (g.first y) := by
    refine isMatrix_iff.2 ⟨fun u => ?_, fun v r => ?_⟩
    · obtain ⟨p, m, q, n, rfl⟩ := Lin.Sub.mem_sup.1 (hC.sup_eq_top.ge (show u ∈ _ by simp))
      exact ⟨_, (rel_le_iff.1 le_sup_left _ _ (mem_map_fst.1 m).choose_spec).add (rel_le_iff.1 le_sup_right _ _ (rel_prod.2 ⟨n, zero_mem _⟩))⟩
    obtain ⟨p, m, q, n, e⟩ := Lin.Sub.mem_sup.1 r
    obtain ⟨n, z⟩ := Lin.Sub.mem_prod.1 n
    replace m : (f'.first y).Rel (-fun i => q (.inl i)) v := by
      convert mem_iff_rel.1 m using 2 <;> simp [eq_sub_of_add_eq e, show ∀ i, q (.inr i) = 0 from congrFun (Lin.Sub.mem_bot.1 z)]
    rw [Lin.Sub.mem_bot.1 (hC.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨mem_map_fst.2 ⟨_, m⟩, neg_mem n⟩))] at m
    exact Lin.Sub.mem_bot.1 (hB.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨by simpa [Lin.Sub.Rel] using (rel_inf.1 m).1, rel_comap_snd.1 (rel_inf.1 m).2⟩))
  have e : exc (f.first y) (g.first y) ≤ ε := by
    refine le_trans (b := exc (f.first y) (f.first y ⊓ B.comap .snd)) (by gcongr; exact le_sup_left) ?_
    grw [excess_inf_le₂, excess_eq_zero₂.2 le_rfl, exc, rk_le_card (_ ⊔ _), rk_comap, exc, rk_le_card (_ ⊔ B)]
    linarith [(isCompl_iff_rk.1 hB).2, h.2]
  have r := isMatrix_iff_rk.1 m
  refine ⟨⟨m, low (f.mem y).1.2 (Class.comap _ b) (Class.prod _ k (Class.bot _)), ?_⟩, isMatrix_iff_rk.2 ⟨r₂.2.trans (r₂.1 ▸ r.1), r₃.2.trans (r₃.1 ▸ r.2)⟩,
    low (f.mem y).2.2 (y.const _) (y.const _), ?_⟩ <;> rw [dist_eq_two_mul_excess] <;> linarith [r₁.1, r₁.2, r₂.1, r₂.2, r₄.1, r₄.2, r.1, h.1]

end

end FormsAsCovers.Cover.Hartogs
