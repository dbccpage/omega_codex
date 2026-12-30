import Gln.GaussianModel.AllRanks.ShtukaField.Cone.ProductSubspaces
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.Subquotients
import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence

noncomputable section
namespace Grand.Tangent
open GaussianFoundations Maass Filter Polynomial Line Ordinary Finset
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped TensorProduct

variable {σ : Scale} {L : Lin} [World L] {W : AllFields σ L} {Q Q₀ : Width σ} {F F' : W.ordinary.Frame Q} (P : Pair F F') {α J Λ : Type} [Fintype α] [Fintype J]
  [DecidableEq α] [DecidableEq J] {D E Y : L.Sub Unit} {c η s t m v μ : ℝ} {H : σ → Qbar[X]} {a b b' : Qbar}

theorem ratio_len (Q : Width σ) (t : ℝ) : Q.Ratio (Q.len t) (max t 0) := by simpa [Width.Ratio] using Q.ratio_len (le_max_right t 0)

def spot (F : W.ordinary.Frame Q) (a : Qbar) (m v : ℝ) : L.Sub Unit := F.model v {()} (fun _ => a) fun _ => m

def Sandwich (F F' : W.ordinary.Frame Q) (π : J → L.Map Unit Unit) (c η : ℝ) (Y : L.Sub Unit) (a : Qbar) (m v : ℝ) : Prop :=
  Between π Y (spot F a (c * m + 2 * η) (c * v - 2 * η) ⊓ F'.kernel Unit c 0 (c - η)) (spot F a (c * m - 2 * η) (c * v + 2 * η) ⊓ F'.kernel Unit c 0 (c - η))

def IsDiag (a : Qbar) (H : σ → Qbar[X]) (t : ℝ) (D : L.Sub Unit) : Prop := ∃ p, Stands P p D ∧ ∀ᶠ i in σ.𝒰,
  (∀ f ∈ rect 1 1 (Q i) (Q i), p i f → slope a (H i) ∣ f) ∧ ∀ f ∈ rect 1 1 (Q.len t i) (Q.len t i), slope a (H i) * f ∈ rect 1 1 (Q i) (Q i) ∧ p i (slope a (H i) * f)

def triangle (t : ℝ) : L.Sub Unit := vanish P 0 0 fun i u v => Q.len t i ≤ u + v

def order (z : α → Qbar) (t : ℝ) : L.Sub Unit := univ.inf fun u : α × α => (homogeneousPartsMap P (z u.1) (z u.2) 0 t).ker

def box (F F' : W.ordinary.Frame Q) (z : α → Qbar) (s t : ℝ) : L.Sub Unit := univ.inf fun u : α × α => F.kernel Unit 1 (z u.1) s ⊔ F'.kernel Unit 1 (z u.2) t

variable [Q.Linear] [Q₀.Linear]

theorem spot_eq (F : W.ordinary.Frame Q) (a m v) : spot F a m v = F.multiples Unit (max v 0) fun i => (X - C a) ^ Q.len m i := by
  simp only [spot, Acts.model, Acts.multiples, Acts.polys, Acts.cut_eq, equation_singleton, Width.len_max]; rfl

theorem rankExcess_spot_le (F : W.ordinary.Frame Q) (a m v m' v') : exc (spot F a m v) (spot F a m' v') ≤ max (v - v') 0 + max (m' - m) 0 :=
  (F.exc_model_le_add_sum (by simp) ..).trans (by simp)

theorem count_spot (F : W.ordinary.Frame Q) (G : W.ordinary.Frame Q₀) (p : 0 < Q.scale) (e : Q₀.scale = c * Q.scale) (l : c ≤ 1) {ι : Type} [Fintype ι]
    (C : L.Sub ι) (a : ι → Qbar) (m v : ι → ℝ) (o : ∀ s, v s ≤ 1) :
    count C (fun s => spot F (a s) (c * m s) (c * v s)) = c * count C fun s => spot G (a s) (m s) (v s) := by
  obtain ⟨g, d⟩ := Site.exists_disjoint G.finite.countable F.finite.countable
  replace d : Disjoint (G.move g).sites F.sites := by simpa using d.symm
  have r : Q.Ratio Q₀ c := by simpa [e, p.ne'] using Line.ratio_N p Q₀.ratio_scale
  obtain ⟨u, b, -, k⟩ := (G.move g).exists_rescale F d r l
  have h := Alike.image b fun s => spot (G.move g) (a s) (m s) (v s) ⊓ F.polys Unit c
  have := count_inf (K := fun s => spot (G.move g) (a s) (m s) (v s)) (fun _ => On.indep ((G.move g).on_model (by simp)) (F.on_polys (w := c)) d) C
  have x := h.le ι id C; have y := h.ge ι id C
  simp only [spot, id, zero_mul, add_zero, fun s => k (v s) {()} (fun _ => a s) (fun _ => m s) (o s) (by simp)] at x y
  refine (x.antisymm y).trans (this.trans ?_)
  simp only [F.rk_polys (κ := Unit) (Q.ratio_nonneg r) (by simpa), spot, Ordinary.Frame.move, Acts.map_model]
  exact congrArg _ (solCount_perm _ _ _ fun _ => g)

include P in
theorem hasNearCounts_of_sandwich (G : W.ordinary.Frame Q₀) (p : 0 < Q.scale) (e : Q₀.scale = c * Q.scale) (z : 0 < η) (o : 8 * η ≤ c) (l : c ≤ 1) {π : J → L.Map Unit Unit}
    {D : Λ → L.Sub Unit} {a : Λ → Qbar} {m v : Λ → ℝ} (w : ∀ l, v l ≤ 1) (top : Sandwich F F' π c η E 0 0 1) (h : ∀ l, Sandwich F F' π c η (D l ⊓ E) (a l) (m l) (v l))
    {E'} (ker : E' = E ⊓ univ.inf fun j => (π j).ker) :
    HasNearCounts (16 * (η / c) * exc E E') E' E D (fun l => spot G (a l) (m l) (v l)) ∧ Fintype.card J * (c * η) / 2 ≤ exc E E' := by
  have c0 : 0 < c := by linarith
  have i (a m v) : Indep (spot F a m v) (F'.kernel Unit c 0 (c - η)) := On.indep (F.on_model (by simp)) (on_kernel F' (by simp) ..) P.disjoint
  have r := (F'.rk_kernel (κ := Unit) (c := 0) (ε := c - η) (v := c) (by simp) (by linarith) (by linarith) (by simpa)).trans (sub_sub_cancel ..)
  have x (a m v m' v') := (excess_inf_pow₃ (i a m v) (i a m' v')).trans_le (mul_le_mul_of_nonneg_right (rankExcess_spot_le ..) (rk_nonneg _))
  simp only [r, Lin.Sub.pow_unit] at x
  obtain ⟨s, t⟩ := hasNearCounts_of_between (Λ := Option Λ) (δ := (2 * η + 2 * η) * η) (ρ := η * c) (D := (·.elim ⊤ D))
    (T := fun l => spot F (l.elim 0 a) (c * l.elim 0 m) (c * l.elim 1 v) ⊓ F'.kernel Unit c 0 (c - η)) (K := fun l => spot G (l.elim 0 a) (l.elim 0 m) (l.elim 1 v)) ker
    (fun l => show Sandwich F F' π c η _ (l.elim 0 a) (l.elim 0 m) (l.elim 1 v) by cases l; exacts [by simpa, h _])
    (fun _ => (x ..).trans (by simp [z.le])) (fun _ => (x ..).trans (by simp [z.le]))
    (fun _ _ k C => by rw [count_inf fun _ => i .., r, count_spot F G p e l _ _ _ _ fun s => by cases k s <;> simp [w], mul_assoc]) none le_top
    ((G.model_of_nonpos (by simp)).trans (G.polys_eq_top (by simp)))
  have k : Fintype.card J * (c * η) / 2 ≤ exc E E' := le_trans (by rw [mul_div_assoc]; gcongr _ * ?_; nlinarith) t
  exact ⟨(s.comp some).mono (by grw [← k]; apply le_of_eq; field_simp; ring), k⟩

theorem isDiag_top (l : t ≤ 1) : IsDiag P a (fun _ => 1) t ⊤ :=
  ⟨_, .top P, .of_forall fun i => ⟨by simp, fun f m => by simpa using rect_mono (len_le l i) (len_le l i) m⟩⟩

theorem isDiag_diag (p : 0 < Q.scale) (q : IsMonic Adm (.N σ) H μ) (z : 0 ≤ t) (l : t < 1 - μ / Q.scale) : IsDiag P a H t (P.diag a H μ Q.scale Q.scale) := by
  obtain ⟨n, r, fit⟩ := exists_ratio_sub_add_le (Q := Q) q.ratio ((div_lt_one p).1 (by linarith)) le_rfl
  replace r := Line.ratio_N p r
  refine ⟨_, ((stands_left P r).inf (stands_right P r)).image (φ := fun i u v => coeff₂ u v ∘ₗ .mulLeft Qbar (slope a (H i)))
    (IsOper₂.mul (a := -a) (by simp) q.poly).entries, ?_⟩
  filter_upwards [fit, le_of_ratio (Q.ratio_len z) r (by rwa [sub_div, div_self p.ne'])] with i fit le
  have k {f} (m : f ∈ rect 1 1 (n i) (n i)) : slope a (H i) * f ∈ rect 1 1 (Q i) (Q i) := rect_mono fit fit (shear_mul_mem_rect m)
  refine ⟨fun g m ⟨f, _, h, e⟩ => ⟨f, sub_eq_zero.1 (eq_zero_of_coeff₂ fun u v => by_contra fun o => ?_)⟩, fun f m => ?_⟩
  · have := mem_rect.1 (sub_mem m (k (mem_rect.2 fun u v o => ⟨h.1 u v o, h.2 u v o⟩))) u v o
    exact o (by rw [map_sub, ← e u this.1 v this.2]; simp)
  replace m := rect_mono le le m
  exact ⟨k m, f, rect_mono (by omega) (by omega) m, ⟨(mem_rect.1 m · · · |>.1), (mem_rect.1 m · · · |>.2)⟩, by simp⟩

omit [Q.Linear] in
theorem degree_iff {n : ℕ} {f : Poly₂ Qbar} : (∀ d, n ≤ d → (cone (0 : Qbar) 0 f).coeff d = 0) ↔ ∀ u v, coeff₂ u v f ≠ 0 → u + v < n := by
  simp only [coeff_cone_eq_zero, jet_zero]; exact ⟨fun h u v z => not_le.1 fun l => z (h _ l u v rfl), by grind⟩

theorem stands_triangle (t) : Stands P (fun i f => ∀ d, Q.len t i ≤ d → (cone (0 : Qbar) 0 f).coeff d = 0) (triangle P t) :=
  (stands_vanish P ..).congr <| .of_forall fun i f m => by rw [mem_rect] at m; simp only [degree_iff, jet_zero]; grind

theorem triangle_eq (o : s ≤ t) (l : t ≤ 1) : triangle P s = triangle P t ⊓ (homogeneousPartsMap P 0 0 s t).ker :=
  have h := (stands_triangle P t).inf (stands_slab_ker P (c := 0) (c' := 0) (s := s) l)
  le_antisymm ((stands_triangle P s).le h (.of_forall fun i f _ => by have := Q.len_mono o i; grind)) (h.le (stands_triangle P s) (.of_forall (by grind)))

theorem sandwich_top (p : 0 < Q.scale) (z : 0 < η) (o : η ≤ c) (l : c ≤ 1) (w : v ≤ 1) (q : IsMonic Adm Q H μ) (near : |μ - c * m| < η) (d : IsDiag P a H c D) :
    Sandwich F F' (fun _ : Unit => homogeneousPartsMap P 0 0 (c - η) c) c η (D ⊓ F.polys Unit (c * v) ⊓ triangle P c) a m v := fun _ => by
  obtain ⟨_, st, d⟩ := d
  replace st := (st.inf (stands_left P (ratio_len Q (c * v)))).inf (stands_triangle P c)
  rw [show F.polys Unit (max (c * v) 0) = F.polys Unit (c * v) by simp [Acts.polys, Acts.cut_eq]] at st
  rw [abs_lt] at near
  have := q.nonneg
  have r := Q.ratio_len (z.le.trans o); have r' := Q.ratio_len (sub_nonneg.2 o)
  rw [spot_eq, spot_eq, show ({()}ᶜ : Finset Unit) = ∅ from rfl, inf_empty, inf_top_eq]
  refine ⟨st.image_homogeneousParts_le p (sub_nonneg.2 o) (by linarith) l (.pow (by simp) (ratio_len ..)) (ratio_len ..) ?_,
    st.le_image_homogeneousParts p (sub_nonneg.2 o) (by linarith) l (.pow (by simp) (ratio_len ..)) (ratio_len ..) ?_⟩
  · filter_upwards [d, eventually_imp_distrib_left.2 fun k : 0 ≤ c * m - 2 * η => le_of_ratio (Q.ratio_add (Q.ratio_len k) r) (Q.ratio_add q.ratio r') (by linarith)]
    intro i d le f mem ⟨⟨x, flag⟩, deg⟩ k ⟨lo, _⟩
    refine ⟨?_, degree_coeff_cone fun u j _ y => by have := Q.len_mono (s := c * v) (t := c * v + 2 * η) (by linarith) i; rw [jet_zero]; grind⟩
    obtain y | y := le_total (c * m - 2 * η) 0
    · simp [Q.len_of_nonpos y]
    obtain ⟨f, rfl⟩ := d.1 f mem x
    exact (pow_dvd_pow _ (by have := le y; omega)).trans (dvd_top (e := Q.len c i - Q.len (c - η) i) (q.monic i) deg (by omega))
  filter_upwards [d, le_of_ratio (Q.ratio_add q.ratio r) (Q.ratio_add (Q.ratio_len (t := c * m + 2 * η) (by linarith)) r') (by linarith)]
  intro i d le k ⟨lo, hi⟩ g dvd deg
  obtain ⟨f, h⟩ := exists_top (e := Q.len c i - Q.len (c - η) i) (d := k) (q.monic i) ((pow_dvd_pow _ (by omega)).trans dvd)
    ((natDegree_le_of_degree_le deg.le).trans ((Q.len_mono (by nlinarith) i).trans lo))
  have tri (j) (y : Q.len c i ≤ j) := ((h j).2 (by omega)).trans (ite_eq_right (by omega))
  obtain ⟨mem, x⟩ := d.2 f (mem_rect.2 fun u v y => by
    have := (degree_iff (n := Q.len c i)).1 (fun j y => cofactor_coeff (q.monic i) tri (by omega)) u v y; omega)
  refine ⟨_, mem, ⟨⟨x, fun u j y => not_le.1 fun b => y ?_⟩, tri⟩, fun j y => (h j).2 (by grind)⟩
  rw [← jet_zero, jet_eq_coeff]; exact (degree_lt_iff_coeff_zero ..).1 ((h _).1.trans_lt deg) u ((Q.len_mono (by linarith) i).trans b)

theorem stands_order (z : α → Qbar) (l : t ≤ 1) : Stands P (fun i f => ∀ u : α × α, ∀ d < Q.len t i, (cone (z u.1) (z u.2) f).coeff d = 0) (order P z t) :=
  (Stands.finsetInf fun _ => stands_slab_ker P l).congr (by simp)

theorem order_eq (z : α → Qbar) (o : s ≤ t) (l : t ≤ 1) : order P z t = order P z s ⊓ univ.inf fun u : α × α => (homogeneousPartsMap P (z u.1) (z u.2) s t).ker :=
  have h := (stands_order P z (o.trans l)).inf (.finsetInf (S := univ) fun u : α × α => stands_slab_ker P (c := z u.1) (c' := z u.2) (s := s) l)
  le_antisymm ((stands_order P z l).le h (.of_forall fun i f _ k => ⟨fun u d y => k u d (y.trans_le (Q.len_mono o i)), fun u _ d y => k u d y.2⟩))
    (h.le (stands_order P z l) (.of_forall fun _ _ _ k u d y => (lt_or_ge d _).elim (k.1 u d) fun x => k.2 u (mem_univ u) d ⟨x, y⟩))

theorem stands_boxes (p : 0 < Q.scale) (z : α → Qbar) (a : s ∈ Set.Icc 0 1) (b : t ∈ Set.Icc 0 1) :
    Stands P (fun i f => ∀ u : α × α, ∀ j < Q.len s i, ∀ k < Q.len t i, jet (z u.1) (z u.2) j k f = 0) (box F F' z s t) :=
  (Stands.finsetInf fun _ => stands_box P p _ _ (Q.ratio_len a.1) (Q.ratio_len b.1) (len_le a.2) (len_le b.2)).congr (by simp)

theorem sandwich_bottom (p : 0 < Q.scale) (z : 0 < η) (o : η ≤ c) (l : c ≤ 1) (w : v ∈ Set.Icc 0 1) {s : α → Qbar} (inj : s.Injective) {n} (ord : Q.Ratio n (c * m))
    (root : ∀ i (u : α × α), ∃ U : Qbar[X], U.eval (s u.1 - a * s u.2) ≠ 0 ∧ H i = (X - C (s u.1 - a * s u.2)) ^ n i * U) (d : IsDiag P a H t D)
    (room : Fintype.card α * (c + c) < t) :
    Sandwich F F' (fun u : α × α => homogeneousPartsMap P (s u.1) (s u.2) (c - η) c) c η (D ⊓ box F F' s c (c - c * v) ⊓ order P s (c - η)) a m v := fun u => by
  obtain ⟨_, st, d⟩ := d
  obtain ⟨w, w'⟩ := w
  have c0 := z.le.trans o
  replace st := (st.inf (stands_boxes P (t := c - c * v) p s ⟨c0, l⟩ ⟨by nlinarith, by nlinarith⟩)).inf (stands_order P s (t := c - η) (by linarith))
  have r := Q.ratio_len c0; have r' := Q.ratio_len (t := c - c * v) (by nlinarith)
  have := Q.ratio_nonneg ord
  rw [spot_eq, spot_eq]
  refine ⟨st.image_homogeneousParts_le p (sub_nonneg.2 o) (by linarith) l (.pow (by simp) (ratio_len ..)) (ratio_len ..) ?_,
    (st.inf (.finsetInf fun _ => stands_slab_ker P l)).le_image_homogeneousParts p (sub_nonneg.2 o) (by linarith) l (.pow (by simp) (ratio_len ..)) (ratio_len ..) ?_⟩
  · filter_upwards [d, eventually_imp_distrib_left.2 fun k : 0 ≤ c * m - 2 * η => le_of_ratio (Q.ratio_len k) ord (by linarith),
      le_of_ratio r (Q.ratio_add (Q.ratio_len (t := c * v + 2 * η) (by positivity)) r') (by linarith)]
    intro i d le le' f mem ⟨⟨x, flag⟩, _⟩ k ⟨_, hi⟩
    refine ⟨?_, degree_coeff_cone fun j j' _ _ => flag u j (by omega) j' (by omega)⟩
    obtain y | y := le_total (c * m - 2 * η) 0
    · simp [Q.len_of_nonpos y]
    obtain ⟨f, rfl⟩ := d.1 f mem x
    exact (pow_dvd_pow _ (le y)).trans (dvd_bottom ((root i u).imp fun _ => And.right) f)
  filter_upwards [d, le_of_ratio ord (Q.ratio_len (t := c * m + 2 * η) (by linarith)) (by linarith),
    le_of_ratio (Q.ratio_mul (Fintype.card α) (Q.ratio_add r r)) (ratio_len Q t) (lt_max_of_lt_left room),
    eventually_imp_distrib_left.2 fun k : 0 ≤ c * v - 2 * η => le_of_ratio (Q.ratio_add (Q.ratio_len k) r') (Q.ratio_len (sub_nonneg.2 o)) (by linarith)]
  intro i d le room le' k ⟨lo, hi⟩ g dvd deg
  obtain ⟨U, unit, e⟩ := root i u
  obtain ⟨f, mem, h⟩ := exists_bottom (d := k) inj u unit e ((pow_dvd_pow _ le).trans dvd)
    ((natDegree_le_of_degree_le deg.le).trans ((Q.len_mono (by nlinarith) i).trans lo)) (Q.len c i + Q.len c i)
  obtain ⟨mem, x⟩ := d.2 f (rect_mono room room mem)
  have val (u' : α × α) (j) (y : j < Q.len c i + Q.len c i) : (cone (s u'.1) (s u'.2) (slope a (H i) * f)).coeff j = if u' = u ∧ j = k then g else 0 := by
    by_cases e : u' = u
    exacts [by simpa only [e, true_and] using (h j y).1, by rw [(h j y).2 u' e, ite_eq_right (e ·.1)]]
  refine ⟨_, mem, ⟨⟨⟨x, fun u' j y j' y' => ?_⟩, fun u' j y => by rw [val u' j (by omega), ite_eq_right (by omega)]⟩,
    fun u' e j ⟨_, _⟩ => (h j (by omega)).2 u' (by simpa using e)⟩, fun j ⟨_, _⟩ => (h j (by omega)).1⟩
  rw [jet_eq_coeff, val u' _ (add_lt_add y (y'.trans_le (Q.len_mono (by nlinarith) i)))]; split; swap; · rfl
  refine (degree_lt_iff_coeff_zero ..).1 deg j ((le_total (c * v - 2 * η) 0).elim (by simp +contextual [Q.len_of_nonpos]) fun y => by have := le' y; omega)

end Grand.Tangent
