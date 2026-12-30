import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.MarkAverage
import Gln.GaussianModel.FiniteCovers.Averages.RandomMarkings
import Gln.GaussianModel.Foundations.Motives.Limits.TameSequences
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
open scoped ENNReal
variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] {𝒰 : Ultrafilter ℕ} {α β : Type} [Fintype α] [Fintype β]

theorem tendsto_of_near {l : Filter ℕ} {f k : ℕ → ℝ} {a K : ℝ} (t : Tendsto k l (𝓝 K))
    (h : ∀ ε > 0, ∃ g b, Tendsto g l (𝓝 b) ∧ (∀ᶠ n in l, |g n - f n| ≤ k n * ε) ∧ |b - a| ≤ K * ε) : Tendsto f l (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (2 * K + 2)
  obtain ⟨g, b, s, u, v⟩ := h δ p
  filter_upwards [u, Metric.tendsto_nhds.1 s δ p, t.eventually_le_const (lt_add_one K)] with n u s t
  grw [t] at u; rw [Real.dist_eq] at s ⊢; grind

abbrev push (φ : Ext L L₁) (y : L.SubspaceFlag) : L₁.SubspaceFlag := y.map (.ofEmb φ.toEmb)

theorem isEmb (φ : Ext L L₁) : (Flag.Map.ofEmb (ι := Unit) φ.toEmb).IsEmb := ⟨⟨φ.rk_eq⟩, φ.toHom.map_inf⟩

theorem height_push (φ : Ext L L₁) (y : L.SubspaceFlag) : (push φ y).height = y.height :=
  lintegral_congr fun t => by change extendedHeight (φ (y t)) = _; by_cases h : Bdl (y t) <;> simp [extendedHeight, φ.bdl_iff, h, φ.ht_eq]

theorem fits_push {T b} {y : L.SubspaceFlag} (h : Fits T b y) (φ : Ext L L₁) : Fits T b (push φ y) :=
  ⟨h.pos, h.bound, h.lawSupportedInSet.map _, fun t => φ.bdl_iff.2 (h.bdl t)⟩

variable (𝒰 L L₁ L₂) in
structure Passage where
  Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁
  e : Ext L₁ L₂
  keeps : e.KeepsSlopes
  δ : Ext L L₁
  term (n V) : Λ.term n (δ.div V) = V
  diag {ι : Type} [Finite ι] (X : L.Sub ι) : Λ.To (fun _ => X) (δ X)

namespace Passage
variable (Γ : Passage L L₁ L₂ 𝒰) {y : ℕ → L.SubspaceFlag} {A B : L₂.SubspaceFlag} {X : ℕ → L.Sub Unit} {Y : L₁.Sub Unit} {R : ℝ}

def up (m : L.SubspaceFlag) : L₂.SubspaceFlag := push (Γ.e.comp Γ.δ) m

@[simp] theorem norm_up (m) : ‖Γ.up m‖ = ‖m‖ := (isEmb _).toIsSpec.norm m
@[simp] theorem mean_up (m) : (Γ.up m).mean = m.mean := (isEmb _).toIsSpec.mean m
@[simp] theorem law_up (m) : (Γ.up m).law = m.law := (isEmb _).toIsSpec.law m
@[simp] theorem d2_up (m m') : d2 (Γ.up m) (Γ.up m') = d2 m m' := (isEmb _).d2 m m'
@[simp] theorem up_zero : Γ.up 0 = 0 := Flag.map_zero _

theorem neutral_up {m : L.SubspaceFlag} (h : m.In (Neutral ·)) : (Γ.up m).In (Neutral ·) := fun t => (Γ.e.comp Γ.δ).neutral_iff.2 (h t)

@[fun_prop] theorem bddFlags_up {Ω : Type*} [MeasurableSpace Ω] {m : Ω → L.SubspaceFlag} (h : BddFlags m) : BddFlags fun ω => Γ.up (m ω) :=
  ⟨(Isometry.of_dist_eq (f := fun y : Sq _ => Sq.mk (Γ.up y.1)) fun _ _ => Γ.d2_up ..).continuous.comp_stronglyMeasurable h.measurable,
    by simpa using h.bounded⟩

def Tends (y : ℕ → L.SubspaceFlag) (A : L₂.SubspaceFlag) : Prop := ∃ w, (SubspaceLimitRule.ofLimit Γ.Λ Γ.δ Γ.term).Tends y w ∧ push Γ.e w = A

theorem exists_tends {B C : ℝ} (h : ∀ n, (y n).MomentLE B) (k : ∀ n, (y n).height ≤ .ofReal C) : ∃ A, Γ.Tends y A := by
  have t := SubspaceLimitRule.IsTameFlag.of_height_le (𝒰 := 𝒰) (unifSq_of_moment h) (.of_forall k)
  obtain ⟨θ, s⟩ := SubspaceLimitRule.exists_shift t.step
  obtain ⟨w, t⟩ := SubspaceLimitRule.exists_tends_of_rat (Λ := .ofLimit Γ.Λ Γ.δ Γ.term) t.unifSq (θ := θ) fun q =>
    Γ.Λ.exists_lim (by simpa [GaussianFoundations.Tame] using! s q)
  exact ⟨_, w, t, rfl⟩

theorem tends_const (m) : Γ.Tends (fun _ => m) (Γ.up m) :=
  ⟨push Γ.δ m, SubspaceLimitRule.tends_const (dense_univ.mono fun t _ => Γ.diag (m t)), rfl⟩

variable {Γ} in
theorem Tends.norm : Γ.Tends y A → Tendsto (‖y ·‖) 𝒰 (𝓝 ‖A‖) := by rintro ⟨w, t, rfl⟩; rw [(isEmb _).toIsSpec.norm]; exact t.norm

variable {Γ} in
theorem Tends.height_le {C} (h : Γ.Tends y A) (l : ∀ᶠ n in 𝒰, (y n).height ≤ C) : A.height ≤ C := by
  obtain ⟨w, t, rfl⟩ := h; exact height_push Γ.e w ▸ t.height_le l

theorem tendsto_divisorDegree (V) : Tendsto (fun n => ddeg (Γ.Λ.term n V)) 𝒰 (𝓝 (ddeg (Γ.e.div V))) := by simpa [Ext.divisorDegree_div] using Γ.Λ.tendsto_divisorDegree V

theorem nonneg_iff {V} : 0 ≤ V ↔ ∀ n, 0 ≤ Γ.Λ.term n V := by
  simp only [← sup_eq_left]
  exact ⟨fun h n => by simpa [Γ.Λ.term_sup] using congr(Γ.Λ.term n $h), fun h => Γ.Λ.div_ext fun n => by simpa [Γ.Λ.term_sup] using h n⟩

variable [Sheaves L] [Places L] [Sheaves L₂] [Places L₂]

theorem tendsto_resp_ind {V} (p : 0 ≤ V) (m) (t : Γ.Λ.To X Y) :
    Tendsto (fun n => resp (Γ.Λ.term n V) m (ind (X n))) 𝒰 (𝓝 (resp (Γ.e.div V) (Γ.up m) (ind (Γ.e Y)))) := by
  have q := Γ.nonneg_iff.1 p
  refine tendsto_of_near (Γ.tendsto_divisorDegree V) fun ε e => ?_
  obtain ⟨u, s, d, -⟩ := exists_simple m e
  obtain ⟨T, b, f⟩ := exists_fits (finite_singleton u) (by simpa)
  specialize f u rfl
  refine ⟨_, _, ?_, .of_forall fun n => resp_ind_left (q n) d _, resp_ind_left (Γ.e.div_nonneg p) ((Γ.d2_up ..).trans_le d) _⟩
  have v {X Y} (t : Γ.Λ.To X Y) := Γ.Λ.tendsto_vol (-twist (fun _ : Unit => V) T b ·)
    (Γ.Λ.to_inf (Γ.diag (lift (fun _ (τ : T) => u τ) ⊤)) (Γ.Λ.to_comap .fst t))
  have h := ((v t).sub (v (Γ.diag ⊥))).add (((Γ.tendsto_divisorDegree V).const_mul b).mul (Γ.Λ.tendsto_rk t))
  have e₁ (n) := vol_lift (α := Unit) ⟨fun _ => q n, Subsingleton.pairwise⟩ (fun _ => f) (X n)
  have e₂ := vol_lift (α := Unit) ⟨fun _ => Γ.e.div_nonneg p, Subsingleton.pairwise⟩ (fun _ => fits_push f (Γ.e.comp Γ.δ)) (Γ.e Y)
  simp only [show ∀ τ, push (Γ.e.comp Γ.δ) u τ = Γ.e (Γ.δ (u τ)) from fun _ => rfl] at e₂
  simp only [← Γ.e.vol_eq, map_lift, Lax.map_top, Lax.map_bot, lift_inf, top_inf_eq, div_one, map_neg, map_twist, e₁, e₂] at h
  simpa using! h

theorem tendsto_resp {V} (p : 0 ≤ V) (m) (t : Γ.Tends y A) :
    Tendsto (fun n => resp (Γ.Λ.term n V) m (y n)) 𝒰 (𝓝 (resp (Γ.e.div V) (Γ.up m) A)) := by
  obtain ⟨w, t, rfl⟩ := t
  have q := Γ.nonneg_iff.1 p; have r := Γ.e.div_nonneg p; have := m.norm_nonneg
  refine tendsto_of_near ((Γ.tendsto_divisorDegree V).mul_const ‖m‖) fun ε e => ?_
  obtain ⟨z, v, s, d, d'⟩ := t.exists_round e
  obtain ⟨T, s⟩ := s.exists
  obtain ⟨J, _, c, τ, h⟩ := exists_resp_nodes T
  refine ⟨fun n => resp (Γ.Λ.term n V) m (z n), resp (Γ.e.div V) (Γ.up m) (push Γ.e v), ?_, d.mono fun n d => ?_, ?_⟩
  · simp only [h m (q _) (s.lawSupportedInSeq _), h _ r (s.w_lawSupportedIn.map _), mean_up]
    exact tendsto_finsetSum _ fun j _ => ((Γ.tendsto_resp_ind p m (s.step _)).sub ((Γ.tendsto_divisorDegree V).mul_const _)).const_mul _
  · have := divisor_degree_nonneg (q n); grw [resp_right (q n), d, mul_assoc]
  · have := divisor_degree_nonneg r; grw [resp_right r, (isEmb _).d2, norm_up, d', mul_assoc]

variable {V : α → L₁.Div} (p : ∀ l, 0 ≤ V l) (a : Apart fun l => Γ.e.div (V l))
include a

omit [Sheaves L] [Places L] in
theorem keeps_marks (m : α → L.SubspaceFlag) {t M : ℝ} (h : ∀ X, Bdl X → ∑ l, resp (Γ.e.div (V l)) (Γ.up (m l)) (ind (Γ.e X)) - ht X - t * rk X ≤ M)
    {X} (x : Bdl X) : ∑ l, resp (Γ.e.div (V l)) (Γ.up (m l)) (ind X) - ht X - t * rk X ≤ M := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨η, e, lt⟩ := exists_pos_mul_lt (half_pos e) (∑ l, ddeg (Γ.e.div (V l)))
  choose u s d _ using fun l => exists_simple (m l) e
  obtain ⟨T, b, f⟩ := exists_fits (finite_range u) (by simpa)
  rw [forall_mem_range] at f
  have near (X) : |∑ l, resp (Γ.e.div (V l)) (Γ.up (u l)) (ind X) - ∑ l, resp (Γ.e.div (V l)) (Γ.up (m l)) (ind X)| ≤ ε / 2 := by
    grw [← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, ← lt.le, Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => resp_ind_left (a.nonneg l) ((Γ.d2_up ..).trans_le (d l)) _
  let Q (l) (τ : T) := Γ.δ (u l τ)
  have f₁ (l) := fits_push (f l) Γ.δ; have f₂ (l) := fits_push (f l) (Γ.e.comp Γ.δ)
  have q (l τ) : Bdl (Q l τ) := (f₁ l).bdl τ
  let D (i) := Γ.e.div (-twist V T b i)
  let w := ∑ l, b * ddeg (Γ.e.div (V l)) - t
  let Φ (X) := deg D (lift (Γ.e <| Q · ·) X) + w * rk (lift (Γ.e <| Q · ·) X)
  have key {X} (x : Bdl X) : Φ X = Φ ⊥ + (∑ l, resp (Γ.e.div (V l)) (Γ.up (u l)) (ind X) - ht X - t * rk X) := by
    have full (l) : ∃ τ, Γ.e (Q l τ) = ⊤ := fits_full (f₂ l)
    have v : vol _ (lift (Γ.e <| Q · ·) X) - vol _ (lift (Γ.e <| Q · ·) ⊥) = _ := vol_lift (m := fun l => Γ.up (u l)) a f₂ X
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at v
    simp only [Φ, D, w, deg, map_neg, map_twist, rk_lift full X, ht_lift full (fun l τ => Γ.e.bdl_iff.2 (q l τ)) x]; linarith
  have mono {K : Lin} (Q : α → T → K.Sub Unit) {X Y} (l : X ≤ Y) : lift Q X ≤ lift Q Y := inf_eq_right.2 l ▸ lift_inf.ge.trans inf_le_left
  have : Φ X ≤ Φ ⊥ + M + ε / 2 := Γ.keeps (D := (-twist V T b ·)) (lift_mem Bdl q Bdl.bot) (lift_mem Bdl q Bdl.top) (mono _ le_top) (fun Y y l l' => by
    have x : Bdl (Y.map .fst) := Bdl.map y
    rw [← Γ.e.deg_eq _ y, ← Γ.e.rk_eq Y, ← lift_map_eq l l', map_lift]; change Φ _ ≤ _
    rw [key (Γ.e.bdl_iff.2 x), Γ.e.ht_eq x, Γ.e.rk_eq]; linarith [h _ x, abs_le.1 (near (Γ.e (Y.map .fst)))]) _
      (lift_mem Bdl (fun l τ => Γ.e.bdl_iff.2 (q l τ)) x) (by rw [map_lift]; exact mono _ (by simp)) (by rw [map_lift]; exact mono _ (by simp))
  linarith [key x, abs_le.1 (near X)]

include p

theorem net_le_ordinary {m : α → L.SubspaceFlag} (r : 0 < R) (t : Γ.Tends y A) (f : B.height ≠ ∞)
    (h : ∀ n, IsAverage (fun y => ∑ l, R * resp (Γ.Λ.term n (V l)) (m l) y - R * y.height.toReal) (y n)) :
    2 * (∑ l, R * resp (Γ.e.div (V l)) (Γ.up (m l)) B - R * B.height.toReal) - ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  obtain ⟨w, t, rfl⟩ := t
  refine (a.afford r fun _ => ⟨r.le, le_rfl⟩).net_le ?_ (fun τ X x => ?_) f
  · rw [(isEmb _).toIsSpec.mean]
    refine tendsto_nhds_unique t.mean ((tendsto_finsetSum _ fun l _ => ((Γ.tendsto_divisorDegree (V l)).mul_const _).const_mul R).congr fun n => ?_)
    have k (c) := (h n).le (y := const c) (by simp)
    have := k 1; have := k (-1)
    simp [resp_const (Γ.nonneg_iff.1 (p _) n)] at *; linarith
  · have k := Γ.keeps_marks a m (t := τ / R) (M := (w.meanOn (w τ) - τ * rk (w τ)) / R) (fun X x => ?_) x
    · rw [le_div_iff₀ r] at k
      rw [← Finset.mul_sum, map_apply, (isEmb _).meanOn, (isEmb _).rk_eq]; refine le_trans (le_of_eq ?_) k; field_simp
    obtain ⟨Z, b⟩ := Γ.Λ.exists_best x
    have l := le_of_tendsto_of_tendsto' ((tendsto_finsetSum .univ fun l _ => (Γ.tendsto_resp_ind (p l) (m l) b.lim).const_mul R).sub
      (b.tendsto_ht.const_mul R)) (t.pair (tends_ind b.lim)) fun n => by
        have e : (ind (Z n)).height = .ofReal (ht (Z n)) := by simp [height_ind, extendedHeight, b.bdl n]
        simpa [e, Degrees.ht_nonneg (b.bdl n)] using (h n).le (y := ind (Z n))
    rw [← Finset.mul_sum, show pair w (ind X) = w.meanOn X by simp] at l
    grw [le_div_iff₀ r, ← meanOn_sub_le w τ X, ← l]; refine le_of_eq ?_; field_simp

theorem net_le_mixed (a' : ∀ n, Apart fun l => Γ.Λ.term n (V l)) {m : α → β → L.SubspaceFlag} {ϖ : α → β → ℝ} {C K c : ℝ} (r : 0 < R) (q : ∀ l i, 0 ≤ ϖ l i)
    (s : ∀ l, ∑ i, ϖ l i = 1) (mo : ∀ l i, (m l i).MomentLE C) (c₀ : 0 ≤ C) (c₁ : 0 ≤ c) (k : ∀ n l, ddeg (Γ.Λ.term n (V l)) ≤ K) (f : B.height ≠ ∞)
    (h : ∀ᶠ n in 𝒰, ∀ y : L.SubspaceFlag, y.height ≠ ∞ → ∑ l, ∑ i, ϖ l i * (R * resp (Γ.Λ.term n (V l)) (m l i) y) - R * y.height.toReal ≤ c * ‖y‖) :
    2 * (∑ l, ∑ i, ϖ l i * (R * resp (Γ.e.div (V l)) (Γ.up (m l i)) B) - R * B.height.toReal) - ‖B‖ ^ 2 ≤
      c ^ 2 + ∑ l, (R * (ddeg (Γ.e.div (V l)) * (2 * √(C + 1)))) ^ 2 := by
  classical
  have e (w : α → β) : ∃ y A, Γ.Tends y A ∧
      ∀ n, IsAverage (fun y => ∑ l, R * resp (Γ.Λ.term n (V l)) (m l (w l)) y - R * y.height.toReal) (y n) := by
    choose y i j l using fun n => ((a' n).afford r fun _ => ⟨r.le, le_rfl⟩).exists_average (fun l => mo l (w l)) c₀
      (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (k n l) r.le)
    obtain ⟨A, t⟩ := Γ.exists_tends j fun n => (ENNReal.ofReal_toReal (i n).finite).ge.trans (ENNReal.ofReal_le_ofReal (l n))
    exact ⟨y, A, t, i⟩
  choose y A t i using e
  have one : ∑ w : α → β, ∏ l, ϖ l (w l) = 1 := by simp [← Fintype.prod_sum, s]
  have mean (l) (g : β → ℝ) : ∑ w : α → β, (∏ l, ϖ l (w l)) * g (w l) = ∑ i, ϖ l i * g i := by
    simpa [← Finset.sum_mul, one, s] using (FiniteCoverTheory.Averages.sum_exchange (ϖ := ϖ) l fun _ => g).symm
  refine le_trans (b := ∑ w : α → β, (∏ l, ϖ l (w l)) * ‖A w‖ ^ 2) ?_ ?_
  · refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (Γ.net_le_ordinary p a r (t w) f (i w)) (Finset.prod_nonneg fun _ _ => q ..))
    simp only [← mean]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mul_sub, mul_left_comm _ (2 : ℝ), Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul]
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun w _ => ((t w).norm.pow 2).const_mul _)
    ((tendsto_finsetSum _ fun l _ => (((Γ.tendsto_divisorDegree (V l)).mul_const _).const_mul R).pow 2).const_add _) (h.mono fun n h => ?_)
  have af : BoundsStrengths (fun x : α × β => Γ.Λ.term n (V x.1)) (fun x => ϖ x.1 x.2 * R) R := ⟨fun _ => (a' n).nonneg _, fun _ => mul_nonneg (q ..) r.le, r, by
    simpa [Fintype.sum_prod_type, ← Finset.sum_mul, s] using ((a' n).afford r fun _ => ⟨r.le, le_rfl⟩).le⟩
  obtain ⟨Y, j, -⟩ := af.exists_average (fun x => mo x.1 x.2) c₀ le_rfl
  simp only [Fintype.sum_prod_type, mul_assoc] at j
  have d (l) := divisor_degree_nonneg ((a' n).nonneg l)
  have := (FiniteCoverTheory.Averages.random (G := fun l i y => R * resp (Γ.Λ.term n (V l)) (m l i) y) (ε := fun l => R * (ddeg (Γ.Λ.term n (V l)) * (2 * √(C + 1))))
    q s (i · n) j (fun l _ => by have := d l; positivity) fun l i j y y' => ?_).2
  · linarith [pow_le_pow_left₀ Y.norm_nonneg (j.norm_le c₁ (h Y j.finite)) 2]
  have b (i) : ‖m l i‖ ≤ √(C + 1) := Real.le_sqrt_of_sq_le (by simpa [c₀] using SlidingFunctions.Averages.sq_norm_le (mo l i))
  have := le_of_abs_le (resp_four ((a' n).nonneg l) (m l i) (m l j) y y')
  have _ := d l; have _ := d2_nonneg y y'
  grw [show d2 (m l i) (m l j) ≤ ‖m l i‖ + ‖m l j‖ by simpa [d2_comm 0] using d2_triangle (m l i) 0 (m l j), b, b] at this
  nlinarith

end Passage
end FiniteCoverTheory.Shadows.Principle
