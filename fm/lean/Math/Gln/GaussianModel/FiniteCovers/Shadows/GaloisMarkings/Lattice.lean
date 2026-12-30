import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.Foundations.Motives.Averages.Bundle
import Gln.GaussianModel.Foundations.Motives.Averages.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Bounded
import Gln.GaussianModel.Foundations.Motives.Limits.RampConvergenceInLaw

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws GaussianFoundations.SlidingFunctions MeasureTheory Finset Filter Topology
variable {L K : Lin} {α β : Type} [Fintype α] [Fintype β] {Q : α → β → L.Sub Unit} {X Y : L.Sub Unit}

theorem mem_sup_iff (Q : β → L.Sub Unit) (x : L.M) :
    (fun _ => x) ∈ univ.sup Q ↔ ∃ u : β → L.M, (∀ i, (fun _ => u i) ∈ Q i) ∧ ∑ i, u i = x := by
  classical
  constructor
  · intro h
    have l : univ.sup Q ≤ (box Q).map (.of fun u _ => ∑ i, u i) := Finset.sup_le fun i _ y k =>
      ⟨Pi.single i (y ()), mem_box.2 fun j => by rcases eq_or_ne j i with rfl | n; simpa using k; simp [n], by simp⟩
    obtain ⟨u, m, e⟩ := l h
    exact ⟨u, mem_box.1 m, by simpa using congr($e ())⟩
  · rintro ⟨u, m, rfl⟩
    convert sum_mem fun i k => le_sup (s := univ) (f := Q) k (m i); simp

def lift (Q : α → β → L.Sub Unit) (X : L.Sub Unit) : L.Sub (Unit ⊕ α × β) :=
  box (Sum.elim (fun _ => X) fun p => Q p.1 p.2) ⊓ .ker (.of fun x (l : α) => ∑ τ, x (.inr (l, τ)) - x (.inl ()))

theorem mem_lift {x} : x ∈ lift Q X ↔
    (fun _ => x (.inl ())) ∈ X ∧ ∀ l, (∀ τ, (fun _ => x (.inr (l, τ))) ∈ Q l τ) ∧ ∑ τ, x (.inr (l, τ)) = x (.inl ()) := by
  simp [lift, funext_iff, sub_eq_zero, forall_and, and_assoc, Unique.forall_iff]

theorem lift_map : (lift Q X).map .fst = X ⊓ univ.inf fun l => univ.sup (Q l) := by
  ext x
  obtain ⟨x, rfl⟩ : ∃ y, x = fun _ => y := ⟨x (), rfl⟩
  simp only [Lin.Sub.mem_map, mem_lift, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf, mem_sup_iff, Mat.pull_app, funext_iff]
  constructor
  · rintro ⟨y, h, e⟩; rw [← e ()]; exact ⟨h.1, fun l _ => ⟨_, h.2 l⟩⟩
  · rintro ⟨m, h⟩
    choose u h using fun l => h l (mem_univ l)
    exact ⟨Sum.elim (fun _ => x) fun p => u p.1 p.2, ⟨m, h⟩, fun _ => rfl⟩

theorem lift_inf : lift Q X ⊓ Y.comap .fst = lift Q (X ⊓ Y) := by
  ext; simp only [Lin.Sub.mem_inf, mem_lift, Lin.Sub.mem_comap, Mat.pull_app]; exact and_right_comm

theorem lift_inf_box (I) : lift Q X ⊓ box I = lift (fun l τ => Q l τ ⊓ I (.inr (l, τ))) (X ⊓ I (.inl ())) := by
  ext; simp [mem_lift, forall_and, Unique.forall_iff]; tauto

theorem map_lift (φ : Hom L K) : φ (lift Q X) = lift (fun l τ => φ (Q l τ)) (φ X) := by
  simp only [lift, Hom.map_inf, Hom.map_box, Hom.map_comap, Lax.map_bot]; congr 2 with (_ | _) : 1 <;> rfl

theorem lift_map_eq {Y} (l : lift Q ⊥ ≤ Y) (l' : Y ≤ lift Q ⊤) : lift Q (Y.map .fst) = Y := by
  rw [← top_inf_eq (Y.map _), ← lift_inf, Lin.Sub.comap_map, inf_comm, sup_inf_assoc_of_le _ l', inf_comm, lift_inf]; simpa

theorem lift_mem (P : Class L) (q : ∀ l τ, P (Q l τ)) (x : P X) : P (lift Q X) :=
  P.inf (P.inter fun i => P.comap (by cases i; exacts [x, q ..])) (P.comap P.bot)

theorem lift_map_full (h : ∀ l, ∃ τ, Q l τ = ⊤) : (lift Q X).map .fst = X :=
  lift_map.trans (inf_eq_left.2 (Finset.le_inf fun l _ => (h l).elim fun τ e => le_sup_of_le (mem_univ τ) (e ▸ le_top)))

variable [World L]

theorem rk_lift (h : ∀ l, ∃ τ, Q l τ = ⊤) (X) : rk (lift Q X) = rk (lift Q ⊥) + rk X := by
  rw [← rk_exact .fst, lift_inf, inf_bot_eq, lift_map_full h]

@[fun_prop] theorem continuous_lift : Continuous (lift Q) := by
  simpa [lift_inf] using (by fun_prop : Continuous fun X : L.Sub Unit => lift Q ⊤ ⊓ X.comap .fst)

variable {T : Finset ℝ} {b : ℝ} {V : α → L.Div} {m : α → L.SubspaceFlag}

theorem fits_full {y : L.SubspaceFlag} (h : Fits T b y) : ∃ τ : T, y τ = ⊤ := by
  have e := (lawSupportedIn_Icc_iff.1 h.bounded).1
  obtain k | ⟨τ, t, -, k⟩ := h.cases (-b)
  · simpa using congr(rk $(e.symm.trans k))
  · exact ⟨⟨τ, t⟩, k ▸ e⟩

def twist (V : α → L.Div) (T : Finset ℝ) (b : ℝ) : Unit ⊕ α × T → L.Div := Sum.elim (fun _ => 0) fun p => (b - p.2) • V p.1

omit [Fintype α] in
theorem map_twist [World K] (f : L.Div →ₗ[ℝ] K.Div) (i) : f (twist V T b i) = twist (f <| V ·) T b i := by cases i <;> simp [twist]

variable [Sheaves L]

theorem sheaf_lift (q : ∀ l τ, Bdl (Q l τ)) (x : Bdl X) : sheaf (lift Q X) = lift (fun l τ => sheaf (Q l τ)) (sheaf X) := by
  have b (i) : Bdl (Sum.elim (fun _ : Unit => X) (fun p : α × β => Q p.1 p.2) i) := by cases i; exacts [x, q ..]
  rw [lift, Sheaf.box, sheaf_inf (by in_class) (by in_class), sheaf_inter fun _ => by in_class, sheaf_comap _ Bdl.bot, sheaf_bot]
  simp only [sheaf_comap _ (b _), lift, Sheaf.box]; congr 2 with (_ | _) : 1 <;> rfl

theorem ht_lift (h : ∀ l, ∃ τ, Q l τ = ⊤) (q : ∀ l τ, Bdl (Q l τ)) (x : Bdl X) : ht (lift Q X) = ht (lift Q ⊥) + ht X := by
  rw [← height_sheaf (lift_mem _ q x), ← height_sheaf (lift_mem _ q Bdl.bot), sheaf_lift q x, sheaf_lift q Bdl.bot, ← Core.height_exact .fst,
    lift_inf, lift_map_full fun l => (h l).imp fun _ e => by simp [e], height_sheaf x]; simp

variable [Places L]

def resp (V : L.Div) (m y : L.SubspaceFlag) : ℝ := ∫ v, response v (order V v) m y ∂weight V

section
variable {V : L.Div} (n : 0 ≤ V) (m m' y y' : L.SubspaceFlag)

theorem integrable_resp (V : L.Div) (m y : L.SubspaceFlag) : Integrable (fun v => response v (order V v) m y) (weight V) :=
  have := measurable_order V; BddReal.integrable (by fun_prop)

include n
theorem weight_univ : (weight V).real .univ = ddeg V := by simpa [integral_order n] using integral_weight V 1

theorem abs_integral_le {f : L.Place → ℝ} {C} (l : ∀ v, |f v| ≤ C) : |∫ v, f v ∂weight V| ≤ ddeg V * C := by
  rw [← weight_univ n, mul_comm]; exact norm_integral_le_of_norm_le_const (f := f) (.of_forall l)

theorem resp_four : |resp V m y - resp V m' y - resp V m y' + resp V m' y'| ≤ ddeg V * (d2 m m' * d2 y y') := by
  have i := integrable_resp V
  rw [resp, resp, resp, resp, ← integral_sub (i ..) (i ..), ← integral_sub ((i ..).sub' (i ..)) (i ..),
    ← integral_add (((i ..).sub' (i ..)).sub' (i ..)) (i ..)]
  exact abs_integral_le n fun v => (response_four_point ..).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (Real.sqrt_nonneg _))

theorem resp_left : |resp V m y - resp V m' y| ≤ ddeg V * (d2 m m' * ‖y‖) := by simpa [resp] using resp_four n m m' y 0
theorem resp_right : |resp V m y - resp V m y'| ≤ ddeg V * (‖m‖ * d2 y y') := by simpa [resp] using resp_four n m 0 y y'

theorem resp_const (c : ℝ) : resp V m (const c) = c * (ddeg V * m.mean) := by
  have e : (const c : L.SubspaceFlag) = shift 0 c := by rw [← Flag.const_zero, shift_const, zero_add]
  simp only [resp, e, rampPairing_shift_right]; simp [weight_univ n]; ring

theorem continuous_resp : Continuous fun X => resp V m (ind X) := continuous_iff_continuousAt.2 fun X =>
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => resp_right n ..)
    (Continuous.tendsto' (by simp only [d2_ind]; fun_prop) _ _ (by simp)))

end

theorem exists_resp_nodes (T : Finset ℝ) : ∃ (J : Type) (_ : Fintype J) (c t : J → ℝ),
    ∀ {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (m) {y : L.SubspaceFlag}, 0 ≤ V → y.LawSupportedIn T →
      resp V m y = ∑ j, c j * (resp V m (ind (y (t j))) - ddeg V * if t j ≤ 0 then m.mean else 0) := by
  obtain ⟨c, t, h⟩ := SubspaceLimitRule.exists_nodes (insert 0 T)
  refine ⟨_, inferInstance, c, t, fun {L _ _ _ V} m {y} n s => ?_⟩
  have e (v) := h (integrates_rampPairing v (order V v) m y) fun a b e => by rw [forall_mem_insert] at e; simp only [s.step_eq e.2, e.1]
  simp only [resp, ← e]
  rw [integral_finsetSum _ fun _ _ => ((integrable_resp ..).sub' (integrable_const _)).const_mul _]
  simp only [integral_const_mul, integral_sub (integrable_resp ..) (integrable_const _), integral_const, weight_univ n, smul_eq_mul]

structure Apart (V : α → L.Div) : Prop where
  nonneg (l) : 0 ≤ V l
  out : Pairwise fun i j => ∀ᵐ v, order (V i) v = 0 ∨ order (V j) v = 0

theorem vol_lift (a : Apart V) (f : ∀ l, Fits T b (m l)) (X) :
    vol (-twist V T b ·) (lift (fun l (τ : T) => m l τ) X) - vol (-twist V T b ·) (lift (fun l (τ : T) => m l τ) ⊥) =
      ∑ l, (resp (V l) (m l) (ind X) - b * ddeg (V l) * rk X) := by
  have c := Degrees.continuous_vol (-twist V T b ·)
  have c' (l) := continuous_resp (a.nonneg l) (m l)
  refine Degrees.dense.induction (fun X (x : Bdl X) => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) X
  have q (l) (τ : T) := (f l).bdl τ
  have n (i) : 0 ≤ twist V T b i := by
    rcases i with _ | ⟨l, τ⟩; exacts [le_rfl, smul_nonneg (sub_nonneg.2 ((f l).bound _ τ.2).2) (a.nonneg l)]
  have h {X} (x : Bdl X) := Core.height_sheaf_inf_box n (lift_mem _ q x)
  have k := (Motives.Averages.height_finsetInf (I := univ) (V := fun l => (b + b) • V l) (F := fun l => rampSheaf (V l) T b (m l))
    (fun l => smul_nonneg (by linarith [(f l).pos]) (a.nonneg l)) (fun i j ne => ?_) (fun l _ => (f l).ideal_le (a.nonneg l) le_rfl) x).2
  swap
  · have p : 0 ≤ b + b := by linarith [(f i).pos]
    have n (l) := smul_nonneg p (a.nonneg l)
    refine (integral_order (le_inf (n i) (n j))).symm.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [a.out ne, order_inf (n i) (n j), order_smul (a.nonneg i) p, order_smul (a.nonneg j) p] with v z e _ _
    have := order_nonneg ((b + b) • V i) v; have := order_nonneg ((b + b) • V j) v
    rw [e]; rcases z with z | z <;> simp_all
  have h₁ := h x; have h₀ := h Bdl.bot
  rw [sheaf_lift q (by in_class), lift_inf_box] at h₀ h₁
  rw [← Core.height_exact .fst, lift_inf, lift_map] at h₁
  simp only [inf_bot_eq, sheaf_bot, bot_inf_eq] at h₀ h₁
  rw [h₀] at h₁
  have e (l) : (univ.sup fun τ : T => sheaf (m l τ) ⊓ ideal (twist V T b (.inr (l, τ)))) = rampSheaf (V l) T b (m l) :=
    T.sup_attach fun τ => sheaf (m l τ) ⊓ ideal ((b - τ) • V l)
  simp only [e, show twist V T b (.inl ()) = 0 from rfl, ideal_zero, inf_top_eq, k,
    Motives.Averages.height_rampSheaf (a.nonneg _) (f _) x, deg, ht_lift (fun l => fits_full (f l)) q x] at h₁
  simp only [sum_sub_distrib, resp, integral_weight] at h₁ ⊢
  linarith

end FiniteCoverTheory.Shadows.Principle
