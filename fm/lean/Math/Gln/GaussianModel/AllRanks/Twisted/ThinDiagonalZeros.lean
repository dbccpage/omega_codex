import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Frames Divisor

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {V : Set G} {α α' A A' E E' : Profile G} {ρ ρ' t w θ μ : ℝ}

def Slides (α : Profile G) (ρ : ℝ) (A A' : Profile G) : Prop := ∃ (h : ℝ) (B : Profile G), h * B.mass ≤ ρ ∧ (∀ x, 0 < A x ∨ 0 < A' x → 1 ≤ B x) ∧
  ∀ v, 0 < α v → α v ≤ h ∧ ∀ x, |A (v * x) - A' x| ≤ h

def Narrow (V : Set G) (α : Profile G) : Prop := ∀ u v, 0 < α u → 0 < α v → u⁻¹ * v ∈ V

theorem pos_of_smul {P : Type} [MulAction G P] {A : Divisor G P} {x} (h : 0 < (t • A) x) : 0 < A x := pos_of_mul_pos_right h (by simp)

theorem Narrow.smul (h : Narrow V α) (t : ℝ) : Narrow V (t • α) := fun u v a b => h u v (pos_of_smul a) (pos_of_smul b)

theorem Slides.smul (s : Slides α ρ A A') (p : 0 ≤ t) : Slides (t • α) (ρ * t) (t • A) (t • A') := by
  obtain ⟨h, B, a, b, c⟩ := s
  refine ⟨t * h, B, by nlinarith, fun x o => b x (o.imp pos_of_smul pos_of_smul), fun v z => ?_⟩
  have := c v (pos_of_smul z)
  simp only [Divisor.smul_apply, max_eq_left p, ← mul_sub, abs_mul, abs_of_nonneg p]
  exact ⟨by grw [this.1], fun x => by grw [this.2]⟩

theorem Slides.zero (s : Slides α ρ A A') : Slides α ρ 0 0 :=
  let ⟨h, B, a, _, c⟩ := s; ⟨h, B, a, by simp, fun v z => ⟨(c v z).1, fun _ => by simpa using z.le.trans (c v z).1⟩⟩

theorem mass_le_of_bound {B : Profile G} {h : ℝ} (p : 0 ≤ h) (l : ∀ x, 0 < A x → A x ≤ A' x + h ∧ 1 ≤ B x) : A.mass ≤ A'.mass + h * B.mass := by
  refine (mass_mono (E' := A' + h • B) fun x => ?_).trans (by simp [p])
  simp only [Divisor.add_apply, Divisor.smul_apply, max_eq_left p]
  obtain z | z := (A.nonneg x).eq_or_lt
  · linarith [A'.nonneg x, mul_nonneg p (B.nonneg x)]
  · nlinarith [l x z]

variable [Points G G]

theorem lowers_of_bound {B : Profile G} {h : ℝ} (p : 0 ≤ h) (a : h * B.mass ≤ ρ) (b : ∀ x, 0 < A x → 1 ≤ B x)
    (c : ∀ v, 0 < α v → α v ≤ h ∧ ∀ x, A x ≤ A (v * x) + 2 * h) (t₀ : 0 ≤ t) (t₁ : t ≤ 1) : Lowers α (3 * ρ) (t • A) := by
  have e (x) : (t • A).lower (3 * h) x = max (t * A x - 3 * h) 0 := by simp [p, t₀]
  refine ⟨(t • A).lower (3 * h), fun x => ?_, ?_, fun u x i j => ?_⟩
  · have := mul_nonneg t₀ (A.nonneg x); simp [p, t₀, this]
  · linarith [mass_le_of_bound (A := t • A) (A' := (t • A).lower (3 * h)) (h := 3 * h) (by positivity) fun x z =>
      ⟨by rw [e, Divisor.smul_apply, max_eq_left t₀]; linarith [le_max_left (t * A x - 3 * h) 0], b x (pos_of_smul z)⟩]
  · rw [e] at j ⊢
    rw [max_eq_left ((lt_max_iff.1 j).resolve_right (lt_irrefl _)).le]
    simp only [Divisor.smul_apply, max_eq_left t₀, smul_eq_mul, le_min_iff]
    constructor <;> nlinarith [(c u i).1, (c u i).2 x]

variable {C : Curve Ω G G} {T T' : Frame Ω G G}

structure Plain (V : Set G) (C : Curve Ω G G) : Prop where
  bound : C.bound = 0
  nhd : closure V ⊆ C.nhd
  full : C.IsFull

@[simp] theorem about_one (α : Profile G) : α.about (1 : G) = α := by ext; simp

theorem mass_sub_le {B F : Profile G} {h : ℝ} (p : 0 ≤ h) (θ₀ : 0 < θ) (θ₁ : θ ≤ 1 / 2) (b : ∀ x, 0 < A x → 1 ≤ B x)
    (l : ∀ x, (1 - θ) * (A x - h) ≤ F x) : (A - F).mass ≤ θ * A.mass + h * B.mass := by
  refine (mass_le_of_bound (A' := θ • A) (B := B) p fun y k => ?_).trans (by simp [θ₀.le])
  simp only [Divisor.sub_apply, Divisor.smul_apply, max_eq_left θ₀.le, lt_max_iff, lt_irrefl, or_false] at k ⊢
  exact ⟨by rw [max_eq_left k.le]; nlinarith [l y], b y (by linarith [F.nonneg y])⟩

theorem exists_steps (θ₀ : 0 < θ) (θ₁ : θ ≤ 1 / 2) : ∃ (n : ℕ) (t : ℝ), n * θ ≤ 3 ∧ 0 ≤ t ∧ n * t = 1 - θ ∧ t ≤ θ / 2 := by
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, 2 ≤ n * θ ∧ n * θ ≤ 3 := ⟨⌈2 / θ⌉₊, (div_le_iff₀ θ₀).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ θ₀.ne']; linarith⟩
  have n₀ : (0 : ℝ) < n := by nlinarith
  obtain ⟨t, t₀, t₁⟩ : ∃ t ≥ 0, n * t = 1 - θ := ⟨(1 - θ) / n, div_nonneg (by linarith) n₀.le, by field_simp⟩
  exact ⟨n, t, n₂, t₀, t₁, by nlinarith⟩

theorem Plain.slide [Complete Ω] (pl : Plain V C) (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (e : T.width = w)
    (e' : T'.width = w) (θ₀ : 0 < θ) (θ₁ : θ ≤ 1 / 2) (nar : Narrow V α) (small : α.mass ≤ θ ^ 2 * w) (sA : Slides α (θ ^ 2 * w) A A')
    (sE : Slides α (θ ^ 2 * w) E E') (hμ : μ ∈ Set.Icc 0 α.mass) (lA : A.mass + μ ≤ w) (lE : E'.mass + μ ≤ w) :
    exc (T.K E ⊓ T'.K A') (T.K A ⊓ T'.K E' ⊔ T.D T' α) ≤ T.unit * T'.unit * (w * (28 * θ * α.mass + 2 * (α.mass - μ))) := by
  have := T.unit_pos; have := T'.unit_pos; have := sub_nonneg.2 hμ.2; have := α.mass_nonneg
  have w₀ : 0 ≤ w := by linarith [A.mass_nonneg, hμ.1]
  by_cases z : α = 0 ∨ T.K E = ⊥ ∨ T'.K A' = ⊥
  · rw [excess_eq_zero₂.2]; · positivity
    rcases z with z | z | z
    · rw [z, Frame.D_zero]; exact le_sup_of_le_right (inf_le_inf (T.K_le _) (T'.K_le _))
    all_goals simp [z]
  simp only [Frame.K_eq_bot, not_or, not_le, e, e'] at z
  obtain ⟨v, pv⟩ : ∃ v, 0 < α v := (DFunLike.ne_iff.1 z.1).imp fun _ => apply_pos.2
  obtain ⟨n, t, n₂, t₀, t₁, t₂⟩ := exists_steps θ₀ θ₁
  obtain ⟨h, B, a, b, c⟩ := sA; obtain ⟨h', B', a', b', c'⟩ := sE
  have p := pv.le.trans (c v pv).1; have p' := pv.le.trans (c' v pv).1
  have l₁ : Lowers (v⁻¹ • α) (3 * (θ ^ 2 * w)) (t • A') := lowers_of_bound p a (fun x z => b x (.inr z)) (fun u z => by
    simp only [Divisor.translate_apply, inv_inv, smul_eq_mul] at z ⊢
    exact ⟨(c _ z).1, fun x => by linarith [abs_le.1 (mul_assoc v u x ▸ (c _ z).2 x), abs_le.1 ((c v pv).2 (u * x))]⟩) t₀ (by linarith)
  have l₂ : Lowers (v⁻¹ • α) (3 * (θ ^ 2 * w)) (t • v⁻¹ • E) := lowers_of_bound (B := v⁻¹ • B') p' (by simpa using a') (fun x z => b' _ (.inl z)) (fun u z => by
    simp only [Divisor.translate_apply, inv_inv, smul_eq_mul] at z ⊢
    exact ⟨(c' _ z).1, fun x => by linarith [abs_le.1 (mul_assoc v u x ▸ (c' _ z).2 x), abs_le.1 ((c' v pv).2 x)]⟩) t₀ (by linarith)
  have x {E : Profile G} (h : E.mass ≤ w) : (t • E).mass ≤ t * w := by rw [mass_smul, max_eq_left t₀]; gcongr
  have xE := x (E := v⁻¹ • E) (by simpa using z.2.1.le)
  have key := excess_bracket_nsmul_le (T := T.translate v) (α := v⁻¹ • α) (n := n) d (C.translate_mem m v) m' (by simpa using mass_pos.2 z.1)
    ((closure_mono fun u k => by simpa using nar v (v * u) pv (apply_pos.2 (by simpa using k))).trans pl.nhd)
    (add_comm (t • A') (t • v⁻¹ • E)).le l₁ l₂ xE (x z.2.2.le) (x z.2.2.le) xE
    (by rw [Frame.translate_width, e, mass_translate]; linear_combination w * (t₁ + t₂ + θ * θ₁) + small)
    (by rw [e', mass_translate]; linear_combination w * (t₁ + θ₀.le / 2 + θ * θ₁) + small)
  have br (X Y) : bracket (T.translate v) T' (v⁻¹ • α) X Y = bracket T T' α (v • X) Y := by
    have := T.D_translate T' v 1 (v⁻¹ • α)
    rw [show T'.translate 1 = T' from Frame.ext (by simp [funext_iff]) rfl rfl rfl] at this
    simp [bracket, this]
  have ev (E : Profile G) (x) : (n • t • E) x = (1 - θ) * E x := by rw [Divisor.nsmul_apply, Divisor.smul_apply, max_eq_left t₀, ← mul_assoc, t₁]
  have q (E : Profile G) : n • t • E ≤ E := fun x => by rw [ev]; nlinarith [E.nonneg x]
  have fin := excess_bracket_le d m m' (v • n • t • A') (n • t • v⁻¹ • E) hμ (e ▸ lA) (e' ▸ lE)
  have m₁ := mass_sub_le (A := A) (F := v • n • t • A') p θ₀ θ₁ (fun x z => b x (.inl z)) fun y => by
    rw [Divisor.translate_apply, ev, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 (mul_inv_cancel_left v y ▸ (c v pv).2 (v⁻¹ * y))).2]) (by linarith only [θ₁])
  have m₂ := mass_sub_le (A := E') (F := n • t • v⁻¹ • E) p' θ₀ θ₁ (fun x z => b' x (.inr z)) fun y => by
    rw [ev, Divisor.translate_apply, inv_inv, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 ((c' v pv).2 y)).1]) (by linarith only [θ₁])
  simp only [br, err, pl.bound, zero_mul, add_zero, mass_translate, Frame.translate_unit] at key fin
  have : T.K E ⊓ T'.K A' ≤ bracket T T' α (v • n • t • v⁻¹ • E) (n • t • A') :=
    le_sup_of_le_left (inf_le_inf (T.K_anti fun x => (q (v⁻¹ • E) (v⁻¹ • x)).trans (by simp)) (T'.K_anti (q _)))
  refine (excess_mono₃ this le_rfl).trans ((excess_triangle₄ ..).trans ((add_le_add key fin).trans ?_))
  linear_combination T.unit * T'.unit * α.mass * (m₁ + m₂ + a + a' + θ * (lA + lE + 2 * hμ.1) + (2 * n + 1) * small + θ * w * (8 * n₂ + 3 * θ₁) + θ / 2 * w₀) +
    T.unit * T'.unit * (α.mass - μ) * (e + e')

end Grand.Twisted
