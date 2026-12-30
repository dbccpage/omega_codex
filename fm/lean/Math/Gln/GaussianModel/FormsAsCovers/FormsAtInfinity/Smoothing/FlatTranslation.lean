import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.InvariantFrame

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix Filter
open scoped ContDiff

attribute [-simp] Complex.coe_smul

variable {n : ℕ} {ι : Type} {x : Point n} (v : Flat n)

def ex : ℂ → ℂ := dslope Complex.exp 0

lemma diff_dslope {f : ℂ → ℂ} (d : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 d.differentiableOn)

lemma eq_dslope (f : ℂ → ℂ) (z) : f z = f 0 + z * dslope f 0 z := by
  have := sub_smul_dslope f 0 z; rw [sub_zero, smul_eq_mul] at this; rw [this]; ring

lemma diff_ex : Differentiable ℂ ex := diff_dslope Complex.differentiable_exp
lemma exp_eq (z) : Complex.exp z = 1 + z * ex z := by simpa [ex] using eq_dslope Complex.exp z
lemma ex_eq (z) : ex z = 1 + z * dslope ex 0 z := by rw [eq_dslope ex z]; simp [ex]

def turn (x : Point n) (s : Fin n → ℂ) : Mat n :=
  1 + ex (beta x ⬝ᵥ s) • vecMulVec s (beta x) + (Complex.exp (-(beta x ⬝ᵥ s)) - 1) • vecMulVec x.2.1 (tau x)

def hop (x : Point n) : Point n :=
  mk (turn x (frame x *ᵥ (v ∘ .inl)) * gm x) (x.2.1 + frame x *ᵥ (v ∘ .inr))
    ((beta x - (beta x ⬝ᵥ frame x *ᵥ (v ∘ .inr)) • tau x) ᵥ* (turn x (frame x *ᵥ (v ∘ .inl)) * gm x))

lemma det_turn (hx : x ∈ dom n) {s} (h : tau x ⬝ᵥ s = 0) : (turn x s).det = 1 := by
  have d (c : ℂ) (a b : Fin n → ℂ) : (1 + c • vecMulVec a b).det = 1 + b ⬝ᵥ a * c := by
    rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [mul_comm]
  have : turn x s = (1 + (Complex.exp (-(beta x ⬝ᵥ s)) - 1) • vecMulVec x.2.1 (tau x)) *
      (1 + ex (beta x ⬝ᵥ s) • vecMulVec s (beta x)) := by
    simp [turn, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec, h]; abel
  rw [this, det_mul, d, d, tau_p hx, ← exp_eq]; simp [← Complex.exp_add]

lemma detAt_flatTranslate (hx : x ∈ dom n) : detAt (hop v x) = detAt x :=
  (det_mul _ (gm x)).trans (by rw [det_turn hx (tau_frame hx _), one_mul]; rfl)

lemma tau_dotProduct_flatTranslate (hx : x ∈ dom n) : tau x ⬝ᵥ (hop v x).2.1 = 1 := by simp [hop, tau_frame hx, tau_p hx]

lemma flatTranslate_mem_dom (hx : x ∈ dom n) : hop v x ∈ dom n :=
  ⟨fun h => by simpa [h] using tau_dotProduct_flatTranslate v hx, detAt_flatTranslate v hx ▸ hx.2⟩

lemma flatTranslate_snd_snd : (hop v x).2.2 = (beta x - (beta x ⬝ᵥ frame x *ᵥ (v ∘ .inr)) • tau x) ᵥ* gm (hop v x) := rfl

lemma beta_flatTranslate (hx : x ∈ dom n) : beta (hop v x) = beta x - (beta x ⬝ᵥ frame x *ᵥ (v ∘ .inr)) • tau x := by
  rw [beta, flatTranslate_snd_snd, vecMul_vecMul, gm_inv (flatTranslate_mem_dom v hx), vecMul_one]

lemma yAt_flatTranslate (hx : x ∈ dom n) : yAt (hop v x) = yAt x := by
  rw [← beta_p, beta_flatTranslate v hx, sub_dotProduct, smul_dotProduct, tau_dotProduct_flatTranslate v hx]; simp [hop, beta_p]

lemma flatTranslation_zero (hx : x ∈ dom n) : hop 0 x = x := by apply point_ext₂ <;> simp [hop, turn, beta_gm hx]

class Small (ι : Type) extends Scale ι where
  eps : ι → ℝ
  pos : ∀ i, 0 < eps i
  le : ∀ i, eps i ≤ 1

variable [Small ι] (d : ℕ) {z : Pt ι n}

def pw (j : ℤ) (i : ι) : ℂ := (Small.eps i ^ j : ℝ)

lemma pw_ne_zero₂ (j) (i : ι) : pw j i ≠ 0 := Complex.ofReal_ne_zero.2 (zpow_pos (Small.pos i) j).ne'
lemma scalePow_add (j k) (i : ι) : pw (j + k) i = pw j i * pw k i := by simp [pw, zpow_add₀ (Small.pos i).ne', -Complex.ofReal_zpow]
@[simp] lemma scalePow_zero (i : ι) : pw 0 i = 1 := by simp [pw]
lemma scalePow_neg (j) (i : ι) : pw (-j) i = (pw j i)⁻¹ := by simp [pw]
@[simp] lemma tw_scalePow (e j) (i : ι) : tw e (pw j i) = pw j i := tw_ofReal ..

lemma norm_pw_le_one {j} (h : 0 ≤ j) (i : ι) : ‖pw j i‖ ≤ 1 := by
  rw [pw, Complex.norm_of_nonneg (zpow_pos (Small.pos i) j).le]; exact zpow_le_one₀ (Small.pos i) (Small.le i) h

lemma symbol_scalePow {j} (h : 0 ≤ j) : Sym fun z : Pt ι n => pw j z.1 := .index _ 1 (norm_pw_le_one h)

def ScaledFlatTranslation (z : Pt ι n) : Point n := hop (pw d z.1 • z.2.2) z.2.1

lemma Ph_mem_dom (h : z.2.1 ∈ dom n) : ScaledFlatTranslation d z ∈ dom n := flatTranslate_mem_dom _ h

def flats (ι n) [Scale ι] : Set (Pt ι n → Point n) := {F | ∃ w s, F = fun z => tameAt (lam z.1) z.2.1 (mk 0 w s)}

lemma span_flats {w s : Pt ι n → Fin n → ℂ} (a : IsVectorSymbol w) (b : IsVectorSymbol s) :
    Span (flats ι n) fun z => tameAt (lam z.1) z.2.1 (mk 0 (w z) (s z)) :=
  (IsPointSymbol.mk (.const 0) a b).span (fun z => tameAt (lam z.1) z.2.1 ∘ₗ .inr ℂ _ _ ∘ₗ .snd ℂ _ _) fun η => .mem ⟨η.2.1, η.2.2, rfl⟩

theorem expand : ∃ (Ξ T N : Pt ι n → Point n), IsPointSymbol Ξ ∧ Span (flats ι n) T ∧ Span (naturalFields ι n) N ∧ ∀ z : Pt ι n, z.2.1 ∈ dom n →
    ScaledFlatTranslation d z = z.2.1 + pw d z.1 • natAt (lam z.1) z.2.1 (Ξ z) ∧
    natAt (lam z.1) z.2.1 (Ξ z) = mirror z.2.1 z.2.2 + T z + pw d z.1 • N z := by
  have δ : Sym fun z : Pt ι n => pw d z.1 := symbol_scalePow (by omega)
  have s (f : Fin n → Period n) := nat_frame (t := fun z : Pt ι n => z.2.2 ∘ f) fun _ => sym_flat _
  have b := (s .inl).onB
  have o := IsVectorSymbol.outer (s .inl) sym_a
  have θ := (sym_t (ι := ι) (n := n)).vecMul sym_g
  have w := θ.smul (b.mul ((δ.mul b).neg.entire diff_ex)).neg
  have o' := o.smul (b.mul ((δ.mul b).entire (diff_dslope diff_ex)))
  have name {B : Pt ι n → Mat n} (b : SymM B) : ∃ A : Pt ι n → Mat n, SymM A ∧ ∀ z, A z = B z := ⟨B, b, fun _ => rfl⟩
  obtain ⟨A, a, e⟩ := name ((o.add (IsVectorSymbol.outer nat_p w)).add (o'.smul δ))
  have σ := (sym_a.vecMul a).sub ((θ.add ((θ.vecMul a).smul δ)).smul (s .inr).onB)
  refine ⟨_, _, _, .mk a (s .inr) σ, span_flats w σ, (IsPointSymbol.mk o' (.const 0) (.const 0)).rough, fun z h => ⟨?_, ?_⟩⟩
  · have g : gm (ScaledFlatTranslation d z) = gm z.2.1 + pw d z.1 • (gm z.2.1 * A z) := by
      simp only [ScaledFlatTranslation, hop, turn, Pi.smul_comp, mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [ex_eq, exp_eq]
      simp [e, Matrix.add_mul, Matrix.mul_add, mul_vecMulVec, vecMulVec_mul, gm_nat h, beta_gm h, onB, aS, tS, pS, gS, vecMul_smul]
      match_scalars <;> field_simp [lam_ne z.1]
    apply point_ext₂
    · simpa using g
    · simp [ScaledFlatTranslation, hop, Pi.smul_comp, mulVec_smul, gm_nat h, lam_ne]
    · rw [ScaledFlatTranslation, flatTranslate_snd_snd, ← ScaledFlatTranslation, g]
      simp only [Pi.smul_comp, mulVec_smul, dotProduct_smul, vecMul_add, sub_vecMul, vecMul_smul, smul_vecMul, ← vecMul_vecMul,
        beta_gm h, Prod.snd_add, Prod.smul_snd, natAt_a, mk_a, onB, aS, tS, gS, smul_eq_mul]
      match_scalars <;> field_simp [lam_ne z.1]
  · apply point_ext₂ <;> simp [e, mirror_apply, Matrix.mul_add, mul_vecMulVec, gm_nat h, aS, pS, lam_ne]
    module

lemma smooth_natAt (l : ℝ) (ξ : Point n) : Smooth fun x => natAt l x ξ := fun _ _ => by simp only [natAt_apply]; fun_prop
lemma smooth_tameAt (l : ℝ) (ξ : Point n) : Smooth fun x => tameAt l x ξ := fun _ _ => by simp only [tameAt_apply]; fun_prop

variable {X : Pt ι n → Point n}

lemma Span.smooth_of_span_naturalFields (h : Span (naturalFields ι n) X) : IsSmoothFamily₂ X :=
  h.sm fun _ ⟨ξ, e⟩ => e ▸ smooth_of_forall_smooth fun i : ι => smooth_natAt (lam i) ξ

lemma smooth_Ph : IsSmoothFamily₂ (ScaledFlatTranslation (ι := ι) (n := n) d) := by
  obtain ⟨Ξ, _, _, s, -, -, e⟩ := expand (ι := ι) (n := n) d
  exact IsSmoothFamily₂.congr (fun z h => contDiffAt_fst.add ((s.rough.smooth_of_span_naturalFields z h).const_smul (pw d z.1))) fun z h => (e z h).1

lemma Span.derive {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {S T : Set (Pt ι n → V)} {F} (f : Span S F) (e c)
    (L : Pt ι n → V →ₗ[ℂ] V) (s : ∀ F ∈ S, IsSmoothFamily₂ F ∧ Span T F ∧ Span T fun z => der e F z (field c z) - L z (F z)) :
    Span T fun z => der e F z (field c z) - L z (F z) := by
  have sm {F} (f : Span S F) := f.sm fun F m => (s F m).1
  induction f with
  | mem m => exact (s _ m).2.2
  | zero => simpa using zero
  | add f g a b => exact (a.add b).congr fun z h => by rw [der_add (sm f) (sm g) h, map_add]; abel
  | smul u f a =>
    exact ((a.smul u).add ((f.trans fun F m => (s F m).2.1).smul (u.der e c))).congr fun z h => by
      rw [der_smul u.sm (sm f) h, map_smul]; module
  | congr _ k a => exact a.congr fun z h => by rw [der_congr k h, k z h]

def linOf (l : ℝ) (η ξ : Point n) : Point n →ₗ[ℂ] Point n where
  toFun u := mk (gm η * gm u + (l : ℂ) • vecMulVec u.2.1 η.2.1 + gm u * gm ξ) (gm η *ᵥ u.2.1 + (l : ℂ)⁻¹ • gm u *ᵥ ξ.2.1) 0
  map_add' _ _ := by apply point_ext₂ <;> simp [Matrix.mul_add, Matrix.add_mul, add_vecMulVec, mulVec_add, add_mulVec] <;> abel
  map_smul' _ _ := by apply point_ext₂ <;> simp [mulVec_smul, smul_mulVec] <;> module

lemma field_add (l : ℝ) (η ξ u : Point n) :
    tameAt l (x + u) η + natAt l (x + u) ξ = tameAt l x η + natAt l x ξ + linOf l η ξ u := by
  apply point_ext₂ <;> simp [linOf, Matrix.mul_add, Matrix.add_mul, add_vecMulVec, mulVec_add, add_mulVec] <;> abel

lemma der_scaledFlatTranslation_eq (s : IsSmoothFamily₂ X) (k : ∀ z : Pt ι n, z.2.1 ∈ dom n → ScaledFlatTranslation d z = z.2.1 + pw d z.1 • X z) (h : z.2.1 ∈ dom n) (e u) :
    der e (ScaledFlatTranslation d) z u = (if e then 0 else u.1) + pw d z.1 • der e X z u := by
  rw [der_congr k h]
  refine (wirtingerDeriv_add differentiableAt_fst ((s.diff h).fun_const_smul (pw d z.1)) _ _).trans ?_
  rw [wirtinger_const_smul (s.diff h), wirtinger_of_affine_on_line (u := u.1) differentiableAt_fst fun _ => rfl]; rfl

theorem der_scaledFlatTranslation_field (e : Bool) (c) : ∃ N, Span (naturalFields ι n) N ∧ ∀ z : Pt ι n, z.2.1 ∈ dom n → der e (ScaledFlatTranslation d) z (field c z) =
    (if e then 0 else tameAt (lam z.1) (ScaledFlatTranslation d z) c.1 + natAt (lam z.1) (ScaledFlatTranslation d z) c.2.1) + pw d z.1 • N z := by
  obtain ⟨Ξ, _, _, s, -, -, k⟩ := expand (ι := ι) (n := n) d
  refine ⟨_, s.rough.derive e c (fun z => if e then 0 else linOf (lam z.1) c.1 c.2.1) fun F m =>
    ⟨(Span.mem m).smooth_of_span_naturalFields, .mem m, ?_⟩, fun z h => ?_⟩
  · obtain ⟨ξ, rfl⟩ := m
    have q {z : Pt ι n} (h : z.2.1 ∈ dom n) (u) := (der_plain (fun i : ι => smooth_natAt (lam i) ξ) h e u).trans
      (wirtinger_of_affine_on_line (u := linOf (lam z.1) 0 ξ u.1) ((smooth_natAt _ ξ).diff h)
        (fun t => by simpa using field_add (lam z.1) 0 ξ (t • u.1)) e)
    cases e; swap
    · exact Span.zero.congr fun z h => by simp [q h]
    have B := (IsVectorSymbol.outer (ι := ι) nat_p (.const c.1.2.1)).add (.const (gm c.2.1))
    refine (IsPointSymbol.mk ((B.mul (.const (gm ξ))).sub (.const (vecMulVec ξ.2.1 c.1.2.1 + gm ξ * gm c.2.1)))
      ((B.mulVec (.const ξ.2.1)).sub (.const (gm ξ *ᵥ c.2.1.2.1))) (.const 0)).rough.congr fun z h => ?_
    rw [q h]
    apply point_ext₂ <;> simp [linOf, gm_field c h, pS, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, mulVec_sub,
      add_mulVec, mulVec_add, mulVec_smul, mul_vecMulVec _ ξ.2.1, lam_ne] <;> module
  · rw [der_scaledFlatTranslation_eq d s.rough.smooth_of_span_naturalFields (fun z h => (k z h).1) h, (k z h).1, field_add]
    cases e <;> simp [field, smul_sub]

def moved (S : Set (Pt ι n → Point n)) : Set (Pt ι n → Point n) := (fun F z => F (z.1, ScaledFlatTranslation d z, z.2.2)) '' S

lemma exists_mats : ∃ A B : Bool → Pt ι n → Mat n, ∀ o, SymM (A o) ∧ SymM (B o) ∧ ∀ z : Pt ι n, z.2.1 ∈ dom n →
    of (mat o (ScaledFlatTranslation d z)) = of (mat o z.2.1) * (1 + pw d z.1 • A o z) ∧
    of (mat o z.2.1) = of (mat o (ScaledFlatTranslation d z)) * (1 + pw d z.1 • B o z) := by
  obtain ⟨Ξ, _, _, s, -, -, k⟩ := expand (ι := ι) (n := n) d
  let Q (z : Pt ι n) := 1 + pw d z.1 • gm (Ξ z)
  let C (z : Pt ι n) := -((Q z).adjugate * gm (Ξ z))
  have c : SymM C := (((SymM.const 1).add (s.1.smul (symbol_scalePow (by omega)))).adjugate.mul s.1).neg
  have q {z : Pt ι n} (h : z.2.1 ∈ dom n) : gm (ScaledFlatTranslation d z) = gm z.2.1 * Q z := by simp [(k z h).1, Q, Matrix.mul_add]
  have r {z : Pt ι n} (h : z.2.1 ∈ dom n) : gm z.2.1 = gm (ScaledFlatTranslation d z) * (1 + pw d z.1 • C z) := by
    have : (Q z).det = 1 := mul_left_cancel₀ h.2 (by
      rw [mul_one]; exact ((det_mul (gm z.2.1) _).symm.trans (congrArg det (q h).symm)).trans (detAt_flatTranslate _ h))
    rw [q h, Matrix.mul_assoc]
    simp only [C, Matrix.mul_add (Q z), Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc (Q z), mul_adjugate, this]
    simp [Q]
  have inv {x y : Point n} (hx : x ∈ dom n) (hy : y ∈ dom n) {c : ℂ} {A} (e : gm x = gm y * (1 + c • A)) :
      of (mat true y) = of (mat true x) * (1 + c • Aᵀ) := by
    have := congrArg (fun G => ((gm y)⁻¹ * G * (gm x)⁻¹)ᵀ) e
    simp only [Matrix.mul_assoc _ (gm x), gm_inv hx, ← Matrix.mul_assoc _ (gm y), inv_gm hy] at this
    change (gm y)⁻¹ᵀ = (gm x)⁻¹ᵀ * _
    simpa using this
  refine ⟨fun o z => if o then (C z)ᵀ else gm (Ξ z), fun o z => if o then (gm (Ξ z))ᵀ else C z, fun o => ?_⟩
  cases o
  · exact ⟨s.1, c, fun z h => ⟨q h, r h⟩⟩
  · exact ⟨fun i k => c k i, fun i k => s.1 k i, fun z h => ⟨inv h (Ph_mem_dom d h) (r h), inv (Ph_mem_dom d h) h (q h)⟩⟩

theorem Span.moved_rough (h : Span (naturalFields ι n) X) : Span (moved d (naturalFields ι n)) X := h.trans fun _ ⟨ξ, e⟩ => by
  subst e
  obtain ⟨_, B, k⟩ := exists_mats (ι := ι) (n := n) d
  have b := (SymM.const 1).add ((k false).2.1.smul (symbol_scalePow (j := d) (by omega)))
  refine ((IsPointSymbol.mk (b.mul (.const (gm ξ))) (b.mulVec (.const ξ.2.1)) (.const ξ.2.2)).span (fun z => natAt (lam z.1) (ScaledFlatTranslation d z))
    fun η => .mem (S := moved d (naturalFields ι n)) ⟨_, ⟨η, rfl⟩, rfl⟩).congr fun z h => ?_
  have : gm z.2.1 = gm (ScaledFlatTranslation d z) * _ := ((k false).2.2 z h).2
  apply point_ext₂ <;> simp [this, Matrix.mul_assoc]

@[simp] lemma field_flat (u : Flat n) : field (0, 0, u) z = (0, u) := by simp [field]

theorem der_Ph_translation (e : Bool) (u : Flat n) : ∃ T N, Span (moved d (flats ι n)) T ∧ Span (naturalFields ι n) N ∧
    ∀ z : Pt ι n, z.2.1 ∈ dom n →
      der e (ScaledFlatTranslation d) z (0, u) = pw d z.1 • ((if e then 0 else mirror z.2.1 u) + (T z + pw d z.1 • N z)) := by
  obtain ⟨Ξ, T, N, s, t, r, k⟩ := expand (ι := ι) (n := n) d
  have key {S : Set (Pt ι n → Point n)} {F} (f : Span S F) (g : ∀ F ∈ S, ∃ h : ι → Point n → Point n,
      (∀ i, Smooth (h i)) ∧ F = fun z => h z.1 z.2.1) : IsSmoothFamily₂ F ∧ Span S fun z => der e F z (0, u) := by
    have sm (F m) : IsSmoothFamily₂ F := let ⟨_, a, b⟩ := g F m; b ▸ smooth_of_forall_smooth a
    refine ⟨f.sm sm, (f.derive e (0, 0, u) 0 fun F m => ⟨sm F m, .mem m, Span.zero.congr fun z h => ?_⟩).congr (by simp)⟩
    obtain ⟨_, a, rfl⟩ := g F m; simp [der_plain a h]
  obtain ⟨st, t⟩ := key t fun _ ⟨_, _, e⟩ => ⟨_, fun i => smooth_tameAt (lam i) _, e⟩
  obtain ⟨sr, r⟩ := key r fun _ ⟨_, e⟩ => ⟨_, fun i => smooth_natAt (lam i) _, e.symm⟩
  have split {F} (f : Span (flats ι n) F) : ∃ M, Span (naturalFields ι n) M ∧ Span (moved d (flats ι n)) fun z => F z + pw d z.1 • M z := by
    induction f with
    | mem m =>
      obtain ⟨w, σ, rfl⟩ := m
      refine ⟨_, (IsPointSymbol.mk (s.2.1.outer (.const w)) (.const 0) (.const 0)).rough,
        (Span.mem (S := moved d (flats ι n)) ⟨_, ⟨w, σ, rfl⟩, rfl⟩).congr fun z h => ?_⟩
      apply point_ext₂ <;> simp [(k z h).1, add_vecMulVec, mul_vecMulVec, smul_comm (lam z.1 : ℂ) (pw d z.1), lam_ne]
    | zero => exact ⟨_, .zero, by simpa using Span.zero⟩
    | add _ _ f g => obtain ⟨_, a, b⟩ := f; obtain ⟨_, c, d⟩ := g; exact ⟨_, a.add c, (b.add d).congr fun _ _ => by module⟩
    | smul c _ f => obtain ⟨_, a, b⟩ := f; exact ⟨_, a.smul c, (b.smul c).congr fun _ _ => by module⟩
    | congr _ c f => obtain ⟨_, a, b⟩ := f; exact ⟨_, a, b.congr fun z h => by rw [c z h]⟩
  obtain ⟨M, m, t⟩ := split t
  refine ⟨_, _, t, r.sub m, fun z h => ?_⟩
  have δ := (symbol_scalePow (ι := ι) (n := n) (j := d) (by omega)).sm
  have sn : IsSmoothFamily₂ fun z => pw d z.1 • N z := fun z h => (δ z h).smul (sr z h)
  have sm : IsSmoothFamily₂ fun z : Pt ι n => mirror z.2.1 z.2.2 :=
    ((Span.sum univ fun a => (mirror_rough (Pi.single a 1)).smul (sym_flat a)).congr fun z _ => by
      simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']).smooth_of_span_naturalFields
  have : der e (fun z : Pt ι n => mirror z.2.1 z.2.2) z (0, u) = if e then 0 else mirror z.2.1 u :=
    wirtinger_of_affine_on_line (sm.diff h) (by simp) e
  rw [der_scaledFlatTranslation_eq d s.rough.smooth_of_span_naturalFields (fun z h => (k z h).1) h, der_congr (fun z h => (k z h).2) h,
    der_add (fun z h => (sm z h).add (st z h)) sn h, der_add sm st h, der_smul δ sr h, this, der_index, ite_self]
  module

theorem exists_within_Ph (H : ℝ) : ∃ K, ∀ z : Pt ι n, Within H z → Within K (z.1, ScaledFlatTranslation d z, z.2.2) := by
  obtain ⟨Ξ, _, _, s, -, -, k⟩ := expand (ι := ι) (n := n) d
  obtain ⟨A, _, m⟩ := exists_mats (ι := ι) (n := n) d
  have δ : Sym fun z : Pt ι n => pw d z.1 := symbol_scalePow (by omega)
  have q (o : Bool) := (SymM.const 1).add ((m o).1.smul δ)
  have e (o : Bool) {z : Pt ι n} (h : z.2.1 ∈ dom n) (i j) : mat o (ScaledFlatTranslation d z) i j = ∑ a, mat o z.2.1 i a * (1 + pw d z.1 • A o z) a j :=
    congr($(((m o).2.2 z h).1) i j)
  have p : HasSymbolNaturalCoords fun z : Pt ι n => (ScaledFlatTranslation d z).2.1 := (IsVectorSymbol.add nat_p (s.2.1.smul δ)).congr fun z h => by
    simp [(k z h).1, nat, pS, mulVec_add, mulVec_smul, inv_gm h, smul_comm (lam z.1 : ℂ) (pw d z.1), lam_ne]
  have a (a : Atom n) : Sym fun z : Pt ι n => atom a (lam z.1) (ScaledFlatTranslation d z) := by
    cases a with
    | entry o i j =>
      exact (Sym.sum univ fun a => (sym_at (.entry o i a)).mul (q o a j)).congr fun z h => by
        simp only [AtomFamily₂, atom, e o h, sum_div, div_mul_eq_mul_div]
    | minor o i j u v =>
      refine (Sym.sum univ fun a => Sym.sum univ fun b => ((sym_at (.minor o i j a b)).mul (q o a u)).mul (q o b v)).congr fun z h => ?_
      rw [atom, mul_comm (mat o _ i v)]
      simp only [AtomFamily₂, atom, e o h, sum_mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    | pi j =>
      refine (IsVectorSymbol.vecMul p (q true) j).congr fun z h => ?_
      have : (gm (ScaledFlatTranslation d z))⁻¹ᵀ = (gm z.2.1)⁻¹ᵀ * _ := ((m true).2.2 z h).1
      change _ * ((gm (ScaledFlatTranslation d z))⁻¹ *ᵥ _) j = _
      simp only [nat, ← vecMul_transpose, this, smul_vecMul, vecMul_vecMul]; rfl
    | alpha j => exact ((sym_a j).add (δ.mul (s.2.2 j))).congr fun z h => by simp [atom, (k z h).1, aS]; field_simp [lam_ne z.1]
    | p j => exact p.sym j
  have b := sym_t.smul (δ.mul (nat_frame (t := fun z : Pt ι n => z.2.2 ∘ .inr) fun _ => sym_flat _).onB)
  obtain ⟨C, ⟨⟨a, b⟩, t⟩, o⟩ := ((((eventually_all.2 fun x => (a x).bdd.eventually H).and
    (eventually_all.2 fun i => (b i).bdd.eventually H)).and
    (eventually_all.2 fun i : Fin n => (sym_t (ι := ι) i).bdd.eventually H)).and (eventually_ge_atTop 0)).exists
  refine ⟨H * (1 + C) + C + n * C, fun z w => ?_⟩
  have h := w.1.mem; have hH := (norm_nonneg _).trans w.2
  have := mul_nonneg hH o; have : 0 ≤ n * C := by positivity
  refine ⟨⟨Ph_mem_dom d h, ?_, fun x => (a x z w).trans (by linarith), ?_⟩, w.2.trans (by linarith)⟩
  · have u : ‖(ScaledFlatTranslation d z).2.1‖ ≤ C := (pi_norm_le_iff_of_nonneg o).2 fun i => a (.p i) z w
    have l : ‖(ScaledFlatTranslation d z).2.1‖⁻¹ ≤ n * C := (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (Ph_mem_dom d h).1)).2 (by
      have : ‖tau z.2.1 ⬝ᵥ (hop _ _).2.1‖ ≤ _ :=
        norm_sum_le_of_le univ fun i _ => norm_mul_le_of_le (t i z w) (norm_le_pi_norm (ScaledFlatTranslation d z).2.1 i)
      simpa [tau_dotProduct_flatTranslate _ h, mul_assoc] using this)
    have := (size_parts w.1.size).2.2
    simp only [size, ScaledFlatTranslation, detAt_flatTranslate _ h, yAt_flatTranslate _ h] at *; linarith
  · have l : ‖beta z.2.1 - beta (ScaledFlatTranslation d z)‖ ≤ C := (pi_norm_le_iff_of_nonneg o).2 fun i => by
      simpa [ScaledFlatTranslation, beta_flatTranslate _ h, Pi.smul_comp, mulVec_smul, onB, tS] using b i z w
    have l := mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans l) hH
    have f := w.1.far
    simp only [← beta_apply] at f ⊢
    nlinarith [norm_nonneg (beta (ScaledFlatTranslation d z))]

def IsTranslationIndependentSymbol (h : ι → Point n → ℂ) : Prop := Sym fun z : Pt ι n => h z.1 z.2.1

lemma IsTranslationIndependentSymbol.smooth {h : ι → Point n → ℂ} (s : IsTranslationIndependentSymbol h) (i) : Smooth (h i) := fun x hx =>
  (s.sm (i, x, 0) hx).comp (f := fun x : Point n => (x, (0 : Flat n))) x (by fun_prop)

theorem IsTranslationIndependentSymbol.moved {h : ι → Point n → ℂ} (s : IsTranslationIndependentSymbol h) : Sym fun z => (pw d z.1)⁻¹ * (h z.1 (ScaledFlatTranslation d z) - h z.1 z.2.1) := by
  intro k
  let D (h : ι → Point n → ℂ) (z : Pt ι n) := (pw d z.1)⁻¹ * (h z.1 (ScaledFlatTranslation d z) - h z.1 z.2.1)
  have su {h} (s : IsTranslationIndependentSymbol h) : IsSmoothFamily₂ fun z : Pt ι n => h z.1 (ScaledFlatTranslation d z) := fun z m => 
    ContDiffAt.comp (g := h z.1) z.2 (s.smooth _ _ (Ph_mem_dom d m)) (smooth_Ph d z m)
  have sd {h} (s : IsTranslationIndependentSymbol h) : IsSmoothFamily₂ (D h) := fun z m => (contDiffAt_const (c := (pw d z.1)⁻¹)).mul ((su s z m).sub (s.sm z m))
  have next {h : ι → Point n → ℂ} (s : IsTranslationIndependentSymbol h) (e η ξ) : IsTranslationIndependentSymbol fun i x => wirtingerDeriv e (h i) x (tameAt (lam i) x η + natAt (lam i) x ξ) :=
    (s.der e (η, ξ, 0)).congr fun z m => (der_plain s.smooth m e (field (η, ξ, 0) z)).symm
  have rule {h} (s : IsTranslationIndependentSymbol h) (e c) : ∃ F, Span {F | ∃ h, IsTranslationIndependentSymbol h ∧ F = fun z : Pt ι n => h z.1 (ScaledFlatTranslation d z)} F ∧
      ∀ z : Pt ι n, z.2.1 ∈ dom n → der e (D h) z (field c z) =
        D (fun i x => wirtingerDeriv e (h i) x (tameAt (lam i) x c.1 + natAt (lam i) x c.2.1)) z + F z := by
    choose N r q using fun e => der_scaledFlatTranslation_field (ι := ι) d e c
    have (e e' : Bool) := ((r e').moved_rough d).map (T := {F | ∃ h, IsTranslationIndependentSymbol h ∧ F = fun z : Pt ι n => h z.1 (ScaledFlatTranslation d z)}) e
      (fun z => wirtingerDeriv e (h z.1) (ScaledFlatTranslation d z)) (fun _ => wirtinger_add_right e) (fun _ => wirtinger_smul_right e) (by
        rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩; exact .mem ⟨_, next s e 0 ξ, by simp⟩)
    refine ⟨_, (this e false).add (this (!e) true), fun z m => ?_⟩
    refine (wirtinger_const_smul (((su s).diff m).fun_sub (s.sm.diff m)) (pw d z.1)⁻¹ _ _).trans ?_
    rw [wirtinger_sub ((su s).diff m) (s.sm.diff m)]
    erw [wirtinger_comp (u := fun y => ScaledFlatTranslation d (z.1, y)) ((s.smooth z.1).diff (Ph_mem_dom d m)) ((smooth_Ph d).diff m),
      show wirtingerDeriv e _ _ _ = _ from der_plain s.smooth m e _, show wirtingerDeriv _ _ _ _ = _ from q false z m, show wirtingerDeriv _ _ _ _ = _ from q true z m]
    simp [D, field, wirtinger_add_right, wirtinger_smul_right]; field_simp [pw_ne_zero₂ d z.1]; ring
  have close {k} (g : ∀ h, IsTranslationIndependentSymbol h → IsSymbolUpToOrder k fun z : Pt ι n => h z.1 (ScaledFlatTranslation d z)) {F}
      (f : Span {F | ∃ h, IsTranslationIndependentSymbol h ∧ F = fun z : Pt ι n => h z.1 (ScaledFlatTranslation d z)} F) : IsSymbolUpToOrder k F := by
    induction f with
    | mem m => obtain ⟨_, s, rfl⟩ := m; exact g _ s
    | zero => exact .const 0
    | add _ _ f g => exact f.add g
    | smul c _ f => exact (c k).mul f
    | congr _ c f => exact f.congr c
  change IsSymbolUpToOrder k (D h)
  induction k generalizing h with
  | succ k ih =>
    refine ⟨ih s, fun e c => ?_⟩
    obtain ⟨F, f, q⟩ := rule s e c
    exact ((ih (next s e _ _)).add (close (fun h s => ((s k).add ((symbol_scalePow (j := d) (by omega) k).mul (ih s))).congr
      fun z _ => by simp [D, pw_ne_zero₂]) f)).congr q
  | zero =>
    refine ⟨sd s, fun H => ?_⟩
    have b (a : Bool × Period n) : Bdd fun z => der a.1 (D h) z (0, Pi.single a.2 1) := by
      obtain ⟨F, f, q⟩ := rule s a.1 (0, 0, Pi.single a.2 1)
      refine (close (k := 0) (fun h s => ⟨su s, fun H => ?_⟩) f).2.congr fun z m => by simpa [D] using q z m
      obtain ⟨K, k⟩ := exists_within_Ph (ι := ι) (n := n) d H
      exact (s.bdd K).imp fun _ c z w => c _ (k z w)
    choose C c using fun a => b a H
    refine ⟨∑ a, H * C a, fun ⟨i, x, v⟩ w => ?_⟩
    have := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ∑ a, H * C a) (fun t _ =>
      (HasFDerivAt.comp_hasDerivAt (l := fun y => D h (i, y)) (l' := fderiv ℝ (fun y => D h (i, y)) (x, t • v)) t
        ((sd s).diff (z := (i, x, t • v)) w.1.mem).hasFDerivAt
        ((hasDerivAt_const t x).prodMk ((hasDerivAt_id' t).smul_const v))).hasDerivWithinAt) fun t m => ?_
    · simpa [D, ScaledFlatTranslation, flatTranslation_zero w.1.mem] using this
    have e : ((0 : Point n), (1 : ℝ) • v) = ∑ a, v a • (0, Pi.single a 1) := Prod.ext (by simp [Prod.fst_sum])
      (by simp only [Prod.snd_sum, Prod.smul_snd, ← pi_eq_sum_univ', one_smul])
    have l (e : Bool) (a : Period n) : ‖tw e (v a) • der e (D h) (i, x, t • v) (0, Pi.single a 1)‖ ≤ H * C (e, a) :=
      norm_mul_le_of_le ((norm_tw _ _).trans_le ((norm_le_pi_norm v a).trans w.2)) (c (e, a) _ ⟨w.1, by
        rw [norm_smul, Real.norm_of_nonneg m.1]; exact (mul_le_of_le_one_left (norm_nonneg _) m.2.le).trans w.2⟩)
    rw [fderiv_eq_wirtinger_add, e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [wirtinger_sum_right, wirtinger_smul_right]
    exact norm_add_le_of_le (norm_sum_le_of_le _ fun a _ => l _ a) (norm_sum_le_of_le _ fun a _ => l _ a)

end FormsAsCovers.Infinity.Tail
