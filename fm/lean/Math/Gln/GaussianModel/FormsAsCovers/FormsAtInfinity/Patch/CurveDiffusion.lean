import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.FibreFunctions

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit FormsAsCovers.Graph Set Filter Topology Fn

variable {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] {A : units P} (Ω : Graph.Cycle P) {u f g : Fn A}

def kl : Fn A →ₗ[ℝ] Graph.Cycle P := cl ∘ₗ ⟨⟨fun f p => fib A p * f p, fun _ _ => funext fun _ => mul_add ..⟩,
  fun _ _ => funext fun _ => mul_left_comm ..⟩

theorem kl_apply (f : Fn A) : kl f = cl fun p => fib A p * f p := rfl

theorem kl_apart (h : ∀ p, u p = 0 ∨ f p = 0) : kl u * kl f = 0 :=
  cl_mul_cl u.divisor f.divisor fun p => (h p).imp (by simp [·]) (by simp [·])

theorem kl_mul_cl {D D' : P → ℝ} (a : IsDivisor D) (b : IsDivisor D') (h : ∀ p, 0 < fib A p → u p ≠ 0 → D p = D' p) :
    kl u * cl D = kl u * cl D' := by
  rw [← sub_eq_zero, ← mul_sub, ← cl_sub]
  exact cl_mul_cl u.divisor (a.sub b) fun p => or_iff_not_imp_left.2 fun ne =>
    sub_eq_zero.2 (h p ((fib_nonneg A p).lt_of_ne' (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne))

theorem kl_mul_one (u : Fn A) : kl u * kl (1 : Fn A) = 0 := by
  rw [kl_apply 1, kl_mul_cl (divisor 1) (.of_unit A.2) fun p l _ => by simpa [fib] using le_of_lt (by simpa [fib] using l),
    cl_unit A.2, mul_zero]

def meet (u : Fn A) : Fn A →L[ℝ] ℝ := (deg ∘ₗ LinearMap.mulRight ℝ (kl u * Ω) ∘ₗ kl).mkContinuousOfExistsBound <| by
  obtain ⟨C, H⟩ := exists_bound (kl u * Ω)
  obtain ⟨M, pM, hM⟩ := (convex_fib A).isDivisor.exists_le
  refine ⟨M * C, fun f => (H (a := ‖f‖ * M) f.divisor fun p => ?_).trans_eq (by ring)⟩
  grw [abs_mul, f.abs_le p, hM p]; linarith

theorem meet_apply (u f : Fn A) : meet Ω u f = deg (kl u * kl f * Ω) := congrArg deg (by simp; ring)

theorem meet_comm (u f : Fn A) : meet Ω u f = meet Ω f u := by simp only [meet_apply, mul_comm]

@[simp] theorem meet_C (u : Fn A) (c : ℝ) : meet Ω u (C c) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one, meet_apply, kl_mul_one]

theorem meet_congr (h : ∀ p, u p ≠ 0 → f p = g p) : meet Ω u f = meet Ω u g := by
  rw [← sub_eq_zero, ← map_sub, meet_apply, kl_apart fun p => or_iff_not_imp_left.2 fun ne => sub_eq_zero.2 (h p ne)]; simp

theorem hasDerivAt_of_le {G : ℝ → Fn A} {c K : ℝ} (h : ∀ t, |t| ≤ 1 → ∀ p, |G (c + t) p - G c p - t * g p| ≤ K * t ^ 2) :
    HasDerivAt G g c := by
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.IsBigO.trans_isLittleO (.of_bound K ?_) (Asymptotics.isLittleO_pow_id one_lt_two))
  filter_upwards [eventually_abs_sub_lt (0 : ℝ) one_pos] with t l
  exact norm_le fun p => by simpa using h t (by simpa using l.le) p

variable [DiscreteTopology P]

theorem hasDerivAt_sq (f : Fn A) (c : ℝ) : HasDerivAt (fun c => (f - C c).pos ^ 2) ((-2 : ℝ) • (f - C c).pos) c :=
  hasDerivAt_of_le (K := 1) fun t _ p => by
    simp only [pow_apply, pos_apply, Fn.sub_apply, C_apply, Fn.smul_apply, ← sub_sub]
    generalize f p - c = a
    obtain ⟨e, l⟩ | ⟨e, l⟩ := max_cases a 0 <;> obtain ⟨e', l'⟩ | ⟨e', l'⟩ := max_cases (a - t) 0 <;>
      rw [e, e', _root_.abs_le] <;> constructor <;> nlinarith

theorem hasDerivAt_C (c : ℝ) : HasDerivAt (fun c => (C c : Fn A)) 1 c := by
  simpa [Algebra.algebraMap_eq_smul_one] using (hasDerivAt_id c).smul_const (1 : Fn A)

theorem meet_wall (u f : Fn A) : meet Ω (u * f) f.pos = meet Ω (u * f.pos) f := by
  rw [meet_comm, meet_congr Ω (g := u * f.pos) fun p ne => by simp [(not_le.1 (by simpa using ne) : 0 < f p).le], meet_comm]
  exact meet_congr Ω fun p ne => max_eq_left (le_of_lt (by simpa using right_ne_zero_of_mul (a := u p) (b := max (f p) 0) ne))

theorem meet_cube (u f : Fn A) : meet Ω u (f ^ 3) = 3 * meet Ω (u * f) (f ^ 2) - 3 * meet Ω (u * f ^ 2) f := by
  have D (c : ℝ) : HasDerivAt (fun c => meet Ω u ((f - C c) * (f - C c).pos ^ 2) - 3 * meet Ω (u * f) ((f - C c).pos ^ 2) +
      3 * (c * meet Ω u ((f - C c).pos ^ 2)) + 3 * meet Ω f (u * (f - C c).pos ^ 2)) 0 c := by
    have s := hasDerivAt_sq f c
    have m (u : Fn A) {G g} (h : HasDerivAt G g c) := (meet Ω u).hasFDerivAt.comp_hasDerivAt c h
    refine ((((m u (((hasDerivAt_C c).const_sub f).mul s)).sub ((m (u * f) s).const_mul 3)).add
      (((hasDerivAt_id c).mul (m u s)).const_mul 3)).add ((m f (s.const_mul u)).const_mul 3)).congr_deriv ?_
    have w := meet_wall Ω u (f - C c)
    have e : (f - C c) * (f - C c).pos = (f - C c).pos ^ 2 := Fn.ext fun p => by
      change (f p - c) * max (f p - c) 0 = max (f p - c) 0 ^ 2
      obtain ⟨e, -⟩ | ⟨e, -⟩ := max_cases (f p - c) 0 <;> rw [e] <;> ring
    rw [mul_sub, mul_comm u (C c), ← Algebra.smul_def, meet_comm, map_sub, map_sub, map_smul, meet_C, meet_comm,
      meet_comm _ _ u, meet_comm _ _ f, smul_eq_mul] at w
    simp only [mul_smul_comm, e, map_add, map_smul, neg_one_mul, map_neg, smul_eq_mul, Function.comp_apply, id]
    linarith
  have := is_const_of_deriv_eq_zero (fun c => (D c).differentiableAt) (fun c => (D c).deriv) (-‖f‖) ‖f‖
  have e₁ : (f - C ‖f‖).pos = 0 := Fn.ext fun p => by simpa using le_of_abs_le (f.abs_le p)
  have e₂ : (f - C (-‖f‖)).pos = f - C (-‖f‖) := Fn.ext fun p => max_eq_left (sub_nonneg.2 (_root_.abs_le.1 (f.abs_le p)).1)
  generalize -‖f‖ = c at this e₂
  have e₃ : (f - C c) * (f - C c) ^ 2 = f ^ 3 - (3 * c) • f ^ 2 + (3 * c ^ 2) • f - C (c ^ 3) := Fn.ext fun p => by simp; ring
  have e₄ : u * (f - C c) ^ 2 = u * f ^ 2 - (2 * c) • (u * f) + c ^ 2 • u := Fn.ext fun p => by simp; ring
  have e₅ : (f - C c) ^ 2 = f ^ 2 - (2 * c) • f + C (c ^ 2) := Fn.ext fun p => by simp; ring
  rw [e₁, e₂, e₃, e₄, e₅] at this
  simp only [map_add, map_sub, map_smul, meet_C, smul_eq_mul, zero_pow two_ne_zero, mul_zero, map_zero] at this
  simp only [meet_comm Ω f] at this
  linarith

def NefOn (A : units P) (S : Set P) (Ω : Graph.Cycle P) : Prop :=
  ∀ x, Nef x → ∀ u : Fn A, (∀ p, 0 ≤ u p) → (∀ p, u p ≠ 0 → p ∈ S) → 0 ≤ deg (kl u * Ω * x)

def NullOn (A : units P) (S : Set P) (Ω : Graph.Cycle P) : Prop :=
  ∀ x, ∀ u : Fn A, (∀ p, u p ≠ 0 → p ∈ S) → deg (kl u * Ω * x) = 0

variable {Ω} {S : Set P}

omit [DiscreteTopology P] in
theorem nefOn_of_nef (h : Nef Ω) : NefOn A S Ω := fun x n u pos _ => by
  rw [mul_assoc]; exact (h.mul n).nonneg u.divisor fun p => mul_nonneg (fib_nonneg A p) (pos p)

theorem nonneg_of_small {a m : ℝ} (h : ∀ ε > 0, 0 ≤ a + ε * m) : 0 ≤ a :=
  neg_nonpos.1 (le_zero_of_small (C := m) fun ε p _ => by linarith [h ε p])

theorem NefOn.symbol (h : NefOn A S Ω) (f : Fn A) (pos : ∀ p, 0 ≤ u p) (sub : ∀ p, u p ≠ 0 → p ∈ S) :
    0 ≤ meet Ω (f ^ 2) u - 2 * meet Ω f (f * u) := by
  obtain ⟨H, dom⟩ := f.divisor
  let K (p) := fib A p + H p
  have cK : IsConvex K := (convex_fib A).add dom.convex
  let m : Fn A →ₗ[ℝ] ℝ := deg ∘ₗ LinearMap.mulRight ℝ (Ω * cl K) ∘ₗ kl
  have key {a : ℝ} {g : Fn A} (c : IsConvex fun p => a * K p + fib A p * g p) (v : Fn A) (pos : ∀ p, 0 ≤ v p)
      (sub : ∀ p, v p ≠ 0 → p ∈ S) : 0 ≤ a * m v + meet Ω g v := by
    refine (h _ (.cons c .one) v pos sub).trans_eq ?_
    rw [meet_apply, cl_add, cl_mul a, ← kl_apply, mul_one, mul_add, mul_smul_comm, map_add, map_smul]
    simp only [m, LinearMap.comp_apply, LinearMap.mulRight_apply, smul_eq_mul]; ring_nf
  refine nonneg_of_small (m := (2 * ‖f‖ + 6) * m u) fun ε pε => ?_
  suffices PosOn ((meet Ω (f ^ 2)).toLinearMap - (2 : ℝ) • (meet Ω f).toLinearMap ∘ₗ LinearMap.mulLeft ℝ f +
    (ε * (2 * ‖f‖ + 6)) • m) S by simpa [mul_assoc] using this u pos sub
  refine posOn_of_local (fun _ : Unit => f) fun c hc => ⟨min ε 1, by positivity, fun v pos k => ?_⟩
  replace hc : |c ()| ≤ ‖f‖ := closure_minimal (t := {c : Unit → ℝ | |c ()| ≤ ‖f‖}) (by rintro _ ⟨p, -, rfl⟩; exact f.abs_le p)
    (isClosed_le (by fun_prop) (by fun_prop)) hc
  have near (p ne) := ((k p ne).2 ()).le
  replace k (p ne) := (k p ne).1
  generalize c () = c at hc near
  obtain ⟨δ, e, pδ, l₁, l₂⟩ : ∃ δ, min ε 1 = δ ∧ 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 := ⟨_, rfl, by positivity, by simp, by simp⟩
  rw [e] at near
  let r : Fn A := (f - C c + C δ).pos - (f - C c - C δ).pos - C δ
  have hr (p : P) : r p = f p - c ∧ |f p - c| ≤ δ ∨ r p = δ ∧ δ ≤ f p - c ∨ r p = -δ ∧ f p - c ≤ -δ := by
    simp only [r, Fn.sub_apply, pos_apply, Fn.add_apply, C_apply]; grind
  have br (p : P) : |r p| ≤ δ := by have := hr p; grind
  have h₁ := key (g := 2 * r * (f - C c) - r ^ 2) (convex_of_lines (M := δ * (2 * ‖f‖ + 4)) (convex_fib A).dominates dom fun p =>
    ⟨-(r p * (2 * c + r p)), r p * 2, by grw [abs_neg, abs_mul, abs_add_le, abs_mul, hc, abs_two, br p]; gcongr; linarith [br p],
      by grw [abs_mul, br p, abs_two]; gcongr; linarith [norm_nonneg f], by simp; ring, fun q => ?_⟩) v pos k
  swap
  · have b := _root_.abs_le.1 (br p)
    suffices 0 ≤ (r q - r p) * (2 * (f q - c) - r q - r p) by
      simp only [Fn.sub_apply, mul_apply, pow_apply, C_apply, ofNat_apply]; linarith
    obtain ⟨e, -⟩ | ⟨e, l⟩ | ⟨e, l⟩ := hr q <;> rw [e] <;> nlinarith [sq_nonneg (f q - c - r p)]
  rw [meet_comm, meet_congr Ω (g := f ^ 2 - (2 * c) • f + C (c ^ 2)) fun p ne => by
    have : r p = f p - c := by have := hr p; have := near p ne; grind
    simp [this]; ring, map_add, map_sub, map_smul, meet_C, meet_comm, meet_comm _ v] at h₁
  have side (s : ℝ) (hs : |s| = 1) := key (a := 1) (g := -s • f)
    ((((convex_fib A).add_dominates dom).shrink hs.le).convex_sub.congr fun p => by simp [K]; ring)
    (δ • v + s • (f * v - c • v)) (fun p => by
      obtain e | ne := eq_or_ne (v p) 0
      · simp [e]
      have := (_root_.abs_le.1 (show |s * (f p - c)| ≤ δ by simpa [hs] using near p ne)).1
      simp; nlinarith [pos p]) fun p ne => k p fun e => ne (by simp [e])
  have h₂ := side 1 abs_one
  have h₃ := side (-1) (by simp)
  have h₄ : 0 ≤ m v := by simpa [meet_comm Ω 0] using key (a := 1) (g := 0) (cK.congr (by simp)) v pos k
  simp only [map_add, map_smul, map_sub, meet_comm Ω (_ • f), smul_eq_mul] at h₁ h₂ h₃
  simp only [meet_comm Ω _ f, map_add, map_smul, map_sub, smul_eq_mul] at h₂ h₃
  simp
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 l₁) (show 0 ≤ 2 * ‖f‖ + 6 by positivity)) h₄]

omit [DiscreteTopology P] in
theorem NullOn.meet (h : NullOn A S (kl f)) (Ω) (sub : ∀ p, u p ≠ 0 → p ∈ S) : meet Ω u f = 0 := by
  rw [meet_apply, h _ _ sub]

theorem NefOn.mul_sq (h : NefOn A S Ω) (flat : NullOn A S (kl f)) : NefOn A S (kl (f ^ 2) * Ω) := fun x n u pos sub => by
  have := NefOn.symbol (Ω := Ω * x) (fun y m u a b => by simpa only [mul_assoc] using h _ (n.mul m) u a b) f pos sub
  rw [meet_comm _ f, flat.meet (u := f * u) _ fun p ne => sub p (right_ne_zero_of_mul ne), meet_comm, meet_apply] at this
  simpa [mul_assoc] using this

theorem NullOn.sq_sq (flat : NullOn A S (kl f)) : NullOn A S (kl (f ^ 2) * kl (f ^ 2)) := fun x u sub => by
  have wall (c : ℝ) : Patch.meet (kl (f ^ 2) * x) u (f - C c).pos = 0 := by
    obtain ⟨a, b, ha, e, ap⟩ : ∃ a b : Fn A, (f - C c).pos = a ∧ f = a - b + c • 1 ∧ ∀ p, a p = 0 ∨ b p = 0 :=
      ⟨_, (C c - f).pos, rfl, Fn.ext fun p => by simp; grind, fun p => by simpa using le_total _ _⟩
    have e₂ : f ^ 2 = a ^ 2 + b ^ 2 + (2 * c) • f - c ^ 2 • 1 := Fn.ext fun p => by obtain h | h := ap p <;> simp [e, h] <;> ring
    have a₁ := kl_apart (u := a) (f := b ^ 2) (by simpa)
    have a₂ := kl_apart (u := a ^ 2) (f := b) (by simpa)
    replace e := congrArg kl e
    replace e₂ := congrArg kl e₂
    simp only [map_add, map_sub, map_smul] at e e₂
    simp only [Algebra.smul_def] at e e₂
    rw [ha, meet_apply, ← flat ((kl (a ^ 2) + algebraMap ℝ _ (2 * c) * kl a) * x) u sub]
    congr 1
    linear_combination kl u * x * (kl a * e₂ + a₁ + a₂ - kl (a ^ 2) * e) -
      x * (algebraMap ℝ _ (c ^ 2) * kl a + algebraMap ℝ _ c * kl (a ^ 2)) * kl_mul_one u
  have D (c : ℝ) := (Patch.meet (kl (f ^ 2) * x) u).hasFDerivAt.comp_hasDerivAt c (hasDerivAt_sq f c)
  have := is_const_of_deriv_eq_zero (fun c => (D c).differentiableAt) (fun c => (D c).deriv.trans (by simp [wall])) (-‖f‖) ‖f‖
  have e₁ : (f - C ‖f‖).pos = 0 := Fn.ext fun p => by simpa using le_of_abs_le (f.abs_le p)
  have e₂ : (f - C (-‖f‖)).pos ^ 2 = f ^ 2 + (2 * ‖f‖) • f + C (‖f‖ ^ 2) := Fn.ext fun p => by
    rw [pow_apply, pos_apply, max_eq_left (by exact sub_nonneg.2 (_root_.abs_le.1 (f.abs_le p)).1)]; simp; ring
  rw [Function.comp_apply, Function.comp_apply, e₁, e₂, map_add, map_add, meet_C, map_smul, flat.meet _ sub, meet_apply] at this
  simpa [mul_assoc] using this

end FormsAsCovers.Infinity.Patch
