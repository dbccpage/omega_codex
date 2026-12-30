import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Algebra
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
open Function Finset
local postfix:max "!" => Nat.factorial

variable {R k Λ 𝔽 Y α β N κ ι : Type} [CommRing R] [Field k] [CommRing Λ] [Field 𝔽] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype N] [DecidableEq N] [Fintype ι]

def wd (e : α ⊕ β ≃ N) (E : α → N → R) (H : β → N → R) : R := (Matrix.of fun a b => Sum.elim E H a (e b)).det
def pl (E G : α → N → R) : R := (Matrix.of fun a b => E a ⬝ᵥ G b).det
def std (I : α → N) (a : α) : N → R := Pi.single (I a) 1

section
variable (e : α ⊕ β ≃ N) (E G : α → N → R) (H V : β → N → R)

theorem wd_swap : wd ((Equiv.sumComm _ _).trans e) H E = wd e E H :=
  .trans (congrArg Matrix.det (by ext (a | a) b <;> rfl)) (Matrix.det_submatrix_equiv_self (Equiv.sumComm _ _) _)

variable {E V} in
theorem wd_mul (h : ∀ a b, V b ⬝ᵥ E a = 0) : wd e E H * wd e G V = pl E G * pl V H := by
  rw [wd, wd, ← (Matrix.of fun a b => Sum.elim G V a (e b)).det_transpose, ← Matrix.det_mul, pl, pl,
    ← (Matrix.of fun a b => V a ⬝ᵥ H b).det_transpose, ← Matrix.det_fromBlocks_zero₁₂ _ (.of fun a b => H a ⬝ᵥ G b)]
  refine congrArg _ (Matrix.ext fun a b => (e.sum_comp fun n => Sum.elim E H a n * Sum.elim G V b n).trans ?_)
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, (dotProduct_comm ..).trans (h a b), rfl, dotProduct_comm ..]

theorem map_wd (f : R →+* Λ) : f (wd e E H) = wd e (fun a n => f (E a n)) fun a n => f (H a n) :=
  (f.map_det _).trans (congrArg _ (by ext (a | a) b <;> rfl))
theorem map_pl_family (f : R →+* Λ) : f (pl E G) = pl (fun a n => f (E a n)) fun a n => f (G a n) :=
  (f.map_det _).trans (congrArg _ (Matrix.ext fun _ _ => f.map_dotProduct _ _))
theorem map_std (f : R →+* Λ) (I : α → N) (a n) : f (std I a n) = std I a n := by simp [std, Pi.single_apply]

theorem exists_alt : ∃ f : (N → R) [⋀^α]→ₗ[R] R, ∀ E, wd e E H = f E := by
  obtain ⟨f, hf⟩ : ∃ f : (N → R) [⋀^α ⊕ β]→ₗ[R] R, ∀ E, wd e E H = f (Sum.elim E H) :=
    ⟨Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft R R e), fun _ => rfl⟩
  exact ⟨⟨.mk' (fun E => f (Sum.elim E H)) (fun _ _ _ _ => by simp only [Sum.elim_update_left, f.map_update_add])
    fun _ _ _ _ => by simp only [Sum.elim_update_left, f.map_update_smul], fun E i j h n => f.map_eq_zero_of_eq _ (i := .inl i) (j := .inl j) h (by simpa)⟩, hf⟩

theorem expand (f : (N → R) [⋀^α]→ₗ[R] R) : f E = ∑ I : α → N, (∏ a, E a (I a)) * f (std I) := by
  simp only [← smul_eq_mul, ← f.map_smul_univ]
  exact .trans (congrArg f (by ext a n; simp [Pi.single_apply])) (f.toMultilinearMap.map_sum fun a n => E a n • Pi.single n 1)

theorem laplace (f : (N → R) [⋀^α]→ₗ[R] R) : (Fintype.card α)! * f E = ∑ I : α → N, f (std I) * (Matrix.of fun a b => E a (I b)).det := by
  simp only [Matrix.det_apply, mul_sum]
  rw [sum_comm, ← Fintype.card_perm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun σ _ => ?_
  rw [f.map_congr_perm E σ, expand, smul_sum]
  exact sum_congr rfl fun I _ => by rw [mul_smul_comm, mul_comm]; rfl

theorem wd_expand : wd e E H = ∑ I : β → N, (∏ a, H a (I a)) * wd e E (std I) := by
  obtain ⟨f, hf⟩ := exists_alt ((Equiv.sumComm _ _).trans e) E
  simpa only [← hf, wd_swap] using expand H f

variable {e E H} in
theorem exists_std (h : wd e E H ≠ 0) : ∃ I, wd e E (std I) ≠ 0 := by
  contrapose! h; rw [wd_expand]; simp [h]
end

section
variable (e : Option α ⊕ β ≃ N) (b : N → R) (E : α → N → R) (H : β → N → R)

theorem exists_alt' : ∃ f : (N → R) [⋀^α]→ₗ[R] R, (∀ E, wd e (Option.elim' b E) H = f E) ∧ ∀ E i, f (update E i b) = 0 := by
  obtain ⟨f, hf⟩ := exists_alt e H
  exact ⟨⟨.mk' (fun E => f (Option.elim' b E)) (fun _ _ _ _ => by simp only [Option.elim'_update, f.map_update_add])
    fun _ _ _ _ => by simp only [Option.elim'_update, f.map_update_smul], fun E i j h n => f.map_eq_zero_of_eq _ (i := some i) (j := some j) h (by simpa)⟩, fun _ => hf _,
    fun E i => f.map_eq_zero_of_eq _ (i := some i) (j := none) (by simp) (by simp)⟩

theorem wd_rows (a c : α → R) : wd e (Option.elim' b fun j n => a j * E j n + c j * b n) H = (∏ j, a j) * wd e (Option.elim' b E) H := by
  obtain ⟨f, hf, z⟩ := exists_alt' e b H
  rw [hf, hf]
  refine (f.map_add_univ (fun j => a j • E j) fun j => c j • b).trans ((Fintype.sum_eq_single univ fun s n => ?_).trans (by rw [piecewise_univ, f.map_smul_univ]; rfl))
  obtain ⟨i, hi⟩ := not_forall.1 (mt eq_univ_of_forall n)
  rw [← update_eq_self i (s.piecewise _ _), piecewise_eq_of_notMem _ _ _ hi, f.map_update_smul, z, smul_zero]

theorem wd_laplace (a : R) (c : α → R) : (Fintype.card α)! * (a ^ Fintype.card α * wd e (Option.elim' b E) H) =
    ∑ I : α → N, wd e (Option.elim' b (std I)) H * (Matrix.of fun j l => a * E j (I l) - c j * b (I l)).det := by
  obtain ⟨f, hf, -⟩ := exists_alt' e b H
  have := laplace (fun j n => a * E j n + -c j * b n) f
  rw [← hf, wd_rows] at this
  simpa [hf, sub_eq_add_neg] using this

variable {b} in
theorem pl_option_elim_eq_mul_dotProduct (w) {h : α → N → R} (z : ∀ j, b ⬝ᵥ h j = 0) : pl (Option.elim' b E) (Option.elim' w h) = pl E h * b ⬝ᵥ w := by
  have := Matrix.det_fromBlocks_zero₂₁ (.of fun a b => E a ⬝ᵥ h b) (.of fun a (_ : Unit) => E a ⬝ᵥ w) (.of fun _ _ => b ⬝ᵥ w)
  rw [Matrix.det_unique (n := Unit), ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit α)] at this
  exact .trans (congrArg Matrix.det (by ext (_ | a) (_ | b); exacts [rfl, z _, rfl, rfl])) this
end

structure Star (e : α ⊕ β ≃ N) (E : α → N → k) (V : β → N → k) (ρ : k) : Prop where
  ne : ρ ≠ 0
  left : ∀ H, wd e E H = ρ * pl V H
  right : ∀ G, wd e G V = ρ⁻¹ * pl E G
  exL : ∃ H, wd e E H ≠ 0
  exR : ∃ G, wd e G V ≠ 0

theorem exists_star (e : α ⊕ β ≃ N) {E G : α → N → k} {V H} (h : ∀ a b, V b ⬝ᵥ E a = 0) (a : pl E G ≠ 0) (b : pl V H ≠ 0) : ∃ ρ, Star e E V ρ := by
  have m := fun G H => wd_mul e G H h
  obtain ⟨c, d⟩ := mul_ne_zero_iff.1 ((m G H).trans_ne (mul_ne_zero a b))
  refine ⟨_, div_ne_zero c b, fun H' => ?_, fun G' => ?_, ⟨_, c⟩, _, d⟩
  · rw [(div_eq_div_iff b d).2 (m G H), div_mul_eq_mul_div, eq_div_iff d, m]
  · rw [inv_div, div_mul_eq_mul_div, eq_div_iff c, mul_comm, m, mul_comm]

variable (φ : Y → Λ →+* k)

def IsIntegralFunction (δ : Y → k) : Prop := ∃ μ : Polynomial Λ, μ.Monic ∧ ∀ y, μ.eval₂ (φ y) (δ y) = 0

def Hartogs (tw : Λ →+* 𝔽) (d : κ → Λ) : Prop := ∀ (n : ℕ) r, (∀ c, tw.IsIntegralElem (tw (d c) ^ n * r)) → tw.IsIntegralElem r

noncomputable def evalAtVectors (f : Λ →+* R) (v : β → N → R) : MvPolynomial (Σ _ : β, N) Λ →+* R := MvPolynomial.eval₂Hom f fun j => v j.1 j.2
@[simp] theorem evl_apply_C (f : Λ →+* R) (v : β → N → R) (c) : evalAtVectors f v (.C c) = f c := by simp [evalAtVectors]
@[simp] theorem evl_apply_X (f : Λ →+* R) (v : β → N → R) (j) : evalAtVectors f v (.X j) = v j.1 j.2 := by simp [evalAtVectors]

structure Gen (E : Y → α → N → k) (V : Y → β → N → k) (d : κ → Λ) (tw : Λ →+* 𝔽) (x : β → N → 𝔽) : Prop where
  zero : ∀ y a b, V y b ⬝ᵥ E y a = 0
  up : ∀ Φ, (∀ y (v : β → N → k), (∀ a b, v b ⬝ᵥ E y a = 0) → evalAtVectors (φ y) v Φ = 0) → evalAtVectors tw x Φ = 0
  down : ∀ y Φ, evalAtVectors tw x Φ = 0 → evalAtVectors (φ y) (V y) Φ = 0
  cover : ∀ y, ∃ c, φ y (d c) ≠ 0
  hartogs : Hartogs tw d

def IsCombinationOffZero (d : Λ) (Z : Y → ι → k) (f : Y → k) : Prop := ∃ M : ι → Λ, ∀ y, φ y d ≠ 0 → f y = ∑ l, φ y (M l) * Z y l

def Rel (d : Λ) (b t r : N → Λ) (E : Y → α → N → k) (V : Y → β → N → k) (c : Y → k) (C : k) : Prop :=
  ∀ I : α → N, ∃ (T : Type) (_ : Fintype T) (F : T → Λ) (h : T → β → N → Λ), ∀ y, φ y d ≠ 0 → (∀ s j, φ y ∘ r ⬝ᵥ φ y ∘ h s j = 0) ∧
    c y * (Matrix.of fun j l => φ y (b ⬝ᵥ t) * E y j (I l) - E y j ⬝ᵥ φ y ∘ t * φ y (b (I l))).det = C * ∑ s, φ y (F s) * pl (V y) fun j => φ y ∘ h s j

variable {φ} {d : κ → Λ} {tw : Λ →+* 𝔽}

theorem IsCombinationOffZero.trans {T : Type} [Fintype T] {d} {Z : Y → ι → k} {f} (g : Y → T → k) (a : IsCombinationOffZero φ d g f) (b : ∀ s, IsCombinationOffZero φ d Z (g · s)) : IsCombinationOffZero φ d Z f := by
  choose F a using a
  choose M b using b
  refine ⟨fun l => ∑ s, F s * M s l, fun y n => ?_⟩
  dsimp only at b
  simp only [a y n, b _ y n, map_sum, map_mul, mul_sum, sum_mul, mul_assoc]; exact sum_comm

open Wt0 in
theorem Gen.eigen {E : Y → α → N → k} {V} {x : β → N → 𝔽} (g : Gen φ E V d tw x) (P : ι → _) {Z : Y → ι → k} {δ : Y → k} (n : ℕ)
    (rel : ∀ c i, IsCombinationOffZero φ (d c) Z fun y => φ y (d c) ^ n * δ y * Z y i)
    (prop : ∀ y (v : β → N → k), (∀ a b, v b ⬝ᵥ E y a = 0) → ∃ c, ∀ i, evalAtVectors (φ y) v (P i) = c * Z y i) (ne : ∀ y, ∃ i, evalAtVectors (φ y) (V y) (P i) ≠ 0) :
    IsIntegralFunction φ δ := by
  obtain h | ⟨⟨y₀⟩⟩ := isEmpty_or_nonempty Y
  · exact ⟨1, Polynomial.monic_one, h.elim⟩
  choose M rel using rel
  let q (c i) := .C (d c) ^ (n + 1) * P i
  let u (c i) := .C (d c) * ∑ l, .C (M c i l) * P l
  have key (y) (v : β → N → k) (h : ∀ a b, v b ⬝ᵥ E y a = 0) (c i) : evalAtVectors (φ y) v (u c i) = δ y * evalAtVectors (φ y) v (q c i) := by
    obtain ⟨a, ha⟩ := prop y v h
    simp only [q, u, map_mul, map_sum, map_pow, evl_apply_C, ha, mul_left_comm _ a, ← mul_sum]
    by_cases z : φ y (d c) = 0
    · simp [z]
    · rw [← rel c i y z]; ring
  have q0 (y) : ∃ c i, evalAtVectors (φ y) (V y) (q c i) ≠ 0 := (g.cover y).imp fun c h => (ne y).imp fun i k => by simp [q, h, k]
  obtain ⟨r, hr⟩ : ∃ r, ∀ c i, evalAtVectors tw x (u c i) = r * evalAtVectors tw x (q c i) := by
    obtain ⟨a, j, h⟩ := q0 y₀
    refine ⟨evalAtVectors tw x (u a j) / evalAtVectors tw x (q a j), fun c i => ?_⟩
    clear_value u q
    rw [div_mul_eq_mul_div, eq_div_iff (mt (g.down y₀ _) h), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    exact g.up _ fun y v h => by simp only [map_sub, map_mul, key y v h]; ring
  obtain ⟨μ, m, hμ⟩ := g.hartogs (n + 1) r fun c => by
    let _ := tw.toAlgebra
    obtain ⟨j, h⟩ := ne y₀
    refine isIntegral_of_smul_mem_submodule (R := Λ) (.span Λ (.range fun i => evalAtVectors tw x (P i)))
      (fun e => h (g.down _ _ (Submodule.span_eq_bot.1 e _ ⟨j, rfl⟩))) (Submodule.fg_span (Set.finite_range _)) _
      ((Submodule.span_le (p := .comap (LinearMap.mulLeft Λ (tw (d c) ^ (n + 1) * r)) (.span Λ (.range fun i => evalAtVectors tw x (P i))))).2 (Set.range_subset_iff.2 fun i =>
        (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun l => d c * M c i l, ?_⟩))
    simpa [q, u, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_sum, mul_assoc, mul_left_comm r] using hr c i
  refine ⟨μ, m, fun y => ?_⟩
  obtain ⟨c, i, h⟩ := q0 y
  have cc {R : Type} [CommRing R] (f : Λ →+* R) (v : β → N → R) : (evalAtVectors f v).comp MvPolynomial.C = f := RingHom.ext (evl_apply_C f v)
  have := g.down y (hm MvPolynomial.C μ (u c i) (q c i)) (by rw [map_homogenization, hr, hm_eq, cc, hμ, mul_zero])
  rwa [map_homogenization, key y _ (g.zero y), hm_eq, cc, mul_eq_zero_iff_left (pow_ne_zero _ h)] at this

variable {b r : N → Λ} {E : Y → α → N → k} {V : Y → β → N → k} {γ ρ : Y → k} {e : Option α ⊕ Option β ≃ N} [CharZero k] {t w : κ → N → Λ} {n : ℕ} {C : k}
  (hd : ∀ y c, φ y (d c) = φ y (b ⬝ᵥ t c) * φ y (r ⬝ᵥ w c))
include hd

theorem step (rel : ∀ c, Rel φ (d c) b (t c) r E V (fun y => φ y (d c) ^ n * γ y) C)
    (st : ∀ y H, wd e (Option.elim' (φ y ∘ b) (E y)) H = ρ y * pl (Option.elim' (φ y ∘ r) (V y)) H) :
    ∃ C ≠ 0, ∃ n : ℕ, ∀ c i, IsCombinationOffZero φ (d c) (fun y i => wd e (Option.elim' (φ y ∘ b) (E y)) (std i))
      fun y => φ y (d c) ^ n * (C * (γ y * ρ y)) * wd e (Option.elim' (φ y ∘ b) (E y)) (std i) := by
  obtain ⟨D, D0, o, ho⟩ : ∃ D ≠ 0, ∃ o : ℕ, o = D * C := by
    by_cases h : C = 0
    exacts [⟨1, one_ne_zero, 0, by simp [h]⟩, ⟨_, inv_ne_zero h, 1, by simp [h]⟩]
  refine ⟨(Fintype.card α)! * D, by simp [D0, Nat.factorial_ne_zero], n + Fintype.card α + 1, fun c i => .trans (fun y (I : α → N) => D * ρ y * φ y (r ⬝ᵥ w c) *
    (φ y (d c) ^ n * γ y * (Matrix.of fun j l => φ y (b ⬝ᵥ t c) * E y j (I l) - E y j ⬝ᵥ φ y ∘ t c * φ y (b (I l))).det))
    ⟨fun I => b ⬝ᵥ t c * (r ⬝ᵥ w c) ^ Fintype.card α * wd e (Option.elim' b (std I)) (std i), fun y _ => ?_⟩ fun I => ?_⟩
  · refine .trans ?_ ((congrArg (φ y (d c) ^ (n + 1) * φ y (r ⬝ᵥ w c) ^ Fintype.card α * D * γ y * ρ y * ·)
      (wd_laplace e (φ y ∘ b) (E y) (std i) (φ y (b ⬝ᵥ t c)) fun j => E y j ⬝ᵥ φ y ∘ t c)).trans ((mul_sum ..).trans (sum_congr rfl fun I _ => ?_)))
    · simp only [hd]; ring
    have : (fun a n => φ y (Option.elim' b (std I) a n)) = Option.elim' (φ y ∘ b) (std I) := by ext (_ | a) n; exacts [rfl, map_std ..]
    simp only [map_mul, map_pow, map_wd, this, map_std, hd, comp_apply]; ring
  obtain ⟨T, _, F, h, H⟩ := rel c I
  refine .trans (fun y s => wd e (Option.elim' (φ y ∘ b) (E y)) fun a => φ y ∘ Option.elim' (w c) (h s) a) ⟨fun s => o * F s, fun y z => ?_⟩
    fun s => ⟨fun I => ∏ a, Option.elim' (w c) (h s) a (I a), fun y _ => by simp only [map_prod]; exact wd_expand ..⟩
  dsimp only at H ⊢
  rw [(H y z).2, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [show (fun a => φ y ∘ Option.elim' (w c) (h s) a) = Option.elim' (φ y ∘ w c) fun j => φ y ∘ h s j by ext (_ | _) <;> rfl,
    st, pl_option_elim_eq_mul_dotProduct _ _ ((H y z).1 s), map_mul, map_natCast, ho, RingHom.map_dotProduct]
  ring

variable {x : Option β → N → 𝔽} (g : Gen φ (fun y => Option.elim' (φ y ∘ b) (E y)) (fun y => Option.elim' (φ y ∘ r) (V y)) d tw x)
  (st : ∀ y, Star e (Option.elim' (φ y ∘ b) (E y)) (Option.elim' (φ y ∘ r) (V y)) (ρ y))
include g st

theorem exists_isIntegralFunction_mul (rel : ∀ c, Rel φ (d c) b (t c) r E V (fun y => φ y (d c) ^ n * γ y) C) : ∃ C ≠ 0, IsIntegralFunction φ fun y => C * (γ y * ρ y) := by
  obtain ⟨C, C0, n, H⟩ := step hd rel fun y => (st y).left
  refine ⟨C, C0, g.eigen (fun i => pl (fun a n => .X ⟨a, n⟩) (std i)) n H (fun y v z => ?_) fun y => ?_⟩ <;> simp only [map_pl_family, evl_apply_X, map_std]
  · obtain ⟨G, h⟩ := (st y).exR
    rw [(st y).right] at h
    exact ⟨wd e G v / pl (Option.elim' (φ y ∘ b) (E y)) G, fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (right_ne_zero_of_mul h), mul_comm, ← wd_mul e _ _ z, mul_comm]⟩
  · exact (exists_std (st y).exL.choose_spec).imp fun i h => right_ne_zero_of_mul ((st y).left _ ▸ h)

theorem exists_isIntegralFunction_mul_inv (rel : ∀ c, Rel φ (d c) r (w c) b V E (fun y => φ y (d c) ^ n * (γ y)⁻¹) C) : ∃ C ≠ 0, IsIntegralFunction φ fun y => C * (γ y * ρ y)⁻¹ := by
  obtain ⟨C, C0, n, H⟩ := step (fun y c => (hd y c).trans (mul_comm ..)) rel fun y G => (wd_swap e _ _).trans ((st y).right G)
  simp only [wd_swap, ← mul_inv] at H
  refine ⟨C, C0, g.eigen (fun i => wd e (std i) fun a n => .X ⟨a, n⟩) n H (fun y v z => ?_) fun y => ?_⟩ <;> simp only [map_wd, evl_apply_X, map_std]
  · obtain ⟨G, h⟩ := (st y).exL
    exact ⟨pl v G * ρ y / wd e (Option.elim' (φ y ∘ b) (E y)) G, fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff h, mul_comm, wd_mul e _ _ z, (st y).right, mul_assoc, mul_inv_cancel_left₀ (st y).ne, mul_comm]⟩
  · simpa only [wd_swap] using exists_std ((wd_swap e _ _).trans_ne (st y).exR.choose_spec)

end ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
