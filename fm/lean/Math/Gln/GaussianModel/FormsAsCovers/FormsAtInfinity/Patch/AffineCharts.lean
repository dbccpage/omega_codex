import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.FlatFunctionMeanZero
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.VanishingHessians
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit hiding Tame
open FormsAsCovers.Graph Set Filter Topology Fn
open Complex (I normSq)
open scoped ContDiff ComplexConjugate

variable {d k : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] {A : units P} {S S' : Set P} {φ ψ : P → ℝ} {B : Subalgebra ℝ (Fn A)}

def AgreeingOnSubalgebra (B : Subalgebra ℝ (Fn A)) (S : Set P) : Subalgebra ℝ (P → ℝ) where
  carrier := {φ | ∃ f ∈ B, ∀ p ∈ S, f p = φ p}
  mul_mem' := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, mul_mem a b, fun p m => by simp [e p m, e' p m]⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, add_mem a b, fun p m => by simp [e p m, e' p m]⟩
  algebraMap_mem' c := ⟨_, B.algebraMap_mem c, fun _ _ => rfl⟩

theorem on_congr : φ ∈ AgreeingOnSubalgebra B S → S' ⊆ S → (∀ p ∈ S', φ p = ψ p) → ψ ∈ AgreeingOnSubalgebra B S'
  | ⟨f, m, e⟩, l, e' => ⟨f, m, fun p h => (e p (l h)).trans (e' p h)⟩

def OnC (B : Subalgebra ℝ (Fn A)) (S : Set P) : Subalgebra ℂ (P → ℂ) where
  carrier := {φ | (fun p => (φ p).re) ∈ AgreeingOnSubalgebra B S ∧ (fun p => (φ p).im) ∈ AgreeingOnSubalgebra B S}
  mul_mem' a b := ⟨sub_mem (mul_mem a.1 b.1) (mul_mem a.2 b.2), add_mem (mul_mem a.1 b.2) (mul_mem a.2 b.1)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
  algebraMap_mem' c := ⟨(AgreeingOnSubalgebra B S).algebraMap_mem c.re, (AgreeingOnSubalgebra B S).algebraMap_mem c.im⟩

theorem onC_congr {φ ψ : P → ℂ} (h : φ ∈ OnC B S) (l : S' ⊆ S) (e : ∀ p ∈ S', φ p = ψ p) : ψ ∈ OnC B S' :=
  ⟨on_congr h.1 l fun p m => by rw [e p m], on_congr h.2 l fun p m => by rw [e p m]⟩

theorem onC_ofReal (h : φ ∈ AgreeingOnSubalgebra B S) : (fun p => (φ p : ℂ)) ∈ OnC B S := ⟨h, zero_mem _⟩

theorem on_normSq {φ : P → ℂ} (h : φ ∈ OnC B S) : (fun p => normSq (φ p)) ∈ AgreeingOnSubalgebra B S := add_mem (mul_mem h.1 h.1) (mul_mem h.2 h.2)

def matrices (x : Point k) : (Fin k → Fin k → ℂ) × (Fin k → Fin k → ℂ) := (x.1, fun i j => x.2.1 i * x.2.2 j)

def offset (x : Point k) : ℝ := dist (matrices x) (fun i j => if i = j then 1 else 0, 0)

variable (A k) in
structure Sheet where
  S : Set P
  pt : P → Point k
  pos {p} : p ∈ S → 0 < fib A p
  tame {p} : p ∈ S → Tame (pt p)
  label {p} : p ∈ S → 2⁻¹ ≤ ‖detAt (pt p)‖
  smooth (h) : ContDiff ℝ 2 h → (fun p => h (coords (pt p))) ∈ AgreeingOnSubalgebra (⊤ : Subalgebra ℝ (Fn A)) S
  atom (j) : ∃ E, IsDivisor E ∧ ∀ p ∈ S, E p = fib A p * logAtom (probe k j) (pt p)
  flat : ∃ H, IsConvex H ∧ ∀ (x : Point k) h, x.2.1 ≠ 0 → x.2.2 ≠ 0 → IsUnitScalingInvariant h → FlatAt x h → ∀ ε > 0, ∃ N ∈ 𝓝 x,
    ∃ (J : Type) (_ : Fintype J) (χ : J → Fn A), (∀ p ∈ S, ∃ i, 1 ≤ χ i p) ∧
      ∀ i, ∃ v, IsConvex v ∧ ∀ p ∈ S, pt p ∈ saturate N → 0 < χ i p → v p = ε * H p + fib A p * h (pt p)
  δ : ℝ
  δ_pos : 0 < δ
  cut : ∃ χ : Fn A, ∀ p, (0 < χ p → p ∈ S) ∧ (p ∈ S → offset (pt p) ≤ δ → 1 ≤ χ p)

variable [DiscreteTopology P]

local notation "𝒪" => (⊤ : Subalgebra ℝ (Fn A))

theorem on_comp (h : φ ∈ AgreeingOnSubalgebra 𝒪 S) {c : ℝ} (pc : 0 < c) (l : ∀ p ∈ S, c ≤ φ p) {F : ℝ → ℝ} (s : ∀ t > 0, ContDiffAt ℝ ∞ F t) :
    (fun p => F (φ p)) ∈ AgreeingOnSubalgebra 𝒪 S := by
  obtain ⟨f, -, e⟩ := h
  have pos (t : ℝ) : 0 < t ^ 2 + expNegInvGlue (c - t) := by
    obtain rfl | ne := eq_or_ne t 0
    · simpa using expNegInvGlue.pos_of_pos pc
    · exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)
  refine ⟨f.comp (F := F ∘ fun t => √(t ^ 2 + expNegInvGlue (c - t))) (contDiff_iff_contDiffAt.2 fun t =>
    (s _ (Real.sqrt_pos.2 (pos t))).comp t (.sqrt (by fun_prop) (pos t).ne')), trivial, fun p m => ?_⟩
  simp [e p m, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (l p m)), pc.le.trans (l p m)]

theorem on_exp {D : P → ℝ} (h : IsDivisor D) (e : ∀ p ∈ S, 0 < fib A p ∧ φ p ≤ 0 ∧ D p = fib A p * φ p) :
    (fun p => Real.exp (φ p)) ∈ AgreeingOnSubalgebra 𝒪 S := by
  obtain ⟨H, dom⟩ := h.min .zero
  let t (p) := min (D p) 0 / fib A p
  have z := fib_nonneg A
  have neg (p) : t p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right ..) (z p)
  refine ⟨.mk (fun p => Real.exp (t p)) ⟨1, by simpa⟩ ⟨_, IsOperation.dominates (M := 1) (u := ![fun p => min (D p) 0, fib A])
    (H := ![H, fib A]) (fun p => ?_) zero_le_one (Fin.forall_fin_two.2 ⟨dom, (convex_fib A).dominates⟩)⟩, trivial, fun p m => ?_⟩
  · obtain l | l := (z p).eq_or_lt
    · exact ⟨0, by simp, by simp [← l], fun q => by simpa using mul_nonneg (z q) (Real.exp_nonneg _)⟩
    refine ⟨![Real.exp (t p), Real.exp (t p) * (1 - t p)], Fin.forall_fin_two.2 ⟨by simp [neg], ?_⟩, by simp [t]; field_simp; ring, fun q => ?_⟩
    · change |Real.exp (t p) * (1 - t p)| ≤ 1
      grw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by linarith [neg p])), Real.one_sub_le_exp_neg, ← Real.exp_add]; simp
    obtain l | l := (z q).eq_or_lt
    · simpa [← l] using mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (min_le_right ..)
    have : Real.exp (t p) * (t q - t p + 1) ≤ Real.exp (t q) := by grw [Real.add_one_le_exp, ← Real.exp_add, add_sub_cancel]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this l.le)
    generalize t p = a
    simp [t]; field_simp; ring
  · obtain ⟨a, b, c⟩ := e p m
    change Real.exp (t p) = _
    simp [t, c, mul_nonpos_of_nonneg_of_nonpos a.le b, a.ne']

theorem exists_affine {v : P → Vec k} {w : P → ℝ} (h : ∀ i j, (fun p => w p * (v p i * conj (v p j))) ∈ OnC 𝒪 S) {c : ℝ} (pc : 0 < c)
    (l : ∀ p ∈ S, 1 ≤ c * (w p * ‖v p‖ ^ 2)) (o : Fin k) : ∃ χ : Fn A, (∀ p ∈ S, ‖v p‖ ≤ 2 * ‖v p o‖ → 1 ≤ χ p) ∧
      (∀ p ∈ {p ∈ S | 0 < χ p}, (8 * c)⁻¹ ≤ w p * ‖v p o‖ ^ 2 ∧ v p o ≠ 0) ∧ ∀ i, (fun p => v p i / v p o) ∈ OnC 𝒪 {p ∈ S | 0 < χ p} := by
  have m : (fun p => w p * ‖v p o‖ ^ 2) ∈ AgreeingOnSubalgebra 𝒪 S := on_congr (h o o).1 le_rfl fun p _ => by simp [Complex.mul_conj, Complex.sq_norm]
  obtain ⟨f, -, e⟩ := id m
  have big : ∀ p ∈ {p ∈ S | 0 < ((8 * c) • f - 1) p}, (8 * c)⁻¹ ≤ w p * ‖v p o‖ ^ 2 := fun p ⟨m, l⟩ =>
    (inv_le_iff_one_le_mul₀' (by positivity)).2 (le_of_lt (by simpa [e p m] using l))
  have ne (p m) := (lt_of_lt_of_le (by positivity) (big p m) : 0 < w p * ‖v p o‖ ^ 2).ne'
  refine ⟨(8 * c) • f - 1, fun p m le => ?_, fun p m => ⟨big p m, by simpa using right_ne_zero_of_mul (ne p m)⟩, fun i =>
    onC_congr (mul_mem (onC_congr (h i o) (sep_subset ..) fun _ _ => rfl) (onC_ofReal (on_comp (on_congr m (sep_subset ..) fun _ _ => rfl)
      (by positivity) big (F := (·⁻¹)) fun t p => contDiffAt_inv _ p.ne'))) le_rfl fun p m => ?_⟩
  · have l := l p m
    have := pos_of_mul_pos_left (pos_of_mul_pos_right (one_pos.trans_le l) pc.le) (sq_nonneg _)
    grw [le] at l
    simp [e p m]; linarith
  · obtain ⟨a, b⟩ : (w p : ℂ) ≠ 0 ∧ conj (v p o) ≠ 0 := by simpa using ne p m
    simp only [Pi.mul_apply, Complex.sq_norm, Complex.ofReal_inv, Complex.ofReal_mul, ← Complex.mul_conj]; field_simp

variable (Z : Sheet k A)

namespace Sheet

def u (i j : Fin k) (p : P) : ℂ := (Z.pt p).2.1 i * (Z.pt p).2.2 j

theorem alphaAt_test_vector (x : Point k) (j) : alphaAt x (probe k j) = x.2.2 j.1 + x.2.2 j.2.1 * if j.2.2 then 1 else I := by
  have : atomVec (probe k j) = Pi.single j.1 1 + Pi.single j.2.1 (if j.2.2 then 1 else I) := by
    ext; simp only [atomVec, probe, Pi.add_apply, Pi.single_apply]; split_ifs <;> simp [GaussianInt.toComplex_def']
  simp only [alphaAt, this, dotProduct_add, dotProduct_single, mul_one]

theorem exists_alpha [NeZero k] : ∃ w : P → ℝ, (∀ i j, (fun p => w p * ((Z.pt p).2.2 i * conj ((Z.pt p).2.2 j))) ∈ OnC 𝒪 Z.S) ∧
    ∀ p ∈ Z.S, 1 ≤ 4 * (w p * ‖(Z.pt p).2.2‖ ^ 2) := by
  choose E dE hE using Z.atom
  have val := alphaAt_test_vector (k := k)
  have pos {p} (m : p ∈ Z.S) (j) : 0 < ‖alphaAt (Z.pt p) (probe k j)‖ := norm_pos_iff.2 <| (Z.tame m).alpha_ne _ fun e => by
    have := congrArg Zsqrtd.re (congrFun e j.1)
    simp only [probe, Pi.add_apply, Pi.single_apply] at this
    split_ifs at this <;> simp at this
  choose top best using fun p => Finite.exists_max fun j => ‖alphaAt (Z.pt p) (probe k j)‖
  have key (j) : (fun p => (‖alphaAt (Z.pt p) (probe k (top p))‖ ^ 2)⁻¹ * normSq (alphaAt (Z.pt p) (probe k j))) ∈ AgreeingOnSubalgebra 𝒪 Z.S := by
    have : (fun p => ‖alphaAt (Z.pt p) (probe k j)‖ / ‖alphaAt (Z.pt p) (probe k (top p))‖) ∈ AgreeingOnSubalgebra 𝒪 Z.S := by
      refine on_congr (on_exp (.inf' Finset.univ_nonempty fun i => (dE j).sub (dE i)) fun p m => ⟨Z.pos m, ?_, ?_⟩) le_rfl
        fun p m => Real.exp_log (div_pos (pos m _) (pos m _))
      · exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ (best p j) (norm_nonneg _))
      have l : len (Z.pt p).2.1 ≠ 0 := (Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _) (by
        simpa [funext_iff, sq_pos_iff] using (Z.tame m).p_ne))).ne'
      have e (i) : E j p - E i p = fib A p * Real.log (‖alphaAt (Z.pt p) (probe k j)‖ / ‖alphaAt (Z.pt p) (probe k i)‖) := by
        simp only [hE _ p m, logAtom, Real.log_mul (pos m _).ne' l, Real.log_div (pos m _).ne' (pos m _).ne']; ring
      simp only [e]
      refine (Finset.inf'_le _ (Finset.mem_univ (top p))).antisymm (Finset.le_inf' _ _ fun i _ => ?_)
      have := Z.pos m; have := pos m i; have := pos m j; have := pos m (top p)
      gcongr; exact best p i
    exact on_congr (pow_mem this 2) le_rfl fun p _ => by rw [Pi.pow_apply, ← Complex.sq_norm]; ring
  refine ⟨fun p => (‖alphaAt (Z.pt p) (probe k (top p))‖ ^ 2)⁻¹, fun i j => ?_, fun p m => ?_⟩
  · have (b : Bool) := sub_mem (Subalgebra.smul_mem _ (key (i, j, b)) 2⁻¹) (Subalgebra.smul_mem _ (add_mem (key (i, i, true)) (key (j, j, true))) 8⁻¹)
    refine ⟨on_congr (this true) le_rfl fun p _ => ?_, on_congr (this false) le_rfl fun p _ => ?_⟩ <;>
    · simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
      generalize (‖alphaAt (Z.pt p) (probe k (top p))‖ ^ 2)⁻¹ = w
      simp [val, Complex.normSq_apply]; ring
  · have : ‖alphaAt (Z.pt p) (probe k (top p))‖ ≤ 2 * ‖(Z.pt p).2.2‖ := by
      rw [val, two_mul]; refine norm_add_le_of_le (norm_le_pi_norm ..) ?_; split_ifs <;> simp [norm_le_pi_norm]
    rw [mul_left_comm, one_le_inv_mul₀ (pow_pos (pos m _) 2)]; grw [this]; linarith

structure Affine (i j : Fin k) where
  χ : Fn A
  mem {p} : 0 < χ p → p ∈ Z.S ∧ Z.u i j p ≠ 0
  one {p} : p ∈ Z.S → offset (Z.pt p) ≤ Z.δ → ‖(Z.pt p).2.1‖ ≤ 2 * ‖(Z.pt p).2.1 i‖ → ‖(Z.pt p).2.2‖ ≤ 2 * ‖(Z.pt p).2.2 j‖ → 1 ≤ χ p
  (ga gb ra rb : Fin k → Fin k → Fn A)
  s : Fn A
  g_eq {p} : 0 < χ p → ∀ a b, ga a b p = ((Z.pt p).1 a b).re ∧ gb a b p = ((Z.pt p).1 a b).im
  r_eq {p} : 0 < χ p → ∀ a b, ra a b p = (Z.u a b p / Z.u i j p).re ∧ rb a b p = (Z.u a b p / Z.u i j p).im
  s_eq {p} : 0 < χ p → s p = normSq (Z.u i j p)
  log : ∃ E, IsDivisor E ∧ ∀ p, 0 < χ p → E p = -(fib A p * Real.log (normSq (Z.u i j p)))

instance (i j : Fin k) : Nonempty (Z.Affine i j) := by
  have : NeZero k := ⟨i.pos.ne'⟩
  have sm (h : _ → ℂ) (s : ContDiff ℝ 2 h) : (fun p => h (coords (Z.pt p))) ∈ OnC 𝒪 Z.S :=
    ⟨Z.smooth _ (Complex.reCLM.contDiff.comp s), Z.smooth _ (Complex.imCLM.contDiff.comp s)⟩
  have pl {p} (m : p ∈ Z.S) : 0 < len (Z.pt p).2.1 := Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _) (by
    simpa [funext_iff, sq_pos_iff] using (Z.tame m).p_ne))
  have pk : (0 : ℝ) < k := mod_cast i.pos
  obtain ⟨χ₁, o₁, b₁, r₁⟩ := exists_affine (A := A) (S := Z.S) (v := fun p => (Z.pt p).2.1) (w := fun p => (len (Z.pt p).2.1 ^ 2)⁻¹)
    (fun a b => onC_congr (sm (·.2.1 a b) (by fun_prop)) le_rfl fun p _ => by simp [coords, div_eq_inv_mul]) pk (fun p m => by
      rw [mul_left_comm, one_le_inv_mul₀ (pow_pos (pl m) 2), len, Real.sq_sqrt (by positivity)]
      exact (Finset.sum_le_card_nsmul _ _ _ fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) 2).trans (by simp)) i
  obtain ⟨w, hw, lw⟩ := Z.exists_alpha
  obtain ⟨χ₂, o₂, b₂, r₂⟩ := exists_affine (v := fun p => (Z.pt p).2.2) hw four_pos lw j
  obtain ⟨χ₀, o₀⟩ := Z.cut
  have inf (f g : Fn A) : ∃ h : Fn A, ∀ p, h p = min (f p) (g p) := ⟨f - (f - g).pos, fun p => by simp; grind⟩
  obtain ⟨χ', e'⟩ := inf χ₁ χ₂
  obtain ⟨χ, e⟩ := inf χ₀ χ'
  have s₀ : {p | 0 < χ p} ⊆ Z.S := fun p l => (o₀ p).1 (by simp [e] at l; exact l.1)
  have s₁ : {p | 0 < χ p} ⊆ {p ∈ Z.S | 0 < χ₁ p} := fun p l => ⟨s₀ l, by simp [e, e'] at l; exact l.2.1⟩
  have s₂ : {p | 0 < χ p} ⊆ {p ∈ Z.S | 0 < χ₂ p} := fun p l => ⟨s₀ l, by simp [e, e'] at l; exact l.2.2⟩
  have g (a b : Fin k) := sm (·.1 a b) (by fun_prop)
  have r (a b : Fin k) : (fun p => Z.u a b p / Z.u i j p) ∈ OnC 𝒪 {p | 0 < χ p} :=
    onC_congr (mul_mem (onC_congr (r₁ a) s₁ fun _ _ => rfl) (onC_congr (r₂ b) s₂ fun _ _ => rfl)) le_rfl fun _ _ => div_mul_div_comm ..
  choose ga _ h₁ using fun a b => (g a b).1
  choose gb _ h₂ using fun a b => (g a b).2
  choose ra _ h₃ using fun a b => (r a b).1
  choose rb _ h₄ using fun a b => (r a b).2
  obtain ⟨s, -, hs⟩ := (sm (fun x => x.2.1 i i * x.2.2 j j) (by fun_prop)).1
  obtain ⟨E, dE, hE⟩ := Z.atom (j, j, true)
  obtain ⟨f, -, hf⟩ := on_comp (on_congr (sm (·.2.1 i i) (by fun_prop)).1 (sep_subset ..) fun p _ => by
    simp only [coords, Complex.star_def, Complex.mul_conj']; norm_cast; exact div_eq_inv_mul ..) (by positivity) (fun p m => (b₁ p m).1)
    (F := Real.log) fun t p => Real.contDiffAt_log.2 p.ne'
  refine ⟨χ, fun l => ⟨s₀ l, mul_ne_zero (b₁ _ (s₁ l)).2 (b₂ _ (s₂ l)).2⟩, fun m a b c => ?_, ga, gb, ra, rb, s,
    fun l a b => ⟨h₁ a b _ (s₀ l), h₂ a b _ (s₀ l)⟩, fun l a b => ⟨h₃ a b _ l, h₄ a b _ l⟩, fun l => ?_,
    _, (C (2 * Real.log 2) - f).divisor.sub (dE.const_mul 2), fun p l => ?_⟩
  · simp [e, e', (o₀ _).2 m a, o₁ _ m b, o₂ _ m c]
  · have := pl (s₀ l)
    simp only [hs _ (s₀ l), coords, Complex.star_def, Complex.mul_conj, u, map_mul]; norm_cast; field_simp
  · have := pl (s₀ l)
    have := (b₁ _ (s₁ l)).2
    have := (b₂ _ (s₂ l)).2
    have val : alphaAt (Z.pt p) (probe k (j, j, true)) = (Z.pt p).2.2 j * 2 := by
      simp [alphaAt_test_vector, mul_two]
    simp only [Fn.sub_apply, C_apply, hf p (s₁ l), hE p (s₀ l), logAtom, val, ← Complex.sq_norm, u, norm_mul, Complex.norm_ofNat]
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_inv]
    push_cast; ring

end Sheet

end FormsAsCovers.Infinity.Patch
