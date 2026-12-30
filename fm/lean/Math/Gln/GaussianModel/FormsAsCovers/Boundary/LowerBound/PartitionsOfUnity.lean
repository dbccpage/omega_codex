import Gln.GaussianModel.AllRanks.Chain.Measures

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 MeasureTheory Function
variable {n : ℕ} {f g σ w : 𝔸 → ℝ} {x y : 𝔸}

def null : AddSubgroup 𝔸 := (⊥ : AddSubgroup ℝ).prod (multiples 2)

theorem mem_null : x ∈ null ↔ x.1 = 0 ∧ x.2 ∈ multiples 2 := .rfl

theorem int_of_even {y : 𝔸f} (h : y ∈ multiples 2) : y ∈ Zhat := mem_Zhat_of_multiples (N := 2) h

theorem int_of_null (h : x ∈ null) : x.2 ∈ Zhat := int_of_even h.2

structure Level (f : 𝔸 → ℝ) : Prop where
  continuous : Continuous f
  int {x : 𝔸} : x.2 ∉ Zhat → f x = 0
  congr {x y : 𝔸} : x - y ∈ null → f x = f y

structure Nice (f : 𝔸 → ℝ) : Prop extends Level f where
  bounded : ∃ R, ∀ x : 𝔸, R ≤ |x.1| → f x = 0

structure Step (σ : 𝔸 → ℝ) : Prop extends Level σ where
  ends : ∃ R, ∀ x : 𝔸, x.2 ∈ Zhat → (x.1 ≤ -R → σ x = 0) ∧ (R ≤ x.1 → σ x = 1)

def Tile (f : 𝔸 → ℝ) : Prop := ∃ σ, Step σ ∧ f = fun x => σ (1 + x) - σ x

theorem Level.shift (h : Level f) (m : y.2 ∈ Zhat) : Level fun x => f (y + x) :=
  ⟨h.1.comp (by fun_prop), fun a => h.int fun b => a ((add_mem_cancel_left m).1 b), fun a => h.congr (by simpa)⟩

theorem Level.sub (h : Level f) (k : Level g) : Level fun x => f x - g x :=
  ⟨h.1.sub k.1, fun a => by simp [h.int a, k.int a], fun a => by rw [h.congr a, k.congr a]⟩

theorem Nice.shift (h : Nice f) (m : y.2 ∈ Zhat) : Nice fun x => f (y + x) :=
  ⟨h.1.shift m, h.2.elim fun R a => ⟨R + |y.1|, fun x l => a _ (by simp only [Prod.fst_add]; grind)⟩⟩

theorem Nice.mul (h : Nice f) (c : Continuous w) (e : ∀ {x y}, x - y ∈ null → w x = w y) : Nice fun x => w x * f x :=
  ⟨⟨c.mul h.1.1, fun a => by simp [h.int a], fun a => by rw [h.congr a, e a]⟩, h.2.imp fun R a x l => by simp [a x l]⟩

theorem Nice.compact (h : Nice f) : HasCompactSupport f := h.2.elim fun R a =>
  .intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_Zhat) fun x m => by
    by_cases i : x.2 ∈ Zhat
    · exact a x (not_le.1 fun l => m ⟨abs_le.1 l, i⟩).le
    · exact h.int i

theorem Step.shift (h : Step σ) (m : y.2 ∈ Zhat) : Step fun x => σ (y + x) :=
  ⟨h.1.shift m, h.2.elim fun R a => ⟨R + |y.1|, fun x i => by have := a (y + x) (add_mem m i); simp only [Prod.fst_add] at this; grind⟩⟩

theorem Step.sub (h : Step f) (k : Step g) : Nice fun x => f x - g x := by
  obtain ⟨R, a⟩ := h.2
  obtain ⟨S, b⟩ := k.2
  refine ⟨h.1.sub k.1, max R S, fun x l => ?_⟩
  by_cases i : x.2 ∈ Zhat
  · have := a x i; have := b x i; grind
  · simp [h.int i, k.int i]

theorem Tile.nice : Tile f → Nice f | ⟨_, h, e⟩ => e ▸ (h.shift (y := 1) (one_mem _)).sub h

theorem Tile.shift : Tile f → y.2 ∈ Zhat → Tile fun x => f (y + x)
  | ⟨_, h, e⟩, m => ⟨_, h.shift m, by simp [e, add_left_comm]⟩

def Integral (x : Fin n → 𝔸) : Prop := ∀ i, (x i).2 ∈ Zhat

theorem integral_iff {x : Fin n → 𝔸} : Integral x ↔ finite x ∈ lattice (Fin n) 1 := mem_lattice_one.symm

structure IsVec (i : Fin n) (t : Fin n → 𝔸) : Prop where
  int : Integral t
  one : t i - 1 ∈ null
  zero : ∀ j > i, t j ∈ null

variable {μ : Measure (Fin n → 𝔸)} [IsFiniteMeasureOnCompacts μ] {F G : Fin n → 𝔸 → ℝ} {k : ℕ} {i : Fin n} {s : Fin n → 𝔸}

variable (μ) in
def total (F : Fin n → 𝔸 → ℝ) : ℝ := ∫ x, ∏ i, F i (x i) ∂μ

theorem integrable_prod (h : ∀ i, Nice (F i)) : Integrable (fun x : Fin n → 𝔸 => ∏ i, F i (x i)) μ :=
  (continuous_finsetProd _ fun i _ => (h i).1.1.comp (continuous_apply i)).integrable_of_hasCompactSupport <|
    .intro (isCompact_univ_pi fun i => (h i).compact) fun x m => by
      obtain ⟨i, m⟩ := not_forall.1 (mt Set.mem_univ_pi.2 m)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport (f := F i) m)

theorem nice_update (h : ∀ i, Nice (F i)) (a : Nice f) (j) : Nice (update F i f j) := by
  by_cases e : j = i <;> simp [e, h, a]

theorem prod_update (x : Fin n → 𝔸) : ∏ j, update F i f j (x j) = f (x i) * ∏ j ∈ {i}ᶜ, F j (x j) := by
  rw [Fintype.prod_eq_mul_prod_compl i, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j m => by rw [update_of_ne (by simpa using m)])

theorem total_sub (h : ∀ i, Nice (F i)) (a : Nice f) (b : Nice g) :
    total μ (update F i fun x => f x - g x) = total μ (update F i f) - total μ (update F i g) := by
  rw [total, total, total, ← integral_sub (integrable_prod (nice_update h a)) (integrable_prod (nice_update h b))]
  simp only [prod_update, sub_mul]

structure Tiled (k : ℕ) (F : Fin n → 𝔸 → ℝ) : Prop where
  nice (i : Fin n) : Nice (F i)
  tile {i : Fin n} : i < k → Tile (F i)

variable (μ) in
def BlindIndependentOfFirstFactors (k : ℕ) : Prop := ∀ ⦃F G⦄, Tiled k F → Tiled k G → (∀ i : Fin n, k ≤ i → F i = G i) → total μ F = total μ G

theorem Tiled.update (h : Tiled i F) (a : Nice f) : Tiled i (update F i f) :=
  ⟨nice_update h.1 a, fun l => by rw [update_of_ne (Fin.ne_of_lt l)]; exact h.2 l⟩

theorem Tiled.mono {l} (h : Tiled k F) (le : l ≤ k) : Tiled l F := ⟨h.1, fun a => h.2 (a.trans_le le)⟩

theorem Tiled.shift (h : Tiled k F) (m : Integral s) : Tiled k fun i x => F i (s i + x) :=
  ⟨fun i => (h.1 i).shift (m i), fun l => (h.2 l).shift (m _)⟩

namespace BlindIndependentOfFirstFactors
variable (b : BlindIndependentOfFirstFactors μ i) (h : Tiled i F) (e : μ.map (s + ·) = μ)
include b h e

omit [IsFiniteMeasureOnCompacts μ] in
theorem shift (m : Integral s) (z : ∀ j > i, s j ∈ null) (a : Nice f) : total μ (update F i fun x => f (s i + x)) = total μ (update F i f) := by
  refine (b (h.update (a.shift (m i))) ((h.update a).shift m) fun j l => ?_).trans
    (MeasurePreserving.integral_comp ⟨by fun_prop, e⟩ (measurableEmbedding_addLeft s) fun x => ∏ j, update F i f j (x j))
  obtain rfl | l := (Fin.le_def.2 l).eq_or_lt
  · simp
  · simp only [update_of_ne l.ne']; exact funext fun x => .symm ((h.1 j).congr (by simpa using z j l))

theorem twisted (v : IsVec i s) (c : Continuous w) (l : ∀ {x y}, x - y ∈ null → w x = w y) (p : ∀ x, w (1 + x) = w x) (hf : Tile f) (hg : Tile g) :
    total μ (update F i fun x => w x * f x) = total μ (update F i fun x => w x * g x) := by
  rw [← sub_eq_zero, ← total_sub h.1 (hf.nice.mul c l) (hg.nice.mul c l)]
  obtain ⟨σ, hσ, rfl⟩ := hf
  obtain ⟨τ, hτ, rfl⟩ := hg
  have K := (hσ.sub hτ).mul c l
  rw [← sub_eq_zero.2 (b.shift h e v.int v.zero K), ← total_sub h.1 (K.shift (v.int i)) K]
  congr 2 with x
  rw [K.congr (x := s i + x) (y := 1 + x) (by simpa using v.one), p]; ring

end BlindIndependentOfFirstFactors

theorem blindIndependentOfFirstFactors_of_invariant (h : ∀ i : Fin n, i < k → ∃ t, IsVec i t ∧ μ.map (t + ·) = μ) : BlindIndependentOfFirstFactors μ k := by
  induction k with
  | zero => exact fun F G _ _ e => congrArg _ (funext fun i => e i (by simp))
  | succ k ih =>
    have b := ih fun i l => h i (by omega)
    intro F G p q e
    have p' := p.mono k.le_succ
    obtain l | l := le_or_gt n k
    · exact b p' (q.mono k.le_succ) fun i _ => by omega
    obtain ⟨t, v, m⟩ := h ⟨k, l⟩ (by simp)
    have := BlindIndependentOfFirstFactors.twisted (i := ⟨k, l⟩) (w := fun _ => 1) b p' m v continuous_const (fun _ => rfl) (fun _ => rfl)
      (p.2 (i := ⟨k, l⟩) (by simp)) (q.2 (i := ⟨k, l⟩) (by simp))
    simp only [one_mul, update_eq_self] at this
    refine this.trans (b (p'.update (i := ⟨k, l⟩) (q.1 _)) (q.mono k.le_succ) fun i a => ?_)
    obtain rfl | ne := eq_or_ne i ⟨k, l⟩
    · simp
    · rw [update_of_ne ne, e i (by grind)]

def char (x : 𝔸) : ℂ := psi ((2⁻¹ : ℚ) • x)

theorem char_add (x y) : char (x + y) = char x * char y := by simp only [char, smul_add, coe_psi_add]

@[fun_prop] theorem continuous_char : Continuous char := continuous_coe_psi.comp (continuous_const_smul _)

theorem char_int (m : ℤ) : char m = 1 := by
  rw [char, ← map_intCast (algebraMap ℚ 𝔸), Algebra.smul_def, ← map_mul, psi_algebraMap]; rfl

theorem char_eq_one (h : x.2 ∈ Zhat) : char x = 1 ↔ ∃ m : ℤ, x - m ∈ null := by
  have key (m : ℤ) (e : (x - m).2 ∈ multiples 2) : char x = 1 ↔ ∃ k : ℤ, k = 2⁻¹ * (x - m).1 := by
    have i : ((2⁻¹ : ℚ) • (x - m)).2 ∈ Zhat := (mem_multiples_iff two_ne_zero).1 e
    rw [show char x = char (x - m) * char m by rw [← char_add, sub_add_cancel], char_int, mul_one, char, psi_of_mem i, Circle.coe_eq_one, fourierChar_eq_one]
    simp [Rat.smul_def]
  refine ⟨fun e => ?_, fun ⟨m, e⟩ => (key m e.2).2 ⟨0, by rw [(mem_null.1 e).1]; simp⟩⟩
  obtain ⟨m, a⟩ := exists_int_sub_mem (mem_multiples_one.2 h) two_ne_zero
  replace a : (x - m).2 ∈ multiples 2 := by simpa using a
  obtain ⟨k, e⟩ := (key m a).1 e
  refine ⟨m + 2 * k, mem_null.2 ⟨by simp [e], ?_⟩⟩
  simpa [sub_sub, map_ofNat] using sub_mem a (algebraMap_mem_multiples.2 ⟨k, rfl⟩)

theorem char_congr (h : x - y ∈ null) : char x = char y := by
  rw [← sub_add_cancel x y, char_add, (char_eq_one (int_of_null h)).2 ⟨0, by simpa⟩, one_mul]

theorem BlindIndependentOfFirstFactors.dead {t} (b : BlindIndependentOfFirstFactors μ i) (h : Tiled i F) (v : IsVec i t) (et : μ.map (t + ·) = μ) (e : μ.map (s + ·) = μ) (m : Integral s)
    (z : ∀ j > i, s j ∈ null) (ne : char (s i) ≠ 1) (hf : Tile f) : total μ (update F i fun x => (char x).re * f x) = 0 := by
  have c (ζ : ℂ) : Continuous fun x => (ζ * char x).re := by fun_prop
  have l (ζ : ℂ) {x y} (h : x - y ∈ null) : (ζ * char x).re = (ζ * char y).re := by rw [char_congr h]
  have nice (ζ) := hf.nice.mul (c ζ) (l ζ)
  obtain ⟨ζ, eζ⟩ : ∃ ζ, ζ * (char (s i) - 1) = 1 := ⟨_, inv_mul_cancel₀ (sub_ne_zero.2 ne)⟩
  have p := b.shift h e m z (nice ζ)
  simp only [char_add, ← mul_assoc] at p
  rw [b.twisted h et v (c _) (l _) (fun x => by rw [char_add, ← Int.cast_one, char_int, one_mul]) (hf.shift (m i)) hf] at p
  rw [← sub_eq_zero.2 p, ← total_sub h.1 (nice _) (nice _)]
  congr 2 with x
  rw [← sub_mul, ← Complex.sub_re]; congr 2; linear_combination -char x * eζ

end FormsAsCovers.Boundary.Lower
