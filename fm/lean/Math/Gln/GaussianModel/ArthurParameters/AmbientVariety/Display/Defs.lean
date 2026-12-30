import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Gauge

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound Legs RamanujanBound.Witt Matrix

namespace Legs

variable {𝔖 : Legs} {S : Type} [CommRing S] [Algebra 𝔖.k S]

def Window.back (x : 𝔖.Window S) : Matrix (Fin 𝔖.N) (Fin 𝔖.N) S := (x.U⁻¹.1.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.T * x.V⁻¹.1).map res

def Window.turn (x : 𝔖.Window S) (b : ℕ) : Matrix (Fin 𝔖.N) (Fin 𝔖.N) S → Matrix (Fin 𝔖.N) (Fin 𝔖.N) S :=
  (fun M => M.map (frob (𝔖.ι₀ S) 𝔖.F.f) * x.back)^[b]

def Window.IsBasic (x : 𝔖.Window S) : Prop := ∀ b, ∀ i ∈ 𝔖.T, ∀ j ∈ 𝔖.T, x.turn b x.back i j = 0

def Window.IsNear (m : ℕ) (x : 𝔖.Window S) : Prop :=
  ∃ (G H : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) (P P' : Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.F.O), ϖ (𝔖.ι₀ S) • G.map σ = G * slope x.U.1 x.V.1 ∧
    (∀ i, ∀ j ∈ 𝔖.T, res (G i j) = 0) ∧ G * H = P.map (algebraMap _ _) ∧ P * P' = 𝔖.F.ϖ • 1 ∧ P.det ∣ 𝔖.F.ϖ ^ m

variable (𝔖) in
structure Equations where
  (r c : ℕ)
  card_dir : Fintype.card 𝔖.Dir = r + c
  two_le : 2 ≤ r
  weight : ℕ → ℕ
  weight_pos (j : ℕ) : 0 < weight j
  eqn {S : Type} [CommRing S] [Algebra 𝔖.k S] : 𝔖.Window S → ℕ → S
  eqn_map {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S') (x : 𝔖.Window S) (j : ℕ) :
    eqn (x.map a) j = a (eqn x j)
  eqn_smul {S : Type} [CommRing S] [Algebra 𝔖.k S] (h : 𝔖.Gauge S) (x : 𝔖.Window S) (j : ℕ) :
    eqn (h • x) j - (Gauge.char h).1 ^ weight j * eqn x j ∈ Ideal.span (eqn x '' Set.Iio j)
  exists_ne (x : 𝔖.Window 𝔖.k) : ∃ j ≤ r + c, eqn x j ≠ 0
  exists_turn : ∃ e, ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] (x : 𝔖.Window S), (∀ j < c, eqn x j = 0) →
    ∀ b, ∀ i ∈ 𝔖.T, ∀ j ∈ 𝔖.T, x.turn b x.back i j ^ 𝔖.F.p ^ e = 0

end Legs

structure Setup extends toLegs : Legs, toEquations : Legs.Equations toLegs

namespace Setup

variable {𝔖 : Setup} {S S' S'' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] [CommRing S''] [Algebra 𝔖.k S'']
  (a : S →ₐ[𝔖.k] S') (b : S' →ₐ[𝔖.k] S'')

variable (𝔖) in
abbrev d : ℕ := 𝔖.r + 𝔖.c

variable (𝔖) in
def number : 𝔖.Dir ≃ Fin 𝔖.d := Fintype.equivFinOfCardEq 𝔖.card_dir

variable (𝔖) in
def Short (x : 𝔖.Window S) : Prop := ∀ j < 𝔖.c, 𝔖.eqn x j = 0

theorem eqn_smul_eq (h : 𝔖.Gauge S) {x : 𝔖.Window S} {j : ℕ} (z : ∀ i < j, 𝔖.eqn x i = 0) :
    𝔖.eqn (h • x) j = (Gauge.char h).1 ^ 𝔖.weight j * 𝔖.eqn x j :=
  sub_eq_zero.1 (Ideal.span_le (I := ⊥).2 (Set.image_subset_iff.2 z) (𝔖.eqn_smul h x j))

theorem Short.smul {x : 𝔖.Window S} (z : 𝔖.Short x) (h : 𝔖.Gauge S) : 𝔖.Short (h • x) := fun j l => by
  rw [eqn_smul_eq h fun i m => z i (m.trans l), z j l, mul_zero]

theorem Short.map {x : 𝔖.Window S} (z : 𝔖.Short x) : 𝔖.Short (x.map a) := fun j l => by rw [𝔖.eqn_map, z j l, map_zero]

variable (𝔖 S) in
@[ext] structure Display where
  U : GL (Fin 𝔖.N) (𝔖.W₁ S)
  V : GL (Fin 𝔖.N) (𝔖.W₀ S)
  g : (S →ₐ[𝔖.k] 𝔖.k) → Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.L
  eq (s) : 𝔖.ϖL • (g s).map 𝔖.σL = g s * (Legs.slope U.1 V.1).map (𝔖.val s)
  det_g (s) : ∃ u : 𝔖.F.W 𝔖.k, IsUnit u ∧ (g s).det = algebraMap _ _ u
  regular : ∃ (n : ℕ) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)), ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ n • g s
  short (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.Short (Window.map s ⟨U, V⟩)

namespace Display

open Gauge

variable (x : 𝔖.Display S)

@[simps] def window : 𝔖.Window S := ⟨x.U, x.V⟩

@[simps] def map (x : 𝔖.Display S) : 𝔖.Display S' where
  U := .map (𝔖.map₁ a).toRingHom x.U
  V := .map (𝔖.map₀ a).toRingHom x.V
  g s := x.g (s.comp a)
  eq s := (x.eq _).trans congr(_ * $(map_slope a x.U x.V).map (𝔖.val s))
  det_g _ := x.det_g _
  regular := let ⟨n, G, e⟩ := x.regular; ⟨n, G.map (𝔖.map₀ a), fun s => e (s.comp a)⟩
  short s := x.short (s.comp a)

@[simp] theorem map_id : x.map (.id _ _) = x := rfl
@[simp] theorem map_map : (x.map a).map b = x.map (b.comp a) := rfl
theorem window_map : (x.map a).window = x.window.map a := rfl

instance : SMul (𝔖.Gauge S) (𝔖.Display S) where
  smul h x :=
    { U := lin₁ h * x.U * Φ₀ h⁻¹
      V := lin₀ h * x.V * Φ₁ h⁻¹
      g s := x.g s * (lin₀ h⁻¹).1.map (𝔖.val s)
      eq s := by
        simp only [Units.val_mul]
        rw [slope_gauge, Matrix.map_mul, ← smul_mul_assoc, x.eq, mul_assoc (x.g s), mul_assoc (x.g s), ← Matrix.map_mul, mul_assoc,
          map_inv, Units.inv_mul_cancel_left, Matrix.map_mul]
        simp only [Matrix.map_map, Function.comp_def, val_σ]
      det_g s := by
        obtain ⟨u, i, e⟩ := x.det_g s
        refine ⟨_, i.mul ((isUnits_det_units (lin₀ h⁻¹)).map (𝔖.point s)), ?_⟩
        rw [det_mul, e, map_mul]; exact congrArg _ (AlgHom.map_det (𝔖.val s) _).symm
      regular := let ⟨n, G, e⟩ := x.regular; ⟨n, G * (lin₀ h⁻¹).1, fun s => by rw [Matrix.map_mul, e, smul_mul_assoc]⟩
      short s := (congrArg 𝔖.Short (x.window.map_smul s h)).mpr ((x.short s).smul _) }

theorem smul_U (h : 𝔖.Gauge S) : (h • x).U = lin₁ h * x.U * Φ₀ h⁻¹ := rfl
theorem smul_V (h : 𝔖.Gauge S) : (h • x).V = lin₀ h * x.V * Φ₁ h⁻¹ := rfl
theorem smul_g (h : 𝔖.Gauge S) (s) : (h • x).g s = x.g s * (lin₀ h⁻¹).1.map (𝔖.val s) := rfl
theorem window_smul (h : 𝔖.Gauge S) : (h • x).window = h • x.window := rfl

instance : MulAction (𝔖.Gauge S) (𝔖.Display S) where
  one_smul x := by ext1 <;> simp [smul_U, smul_V, funext_iff, smul_g]
  mul_smul g h x := by ext1 <;> simp [-map_inv, smul_U, smul_V, funext_iff, smul_g, mul_assoc, Matrix.map_mul]

theorem map_smul (h : 𝔖.Gauge S) : (h • x).map a = Gauge.map a h • x.map a :=
  Display.ext congr(($(x.window.map_smul a h)).U) congr(($(x.window.map_smul a h)).V) rfl

def t (j : Fin 𝔖.c) : S := 𝔖.eqn x.window j

@[simp] theorem t_map (j) : (x.map a).t j = a (x.t j) := 𝔖.eqn_map a x.window j

theorem t_congr {x y : 𝔖.Display S} (u : x.U = y.U) (v : x.V = y.V) : x.t = y.t := by unfold t window; rw [u, v]

theorem t_smul (h : 𝔖.Gauge S) (x : 𝔖.Display S) (j : Fin 𝔖.c) :
    (h • x).t j - (Gauge.char h).1 ^ 𝔖.weight j * x.t j ∈ Ideal.span (x.t '' Set.Iio j) :=
  Ideal.span_mono (by rintro _ ⟨i, l, rfl⟩; exact ⟨⟨i, lt_trans l j.2⟩, l, rfl⟩) (𝔖.eqn_smul h x.window j)

@[simp] theorem t_eq_zero (x : 𝔖.Display 𝔖.k) (j) : x.t j = 0 := x.short (.id _ _) j j.2

variable (v : 𝔖.Dir → S) (h : ∀ i, IsNilpotent (v i))

@[simps] def copy (y : 𝔖.Window S) (e : ∀ s : S →ₐ[𝔖.k] 𝔖.k, y.map s = x.window.map s) : 𝔖.Display S where
  __ := x
  U := y.U
  V := y.V
  eq s := by
    have := y.slope_map s
    rw [e, Window.slope_map] at this
    exact (x.eq s).trans congr(_ * ($this).map (𝔖.val (.id _ _)))
  short s := (congrArg 𝔖.Short (e s)).mpr (x.short s)

def shift : 𝔖.Display S := x.copy ⟨move₁ v * x.U, move₀ v * x.V⟩ fun s =>
  Window.ext (Units.ext (show ((move₁ v).1 * x.U.1).map (𝔖.map₁ s) = x.U.1.map (𝔖.map₁ s) by simp [Matrix.map_mul, map_move₁, apply_nil s (h _)]))
    (Units.ext (show ((move₀ v).1 * x.V.1).map (𝔖.map₀ s) = x.V.1.map (𝔖.map₀ s) by simp [Matrix.map_mul, map_move₀, apply_nil s (h _)]))

@[simp] theorem shift_U : (x.shift v h).U = move₁ v * x.U := rfl
@[simp] theorem shift_V : (x.shift v h).V = move₀ v * x.V := rfl
@[simp] theorem shift_g (s) : (x.shift v h).g s = x.g s := rfl

theorem map_shift : (x.shift v h).map a = (x.map a).shift (fun i => a (v i)) fun i => (h i).map a := by
  refine Display.ext (Units.ext ?_) (Units.ext ?_) rfl
  exacts [Matrix.map_mul.trans congr($(map_move₁ a v) * _), Matrix.map_mul.trans congr($(map_move₀ a v) * _)]

theorem shift_eq_self (z : ∀ i, v i = 0) : x.shift v h = x := by obtain rfl := funext z; ext1 <;> simp [funext_iff]

end Display

end Setup

end ArthurParameters.Ambient
