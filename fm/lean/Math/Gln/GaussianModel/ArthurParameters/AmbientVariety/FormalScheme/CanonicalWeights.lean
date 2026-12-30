import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.DisplaysOverOpen

noncomputable section

namespace ArthurParameters.Ambient.Setup

open RamanujanBound RamanujanBound.Witt Matrix Legs Legs.Gauge

variable {𝔖 : Setup}

variable (𝔖) in
def turn : ℕ := 𝔖.F.q * (𝔖.F.q - 1)

theorem turn_pos (𝔖 : Setup) : 0 < 𝔖.turn := Nat.mul_pos 𝔖.F.one_lt_q.le (Nat.sub_pos_of_lt 𝔖.F.one_lt_q)

theorem corner_twist {A u} (e : 𝔖.toL (𝔖.twist A) = whole u) : corner 𝔖.T u = (block (· ∈ 𝔖.T) A).det ^ 𝔖.F.p ^ (𝔖.F.f - 3 + 1) := by
  rw [← frob_apply (ι := 𝔖.ι₀ 𝔖.k), RingHom.map_det]
  exact congrArg det (Matrix.ext fun i j => (congrArg res (IsFractionRing.injective (𝔖.F.W 𝔖.k) 𝔖.L congr(($e).1 i j))).symm)

namespace Display

variable (x : 𝔖.Display 𝔖.k) (h : 𝔖.Gauge 𝔖.k) {j : ℕ} {f : Marked 𝔖.kind → 𝔖.k}

def factor : 𝔖.k := x.window.unit.1 ^ (𝔖.T.card * 𝔖.F.q)

theorem factor_ne_zero : x.factor ≠ 0 := pow_ne_zero _ (Units.ne_zero _)

theorem factor_smul {u v} (a : (h • x).mark.x = x.mark.x * whole u) (b : (h • x).mark.y = x.mark.y * whole v) (j : ℕ) :
    (h • x).factor ^ j * (corner 𝔖.kind.T u ^ (j * 𝔖.high) / corner 𝔖.kind.T v ^ (j * 𝔖.low)) = (char h).1 ^ (j * 𝔖.turn) * x.factor ^ j := by
  have q : 𝔖.F.q = 𝔖.F.p ^ 2 * 𝔖.F.p ^ (𝔖.F.f - 3 + 1) := by rw [𝔖.F.q_eq, ← pow_add]; congr 1; have := 𝔖.four_le; omega
  have c (h : 𝔖.Gauge 𝔖.k) : (block (· ∈ 𝔖.T) (Φ₀ h)).det = (hodge₀ h).1 ^ 𝔖.F.p ^ 2 := by
    rw [← frob_apply (ι := 𝔖.ι₀ 𝔖.k), coe_hodge₀, RingHom.map_det]; congr 1; ext; simp [block_apply, coe_Φ₀, Step.conj_apply, inner₀_apply]
  rw [kind_T, corner_twist (A := lin₁ h⁻¹) (u := u) (by simpa [mark, top_smul] using a),
    corner_twist (A := Φ₀ h⁻¹) (u := v) (by simpa [mark, top_smul, smul_U, mul_assoc] using b), c,
    show (block (· ∈ 𝔖.T) (lin₁ h⁻¹)).det = hodge₁ h⁻¹ from rfl, factor, factor, window_smul, Window.unit_smul, char_eq, turn, high, low]
  generalize 𝔖.F.q - 1 = r, volume (lin₁ h) / volume (lin₀ h) = w
  generalize 𝔖.F.p ^ 2 = s, 𝔖.F.p ^ (𝔖.F.f - 3 + 1) = t at q
  simp only [q, map_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul]; ring

theorem exists_cone : ∃ m u, x.mark.Scales m u 1 ∧ u ^ 𝔖.high = x.factor := x.mark.exists_rescale x.factor_ne_zero 𝔖.low_lt.1.pos

@[irreducible] def cone : Marked 𝔖.kind := x.exists_cone.choose

@[simp] theorem cone_pair : x.cone.pair = x.pair := by rw [cone]; exact x.exists_cone.choose_spec.choose_spec.1.pair

variable (w : Pair.HasWeight .univ (j * 𝔖.low) (j * 𝔖.high) f)
include w

theorem apply_cone : f x.cone = x.factor ^ j * f x.mark := by
  obtain ⟨u, s, e⟩ := x.exists_cone.choose_spec
  rw [cone, s.eq w trivial, pow_mul', e, one_pow, div_one]

theorem apply_cone_smul : f (h • x).cone = (char h).1 ^ (j * 𝔖.turn) * f x.cone := by
  have e : (h • x).mark.pair = x.mark.pair := x.pair_smul h
  obtain ⟨u, a, -⟩ := x.mark.left.exists_mul (e ▸ (h • x).mark.left)
  obtain ⟨v, b, -⟩ := x.mark.right.exists_mul (e ▸ (h • x).mark.right)
  rw [apply_cone _ w, apply_cone _ w, w _ _ u v trivial e a b, ← mul_assoc, x.factor_smul h a b, mul_assoc]

theorem apply_cone_sl {γ : Matrix.SpecialLinearGroup (Fin 𝔖.N) 𝔖.F.K} (i : ∀ m, f (γ • m) = f m) : f (γ • x).cone = f x.cone := by
  rw [apply_cone _ w, apply_cone _ w, mark_sl, i]; rfl

omit w in
theorem cone_mem {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (x : 𝔖.Display S)
    (w : Pair.IsForm .univ (j * 𝔖.low) (j * 𝔖.high) f) : (fun s => f (x.map s).cone) ∈ (Affine.spec 𝔖.k 𝔖.F.p S).ring :=
  Affine.congr _ (mul_mem (Affine.mem_spec.2 ⟨0, (x.window.unit.1 ^ (𝔖.T.card * 𝔖.F.q)) ^ j, fun _ => (pow_one _).symm⟩) (w.regular x.family (by simp)))
    fun s _ => by simp [apply_cone _ w.weight, factor, window_map, Window.unit_map]

end Display

end ArthurParameters.Ambient.Setup
