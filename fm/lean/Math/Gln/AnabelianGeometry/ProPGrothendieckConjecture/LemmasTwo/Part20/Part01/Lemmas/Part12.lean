import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part26

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {O N : Subgroup Q}

theorem mem_cocycles_iff_continuous_and_map_mul {ψ : O →* ℂ_[p]} {c : O → ℂ_[p]} :
    c ∈ ContinuousTwistedCocycles ψ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v :=
  ⟨fun h => Submodule.span_induction (fun _ => id) ⟨continuous_const, by simp⟩
    (fun a b _ _ u v => ⟨u.1.add v.1, fun x y => by simp only [Pi.add_apply, u.2, v.2]; ring⟩)
    (fun r a _ u => ⟨u.1.const_smul r, fun x y => by
      simp only [Pi.smul_apply, smul_eq_mul, u.2]; ring⟩) h, fun h => Submodule.subset_span h⟩

theorem j2_ne (ψ : O →* ℂ_[p]) (y : O) : ψ y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel, map_one] : ψ y * ψ y⁻¹ = 1)

theorem j2_cm {ψ : O →* ℂ_[p]} {c : O → ℂ_[p]} (h : ∀ u v, c (u * v) = c u + ψ u * c v) (y z : O)
    (k : c (y * z * y⁻¹ * z⁻¹) = 0) : c y * (ψ z - 1) = c z * (ψ y - 1) := by
  have e : y * z = (y * z * y⁻¹ * z⁻¹) * (z * y) := by group
  have h1 := h (y * z * y⁻¹ * z⁻¹) (z * y)
  have h2 : ψ (y * z * y⁻¹ * z⁻¹) = 1 := by
    have hy := j2_ne ψ y
    have hz := j2_ne ψ z
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    field_simp
  rw [← e, k, h y z, h z y, h2, one_mul, zero_add] at h1
  linear_combination -h1

structure j2S (O N : Subgroup Q) (ψ : O →* ℂ_[p]) (d : O) (θ : ℂ_[p]) (n : ℕ) : Prop where
  le : N ≤ O
  op : IsOpen (N : Set Q)
  pr : IsPrimitiveRoot θ n
  n1 : 1 < n
  dd : ψ d = θ
  ke : ∀ y : O, y.1 ∈ N ↔ ψ y = 1
  im : ∀ y, ∃ i : ℕ, ψ y = θ ^ i

def formEigenspace (N : Subgroup Q) (d : Q) (θ : ℂ_[p]) : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {f | IsZeroExtendedHom N f ∧ ∀ x, f (d * x * d⁻¹) = θ * f x}
  add_mem' := fun {a b} u v => ⟨⟨u.1.1.add v.1.1, fun x m => by simp [u.1.2.1 x m, v.1.2.1 x m],
    fun x m y o => by simp only [Pi.add_apply, u.1.2.2 x m y o, v.1.2.2 x m y o]; ring⟩,
    fun x => by simp only [Pi.add_apply, u.2, v.2]; ring⟩
  zero_mem' := ⟨⟨continuous_const, by simp, by simp⟩, by simp⟩
  smul_mem' := fun r a u => ⟨⟨u.1.1.const_smul r, fun x m => by simp [u.1.2.1 x m],
    fun x m y o => by simp only [Pi.smul_apply, smul_eq_mul, u.1.2.2 x m y o]; ring⟩,
    fun x => by simp only [Pi.smul_apply, smul_eq_mul, u.2]; ring⟩

def j2R (h : N ≤ O) : (O → ℂ_[p]) →ₗ[ℂ_[p]] (Q → ℂ_[p]) where
  toFun c x := if m : x ∈ N then c ⟨x, h m⟩ else 0
  map_add' a b := funext fun x => by by_cases m : x ∈ N <;> simp [m]
  map_smul' r a := funext fun x => by by_cases m : x ∈ N <;> simp [m]

theorem restrictExtendByZero_of_mem (h : N ≤ O) (c : O → ℂ_[p]) {x : Q} (m : x ∈ N) : j2R h c x = c ⟨x, h m⟩ := dif_pos m
theorem restrictExtendByZero_of_not_mem (h : N ≤ O) (c : O → ℂ_[p]) {x : Q} (m : x ∉ N) : j2R h c x = 0 := dif_neg m

variable {ψ : O →* ℂ_[p]} {d : O} {θ : ℂ_[p]} {n : ℕ} (S : j2S O N ψ d θ n)
include S

theorem j2S.t1 : θ - 1 ≠ 0 := sub_ne_zero.2 (S.pr.ne_one S.n1)

theorem j2S.nm {y x : Q} (hy : y ∈ O) (hx : x ∈ N) : y * x * y⁻¹ ∈ N := by
  have := (S.ke (⟨y, hy⟩ * ⟨x, S.le hx⟩ * ⟨y, hy⟩⁻¹)).2 (by
    rw [map_mul, map_mul, (S.ke ⟨x, S.le hx⟩).1 hx, mul_one, ← map_mul, mul_inv_cancel, map_one])
  exact this

theorem j2S.nm' {y x : Q} (hy : y ∈ O) : y * x * y⁻¹ ∈ N ↔ x ∈ N :=
  ⟨fun h => by simpa [mul_assoc] using S.nm (inv_mem hy) h, S.nm hy⟩

theorem restrictExtendByZero_mem_formEigenspace {c : O → ℂ_[p]} (hc : c ∈ ContinuousTwistedCocycles ψ) : j2R S.le c ∈ formEigenspace N (d : Q) θ := by
  obtain ⟨c1, c2⟩ := mem_cocycles_iff_continuous_and_map_mul.1 hc
  have c0 : c 1 = 0 := by simpa using c2 1 1
  refine ⟨⟨continuous_extend_zero_of_isClopen_subgroup N S.op (N.isClosed_of_isOpen S.op) (fun x : N => c ⟨x.1, S.le x.2⟩)
    (c1.comp (continuous_subtype_val.subtype_mk _)), fun x m => restrictExtendByZero_of_not_mem _ _ m, fun x m y o => ?_⟩,
    fun x => ?_⟩
  · rw [restrictExtendByZero_of_mem _ _ m, restrictExtendByZero_of_mem _ _ o, restrictExtendByZero_of_mem _ _ (mul_mem m o)]
    have := c2 ⟨x, S.le m⟩ ⟨y, S.le o⟩
    rw [(S.ke ⟨x, S.le m⟩).1 m, one_mul] at this
    exact this
  · by_cases m : x ∈ N
    · rw [restrictExtendByZero_of_mem _ _ m, restrictExtendByZero_of_mem _ _ (S.nm d.2 m)]
      have h1 := c2 (d * ⟨x, S.le m⟩) d⁻¹
      have h2 := c2 d ⟨x, S.le m⟩
      have h3 := c2 d d⁻¹
      rw [mul_inv_cancel, c0, S.dd] at h3
      rw [map_mul, S.dd, (S.ke ⟨x, S.le m⟩).1 m, mul_one, h2, S.dd] at h1
      refine Eq.trans h1 ?_
      linear_combination -h3
    · rw [restrictExtendByZero_of_not_mem _ _ m, restrictExtendByZero_of_not_mem _ _ (mt (S.nm' d.2).1 m), mul_zero]

theorem j2_ker {c : O → ℂ_[p]} (hc : c ∈ ContinuousTwistedCocycles ψ) : j2R S.le c = 0 ↔ c ∈ TwistedCoboundaries ψ := by
  obtain ⟨-, c2⟩ := mem_cocycles_iff_continuous_and_map_mul.1 hc
  constructor
  · intro h
    refine Submodule.mem_span_singleton.2 ⟨c d / (θ - 1), funext fun y => ?_⟩
    have hk : (y * d * y⁻¹ * d⁻¹).1 ∈ N := (S.ke _).2 (by
      have hy := j2_ne ψ y
      have hz := j2_ne ψ d
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      field_simp)
    have := j2_cm c2 y d ((restrictExtendByZero_of_mem S.le c hk).symm.trans (congrFun h _))
    rw [S.dd] at this
    have t := S.t1
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  · intro h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    funext x
    by_cases m : x ∈ N
    · rw [restrictExtendByZero_of_mem _ _ m]
      simp [(S.ke ⟨x, S.le m⟩).1 m]
    · rw [restrictExtendByZero_of_not_mem _ _ m]; rfl
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
