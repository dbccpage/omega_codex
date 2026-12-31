import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Expansions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity WithZero

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

def IsSemilinear (σ : k ≃+* k) (ε : F ≃+* F') : Prop := ∀ c, ε (algebraMap k F c) = algebraMap k F' (σ c)

namespace IsSemilinear
variable {σ : k ≃+* k} {ε : F ≃+* F'} (h : IsSemilinear σ ε)
include h

theorem symm : IsSemilinear σ.symm ε.symm := fun c => by
  rw [ε.symm_apply_eq, h, σ.apply_symm_apply]

theorem map_smul (c : k) (f : F) : ε (c • f) = σ c • ε f := by
  rw [Algebra.smul_def, map_mul, h, Algebra.smul_def]

def map (v : Place k F) : Place k F' where
  ring := v.ring.comap (ε.symm : F' →+* F)
  ne_top H := v.ne_top <| top_unique fun f _ => by
    simpa using H.ge (ValuationSubring.mem_top (ε f))
  algebraMap_mem c := by simpa [h.symm c] using v.algebraMap_mem _

def points : Place k F ≃ Place k F' where
  toFun := h.map
  invFun := h.symm.map
  left_inv v := by ext; simp [map]
  right_inv v := by ext; simp [map]

@[simp] theorem mem_points (v : Place k F) (f : F) : ε f ∈ (h.points v).ring ↔ f ∈ v.ring := by
  simp [points, map]

theorem transcendental [IsAlgClosed k] {x : F} (hx : Transcendental k x) : Transcendental k (ε x) := by
  rw [transcendental_iff_notMem_range] at hx ⊢
  rintro ⟨c, hc⟩
  exact hx ⟨σ.symm c, by rw [← h.symm c, hc, ε.symm_apply_apply]⟩

variable [IsFunctionField k F] [IsFunctionField k F']

@[simp] theorem ord_points (v : Place k F) (f : F) : (h.points v).ord (ε f) = v.ord f := by
  have nonneg (f : F) : 0 ≤ (h.points v).ord (ε f) ↔ 0 ≤ v.ord f := by
    rw [Place.ord_nonneg_iff, Place.ord_nonneg_iff, h.mem_points]
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have t0 : t ≠ 0 := by rintro rfl; simp [Place.ord] at ht
  have key (f : F) : (h.points v).ord (ε f) = v.ord f * (h.points v).ord (ε t) := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [Place.ord]
    have z₁ (n : ℤ) : v.ord (t ^ n) = n * v.ord t := by simp [Place.ord]
    have z₂ (n : ℤ) : (h.points v).ord (ε t ^ n) = n * (h.points v).ord (ε t) := by simp [Place.ord]
    have h₀ : v.ord (f * t ^ (-v.ord f)) = 0 := by
      rw [v.ord_mul hf (zpow_ne_zero _ t0), z₁, ht]; ring
    have h₁ := (nonneg _).2 h₀.ge
    have h₂ := (nonneg (f * t ^ (-v.ord f))⁻¹).2 (by rw [Place.ord_inv, h₀, neg_zero])
    rw [map_inv₀, Place.ord_inv] at h₂
    rw [map_mul, map_zpow₀, Place.ord_mul _ (by simpa using hf) (zpow_ne_zero _ (by simpa using t0)),
      z₂] at h₁ h₂
    linarith
  obtain ⟨s, hs⟩ := ε.surjective.exists.1 (h.points v).exists_ord_eq_one
  rw [key, Int.eq_one_of_mul_eq_one_left ((nonneg t).2 (by omega)) ((key s).symm.trans hs), mul_one]

@[simp] theorem valuation_points (v : Place k F) (f : F) : (h.points v).valuation (ε f) = v.valuation f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [Place.valuation_eq_exp _ hf, Place.valuation_eq_exp _ (by simpa using hf), h.ord_points]

variable [IsAlgClosed k]

theorem eval_points {v : Place k F} {f : F} (hf : f ∈ v.ring) : (h.points v).eval (ε f) = σ (v.eval f) := by
  rw [Place.eval_eq_iff _ ((h.mem_points v f).2 hf), ← h, ← map_sub, h.valuation_points, ← v.eval_eq_iff hf]

variable [CharZero k] {x : F}

theorem map_derivative (hx : Transcendental k x) (f : F) :
    ε (derivative k x f) = derivative k (ε x) (ε f) := by
  let D : Derivation k F F := .mk'
    { toFun := fun f => ε.symm (derivative k (ε x) (ε f))
      map_add' := by simp
      map_smul' := by simp [h.map_smul, h.symm.map_smul] } (by simp)
  have : ε.symm (derivative k (ε x) (ε f)) = derivative k x f • ε.symm (derivative k (ε x) (ε x)) :=
    derivation_apply D hx f
  rw [derivative_self (h.transcendental hx), map_one, smul_eq_mul, mul_one] at this
  rw [← this, ε.apply_symm_apply]

theorem canonicalDivisor_points (x : F) (v : Place k F) :
    canonicalDivisor k (ε x) (h.points v) = canonicalDivisor k x v := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  rw [canonicalDivisor_apply x ht, canonicalDivisor_apply _ ((h.ord_points v t).trans ht),
    ← h.map_derivative (v.transcendental_of_ord_ne_zero (by omega)), h.ord_points]

theorem mem_sections (x f : F) :
    ε f ∈ sections (canonicalDivisor k (ε x)) ↔ f ∈ sections (canonicalDivisor k x) := by
  change (∀ _, _) ↔ ∀ _, _
  rw [h.points.surjective.forall]
  simp only [h.valuation_points, h.canonicalDivisor_points]

end IsSemilinear
end MainClauses.AnabelianReciprocity.Forms.Prym
