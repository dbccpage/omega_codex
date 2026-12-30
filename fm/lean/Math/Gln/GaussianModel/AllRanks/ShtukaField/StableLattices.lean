import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs
import Gln.GaussianModel.AllRanks.ShtukaField.RecedingLattices

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix

variable {n : ℕ} [HasField n] {g h : GL (Fin n) 𝔸}

def IsStable (g : GL (Fin n) 𝔸) : Prop := ∀ c, ∃ A : Matrix (Fin n) (Fin n) ℚ, g.1 * A.map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * g.1

omit [HasField n] in
theorem mul_map_injective (g : GL (Fin n) 𝔸) : Function.Injective fun A : Matrix (Fin n) (Fin n) ℚ => g.1 * A.map (algebraMap ℚ 𝔸) :=
  g.isUnit.mul_right_injective.comp (map_injective (algebraMap ℚ 𝔸).injective)

theorem IsStable.exists_hom (s : IsStable g) : ∃ A : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ, ∀ c, g.1 * (A c).map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * g.1 := by
  choose A e using s
  refine ⟨(RingHom.mk' ⟨⟨A, ?_⟩, fun a b => ?_⟩ fun a b => ?_).toRatAlgHom, e⟩ <;> apply mul_map_injective g
  · simp only [e]; simp
  · simp only [Matrix.map_mul, e, map_mul]; rw [← mul_assoc g.1, e, mul_assoc _ g.1, e, mul_assoc]
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_add _ (map_add _), mul_add, e, map_add, add_mul]

open Classical in
def multAt (g : GL (Fin n) 𝔸) : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ := if s : IsStable g then s.exists_hom.choose else mult n

theorem multAt_of_not (s : ¬IsStable g) : multAt g = mult n := dif_neg s

namespace IsStable
variable (s : IsStable g)
include s

theorem mul_multAt (c) : g.1 * (multAt g c).map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * g.1 := by rw [multAt, dif_pos s, s.exists_hom.choose_spec]

theorem multAt_eq {c} {A : Matrix (Fin n) (Fin n) ℚ} (e : g.1 * A.map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * g.1) : multAt g c = A :=
  mul_map_injective g ((s.mul_multAt c).trans e.symm)

theorem map_mul_multAt {R : Type*} [CommRing R] [Algebra ℚ R] (f : 𝔸 →+* R) (c) : g.1.map f * (multAt g c).map (algebraMap ℚ R) = multIn n R c * g.1.map f := by
  rw [← map_multIn n f, ← Matrix.map_mul, ← s.mul_multAt, Matrix.map_mul]; congr 1; ext i j; exact (RingHom.map_rat_algebraMap ..).symm

theorem real_mul_multAt (c) : (realGL g).1 * (multAt g c).map (↑) = multIn n ℝ c * (realGL g).1 := s.map_mul_multAt (RingHom.fst ..) c

theorem address_multAt (c t) : address g (multAt g c *ᵥ t) = multIn n 𝔸 c *ᵥ address g t := by
  rw [address_apply, address_apply, mulVec_mulVec, ← s.mul_multAt, ← mulVec_mulVec]; congr 1; exact funext ((algebraMap ℚ 𝔸).map_mulVec _ _)

theorem mul_left (m : h ∈ linearGL n) : IsStable (h * g) := fun c =>
  ⟨_, by rw [Units.val_mul, mul_assoc, s.mul_multAt c, ← mul_assoc, mem_linearIn.1 m, mul_assoc]⟩

theorem mul_rat_mul (γ : GL (Fin n) ℚ) (c) : (g * ratGL γ).1 * (γ⁻¹.1 * multAt g c * γ.1).map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * (g * ratGL γ).1 := by
  change g.1 * γ.1.map (algebraMap ℚ 𝔸) * _ = _ * (g.1 * γ.1.map (algebraMap ℚ 𝔸))
  rw [mul_assoc, ← Matrix.map_mul, mul_assoc, Units.mul_inv_cancel_left, Matrix.map_mul, ← mul_assoc, s.mul_multAt, mul_assoc]

theorem mul_rat (γ) : IsStable (g * ratGL γ) := fun c => ⟨_, s.mul_rat_mul γ c⟩

theorem multAt_mul_rat (γ : GL (Fin n) ℚ) (c) : multAt (g * ratGL γ) c = γ⁻¹.1 * multAt g c * γ.1 := (s.mul_rat γ).multAt_eq (s.mul_rat_mul γ c)

end IsStable

attribute [irreducible] multAt

theorem isStable_of_mem (m : g ∈ linearGL n) : IsStable g := fun c => ⟨mult n c, by rw [← multIn_eq, mem_linearIn.1 m]⟩

theorem multAt_of_mem (m : g ∈ linearGL n) : multAt g = mult n := AlgHom.ext fun c => (isStable_of_mem m).multAt_eq (by rw [← multIn_eq, mem_linearIn.1 m])

theorem isStable_mul_left (m : h ∈ linearGL n) : IsStable (h * g) ↔ IsStable g := ⟨fun s => by simpa using s.mul_left (inv_mem m), (·.mul_left m)⟩

@[simp] theorem isStable_mul_rat {γ} : IsStable (g * ratGL γ) ↔ IsStable g := ⟨fun s => by simpa using s.mul_rat γ⁻¹, (·.mul_rat γ)⟩

theorem multAt_mul_left (m : h ∈ linearGL n) : multAt (h * g) = multAt g := by
  by_cases s : IsStable g
  · exact AlgHom.ext fun c => (s.mul_left m).multAt_eq (by rw [Units.val_mul, mul_assoc, s.mul_multAt c, ← mul_assoc, mem_linearIn.1 m, mul_assoc])
  · rw [multAt_of_not s, multAt_of_not (mt (isStable_mul_left m).1 s)]

theorem isStable_iff : IsStable g ↔ ∀ c t, ∃ s, address g s = multIn n 𝔸 c *ᵥ address g t := by
  refine ⟨fun s c t => ⟨_, s.address_multAt c t⟩, fun h c => ?_⟩
  choose A e using fun j => h c (Pi.single j 1)
  refine ⟨(of A)ᵀ, Matrix.ext fun i j => (congrFun (e j) i).trans ?_⟩
  have : rat (Pi.single j 1) = (Pi.single j 1 : Fin n → 𝔸) := funext fun i => by by_cases e : i = j <;> simp [e]
  rw [address_apply, mulVec_mulVec, this, mulVec_single_one]; rfl

theorem shrink_mem (X : ℝ) : shrink n X ∈ linearGL n := by unfold shrink; split; exacts [one_mem _, scalar_mem_linearGL _]

@[simp] theorem isStable_one : IsStable (1 : GL (Fin n) 𝔸) := isStable_of_mem (one_mem _)
@[simp] theorem isStable_shrink (X : ℝ) : IsStable (shrink n X) := isStable_of_mem (shrink_mem X)
@[simp] theorem multAt_one : multAt (1 : GL (Fin n) 𝔸) = mult n := multAt_of_mem (one_mem _)
@[simp] theorem multAt_shrink (X : ℝ) : multAt (shrink n X) = mult n := multAt_of_mem (shrink_mem X)

theorem exists_intertwiner (A : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ) : ∃ γ : GL (Fin n) ℚ, ∀ c, A c * γ.1 = γ.1 * mult n c := by
  let : Module (Fld n) (Fin n → ℚ) := .compHom _ (toLinAlgEquiv'.toAlgHom.comp A).toRingHom
  have smul (c : Fld n) (t : Fin n → ℚ) : c • t = A c *ᵥ t := rfl
  have : IsScalarTower ℚ (Fld n) (Fin n → ℚ) := ⟨fun q c t => by rw [smul, smul, map_smul, smul_mulVec]⟩
  have := Module.Finite.of_restrictScalars_finite ℚ (Fld n) (Fin n → ℚ)
  let e := LinearEquiv.ofFinrankEq (R := Fld n) (Fin (frank n) → Fld n) (Fin n → ℚ) <| Nat.eq_of_mul_eq_mul_left (fieldDegree_pos n) <| by
    rw [Module.finrank_mul_finrank ℚ _ (Fin n → ℚ), Module.finrank_fin_fun, Module.finrank_fin_fun, mul_comm, fieldRank_mul_finrank]
  let f := (restrictionCoordinates n).symm.trans (e.restrictScalars ℚ)
  refine ⟨.mkOfMulEqOne (LinearMap.toMatrix' f.1) (LinearMap.toMatrix' f.symm.1) (by rw [← LinearMap.toMatrix'_comp]; simp), fun c => ext_of_mulVec_single fun i => ?_⟩
  simp only [Units.val_mkOfMulEqOne, Units.mkOfMulEqOne, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← smul]
  exact (e.map_smul ..).symm.trans (congrArg e (restrictionCoordinates_symm_mult ..).symm)

theorem IsStable.exists_linear (s : IsStable g) : ∃ γ, g * ratGL γ ∈ linearGL n := (exists_intertwiner (multAt g)).imp fun γ e => mem_linearIn.2 fun c => by
  rw [← s.mul_rat_mul, mul_assoc γ⁻¹.1, e, Units.inv_mul_cancel_left, multIn_eq]

theorem IsStable.exists_eq (s : IsStable g) : ∃ h ∈ linearGL n, ∃ γ, h * ratGL γ = g := let ⟨γ, m⟩ := s.exists_linear; ⟨_, m, γ⁻¹, by simp⟩

variable (n) in
def stableRecedingFilter : Filter (GL (Fin n) 𝔸) := recedingFilter n ⊓ 𝓟 {g | IsStable g}

theorem stableRecedingFilter_le : stableRecedingFilter n ≤ recedingFilter n := inf_le_left

theorem eventually_stableRecedingFilter {P : GL (Fin n) 𝔸 → Prop} : (∀ᶠ g in stableRecedingFilter n, P g) ↔ ∀ᶠ g in recedingFilter n, IsStable g → P g := eventually_inf_principal

theorem eventually_isStable : ∀ᶠ g in stableRecedingFilter n, IsStable g := eventually_stableRecedingFilter.2 (.of_forall fun _ => id)

theorem tendsto_stableRecedingFilter {I : Type*} {l : Filter I} {f : I → GL (Fin n) 𝔸} : Tendsto f l (stableRecedingFilter n) ↔ Tendsto f l (recedingFilter n) ∧ ∀ᶠ i in l, IsStable (f i) :=
  tendsto_inf.trans (and_congr_right' tendsto_principal)

theorem tendsto_mul_stableRecedingFilter (m : h ∈ linearGL n) : Tendsto (h * ·) (stableRecedingFilter n) (stableRecedingFilter n) :=
  tendsto_stableRecedingFilter.2 ⟨(tendsto_mul_recedingFilter h).mono_left stableRecedingFilter_le, eventually_isStable.mono fun _ s => s.mul_left m⟩

end Grand.Far
