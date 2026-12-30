import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.ThetaEquivariant

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) {n : ℕ}

def ThetaCoordwise (hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c)
    (i : ℕ) : (Fin n → X.A) →ₗ[X.Wk] (Fin n → X.A) where
  toFun v := fun c => X.ThetaOperator₂ n0 x0 i (v c)
  map_add' v w := by funext c; exact thetaOperator_map_add X n0 x0 i _ _
  map_smul' a v := by
    funext c
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
    exact thetaOperator_algebraMap_mul X n0 x0 hW i a _

def MulCoordwise (b : X.A) : (Fin n → X.A) →ₗ[X.Wk] (Fin n → X.A) where
  toFun v := fun c => b * v c
  map_add' v w := by funext c; simp [mul_add]
  map_smul' a v := by
    funext c
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
    ring

def ThetaWordGenerators (E' : Submodule X.Wk (Fin n → X.A)) : Set (Fin n → X.A) :=
  {v | ∃ (j : ℕ) (l : List ℕ) (m : Fin n → X.A), (∀ i ∈ l, i < X.q ^ n0) ∧ m ∈ E' ∧
    v = fun c => X.H X.ist ^ j * l.foldr (fun i a => X.ThetaOperator₂ n0 x0 i a) (m c)}

def ThetaWordSpan (E' : Submodule X.Wk (Fin n → X.A)) : Submodule X.Wk (Fin n → X.A) :=
  Submodule.span X.Wk (ThetaWordGenerators X n0 x0 E')

theorem pow_q_pos : 0 < X.q ^ n0 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne X.q)) n0

theorem theta_pow_mul_eq_pow_div_mul_theta_mod (hX : X.IsFrobeniusLevelData) (i j : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 i (X.H X.ist ^ j * a) =
      X.H X.ist ^ ((i + j) / X.q ^ n0) * X.ThetaOperator₂ n0 x0 ((i + j) % X.q ^ n0) a := by
  rw [← thetaOperator_index_add]
  conv_lhs => rw [← Nat.mod_add_div (i + j) (X.q ^ n0)]
  rw [theta_add_pow_mul X n0 x0 hX]

theorem thetaWordGenerators_thetaOperator₂ (hX : X.IsFrobeniusLevelData) (E' : Submodule X.Wk (Fin n → X.A)) (i : ℕ)
    (v : Fin n → X.A) (hv : v ∈ ThetaWordGenerators X n0 x0 E') :
    (fun c => X.ThetaOperator₂ n0 x0 i (v c)) ∈ ThetaWordGenerators X n0 x0 E' := by
  obtain ⟨j, l, m, hl, hm, rfl⟩ := hv
  refine ⟨(i + j) / X.q ^ n0, ((i + j) % X.q ^ n0) :: l, m, ?_, hm, ?_⟩
  · intro i' hi'
    rcases List.mem_cons.mp hi' with h | h
    · rw [h]; exact Nat.mod_lt _ (pow_q_pos X n0)
    · exact hl i' h
  · funext c
    rw [theta_pow_mul_eq_pow_div_mul_theta_mod X n0 x0 hX]
    rfl

theorem thetaWordGenerators_Z (E' : Submodule X.Wk (Fin n → X.A)) (s : ℕ)
    (v : Fin n → X.A) (hv : v ∈ ThetaWordGenerators X n0 x0 E') :
    (fun c => X.H X.ist ^ s * v c) ∈ ThetaWordGenerators X n0 x0 E' := by
  obtain ⟨j, l, m, hl, hm, rfl⟩ := hv
  exact ⟨j + s, l, m, hl, hm, by funext c; ring⟩

theorem map_mem_thetaWordSpan_of_generators (E' : Submodule X.Wk (Fin n → X.A))
    (f : (Fin n → X.A) →ₗ[X.Wk] (Fin n → X.A))
    (hf : ∀ v ∈ ThetaWordGenerators X n0 x0 E', f v ∈ ThetaWordGenerators X n0 x0 E') :
    ∀ v ∈ ThetaWordSpan X n0 x0 E', f v ∈ ThetaWordSpan X n0 x0 E' := by
  intro v hv
  have h : Submodule.map f (ThetaWordSpan X n0 x0 E') ≤ ThetaWordSpan X n0 x0 E' := by
    rw [ThetaWordSpan, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨w, hw, rfl⟩
    exact hf w hw
  exact h (Submodule.mem_map_of_mem hv)

end FrobeniusLevelData
end Hzk
end G
end PadicSections
