import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.InvariantAlgebra
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {R S : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] [h₁ : NormOneClass R] [h₂ : IsUltrametricDist R] [h₃ : CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra ℂ_[p] S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
namespace Fn

variable (Λ R) in
theorem laws : IsTopologicalRing (Fn Λ R) ∧ T2Space (Fn Λ R) ∧ ContinuousSMul R (Fn Λ R) ∧
    ∃ a : Kˣ × Fn Λ R → Fn Λ R, Continuous a ∧ ∀ u f y, ev y (a (u, f)) = ev (u • y) f :=
  letI := NormedAlgebra.restrictScalars (PadicAlgCl p) ℂ_[p] R
  haveI : IsScalarTower (PadicAlgCl p) ℂ_[p] R := .of_algebraMap_eq' rfl
  laws' Λ R

instance instIsTopologicalRing : IsTopologicalRing (Fn Λ R) := (laws Λ R).1
instance instT2Space : T2Space (Fn Λ R) := (laws Λ R).2.1
instance instContinuousSMul : ContinuousSMul R (Fn Λ R) := (laws Λ R).2.2.1
instance (priority := high) : SMul Kˣ (Fn Λ R) := ⟨fun u f => (laws Λ R).2.2.2.choose (u, f)⟩
instance (priority := high) : ContinuousSMul Kˣ (Fn Λ R) := ⟨(laws Λ R).2.2.2.choose_spec.1⟩

@[simp] theorem ev_act (u : Kˣ) (f : Fn Λ R) (y) : ev y (u • f) = ev (u • y) f := (laws Λ R).2.2.2.choose_spec.2 u f y

instance (priority := high) : MulSemiringAction Kˣ (Fn Λ R) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp only [ev_act, smul_smul, mul_comm]
  smul_zero _ := by ext; simp
  smul_one _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_mul _ _ _ := by ext; simp
instance : SMulCommClass Kˣ R (Fn Λ R) := ⟨fun _ _ _ => by ext; simp⟩
instance : SMulCommClass R Kˣ (Fn Λ R) := .symm ..
@[simp] theorem map_act (φ : R →A[ℂ_[p]] S) (u : Kˣ) (f : Fn Λ R) : map φ (u • f) = u • map φ f := by ext; simp

variable (δ : Kˣ →ₜ* Rˣ)

def tw : Kˣ →* Module.End R (Fn Λ R) where
  toFun u := (δ u : R) • DistribSMul.toLinearMap R _ u
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_smul, mul_left_comm]
theorem tw_apply (u) (f : Fn Λ R) : tw δ u f = (δ u : R) • u • f := rfl
@[simp] theorem ev_tw (u y) (f : Fn Λ R) : ev y (tw δ u f) = δ u * ev (u • y) f := by simp [tw_apply]
@[fun_prop] theorem continuous_tw {X : Type} [TopologicalSpace X] {u : X → Kˣ} {f : X → Fn Λ R} (hu : Continuous u) (hf : Continuous f) :
    Continuous fun x => tw δ (u x) (f x) := (Units.continuous_val.comp (δ.continuous.comp hu)).smul (hu.smul hf)

variable (Λ) in
def Z1 : Submodule R (Kˣ → Fn Λ R) where
  carrier := {c | Continuous c ∧ ∀ u v, c (u * v) = c u + tw δ u (c v)}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2, map_add]; abel⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun g h => by simp [a.2]⟩

variable (Λ) in
def KillsH2 (g : R) : Prop := ∀ c : Kˣ → Kˣ → Fn Λ R, Continuous ↿c → (∀ u v w, c (u * v) w + c u v = tw δ u (c v w) + c u (v * w)) →
  ∃ b : Kˣ → Fn Λ R, Continuous b ∧ ∀ u v, g • c u v = tw δ u (b v) - b (u * v) + b u

end Fn
end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
