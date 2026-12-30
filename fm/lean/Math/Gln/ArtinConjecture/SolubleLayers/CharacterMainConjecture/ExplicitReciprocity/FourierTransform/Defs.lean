import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.FT
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (p K ι) in
structure Side where
  G : Cover p K ι
  I : ι → Emb p K
  v : G.X
  base : G.IsBase I v
  ω : Emb p K → ℂ_[p]
  ω_ne : ∀ τ, ω τ ≠ 0
  ω_eq : ∀ τ ∉ Set.range I, ω τ = G.q τ v

variable (p K) in
def schwartzFunctions : Submodule ℂ_[p] (K → ℂ_[p]) where
  carrier := {Ψ | IsSchwartz Ψ}
  zero_mem' := LF.isSchwartz_zero
  add_mem' := LF.isSchwartz_add
  smul_mem' c _ := LF.isSchwartz_smul c

namespace Side
variable (A : Side p K ι) {Ψ : K → ℂ_[p]}

def q (τ : Emb p K) : A.G.X → ℂ_[p] := (A.ω τ)⁻¹ • A.G.q τ

theorem q_mem (τ) : A.q τ ∈ A.G.D.hol := CoverLemmas.smul_hol _ (Disc.mem_hol (A.G.q_mem τ))
theorem q_add (τ x y) : A.q τ (x + y) = A.q τ x + A.q τ y := by simp [q, A.G.q_add, mul_add]
theorem q_smul (τ) (a : K) (x) : A.q τ (a • x) = τ a * A.q τ x := by simp [q, A.G.q_smul, mul_left_comm]
theorem zeros : A.G.D.IsZeros (fun i => A.q (A.I i)) fun a : K => a • A.v :=
  CoverLemmas.zeros_smul A.base.zeros fun _ => inv_ne_zero (A.ω_ne _)
theorem ok (h : IsSchwartz Ψ) : A.G.D.FractionHypotheses (fun i => A.q (A.I i)) (fun a : K => a • A.v) Ψ 1 1 :=
  ⟨A.zeros, h.1, h.2, one_mem _, one_mem _, fun _ _ => one_ne_zero⟩

theorem exists_S : ∃ S : (K → ℂ_[p]) →ₗ[ℂ_[p]] M p ι,
    ∀ Ψ, IsSchwartz Ψ → S Ψ = A.G.D.frac (fun i => A.q (A.I i)) (fun a : K => a • A.v) Ψ 1 1 := by
  obtain ⟨S, h⟩ := LinearMap.exists_extend (p := schwartzFunctions p K)
    ⟨⟨fun Ψ => A.G.D.frac (fun i => A.q (A.I i)) (fun a : K => a • A.v) Ψ 1 1, fun Ψ Φ => (A.ok Ψ.2).frac_add (A.ok Φ.2)⟩,
      fun c Ψ => (A.ok Ψ.2).frac_smul c⟩
  exact ⟨S, fun Ψ k => LinearMap.congr_fun h ⟨Ψ, k⟩⟩

def S : (K → ℂ_[p]) →ₗ[ℂ_[p]] M p ι := A.exists_S.choose

theorem S_eq (h : IsSchwartz Ψ) : A.S Ψ = A.G.D.frac (fun i => A.q (A.I i)) (fun a : K => a • A.v) Ψ 1 1 :=
  A.exists_S.choose_spec Ψ h

def shear (a : K) : M p (ι ⊕ ι) →L[ℂ_[p]] M p (ι ⊕ ι) :=
  (A.G.D.prod A.G.D).pull (A.G.D.prod A.G.D) fun x => (x.1 + a • x.2, x.2)
end Side

structure Pair (z : P.Roots p) (A : Side p K ι) (B : Side p K κ) where
  bij : Function.Bijective (Sum.elim A.I B.I)
  w : A.G.X × B.G.X → ℂ_[p]
  mem : w ∈ (A.G.D.prod B.G.D).holIn (CompletedUnramifiedIntegers p K)
  add_left : ∀ x x' y, w (x + x', y) = w (x, y) * w (x', y)
  add_right : ∀ x y y', w (x, y + y') = w (x, y) * w (x, y')
  smul : ∀ (a : K) x y, w (a • x, y) = w (x, a • y)
  log : ∀ x y, P.padicLogarithm (w (x, y)) = ∑ τ, A.q τ x * B.q τ y
  val : ∀ a : K, w (A.v, a • B.v) = psi z a

namespace Pair
variable {z : P.Roots p} {A : Side p K ι} {B : Side p K κ} (E : Pair z A B)

def symm : Pair z B A where
  bij := by convert E.bij.comp (Equiv.sumComm κ ι).bijective; funext i; cases i <;> rfl
  w x := E.w (x.2, x.1)
  mem := (Disc.isMor_snd.prod Disc.isMor_fst).comp_mem E.mem
  add_left _ _ _ := E.add_right _ _ _
  add_right _ _ _ := E.add_left _ _ _
  smul _ _ _ := (E.smul _ _ _).symm
  log _ _ := by simp only [E.log, mul_comm]
  val a := (E.smul _ _ _).trans (E.val a)

theorem mem_smul (a : K) : (fun x => E.w (x.1, a • x.2)) ∈ (A.G.D.prod B.G.D).holIn (CompletedUnramifiedIntegers p K) :=
  (Disc.isMor_fst.prod ((B.G.smul_mor a).comp Disc.isMor_snd)).comp_mem E.mem

def W (a : K) : M p (ι ⊕ κ) →L[ℂ_[p]] M p (ι ⊕ κ) := Symb.mulL (Disc.holIn_mono IsRingOfIntegersOfClosed.le (E.mem_smul a))
end Pair
end ArtinSoluble.C.Rec.FT
