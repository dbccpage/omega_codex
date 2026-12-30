import Gln.GaussianModel.AllRanks.Variety.AmbientSpace
import Gln.GaussianModel.AllRanks.Toric.Defs

noncomputable section

namespace Grand

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open Submodule (span)
open scoped Pointwise

namespace Variety

variable {K F I : Type} [OpField K] [OpField F] [Countable I] {U : Ultrafilter I}

abbrev late : Ultrafilter ℕ := hyperfilter ℕ

def iteratedPairUltrafilter : Ultrafilter (ℕ × ℕ) := late.bind fun n => late.map (n, ·)

theorem eventually_pair_iff_eventually_eventually {p : ℕ × ℕ → Prop} : (∀ᶠ q in iteratedPairUltrafilter, p q) ↔ ∀ᶠ n in late, ∀ᶠ i in late, p (n, i) := .rfl

theorem tendsto_fst_pairFilter : Tendsto Prod.fst (iteratedPairUltrafilter : Filter (ℕ × ℕ)) late := fun _ h => eventually_pair_iff_eventually_eventually.2 (by simpa using h)

theorem tendsto_snd_pairFilter : Tendsto Prod.snd (iteratedPairUltrafilter : Filter (ℕ × ℕ)) late := fun _ h => eventually_pair_iff_eventually_eventually.2 (.of_forall fun _ => h)

variable (K) in
abbrev Values := UltraPower K iteratedPairUltrafilter

instance [Consts K F] : Consts (UltraPower K U) (UltraPower F U) := ⟨UltraPower.map U (emb K F)⟩

instance [Consts K F] {κ} : Module (UltraPower F late) (Ambient K F iteratedPairUltrafilter κ) :=
  .compHom _ ((UltraPower.reindex (F := F) _ tendsto_fst_pairFilter).toRingHom.comp ev)

instance [Consts K F] {κ} : SMulCommClass (UltraPower F late) (Values K)ᵐᵒᵖ (Ambient K F iteratedPairUltrafilter κ) :=
  ⟨fun s => smul_comm (UltraPower.reindex _ tendsto_fst_pairFilter (ev s))⟩

abbrev algebraAlong (k : Type*) [Field k] [Algebra k K] (j : K →ₒ F) : Algebra k F :=
  (j.toRingHom.comp (algebraMap k K)).toAlgebra' fun a _ => Apart.commute <| .of_fixed fun g => by
    obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => algebraMap k K a) countable_empty (by simp)
    exact (map_smul j g _).symm.trans (congrArg j (u.mul_left_injective ((e 0).symm.trans (Algebra.commutes a θ).symm)))

instance instAlgebraUltraPower_gaussianModel {k : Type*} [Field k] [Algebra k F] : Algebra k (UltraPower F U) := algebraAlong k (UltraPower.diag U)

structure Pads (K : Type) [OpField K] (E : Type) [AddCommGroup E] [Module ℚ E] where
  F : Type
  [field : OpField F]
  [consts : Consts K F]
  [points : HasPoints K F]
  finite : Module.Finite ℚ E
  x : AddChar E F
  smul_x (g : 𝔖) (φ) : g • x φ = x φ
  H : Val E → ℝ
  polytope : IsPolytope H
  absorbs (φ) : ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G
  grid : ℕ → AddSubgroup E
  mem_grid (φ) : ∀ᶠ i in late, φ ∈ grid i
  finite_grid (i) (D : Val E → ℝ) : {φ ∈ grid i | ∀ G : Val E, G φ ≤ D G}.Finite
  base : ℕ → Set F
  finite_base (i) : (base i).Finite
  κ : ℕ → ℕ
  κ_pos (i) : 0 < κ i
  κ_top : Tendsto κ late atTop

attribute [instance] Pads.field Pads.consts Pads.points

namespace Pads

variable {E : Type} [AddCommGroup E] [Module ℚ E] (X : Pads K E) (D : Val E → ℝ)

instance instAlgebraF {k : Type*} [Field k] [Algebra k K] : Algebra k X.F := algebraAlong k (emb K X.F)

def pad (i : ℕ) : Set X.F := X.x '' {φ ∈ X.grid i | ∀ G : Val E, G φ ≤ D G} * X.base i

def defect (t : ℝ) (N : Set X.F) (i : ℕ) : ℝ := excess K (X.κ i) (tens N (X.pad (t • X.H) i)) (od '' X.pad (D + (2 * t) • X.H) i)

def sections : Filter (Set X.F) := 𝓟 {N | N.Finite} ⊓ ⨅ t > 0, ⨅ ε > 0, 𝓟 {N | ∀ᶠ i in late, X.defect D t N i ≤ ε}

abbrev Lim : Type := UltraPower X.F late

def unit : AddChar E X.Lim := (UltraPower.diag late).toRingHom.toMonoidHom.compAddChar X.x

abbrev Amb : Type := Ambient K X.F iteratedPairUltrafilter (X.κ ·.2)

def space : Submodule (Values K)ᵐᵒᵖ X.Amb := Rk.closure (Ambient.lim _ _ fun q => span _ (ev '' (od '' X.pad D q.2)))

def Γ : Submodule (Values K)ᵐᵒᵖ X.Amb := ⨅ t > (0 : ℝ), X.space (D + t • X.H)

def vol : ℝ := (Rk (X.Γ D) ⊥).toReal

def 𝒜 : AddSubgroup X.Lim where
  carrier := {s | ∀ D', ∀ ξ ∈ X.Γ D', s • ξ ∈ X.Γ (D + D')}
  zero_mem' := by simp
  add_mem' {s t} h k D' ξ m := add_smul s t ξ ▸ add_mem (h D' ξ m) (k D' ξ m)
  neg_mem' := by simp

structure Axioms : Prop where
  stable (t : ℚ) : 0 < t → ∃ v > 0, ∀ Λ > 0, Tendsto (fun i => excess K (X.κ i * Λ) (X.pad ((t : ℝ) • X.H) i) ∅) late (𝓝 (min 1 (v / Λ)))
  narrow : Tendsto X.base late (X.sections 0)
  growth {U : Set (Set X.F)} : U ∈ X.sections 0 → ∀ n : ℕ, ∀ δ > 0, ∃ e C, ∀ᶠ i in late, ∃ μ ≥ 1, ∃ R : Ray K X.F e μ δ,
    R.prod ∈ U ∧ excess K (C * μ) (tens (X.pad ((n : ℝ) • X.H) i) R.prod) ∅ ≤ δ

end Pads

end Variety

structure Variety (K : Type) [OpField K] (E : Type) [AddCommGroup E] [Module ℚ E] (d : ℕ) extends Variety.Pads K E where
  axioms : toPads.Axioms
  numbers : Numbers E d
  vol_eq {D} : IsPolytope D → toPads.vol D = numbers.num (Chow.of D ^ d) / d.factorial

end Grand
