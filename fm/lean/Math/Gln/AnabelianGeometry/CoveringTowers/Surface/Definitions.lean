import Gln.AnabelianGeometry.CoveringTowers.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

def consequences {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (w : Γ) :
    Subgroup Γ :=
  (Subgroup.normalClosure {w}).topologicalClosure

section Consequences

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (w : Γ)

instance consequences_normal : (consequences w).Normal := Subgroup.is_normal_topologicalClosure _

theorem isClosed_consequences : IsClosed (consequences w : Set Γ) :=
  Subgroup.isClosed_topologicalClosure _

theorem mem_consequences : w ∈ consequences w :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)

variable {w} in
theorem consequences_le {N : Subgroup Γ} [N.Normal] (hN : IsClosed (N : Set Γ)) (hw : w ∈ N) :
    consequences w ≤ N :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by simpa)) hN

end Consequences

abbrev relator (p g : ℕ) : FreeProP p (Fin g ⊕ Fin g) := surfaceRelator (FreeProP.gen p)

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [DecidableEq ι] {D : Type} [Group D]
  [TopologicalSpace D]

structure Fox.IsDerivative (d : FreeProP p ι → ι → Iwasawa p (FreeProP p ι)) : Prop where
  continuous : Continuous d
  map_mul : ∀ u v, d (u * v) = d u + Iwasawa.of p u • d v
  map_gen : ∀ i, d (FreeProP.gen p i) = Pi.single i 1

def fox (π : FreeProP p ι →ₜ* D) (u : FreeProP p ι) (i : ι) : Iwasawa p D :=
  Iwasawa.map p π (Classical.epsilon Fox.IsDerivative u i)

def Fox.boundary [Fintype ι] (π : FreeProP p ι →ₜ* D) :
    (ι → Iwasawa p D) →ₗ[Iwasawa p D] Iwasawa p D :=
  Fintype.linearCombination (Iwasawa p D) fun i => Iwasawa.of p (π (FreeProP.gen p i)) - 1

def Fox.jacobian (π : FreeProP p ι →ₜ* D) (φ : FreeProP p κ →ₜ* FreeProP p ι) :
    Matrix κ ι (Iwasawa p D) :=
  .of fun j => fox π (φ (FreeProP.gen p j))

abbrev exponents (u : FreeProP p ι) : ι → ℤ_[p] := (FreeProP.abelianize p ι u).toAdd

def exponentMatrix (φ : FreeProP p κ →ₜ* FreeProP p ι) : Matrix ι κ ℤ_[p] :=
  .of fun i j => exponents (φ (FreeProP.gen p j)) i

structure IsQuadraticPart (q : FreeProP p ι → Matrix ι ι ℤ_[p]) : Prop where
  continuous : Continuous q
  map_mul : ∀ u v, q (u * v) = q u + q v + vecMulVec (exponents u) (exponents v)
  map_gen : ∀ i, q (FreeProP.gen p i) = 0

def quadraticPart : FreeProP p ι → Matrix ι ι ℤ_[p] := Classical.epsilon IsQuadraticPart

end MainClauses.AnabelianReciprocity.Tower
