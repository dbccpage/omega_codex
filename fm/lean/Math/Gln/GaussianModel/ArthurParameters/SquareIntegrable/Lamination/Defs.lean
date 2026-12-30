import Gln.GaussianModel.Ramanujan.Laminations.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs

namespace RamanujanBound.Variety.Covering

open CategoryTheory TensorProduct

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] (C : X.Covering Γ) {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω)
  [MulAction Γ Ω] [𝒞.Invariant Γ] {K : Type} [Field K] {p : ℕ}

structure Operands where
  N : X.Mod
  flat : X.FlatOn .univ N
  resolvable : N.Resolvable
  e : 𝒞 → C.Germs N
  e_mem (B : 𝒞) : e B ∈ C.formal N 0
  e_sup {A B : 𝒞} : Disjoint A B → e (A ⊔ B) = e A + e B
  e_shift (γ : Γ) (B : 𝒞) : C.shift γ (e (γ • B)) = e B

variable {C 𝒞} in
structure Operands.Symbols (E : C.Operands 𝒞) (c : X.Form) (ι : k →+* K) (D : LenCat K) (F : Fld p) extends RandomOps Γ 𝒞 ι D F where
  σ : E.N →ₗ[X.A] C.Germs (X.A ⊗[k] R)
  σ_mem {g m} : m ∈ E.N.deg g → σ m ∈ C.formal (X.const R) (g + c.deg)
  σ_shift (γ : Γ) (m : E.N) : C.shift γ (σ m) = C.mapGerms ((move γ).baseChange X.A) (σ m)
  σ_e (B : 𝒞) : C.bind σ (E.e B) = C.toGerms (c.val ⊗ₜ col B)

structure Laminates (F : Fld p) extends C.Operands 𝒞 where
  (c c' : X.Form)
  frameDeg : X.G
  c_ne : c.val ∉ X.torsion X.A
  c'_ne : c'.val ∉ X.torsion X.A
  symbols {K : Type} [Field K] (ι : k →+* K) (D : LenCat K) : D.Over F → Nonempty (toOperands.Symbols c ι D F)
  label {K : Type} [Field K] (ι : k →+* K) (D : LenCat K) : D.Over F → ∃ L : C.Label 𝒞 c' ι D F, L.deg = frameDeg

class IsWeakLamination : Prop where
  projective : X.Projective
  integral : X.Integral
  weakLef : X.WeakLefschetz₃ C.I
  entropy : 𝒞.FiniteEntropy Γ
  out (p : ℕ) [Fact p.Prime] [CharP k p] : ∃ F : Fld p, IsHard F.L ∧ Nonempty (C.Laminates 𝒞 F)

end RamanujanBound.Variety.Covering
