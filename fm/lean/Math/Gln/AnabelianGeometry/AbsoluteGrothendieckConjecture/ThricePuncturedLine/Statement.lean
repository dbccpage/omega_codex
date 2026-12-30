import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.GenusZeroStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs

namespace AbsoluteGrothendieck.ThricePuncturedLine
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.FreeProPHodgeTateWeights (isContinuousHomToCp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase)
noncomputable section

def Reg (l : ℕ) : Prop := ∀ (K L : Type) [Field K] [NumberField K] [IsCyclotomicExtension {l} ℚ K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L], Module.finrank K L = l →
    ∃ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), ¬ Algebra.IsUnramifiedAt (𝓞 K) P
def RegularityStatement : Prop := Reg 3 ∧ Reg 5 ∧ Reg 7

section
variable {k : Type} [Field k]
def Dec (O : ValuationSubring (Kb k)) : Subgroup (AbsGaloisGroup₂ k) where
  carrier := {σ | ∀ z : Kb k, z ∈ O ↔ σ z ∈ O}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {a b} ha hb z => (hb z).trans (ha (b z))
  inv_mem' := fun {a} ha z => by
    have h := ha (a⁻¹ z)
    have e : a (a⁻¹ z) = z := a.apply_symm_apply z
    rw [e] at h
    exact h.symm
def Inr (O : ValuationSubring (Kb k)) : Subgroup (AbsGaloisGroup₂ k) where
  carrier := {σ | σ ∈ Dec O ∧ ∀ z ∈ O, σ z - z ∈ O.nonunits}
  one_mem' := ⟨(Dec O).one_mem, fun z _ => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨(Dec O).mul_mem ha.1 hb.1, fun z hz => by
    have h := O.nonunits.add_mem (ha.2 (b z) ((hb.1 z).1 hz)) (hb.2 z hz)
    rwa [sub_add_sub_cancel] at h⟩
  inv_mem' := fun {a} ha => ⟨(Dec O).inv_mem ha.1, fun z hz => by
    have h := O.nonunits.neg_mem (ha.2 (a⁻¹ z) (((Dec O).inv_mem ha.1 z).1 hz))
    have e : a (a⁻¹ z) = z := a.apply_symm_apply z
    rwa [e, neg_sub] at h⟩
variable (k) in
def Hmu (l : ℕ) : Subgroup (AbsGaloisGroup₂ k) where
  carrier := {σ | ∀ z : Kb k, z ^ l = 1 → σ z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb z h => by rw [AlgEquiv.mul_apply, hb z h, ha z h]
  inv_mem' := fun {a} ha z h => by
    have h1 : a⁻¹ (a z) = z := a.symm_apply_apply z
    rwa [ha z h] at h1
end

variable (l : ℕ) [Fact l.Prime]

section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def G1E (pr : E →* AbsGaloisGroup₂ k) (ι : Kb k →+* Qb l) : Prop :=
  ∀ V : Subgroup pr.ker, IsOpen (V : Set pr.ker) → ∀ φ : V → ℂ_[l], isContinuousHomToCp l V φ → φ ∈ Submodule.span ℂ_[l]
    {ψ : V → ℂ_[l] | isContinuousHomToCp l V ψ ∧ ∃ (n : ℤ) (U : Subgroup (Gam pr l ι)), IsOpen (U : Set (Gam pr l ι)) ∧
      ∀ g ∈ U, (g : E × padicAbsGaloisGroup l).2 ∈ padicInertiaSubgroup l → ∀ (u : V) (y : pr.ker),
        (y : E) = (g : E × padicAbsGaloisGroup l).1 * ((u : pr.ker) : E) * (g : E × padicAbsGaloisGroup l).1⁻¹ →
        ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = AbsoluteGrothendieck.L0.chi l (g : E × padicAbsGaloisGroup l).2 ^ n * (g : E × padicAbsGaloisGroup l).2 • ψ u}
def CjP (pr : E →* AbsGaloisGroup₂ k) (x : pr.ker) (h : ℤ_[l]ˣ) (a : E) : Prop :=
  ∃ f y : pr.ker, IsPadicPower₂ l x (h : ℤ_[l]) y ∧ a = ((f * y * f⁻¹ : pr.ker) : E)
def IsProLTripodExtension (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι →
    ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, Continuous π ∧ Function.Surjective π ∧
      (∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) ∧
      (∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ InL l k (![0, 1] : Fin 2 → k) γ) ∧
      (∀ c : Fin 2, (∃ ν : Ω ≃ₐ[RatFunc k] Ω,
          Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω ((![0, 1] : Fin 2 → k) c)) ν) ∧
        ∀ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω ((![0, 1] : Fin 2 → k) c)) ν →
          CjP l pr (x c.castSucc) h (π ν)) ∧
      (∃ ν : Ω ≃ₐ[RatFunc k] Ω, CanI k (fun M : ℕ+ => ι (ε M)) ν) ∧
      ∀ ν : Ω ≃ₐ[RatFunc k] Ω, CanI k (fun M : ℕ+ => ι (ε M)) ν → CjP l pr (x 2) h (π ν)
end

def MarkedExtensionUnramifiedOutsidePrime : Prop := ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ ℚ) (z : Fin 2 → pr.ker) (q : ℕ) (O : ValuationSubring (Kb ℚ)) (e : E),
    IsMarkedExtension₂ l (chi l ℚ) pr z → Fre l z → q.Prime → q ≠ l → (q : Kb ℚ) ∈ O.nonunits → pr e ∈ Inr O →
    ∃ u : pr.ker, ∀ f : pr.ker, MulAut.conjNormal e f = u * f * u⁻¹
def DecompositionGroupSurjects : Prop := Reg l → ∀ (N : Subgroup (AbsGaloisGroup₂ ℚ)) (O : ValuationSubring (Kb ℚ)), N.Normal →
    IsClosed (N : Set (AbsGaloisGroup₂ ℚ)) →
    (∀ (q : ℕ) (O' : ValuationSubring (Kb ℚ)), q.Prime → q ≠ l → (q : Kb ℚ) ∈ O'.nonunits → Inr O' ≤ N) →
    (∀ V : Subgroup (AbsGaloisGroup₂ ℚ), V.Normal → IsOpen (V : Set (AbsGaloisGroup₂ ℚ)) → N ≤ V → ∃ a : ℕ, V.relIndex (Hmu ℚ l) = l ^ a) →
    (l : Kb ℚ) ∈ O.nonunits → Dec O ⊔ N = ⊤
def ThricePuncturedLineConclusion : Prop := ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ ℚ) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (ι : Kb ℚ →+* Qb l),
    ProP l pr.ker → MarkSys l α β x → IsMarkedExtension₂ l (chi l ℚ) pr x → G1E l pr ι →
    ∀ ε : ℕ+ → Kb ℚ, Eps ε → ∃ h : ℤ_[l]ˣ, IsProLTripodExtension l pr x ε h
def RegularPrimeTheorem : Prop := l ≠ 2 → Reg l → ThricePuncturedLineConclusion l
def ThreePointLineInstance : Prop := l ≠ 2 → ∀ ι : Kb ℚ →+* Qb l,
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ ℚ) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker),
      ProP l pr.ker ∧ MarkSys l α β x ∧ IsMarkedExtension₂ l (chi l ℚ) pr x ∧ G1E l pr ι
omit [Fact l.Prime] in
def ThreePointLineSmallPrimes : Prop := ∀ (l : ℕ) [Fact l.Prime], l = 3 ∨ l = 5 ∨ l = 7 → ThricePuncturedLineConclusion l

end
end AbsoluteGrothendieck.ThricePuncturedLine
