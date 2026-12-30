import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace CurveTraceFormula

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}
  {O : Type} [CommRing O] {R : Type} [AddCommGroup R] [Module O R]

def dualRep (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) :
    Representation O (towerGaloisGroup₂ k L A l S) (Module.Dual O R) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_inv_rev, Module.End.mul_apply]

def Z1 (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) : Submodule O (towerGaloisGroup₂ k L A l S → Module.Dual O R) where
  carrier := {z | (∀ g h, z (g * h) = z g + dualRep ρ g (z h)) ∧
    ∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, z u ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Module.Dual O R))}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun g h => by simp [ha, hb, map_add]; abel, fun c => ?_⟩
    obtain ⟨U, hU, hU'⟩ := ha' c
    obtain ⟨V, hV, hV'⟩ := hb' c
    refine ⟨U ⊓ V, ?_, fun u hu => Submodule.add_mem _ (hU' u hu.1) (hV' u hu.2)⟩
    exact IsOpen.inter hU hV
  zero_mem' := ⟨fun g h => by simp, fun c => ⟨⊤, isOpen_univ, fun u _ => by simp⟩⟩
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    refine ⟨fun g h => by simp [ha, map_smul, smul_add], fun c => ?_⟩
    obtain ⟨U, hU, hU'⟩ := ha' c
    exact ⟨U, hU, fun u hu => Submodule.smul_mem _ r (hU' u hu)⟩

def phFix (ph : twT k L A l S ≃+* twT k L A l S) (x : HPlace k L) : Prop :=
  ∀ a b : L, ph (algebraMap L _ a) = algebraMap L _ b → (a ∈ x.1 ↔ b ∈ x.1)

def lies (W : towerPlace k L A l S) (x : HPlace k L) : Prop :=
  W.1.comap (algebraMap L (twT k L A l S)) = x.1

def keeps (ph : twT k L A l S ≃+* twT k L A l S) (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    Prop :=
  ∀ a, g (ph a) ∈ W.1 ↔ a ∈ W.1

def Stmt : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (Φ : R ≃ₗ[O] R),
    IsAlgClosed k → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
    (l : k) ≠ 0 → twHypS S → S.Nonempty → twFrob Q ph →
    (∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O R)) →
    (∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v)) →
    {x : HPlace k L | x ∉ S ∧ phFix ph x}.Finite ∧
    (Module.Free O (Z1 ρ) ∧ Module.Finite O (Z1 ρ)) ∧
    (∃ T : Z1 ρ →ₗ[O] Z1 ρ, ∀ z g g', twIsConj ph g g' →
      (T z).1 g' = (Φ.symm : R →ₗ[O] R).dualMap (z.1 g)) ∧
    (∃ (W : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
      ∀ x, x ∉ S → phFix ph x → lies (W x) x ∧ keeps ph (gx x) (W x)) ∧
    ∀ (T : Z1 ρ →ₗ[O] Z1 ρ), (∀ z g g', twIsConj ph g g' →
      (T z).1 g' = (Φ.symm : R →ₗ[O] R).dualMap (z.1 g)) →
    ∀ (W : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
      (∀ x, x ∉ S → phFix ph x → lies (W x) x ∧ keeps ph (gx x) (W x)) →
      ∑ᶠ x ∈ {x : HPlace k L | x ∉ S ∧ phFix ph x},
          LinearMap.trace O _ (dualRep ρ (gx x) ∘ₗ (Φ.symm : R →ₗ[O] R).dualMap) =
        (Q : O) * (LinearMap.trace O _ (Φ.symm : R →ₗ[O] R).dualMap - LinearMap.trace O _ T)

end CurveTraceFormula
end G
end PadicSections
