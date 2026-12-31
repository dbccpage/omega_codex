import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Defs
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace AbelianisedLayerKummer

open B PadicSections.G.FiniteLevelTraceDefs

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

abbrev LayerFixedField (U : Subgroup (towerGaloisGroup₂ k L A l S)) : IntermediateField L (twT k L A l S) :=
  IntermediateField.fixedField U

def UnramifiedContinuousHom (U : Subgroup (towerGaloisGroup₂ k L A l S)) (q : ℕ) : Submodule (ZMod q) (U → ZMod q) :=
  ContinuousHomToZMod U q ⊓
  { carrier := {f | ∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 → ∀ u : U, (u : towerGaloisGroup₂ k L A l S) ∈ twStab W → f u = 0}
    add_mem' := by intro a b ha hb W hW u hu; simp [ha W hW u hu, hb W hW u hu]
    zero_mem' := by intro W hW u hu; rfl
    smul_mem' := by intro c a ha W hW u hu; simp [ha W hW u hu] }

def AbelianizedLayerData (p : ℕ) (Q : ℕ) (ps : twT k L A l S ≃+* twT k L A l S) (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S)
    (U : Subgroup (towerGaloisGroup₂ k L A l S)) : Prop :=
  p.Prime ∧ CharP k p ∧ IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ IsFunField k L ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A ∧ l.Prime ∧ (l : k) ≠ 0 ∧ S.Finite ∧ twFrob Q ps ∧
    (∀ g, twIsConj ps g (α g)) ∧ IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧ Stable α U

def Data (p : ℕ) (Q : ℕ) (ps : twT k L A l S ≃+* twT k L A l S) (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S)
    (U : Subgroup (towerGaloisGroup₂ k L A l S))
    (s : @ConstantPreservingAut₃ k (LayerFixedField U) _ _ (((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra)) : Prop :=
  AbelianizedLayerData p Q ps α U ∧
    letI : Algebra k (LayerFixedField U) := ((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra
    ∀ x : LayerFixedField U, ((s.σ x : LayerFixedField U) : twT k L A l S) = ps x

def TLs : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (p Q : ℕ) (ps : twT k L A l S ≃+* twT k L A l S)
    (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (U : Subgroup (towerGaloisGroup₂ k L A l S)),
    AbelianizedLayerData p Q ps α U →
    ∃ s : @ConstantPreservingAut₃ k (LayerFixedField U) _ _ (((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra),
      letI : Algebra k (LayerFixedField U) := ((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra
      ∀ x : LayerFixedField U, ((s.σ x : LayerFixedField U) : twT k L A l S) = ps x

def LayerIsFunctionField₃ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (p Q : ℕ) (ps : twT k L A l S ≃+* twT k L A l S)
    (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (hS : Stable α U)
    (s : @ConstantPreservingAut₃ k (LayerFixedField U) _ _ (((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra)),
    Data p Q ps α U s →
    letI : Algebra k (LayerFixedField U) := ((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra
    IsFunField k (LayerFixedField U) ∧ (∃ g : ℕ, IsGenus k (LayerFixedField U) g) ∧
      (∀ c : k, s.σ (algebraMap k (LayerFixedField U) c) = algebraMap k (LayerFixedField U) (c ^ Q)) ∧
      ∀ x : LayerFixedField U, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite

def LayerKummerMap₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (p Q : ℕ) (ps : twT k L A l S ≃+* twT k L A l S)
    (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (hS : Stable α U)
    (s : @ConstantPreservingAut₃ k (LayerFixedField U) _ _ (((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra)),
    Data p Q ps α U s → ∀ c : ℕ, 1 ≤ c →
    letI : Algebra k (LayerFixedField U) := ((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra
    ∃ e : Pic k (LayerFixedField U) → UnramifiedContinuousHom U (l ^ c),
      (∀ x y, x ∈ HR.pic0Set k (LayerFixedField U) → (l ^ c : ℕ) • x = 0 → y ∈ HR.pic0Set k (LayerFixedField U) →
        (l ^ c : ℕ) • y = 0 → e (x + y) = e x + e y) ∧
      (∀ x y, x ∈ HR.pic0Set k (LayerFixedField U) → (l ^ c : ℕ) • x = 0 → y ∈ HR.pic0Set k (LayerFixedField U) →
        (l ^ c : ℕ) • y = 0 → e x = e y → x = y) ∧
      (∀ f : UnramifiedContinuousHom U (l ^ c), ∃ x, x ∈ HR.pic0Set k (LayerFixedField U) ∧ (l ^ c : ℕ) • x = 0 ∧ e x = f) ∧
      ∀ x, x ∈ HR.pic0Set k (LayerFixedField U) → (l ^ c : ℕ) • x = 0 → ∀ u : U,
        (e (Pic.push s x)).1 u =
          (Q : ZMod (l ^ c)) * (e x).1 ⟨α.symm u, (hS (α.symm u)).mpr (by simp [u.2])⟩

def LayerHomFreeOfRankTwoGenus : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (p Q : ℕ) (ps : twT k L A l S ≃+* twT k L A l S)
    (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (hS : Stable α U)
    (s : @ConstantPreservingAut₃ k (LayerFixedField U) _ _ (((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra)),
    Data p Q ps α U s → ∀ c : ℕ, 1 ≤ c →
    letI : Algebra k (LayerFixedField U) := ((algebraMap L (LayerFixedField U)).comp (algebraMap k L)).toAlgebra
    ∀ (g : ℕ) (P : Polynomial ℤ), IsGenus k (LayerFixedField U) g → P.Monic → P.natDegree = 2 * g →
      (∀ a ∈ (P.map (Int.castRingHom ℂ)).roots, ‖a‖ ^ 2 = (Q : ℝ)) →
      HR.WeilFixedPlaceCount Q s P → HR.TateModuleCharpoly p g s P →
      ∃ (_ : Module.Free (ZMod (l ^ c)) (UnramifiedContinuousHom U (l ^ c))) (_ : Module.Finite (ZMod (l ^ c)) (UnramifiedContinuousHom U (l ^ c))),
      Module.finrank (ZMod (l ^ c)) (UnramifiedContinuousHom U (l ^ c)) = 2 * g ∧
      ∀ Aα : UnramifiedContinuousHom U (l ^ c) →ₗ[ZMod (l ^ c)] UnramifiedContinuousHom U (l ^ c),
        (∀ f (u : U), (Aα f).1 u = f.1 ⟨α u, (hS u).mp u.2⟩) →
        LinearMap.charpoly Aα = P.map (Int.castRingHom (ZMod (l ^ c)))

def SingleFunctionFieldTorsion : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k N : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field N] [Algebra k N],
    (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) → IsFunField k N →
    ∀ (g : ℕ), IsGenus k N g → ∀ (d : ℕ), 1 ≤ d → ∀ s : ConstantPreservingAut₃ k N,
    (∀ c : k, s.σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ d))) →
    (∀ x : N, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∀ P : Polynomial ℤ, P.Monic → P.natDegree = 2 * g → HR.WeilFixedPlaceCount (p ^ d) s P →
    ∀ PP : ValuationSubring HR.Qb, PP.valuation (p : HR.Qb) < 1 →
      Nat.card (Pic0Tors k N p) =
        p ^ (((P.map (Int.castRingHom HR.Qb)).roots.filter fun a => PP.valuation a = 1).card)

end AbelianisedLayerKummer
end G
end PadicSections
