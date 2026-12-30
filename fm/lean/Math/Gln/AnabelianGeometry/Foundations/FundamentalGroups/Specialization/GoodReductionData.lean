import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GeneralStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements


noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Pointwise

def GoodReductionData (l n g : ℕ) {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁)
    (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    {Lb Ab : Type} [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O) Lb] [Algebra Lb Ab]
    (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb)
    (r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb))
    (be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)) :
    Prop :=
  (∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W ↔ c ∈ O) ∧
  (∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
    GrdKeeps O φ → GrdKeeps O φ.symm → W.comap φ.toRingHom = W) ∧
  IsHyperbolicCurveData (IsLocalRing.ResidueField O) Lb Ab g Sb ∧
  Function.Surjective r ∧ (∀ a : W, r a = 0 ↔ W.valuation (a : twT k₁ L A l (Set.range S)) < 1) ∧
  (∀ (c : k₁) (hc : c ∈ O) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W),
    r ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O ⟨c, hc⟩))) ∧
  (∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : Lb, r ⟨_, h⟩ = algebraMap Lb _ y) ∧
  (∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap Lb _ y) ∧
  (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) ∧
  ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
    ∃ Wq : towerPlace (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
      twOverSet (IsLocalRing.ResidueField O) Lb {Sb i} _ Wq.1 ∧
      (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

def EndLift {K : Type} [Field K] (D : HE.Datum K) (O : ValuationSubring (AlgebraicClosure D.Om))
    (pt : O →+* HE.Cl K) (g : HE.GK K) (gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om) : Prop :=
  (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g • x)) ∧ (∀ y, gt y ∈ O ↔ y ∈ O) ∧
    ∀ y (h : y ∈ O) (h' : gt y ∈ O), pt ⟨gt y, h'⟩ = g (pt ⟨y, h⟩)

def CuspGroupsNontrivialNonconjugate {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (F : Subgroup E)
    (c : Fin n → F) : Prop :=
  (∀ i, (Subgroup.zpowers (c i)).topologicalClosure ≠ ⊥) ∧
  ∀ (i j : Fin n) (f f' : F), MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure =
    MulAut.conj f' • (Subgroup.zpowers (c j)).topologicalClosure → i = j

def CuspGroupsNonconjugateOfCurve : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → CuspGroupsNontrivialNonconjugate π.ker c

def LiftReducesOnTower : Prop :=
  ∀ (l n g : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁) (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O) Lb] [Algebra Lb Ab]
    (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb)
    (r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb))
    (be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)),
    GoodReductionData l n g S O W Sb r be →
  ∀ gt : k₁ ≃+* k₁, (∀ y, gt y ∈ O ↔ y ∈ O) →
  ∀ gh : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
    (∀ x : L, ∃ y : L, gh (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, gh.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : k₁, gh (algebraMap L _ (algebraMap k₁ L x)) = algebraMap L _ (algebraMap k₁ L (gt x))) →
  (∀ a : W, gh a ∈ W) ∧ (∀ a : W, gh.symm a ∈ W) ∧
  ∃ (ghb : twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb) ≃+*
      twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)) (θ : Lb ≃+* Lb),
    (∀ (a : W) (h : gh a ∈ W), r ⟨gh a, h⟩ = ghb (r a)) ∧
    (∀ y : Lb, ghb (algebraMap Lb _ y) = algebraMap Lb _ (θ y)) ∧
    (∀ (x : k₁) (hx : x ∈ O) (hx' : gt x ∈ O), θ (algebraMap _ Lb (IsLocalRing.residue O ⟨x, hx⟩)) =
      algebraMap _ Lb (IsLocalRing.residue O ⟨gt x, hx'⟩)) ∧
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E)
      (al : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* F) (e : E),
      MarkingIntertwinesConj F l S gh al e → MarkingIntertwinesConj F l Sb ghb (be.symm.trans al) e

def ReductionKeepsCusps : Prop :=
  ∀ (l n g : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁) (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O) Lb] [Algebra Lb Ab]
    (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb)
    (r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb))
    (be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)),
    GoodReductionData l n g S O W Sb r be → twBase k₁ L A l → twBase (IsLocalRing.ResidueField O) Lb Ab l →
    IsHyperbolicCurveData k₁ L A g S →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* F), IsInertiaMarking F c l S al → CuspGroupsNontrivialNonconjugate F c →
  ∀ (gt : k₁ ≃+* k₁) (gh : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S))
    (ghb : twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb) ≃+*
      twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)) (θ : Lb ≃+* Lb),
    (∀ y, gt y ∈ O ↔ y ∈ O) →
    (∀ x : L, ∃ y : L, gh (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, gh.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : k₁, gh (algebraMap L _ (algebraMap k₁ L x)) = algebraMap L _ (algebraMap k₁ L (gt x))) →
    KeepsS l S gh → (∀ a : W, gh a ∈ W) → (∀ a : W, gh.symm a ∈ W) →
    (∀ (a : W) (h : gh a ∈ W), r ⟨gh a, h⟩ = ghb (r a)) →
    (∀ y : Lb, ghb (algebraMap Lb _ y) = algebraMap Lb _ (θ y)) →
    ∀ i, (Sb i).1.comap θ.toRingHom = (Sb i).1

def FunctionFieldAutomorphismRigidity : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (p l n g : ℕ)
    (S : Fin n → HPlace k L), TowerCentraliserRigidity → UltralimitFunctionField.PicAll → IsAlgClosed k → CharP k p → p.Prime → l.Prime →
    l ≠ p → IsHyperbolicCurveData k L A g S →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F)
    (ψ₁ ψ₂ : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) (e₁ e₂ : E),
    (∀ x : L, ∃ y : L, ψ₁ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, ψ₁.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, ψ₂ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, ψ₂.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : k, ψ₁ (algebraMap L _ (algebraMap k L x)) = ψ₂ (algebraMap L _ (algebraMap k L x))) →
    MarkingIntertwinesConj F l S ψ₁ al e₁ → MarkingIntertwinesConj F l S ψ₂ al e₂ → e₂⁻¹ * e₁ ∈ F →
    ∀ y : L, ψ₁ (algebraMap L _ y) = ψ₂ (algebraMap L _ y)

def RelationIndependentOfLift : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n : ℕ)
    (S : Fin n → HPlace k L) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (F : Subgroup E) (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F)
    (ψ ψ' : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) (e : E),
    (∀ y : L, ψ (algebraMap L _ y) = ψ' (algebraMap L _ y)) → MarkingIntertwinesConj F l S ψ al e →
    ∃ f : F, MarkingIntertwinesConj F l S ψ' al (e * f)

def BaseChangePlaceUnique : Prop :=
  ∀ (ka Lb A' L' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field A'] [Algebra ka A'] [Field L']
    [Algebra A' L'], IsAlgClosed ka → IsAlgClosed A' → B.IsFunField ka Lb → B.IsFunField A' L' →
  ∀ jL : Lb →+* L', (∀ x : ka, jL (algebraMap ka Lb x) = algebraMap A' L' (algebraMap ka A' x)) →
    IntermediateField.adjoin A' (Set.range jL) = ⊤ →
  ∀ (x : HPlace ka Lb) (V V' : HPlace A' L'), V.1.comap jL = x.1 → V'.1.comap jL = x.1 → V = V'

def BaseChangeOfReducedAction : Prop :=
  ∀ (p l n g : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) (c : Fin n → π.ker),
    p.Prime → l.Prime → l ≠ p → UltralimitFunctionField.PicAll → TowerBaseChangeClosedFields → BaseChangePlaceUnique →
  ∀ (ka Lb Ab : Type) [Field ka] [Algebra ka (HE.Cl K)] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab], CharP ka p → IsAlgClosed ka →
  ∀ Sb : Fin n → HPlace ka Lb, IsHyperbolicCurveData ka Lb Ab g Sb →
  ∀ al : towerGaloisGroup₂ ka Lb Ab l (Set.range Sb) ≃ₜ* π.ker, IsInertiaMarking π.ker c l Sb al →
  ∀ θ : HE.GK K → Lb ≃+* Lb, (∀ g₁ g₂ y, θ (g₁ * g₂) y = θ g₁ (θ g₂ y)) →
    (∀ g₁ (x : ka), ∃ x' : ka, θ g₁ (algebraMap ka Lb x) = algebraMap ka Lb x' ∧
      algebraMap ka (HE.Cl K) x' = g₁ (algebraMap ka (HE.Cl K) x)) →
    (∀ g₁ i, (Sb i).1.comap (θ g₁).toRingHom = (Sb i).1) →
    (∀ y : Lb, IsOpen {g₁ : HE.GK K | θ g₁ y = y}) →
    (∀ (g₁ : HE.GK K) (ψ : twT ka Lb Ab l (Set.range Sb) ≃+* twT ka Lb Ab l (Set.range Sb)),
      (∀ y : Lb, ψ (algebraMap Lb _ y) = algebraMap Lb _ (θ g₁ y)) →
      ∃ e : E, π e = g₁ ∧ MarkingIntertwinesConj π.ker l Sb ψ al e) →
    CurveRealizationConclusion l n g π c

def ReducedActionOpenStabilizers : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ (D : HE.Datum K), D.PL = PL → HE.OmAx l D → HE.EvAx p D →
    ∀ (L₁ A₁ : Type) [Field L₁] [Field A₁] [Algebra (AlgebraicClosure D.Om) L₁] [Algebra L₁ A₁]
      (S₁ : Fin n → HPlace (AlgebraicClosure D.Om) L₁)
      (al : towerGaloisGroup₂ (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁) ≃ₜ* π.ker),
      CurveLinkData l n g π c D L₁ A₁ S₁ al →
    ∀ (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om))
      (pt : O →+* HE.Cl K), IsEquivariantLocalSpecialization D RR pi → IsSpecializationPlace D RR pi O pt → OpenSubgroupLiftsFixFinite →
    ∀ (W : ValuationSubring (twT (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁)))
      (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O) Lb] [Algebra Lb Ab]
      (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb)
      (r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb))
      (be : towerGaloisGroup₂ (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁) ≃ₜ*
        towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)),
      GoodReductionData l n g S₁ O W Sb r be →
    ∀ θ : HE.GK K → Lb ≃+* Lb, (∀ g₁ g₂ y, θ (g₁ * g₂) y = θ g₁ (θ g₂ y)) →
      (∀ g₁ gt gh, EndLift D O pt g₁ gt → IsCompatibleLift l n π S₁ al g₁ gt gh →
        ∀ (a : W) (h : gh a ∈ W) (y : Lb), r a = algebraMap Lb _ y → r ⟨gh a, h⟩ = algebraMap Lb _ (θ g₁ y)) →
      ∀ y : Lb, IsOpen {g₁ : HE.GK K | θ g₁ y = y}

end HR
end G
end PadicSections
