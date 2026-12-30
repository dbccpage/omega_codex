import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

section EndV

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def LinkB (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) : Prop :=
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ PtNorm (aU u) ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (aU u i) = aU u i) ∧
    ∃ al : MarkedLineGaloisGroup l (aU u) ≃ₜ* π.ker, Mark π.ker c l (aU u) al ∧
    ∃ ph : MarkedLineTower l (aU u) ≃+* MarkedLineTower l (aU u), FixesLineCoordinate l (aU u) ph ∧ ActsAsPowOnConstants l (aU u) (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l (aU u) ph al e) ∧
  PtNorm t ∧ (∀ (g : HE.GK K) i, Option.map (fun x => g • x) (t i) = t i) ∧
  (∀ i, (∀ x ∈ t i, x ∈ D.R i0) ∧
    HE.AA D fun u => Option.map (D.ev i0 u) (t i) = Option.map Subtype.val (aU u i)) ∧
  (∀ x : D.Om, ∃ P : Polynomial D.Om, P ≠ 0 ∧
    (∀ j, P.coeff j ∈ Subfield.closure {y | ∃ i, y ∈ t i}) ∧ P.eval x = 0) ∧
  Mark π.ker c l (aStar n t) al ∧
    ∀ (g : HE.GK K) (gh : MarkedLineTower l (aStar n t) ≃+* MarkedLineTower l (aStar n t)), FixesLineCoordinate l (aStar n t) gh →
      (∀ y : AlgebraicClosure D.Om, ∃ y', gh (cM l (aStar n t) y) = cM l (aStar n t) y') →
      (∀ x : D.Om, gh (cM l (aStar n t) (algebraMap D.Om _ x)) = cM l (aStar n t) (algebraMap D.Om _ (g • x))) →
      ∃ e : E, π e = g ∧ Rel π.ker l (aStar n t) gh al e

theorem link_iff (D : HE.Datum K) : Link p l n π c PL D ↔
    ∃ aU t i0 al, LinkB p l n π c PL D aU t i0 al := by
  constructor
  · rintro ⟨aU, t, i0, h1, h2, h3, h4, h5, al, h6, h7⟩
    exact ⟨aU, t, i0, al, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨aU, t, i0, al, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨aU, t, i0, h1, h2, h3, h4, h5, al, h6, h7⟩

def IsEquivariantLocalSpecialization (D : HE.Datum K) (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K) : Prop :=
  (∀ (g : HE.GK K) (x : D.Om), g • x ∈ RR ↔ x ∈ RR) ∧ IsLocalHom pi ∧
    ∀ (g : HE.GK K) (x : RR) (h : g • (x : D.Om) ∈ RR), pi ⟨_, h⟩ = g (pi x)

end EndV

open Classical in
def redPt {k₁ A : Type} [Field k₁] [Field A] (O : ValuationSubring k₁) (pt : O →+* A) :
    Option k₁ → Option A
  | none => none
  | some y => if h : y ∈ O then some (pt ⟨y, h⟩) else none


def IsSpecializationPlace {K : Type} [Field K] (D : HE.Datum K) (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K)
    (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K) : Prop :=
  IsLocalHom pt ∧
  (∀ x : D.Om, ∀ hx : x ∈ RR, ∃ h : algebraMap D.Om (AlgebraicClosure D.Om) x ∈ O, pt ⟨_, h⟩ = pi ⟨x, hx⟩) ∧
  (∀ f : Polynomial (HE.Cl K), 1 ≤ f.natDegree → (∀ j, f.coeff j ∈ Set.range pt) →
    ∃ z ∈ Set.range pt, f.eval z = 0) ∧
  ∀ g : HE.GK K, ∃ gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om,
    (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g • x)) ∧ (∀ y, gt y ∈ O ↔ y ∈ O) ∧
    ∀ y (h : y ∈ O) (h' : gt y ∈ O), pt ⟨gt y, h'⟩ = g (pt ⟨y, h⟩)

def aBar {K : Type} [Field K] {n : ℕ} {D : HE.Datum K} (O : ValuationSubring (AlgebraicClosure D.Om))
    (pt : O →+* HE.Cl K) (t : Fin n → Option D.Om) : Fin n → Option (HE.Cl K) :=
  fun i => redPt O pt (aStar n t i)

def FirstStepStatement : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
      (pi : RR →+* HE.Cl K), D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → IsEquivariantLocalSpecialization D RR pi →
    ∃ O pt, IsSpecializationPlace D RR pi O pt

def ReducedCuspsDistinctNormedFixed : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
      (pi : RR →+* HE.Cl K), D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → IsEquivariantLocalSpecialization D RR pi →
    ∀ O pt, IsSpecializationPlace D RR pi O pt → PtNorm (aBar O pt t) ∧ ∀ (g : HE.GK K) i, Option.map (⇑g) (aBar O pt t i) = aBar O pt t i

def GaussReductionDeckIso : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
      (pi : RR →+* HE.Cl K), D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → IsEquivariantLocalSpecialization D RR pi →
    ∀ O pt, IsSpecializationPlace D RR pi O pt → PtNorm (aBar O pt t) →
    ∃ β : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* MarkedLineGaloisGroup l (aBar O pt t), Mark π.ker c l (aBar O pt t) (β.symm.trans al) ∧
      ∀ (g : HE.GK K) (gh : MarkedLineTower l (aBar O pt t) ≃+* MarkedLineTower l (aBar O pt t)), FixesLineCoordinate l _ gh →
        (∀ x : HE.Cl K, gh (cM l _ x) = cM l _ (g x)) →
        ∃ gh' : MarkedLineTower l (aStar n t) ≃+* MarkedLineTower l (aStar n t), FixesLineCoordinate l _ gh' ∧
          (∀ y : AlgebraicClosure D.Om, ∃ y', gh' (cM l (aStar n t) y) = cM l (aStar n t) y') ∧
          (∀ x : D.Om, gh' (cM l (aStar n t) (algebraMap D.Om _ x)) = cM l (aStar n t) (algebraMap D.Om _ (g • x))) ∧
          ∃ δ : MarkedLineGaloisGroup l (aBar O pt t), ∀ τ τ', twIsConj gh τ τ' → twIsConj gh' (β.symm τ) (β.symm (δ * τ' * δ⁻¹))


theorem f4R_of (h1 : FirstStepStatement) (hD : ReducedCuspsDistinctNormedFixed) (hE : GaussReductionDeckIso) : F4R := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy D hDP hR hL hP
  obtain ⟨aU, t, i0, al, hLB⟩ := (link_iff p l n π c PL D).1 hL
  obtain ⟨RR, hRR, pi, hloc, heq⟩ := hP
  have hPB : IsEquivariantLocalSpecialization D RR pi := ⟨hRR, hloc, heq⟩
  obtain ⟨O, pt, hV⟩ := h1 p l n ka K E π c S PL hy D aU t i0 al RR pi hDP hR hLB hPB
  obtain ⟨hN, hfix⟩ := hD p l n ka K E π c S PL hy D aU t i0 al RR pi hDP hR hLB hPB O pt hV
  obtain ⟨β, hM, hc⟩ := hE p l n ka K E π c S PL hy D aU t i0 al RR pi hDP hR hLB hPB O pt hV hN
  refine ⟨aBar O pt t, hN, hfix, β.symm.trans al, hM, ?_⟩
  intro g gh hT hg
  obtain ⟨gh', hT', hk, hO', δ, hδ⟩ := hc g gh hT hg
  obtain ⟨e, he, hRel⟩ := hLB.2.2.2.2.2.2 g gh' hT' hk hO'
  refine ⟨((al (β.symm δ) : π.ker) : E)⁻¹ * e, ?_, ?_⟩
  · have h0 : π ((al (β.symm δ) : π.ker) : E) = 1 := (al (β.symm δ)).2
    rw [map_mul, map_inv, h0, inv_one, one_mul, he]
  · intro τ τ' hc'
    have h := hRel _ _ (hδ τ τ' hc')
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h
    change ((al (β.symm τ') : π.ker) : E) = _ * ((al (β.symm τ) : π.ker) : E) * _
    set A : E := ((al (β.symm δ) : π.ker) : E)
    set T' : E := ((al (β.symm τ') : π.ker) : E)
    rw [show T' = A⁻¹ * (A * T' * A⁻¹) * A by group, h]
    group

end HR
end G
end PadicSections
