import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE


variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev LetterTuple (X : Src K) : Type := Idx X.J X.t → Fin (qq X)

def xu (X : Src K) (u : List (LetterTuple X)) : Idx X.J X.t → ℕ :=
  fun i => ∑ pos : Fin u.length, ((u.get pos) i).val * qq X ^ (pos : ℕ)

def hx (X : Src K) (x : Idx X.J X.t → ℕ) : K := ∏ i, X.h i ^ x i

abbrev WittRingOfSource (X : Src K) (om : TeichmullerMapData X.k p) : Type := TeichmullerWittSubring X.k om (qq X)

def TraceFormulaOnWittModel (X : Src K) (om : TeichmullerMapData X.k p) (S' : Set (ValuationSubring K))
    (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) : Prop :=
  ∀ κ (u : List (LetterTuple X)), κ ≤ u.length → ∀ m, 1 ≤ m →
    ∀ hst : ∀ x ∈ Md.L κ, (Md.ModelWordOperator κ u ^ m) x ∈ Md.L κ,
    ∃ tt : WittRingOfSource X om, LinearMap.trace _ _ ((Md.ModelWordOperator κ u ^ m).restrict hst) =
        Ideal.Quotient.mk _ tt ∧
      ‖(tt : PadicAlgCl p) + sm X.k om S' (qq X ^ u.length) m (hx X (xu X u))‖ ≤
        ‖(p : PadicAlgCl p) ^ κ‖

abbrev SiV (X : Src K) : Type := Fin 3 → Fin (qq X)

def prj (X : Src K) (j : Fin X.J) (d : LetterTuple X) : SiV X := fun w => d (Sum.inl (j, w))


def BackgroundLetterSet (X : Src K) : Set (SiV X) :=
  {d | ((d 1).val = 0 ∧ (d 2).val = qq X - 1) ∨ ((d 1).val = qq X - 1 ∧ (d 2).val = 0) ∨
    ((d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1)}

def GapLetters (X : Src K) : Set (SiV X) :=
  {d | ((d 0).val = qq X - 1 ∧ (d 1).val = 1 ∧ (d 2).val = qq X - 1) ∨
    ((d 0).val = 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1) ∨
    ((d 0).val = qq X - 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = 1) ∨
    ((d 0).val = qq X - 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1)}

def Slj (X : Src K) (j : Fin X.J) : Set (LetterTuple X) :=
  {d | prj X j d ∈ GapLetters X ∧ ∀ j', j' ≠ j → prj X j' d ∈ BackgroundLetterSet X}

def IsAdditiveModMaximalIdeal {k : Type} [Field k] (om : TeichmullerMapData k p) : Prop :=
  ∀ x y, ‖om.om (x + y) - om.om x - om.om y‖ < 1

def xv (X : Src K) (u : List (SiV X)) : Fin 3 → ℕ :=
  fun w => ∑ pos : Fin u.length, ((u.get pos) w).val * qq X ^ (pos : ℕ)

def TrV (X : Src K) (om : TeichmullerMapData X.k p) (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) : Prop :=
  ∀ κ (u : List (SiV X)), κ ≤ u.length → 0 < xv X u 1 → 0 < xv X u 2 → ∀ m, 1 ≤ m →
    ∀ hst : ∀ x ∈ Mv.L κ, (Mv.ModelWordOperator κ u ^ m) x ∈ Mv.L κ,
    ∃ tt : W0, LinearMap.trace _ _ ((Mv.ModelWordOperator κ u ^ m).restrict hst) = Ideal.Quotient.mk _ tt ∧
      ‖(tt : PadicAlgCl p) + sm (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ u.length) m
          (fz X.k X.c (xv X u))‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖

def WRing (X : Src K) (om : TeichmullerMapData X.k p) (W0 : Subring (PadicAlgCl p)) : Prop :=
  W0 ≤ TeichmullerWittSubring X.k om (qq X) ∧ (∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ W0) ∧ ¬ IsUnit (p : W0) ∧ ∀ x : W0, IsUnit x ∨ (p : W0) ∣ x

variable {X : Src K} {om : TeichmullerMapData X.k p} {W0 : Subring (PadicAlgCl p)}

def FFv (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (Sl : Set (SiV X)) (B : ∀ κ, Mv.L κ →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] Mv.L κ) : Prop :=
  ∀ κ₀, ∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ ∀ κ ≤ κ₀,
    ∀ x : Mv.L κ, (B κ x : Mv.A κ) = Mv.ModelWordOperator κ u x

def TgtV (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) : Prop :=
  (∃ Lr : Submodule (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (Mv.A 1), Lr ≤ Mv.L 1 ∧ Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) Lr = 2 ∧
    (∀ d, ∀ x ∈ Lr, Mv.T d 1 x ∈ Lr) ∧ (∀ d ∈ GapLetters X, Set.BijOn (Mv.T d 1) Lr Lr) ∧
    (∀ u : List (SiV X), u ≠ [] → (∀ d ∈ u, d ∈ BackgroundLetterSet X) → ∃ x ∈ Lr, Mv.ModelWordOperator 1 u x ≠ 0) ∧
    (∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ BackgroundLetterSet X) ∧
      Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (TruncatedWittModel.StabOn (Mv.ModelWordOperator 1 u) (Mv.L 1)) = 1) ∧
    ∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ GapLetters X) ∧ TruncatedWittModel.StabOn (Mv.ModelWordOperator 1 u) (Mv.L 1) = Lr) ∧
  ∀ e, FFv Mv (GapLetters X) e → (∀ κ, e κ * e κ = e κ) →
    Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (e 1)) = 2 →
    ∀ κ (a : LinearMap.range (e κ) →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] LinearMap.range (e κ)), LinearMap.det a = 1 →
      ∃ g, FFv Mv (GapLetters X) g ∧ ∀ x : LinearMap.range (e κ), e κ (g κ (e κ x)) = (a x : Mv.L κ)

def TgtEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∃ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 ∧ Mv.IsNonemptyWordModel ∧ TrV X om W0 Mv ∧ TgtV Mv

def FFm (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (Sl : Set (LetterTuple X))
    (B : ∀ κ, Md.L κ →ₗ[TruncatedWittModel.PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ] Md.L κ)
    (Bv : Fin X.J → ∀ κ, Mv.L κ →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] Mv.L κ) : Prop :=
  ∀ κ₀, ∃ u : List (LetterTuple X), u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ ∀ κ ≤ κ₀,
    (∀ x : Md.L κ, (B κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
    ∀ j (x : Mv.L κ), (Bv j κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (prj X j)) x

def LetterConditionOnModels (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (Sl : Set (LetterTuple X))
    (j : Fin X.J) : Prop :=
  ∃ e ev kk kv, FFm Md Mv Sl e ev ∧ FFm Md Mv Sl kk kv ∧
    (∀ κ, e κ * e κ = e κ ∧ e κ * kk κ * e κ = kk κ) ∧
    (∀ j' κ, ev j' κ * ev j' κ = ev j' κ ∧ ev j' κ * kv j' κ * ev j' κ = kv j' κ) ∧
    (∀ g gv, FFm Md Mv Sl g gv → ∃ h hv, FFm Md Mv Sl h hv ∧
      ∀ κ, (e κ * h κ * e κ) * (e κ * g κ * e κ) = e κ ∧
        ∀ j', (ev j' κ * hv j' κ * ev j' κ) * (ev j' κ * gv j' κ * ev j' κ) = ev j' κ) ∧
    Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev j 1)) = 2 ∧
    (∀ j', j' ≠ j → Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev j' 1)) = 1) ∧
    (∃ κ, ∀ r : TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ, kv j κ ≠ r • ev j κ) ∧
    ∀ (u : List (LetterTuple X)) κ, ∀ hst : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ,
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * kk κ) =
        LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * e κ)

def ModelsAfterBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X → Free X →
    (∀ om : TeichmullerMapData X.k p, HypR X om) →
    ∃ (K₂ : Type) (_ : Field K₂) (X₂ : Src K₂), SrcAx p X₂ ∧ Far X₂ ∧ Ind X₂ ∧
      (∀ om : TeichmullerMapData X₂.k p, HypR X₂ om) ∧ ∃ om : TeichmullerMapData X₂.k p, IsAdditiveModMaximalIdeal om ∧
      ∃ Md : TruncatedWittModel.Model (WittRingOfSource X₂ om) (p : WittRingOfSource X₂ om) (LetterTuple X₂), Md.IsNonemptyWordModel ∧ TraceFormulaOnWittModel X₂ om X₂.S Md ∧
        ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X₂)),
          WRing X₂ om W0 → Mv.IsNonemptyWordModel → TrV X₂ om W0 Mv → TgtV Mv → ∀ j, LetterConditionOnModels Md Mv (Slj X₂ j) j

def CoreM : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → HypR X om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) → False

theorem alg_of (hM : ModelsAfterBaseChange) (hT : TgtEx) (hC : CoreM) : Alg := by
  intro p _ K _ X hX hF hN hR hY
  obtain ⟨K₂, _, X₂, hX₂, hF₂, hN₂, hY₂, om, ha, Md, h1, h3, hK⟩ := hM p K X hX hF hN hR hY
  obtain ⟨W0, Mv, hW, h2, h4, h5⟩ := hT p K₂ X₂ hX₂ om ha
  exact hC p K₂ X₂ hX₂ hF₂ hN₂ om ha (hY₂ om) Md h1 h3 W0 Mv hW h2 h4 h5 (hK W0 Mv hW h2 h4 h5)

end KummerReductionSourceData
end G
end PadicSections
