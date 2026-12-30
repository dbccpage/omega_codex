import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.MatrixRoots

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

abbrev SourceLatticeEndFamily (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) : Type :=
  ∀ κ, Md.L κ →ₗ[TruncatedWittModel.PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ] Md.L κ

abbrev TargetLatticeEndFamily (X : Src K) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) : Type :=
  Fin X.J → ∀ κ, Mv.L κ →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] Mv.L κ

def LettersWithAllStreamsIn (X : Src K) : Set (LetterTuple X) := {d | ∀ j, KummerReductionSourceData.prj X j d ∈ BackgroundLetterSet X}

def MuLe (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (ev gv : TargetLatticeEndFamily X Mv) (j : Fin X.J) (κ c' : ℕ) : Prop :=
  ∃ t : W0, ‖(p : PadicAlgCl p) ^ c'‖ ≤ ‖(t : PadicAlgCl p)‖ ∧ ∀ x : Mv.L κ,
    ev j κ (gv j κ (ev j κ x)) =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ) • ev j κ x

def MinData (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv) (c0 : ℕ) : Prop :=
  FFm Md Mv (LettersWithAllStreamsIn X) e ev ∧ FFm Md Mv Set.univ ep exponentialPolynomialValue ∧
  (∀ κ, e κ * e κ = e κ ∧ e κ * ep κ * e κ = ep κ) ∧
  (∀ j κ, ev j κ * ev j κ = ev j κ ∧ ev j κ * exponentialPolynomialValue j κ * ev j κ = exponentialPolynomialValue j κ) ∧
  (∀ j, Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev j 1)) = 1) ∧
  ∀ j κ, c0 < κ → MuLe Mv ev exponentialPolynomialValue j κ c0

def MinBound (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv) (rh C c' : ℕ) : Prop :=
  ∀ (g g' : SourceLatticeEndFamily Md) (gv g'v : TargetLatticeEndFamily X Mv), FFm Md Mv Set.univ g' g'v →
    (∀ κ, g κ = e κ * g' κ * ep κ) → (∀ j κ, gv j κ = ev j κ * g'v j κ * exponentialPolynomialValue j κ) →
    ∀ κ, c' < κ → (∀ j, MuLe Mv ev gv j κ c') →
    ∃ (n' : ℕ) (B : Matrix (Fin n') (Fin n') (PadicAlgCl p)),
      (∀ i j, ‖B i j‖ ≤ 1) ∧ (∀ i, 1 ≤ i → (B ^ i).rank = rh) ∧
      ‖(p : PadicAlgCl p) ^ C‖ ≤ ‖B.charpoly.coeff (n' - rh)‖ ∧
      ∀ κ', 1 ≤ κ' → ∀ m', 1 ≤ m' → ∃ tt : WittRingOfSource X om,
        LinearMap.trace _ _ ((g κ') ^ m') = Ideal.Quotient.mk _ tt ∧
        ‖(tt : PadicAlgCl p) - (B ^ m').trace‖ ≤ ‖(p : PadicAlgCl p) ^ κ'‖

def ValidK (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv) (j : Fin X.J) (kk : SourceLatticeEndFamily Md)
    (kv : TargetLatticeEndFamily X Mv) : Prop :=
  FFm Md Mv (Slj X j) kk kv ∧ (∀ κ, ej j κ * kk κ * ej j κ = kk κ) ∧
  (∀ j' κ, ejv j j' κ * kv j' κ * ejv j j' κ = kv j' κ) ∧
  ∀ (u : List (LetterTuple X)) κ, ∀ hst : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ,
    LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * kk κ) =
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict hst * ej j κ)

def ConjData (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (c : ℕ) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv) : Prop :=
  ∀ j, FFm Md Mv (Slj X j) (ej j) (ejv j) ∧ (∀ κ, ej j κ * ej j κ = ej j κ) ∧
    (∀ j' κ, ejv j j' κ * ejv j j' κ = ejv j j' κ) ∧
    Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ejv j j 1)) = 2 ∧
    (∀ j', j' ≠ j → Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ejv j j' 1)) = 1) ∧
    ∀ κ, c ≤ κ → ∀ x : Mv.L κ, ejv j j κ x = x →
      (¬ ∃ y : Mv.L κ, x = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) (p : W0) : TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ) • y) →
      ∃ kk kv, ValidK Md Mv ej ejv j kk kv ∧ ∀ (r : TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ) (y : Mv.L κ),
        kv j κ x - r • x ≠
          (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) ((p : W0) ^ c) : TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ) • y

def cutProd {M : Type} [Monoid M] (n : ℕ) (Q : Fin (n + 1) → M) (k : Fin n → M) (σ : Fin n ≃ Fin n)
    (ep : M) : M :=
  (List.finRange n).foldl (fun P i => Q i.succ * k (σ i) * P) (Q 0 * ep)

def CutOf (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv)
    (ka : ℕ) (l wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
    (kk : Fin X.J → SourceLatticeEndFamily Md) (kv : Fin X.J → TargetLatticeEndFamily X Mv) (g : SourceLatticeEndFamily Md) (gv : TargetLatticeEndFamily X Mv) : Prop :=
  ∃ (σ : Fin X.J ≃ Fin X.J) (rd : Fin (X.J + 1) → List (Idx X.J X.t → ℕ))
    (Q : Fin (X.J + 1) → SourceLatticeEndFamily Md) (Qv : Fin (X.J + 1) → TargetLatticeEndFamily X Mv),
    l = wep ++ rd 0 ++ (List.ofFn fun i : Fin X.J => wj (σ i) ++ rd i.succ).flatten ∧
    (∀ i (u : List (LetterTuple X)), HasSourceDigitLetters u (rd i) → ∀ κ ≤ ka,
      (∀ x : Md.L κ, (Q i κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
      ∀ j (x : Mv.L κ), (Qv i j κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j)) x) ∧
    (∀ j, ValidK Md Mv ej ejv j (kk j) (kv j)) ∧
    (∀ κ, g κ = e κ * cutProd X.J (fun i => Q i κ) (fun j => kk j κ) σ (ep κ)) ∧
    ∀ j κ, gv j κ = ev j κ * cutProd X.J (fun i => Qv i j κ) (fun j' => kv j' j κ) σ (exponentialPolynomialValue j κ)

end WordOperatorStatements
end G
end PadicSections
