import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
structure ConstantFieldWithResidueMap (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] where
  j : Ω →+* ℂ_[l]
  O : ValuationSubring Ω
  r : O →+* κ
  ok : ArtinSchreierPicard.IsReductionOfClosedFields O r ∧ Function.Surjective r ∧ (∀ c, c ∈ O ↔ ‖j c‖ ≤ 1) ∧ ∀ z, z ∈ j.range ↔ IsAlgebraic ℚ_[l] z
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
def LiesOverGaussPoint₂ (t : F) (V : ValuationSubring F) : Prop := (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) ∧ ∀ c ∈ b.O, V.valuation (t - algebraMap Ω F c) = 1
structure GaussModel (F : Type) [Field F] [Algebra Ω F] where
  t : F
  n : ℕ
  Fb : Fin n → Type
  fi : ∀ i, Field (Fb i)
  ag : ∀ i, Algebra κ (Fb i)
  V : Fin n → ValuationSubring F
  R : ∀ i, V i →+* Fb i
  ff : IsFunField Ω F ∧ Transcendental Ω t ∧ Function.Injective V ∧ ∀ U, LiesOverGaussPoint₂ b t U ↔ ∃ i, V i = U
  rd : ∀ i, IsFunField κ (Fb i) ∧ IsLocalHom (R i) ∧ Function.Surjective (R i) ∧
    ∀ (c : b.O) h, R i ⟨algebraMap Ω F c, h⟩ = algebraMap κ (Fb i) (b.r c)
attribute [instance] GaussModel.fi GaussModel.ag
def IntegralOverChart (u : F) : Set F := {a | IsIntegral (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) a}
variable {b} (M : GaussModel b F)
def GaussModel.red (i : Fin M.n) (a : F) : M.Fb i := if h : a ∈ M.V i then M.R i ⟨a, h⟩ else 0
abbrev GaussModel.SpecialFibrePlace := Σ i, HPlace κ (M.Fb i)
def GaussModel.ch (w : M.SpecialFibrePlace) : F := if M.red w.1 M.t ∈ w.2.1 then M.t else M.t⁻¹
def GaussModel.PlaceReducesTo₂ (Q : HPlace Ω F) (w : M.SpecialFibrePlace) : Prop := ∀ a ∈ IntegralOverChart b (M.ch w), ∃ c : b.O, Val Q a c.1 ∧ Val w.2 (M.red w.1 a) (b.r c)
def GaussModel.SameChartValues (w w' : M.SpecialFibrePlace) : Prop := ∀ a ∈ IntegralOverChart b (M.ch w), ∃ c, Val w.2 (M.red w.1 a) c ∧ Val w'.2 (M.red w'.1 a) c
def GaussModel.Gd (w : M.SpecialFibrePlace) : Prop := (∀ w', M.SameChartValues w w' → w' = w) ∧ ∃ a ∈ IntegralOverChart b (M.ch w), IsUnif w.2 (M.red w.1 a)
def df {k L : Type} [Field k] [Field L] [Algebra k L] (Q Q' : HPlace k L) : Pic k L := QuotientAddGroup.mk (Finsupp.single Q 1 - Finsupp.single Q' 1)
def GaussModel.SameDiscClasses : AddSubgroup (Pic Ω F) := AddSubgroup.closure {x | ∃ Q Q' w, M.Gd w ∧ M.PlaceReducesTo₂ Q w ∧ M.PlaceReducesTo₂ Q' w ∧ x = df Q Q'}
def GaussModel.SameComponentClasses : AddSubgroup (Pic Ω F) :=
  AddSubgroup.closure {x | ∃ Q Q' w w', M.Gd w ∧ M.Gd w' ∧ M.PlaceReducesTo₂ Q w ∧ M.PlaceReducesTo₂ Q' w' ∧ w.1 = w'.1 ∧ x = df Q Q'}
def GaussModel.ActsWithinComponentClasses (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) : Prop := ∀ σ, IsIsometryFixingField k σ → ∀ Q, df (HPlace.push (τ σ) Q) Q ∈ M.SameComponentClasses
def GaussModel.IsIntegralOnAllComponents (a : F) : Prop := ∀ i, a ∈ M.V i
def GaussModel.IsRationalAction (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) : Prop := Ac b.j k τ ∧ ∀ σ, IsIsometryFixingField k σ → (τ σ).σ M.t = M.t ∧ (∀ i a, (τ σ).σ a ∈ M.V i ↔ a ∈ M.V i) ∧
  (∀ w : M.SpecialFibrePlace, ¬ M.Gd w → ∀ a, M.red w.1 ((τ σ).σ a) ∈ w.2.1 ↔ M.red w.1 a ∈ w.2.1) ∧ (IsInertiaElement₄ k σ → ∀ i a, M.red i ((τ σ).σ a) = M.red i a)
variable {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
structure ModelInDiscsAtInfinity (τ : Au l → ConstantPreservingAut₃ Ω F) (C : PolarGapLaurentChart D ℂ_[l] K) where
  w : Fin (r + 1) → M.SpecialFibrePlace
  ta : Fin (r + 1) → F
  ex : F →+* K
  Q : Fin (r + 1) → Ω → HPlace Ω F
  fn : PolarIndex r → F
  io : M.SameDiscClasses →+ C.toCe.Q
  pl : M.IsRationalAction k τ ∧ C.ι = (IntegerSubring₃ k).subtype ∧ Function.Injective w ∧ (∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t ∉ w'.2.1 ↔ ∃ j, w j = w') ∧
    ∀ j, M.Gd (w j) ∧ ta j ∈ IntegralOverChart b M.t⁻¹ ∧ IsUnif (w j).2 (M.red _ (ta j)) ∧ C.co (ex (ta j)) j = Pi.single 1 1
  xp : (∀ c, ex (algebraMap Ω F c) = C.c (b.j c)) ∧ (∀ p, C.co (ex (fn p)) = fun j n => (D.a p j n : ℂ_[l])) ∧ ∀ a,
    (ex a ∈ C.A ↔ ∀ P : HPlace Ω F, a ∉ P.1 → ∃ j, M.PlaceReducesTo₂ P (w j)) ∧ (∃ k' : FinitePadicSubfield l, ∀ j n, C.co (ex a) j n ∈ k'.1) ∧
    (∀ σ, IsIsometryFixingField k σ → ∀ j n, C.co (ex ((τ σ).σ a)) j n = σ (C.co (ex a) j n)) ∧
    ∀ j, (a ∈ M.V (w j).1 ↔ ∀ n, ‖C.co (ex a) j n‖ ≤ 1) ∧ ((∀ P, M.PlaceReducesTo₂ P (w j) → a ∈ P.1) ↔ ∀ n < (0 : ℤ), C.co (ex a) j n = 0) ∧
      (a ∈ M.V (w j).1 → ∀ c : b.O, Val (w j).2 (M.red _ a) (b.r c) ↔ ‖C.co (ex a) j 0 - b.j c‖ < 1 ∧ ∀ n < (0 : ℤ), ‖C.co (ex a) j n‖ < 1)
  pt : ∀ j z, ‖b.j z‖ < 1 → (∀ P, P = Q j z ↔ M.PlaceReducesTo₂ P (w j) ∧ Val P (ta j) z) ∧ IsUnif (Q j z) (ta j - algebraMap Ω F z) ∧
    (∀ a c, (∀ n < (0 : ℤ), C.co (ex a) j n = 0) → Val (Q j z) a c → b.j c = C.ev (ex a) j (b.j z)) ∧
    ∀ h, io ⟨df (Q j z) (Q j 0), h⟩ = C.toCe.cl (C.pt j (b.j z))
  cls : Function.Injective io ∧ M.SameDiscClasses = AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)}
end D
def NoDefect₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) = Module.finrank Ω⟮M.t⟯ F
def SR : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F), Ac b.j k τ → ∃ (M : GaussModel b F) (k' : FinitePadicSubfield l), k.1 ≤ k'.1 ∧ M.ActsWithinComponentClasses k' τ
def M0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F],
  (∀ j (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F), Ac j k τ → (∃ (κ : Type) (_ : Field κ) (b : ConstantFieldWithResidueMap l Ω κ), b.j = j) ∧
    ∃ t : F, Transcendental Ω t ∧ ∀ σ, IsIsometryFixingField k σ → (τ σ).σ t = t) ∧
  ∀ (κ : Type) [Field κ] (b : ConstantFieldWithResidueMap l Ω κ), CharP κ l ∧ PadicSections.V.IsAlgebraicOverFiniteField κ ∧ ∀ t : F, IsFunField Ω F → Transcendental Ω t → ∃ M : GaussModel b F, M.t = t ∧ 0 < M.n
def M1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∀ u, u = M.t ∨ u = M.t⁻¹ → (∀ a, a ∈ IntegralOverChart b u ↔ M.IsIntegralOnAllComponents a ∧ ∀ P : HPlace Ω F, u ∈ P.1 → a ∈ P.1) ∧
  (∀ i, ∀ a ≠ (0 : F), ∃ c, (M.V i).valuation (algebraMap Ω F c * a) = 1) ∧ ∃ (N : ℕ) (e : Fin N → F), (∀ s, e s ∈ IntegralOverChart b u) ∧
    (∀ a ∈ IntegralOverChart b u, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) u * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) u * e s) ∧
    ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, Polynomial.aeval (M.red i u) (p s) * M.red i (e s) = 0) → p = 0
def M3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), {w | ¬ M.Gd w}.Finite ∧ ∃ m : ℕ, ∀ u, u = M.t ∨ u = M.t⁻¹ → ∀ g : ∀ i, M.Fb i,
  (∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → g w.1 ∈ w.2.1 ∧ (¬ M.Gd w → ∀ s, IsUnif w.2 s → w.2.1.valuation (g w.1) ≤ w.2.1.valuation s ^ m)) →
  ∃ a ∈ IntegralOverChart b u, ∀ i, M.red i a = g i
def M2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), Equivalence M.SameChartValues ∧ (∀ Q, ∃ w, M.PlaceReducesTo₂ Q w) ∧ ∀ w, (∃ Q, M.PlaceReducesTo₂ Q w) ∧ (∀ Q w', M.PlaceReducesTo₂ Q w → (M.PlaceReducesTo₂ Q w' ↔ M.SameChartValues w w')) ∧
  ∀ a, (∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1) → (∀ w', M.SameChartValues w w' → a ∈ M.V w'.1) →
    ∃ c, (∀ w', M.SameChartValues w w' → Val w'.2 (M.red _ a) c) ∧ ∀ Q, M.PlaceReducesTo₂ Q w → ∃ c' : b.O, Val Q a c'.1 ∧ b.r c' = c
def ModelConstantsStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (a : F) E (c : Fin M.n → Ω) (E' : ∀ i, HDiv κ (M.Fb i)) w, IsPrincipalDivisorOf a E → (∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c i) * a)) (E' i)) →
  (E.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = ∑ i, (E' i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0
def M4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (S : Set (Fin M.n)), (∀ w w', M.SameChartValues w w' → w.1 ∈ S → w'.1 ∈ S) → S = ∅ ∨ S = Set.univ
def M5 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (t : F) (S : Set (ValuationSubring F)), IsFunField Ω F → Transcendental Ω t → S.Finite → (∀ V ∈ S, ∃ u, LiesOverGaussPoint₂ b u V) →
  ∃ t' ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})), Transcendental Ω t' ∧ ∀ V ∈ S, LiesOverGaussPoint₂ b t' V
def M6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (m : Polynomial b.O), m.Monic → 0 < m.natDegree → ∃ h, ∀ w,
  (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := h} w ↔ M.Gd w)
def M7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (q : F' →ₐ[Ω] F) i,
  (∃ u, LiesOverGaussPoint₂ b u ((M.V i).comap q.toRingHom)) ∧ ∀ i', (M.V i).comap q.toRingHom = M'.V i' → ∃ q' : M'.Fb i' →ₐ[κ] M.Fb i, (∀ a, M.red i (q a) = q' (M'.red i' a)) ∧
    ∀ᶠ W in cofinite, ∃ W', W.1.comap q'.toRingHom = W'.1 ∧ M.Gd ⟨i, W⟩ ∧ M'.Gd ⟨i', W'⟩ ∧
      ∀ Q Q', M.PlaceReducesTo₂ Q ⟨i, W⟩ → Q.1.comap q.toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨i', W'⟩
def M8 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (M' : GaussModel b F), Set.range M.V ⊆ Set.range M'.V → M.SameDiscClasses ≤ M'.SameDiscClasses ∧ M.SameComponentClasses ≤ M'.SameComponentClasses
def M9 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ, Ac b.j k τ → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → k.1 ≤ k'.1 ∧ M.IsRationalAction k' τ ∧ (M.ActsWithinComponentClasses k' τ →
  ∀ σ σ' x, IsIsometryFixingField k' σ' → Pic.push (τ σ') x - x ∈ M.SameComponentClasses ∧ (IsInertiaElement₄ k' σ → x ∈ M.SameComponentClasses → Pic.push (τ σ) x - x ∈ M.SameDiscClasses))
def ReductionOfClasses : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ (ρ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i)) (c : ℕ),
  (∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → ρ ⟨df Q Q', h⟩ = Pi.single i (df W W')) ∧
  ∀ (k : FinitePadicSubfield l) τ σ (f : ℕ) x, M.IsRationalAction k τ → IsIsometryFixingField k σ → (∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ l ^ f‖ < 1) → ρ x = 0 → l ^ c • (Pic.push (τ σ) x.1 - l ^ f • x.1) ∈ M.SameDiscClasses
def D1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ, Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
  ∃ (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k')), ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → Nonempty (ModelInDiscsAtInfinity M τ C)
def D2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C), (∀ n : ℕ, ∃ δ < (1 : ℝ), ∀ y ∈ C.toCe.G 1, l ^ n • y = 0 → y ∈ C.toCe.G δ ∧ y ∈ X.io.range) ∧
  (∀ p : ℕ, ¬ l ∣ p → ∀ y ∈ C.toCe.G 1, p • y = 0 → y = 0) ∧ ∀ (T : Set Ω), T.Finite → ∀ x ∈ M.SameDiscClasses,
    x ∈ AddSubgroup.closure {x | ∃ j, ∃ z ∉ T, ∃ z' ∉ T, ‖b.j z‖ < 1 ∧ ‖b.j z'‖ < 1 ∧ x = df (X.Q j z) (X.Q j z')}
def ModelPatchingStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : Fin 4 → K), (∀ s j n, C.co (x s) j n ∈ k'.1) → x 0 ∈ C.A → x 0 ≠ 0 →
  IsUnit (x 0) ∧ (∃ y ∈ C.A, ∃ a ≠ 0, x 0 * y = X.ex a) ∧ (x 1 ∈ C.A → x 2 ∈ C.B → x 3 ∈ C.B → IsUnit (x 2) → x 1 * x 2 = x 0 * x 3 → ∃ a, x 1 = X.ex a * x 0)
end PadicSections.G.LocalCurveModels
