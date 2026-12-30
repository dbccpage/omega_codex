import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TraceStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def IsComparisonLevel {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {τ : Au l → ConstantPreservingAut₃ Ω F} {a : κ} {ε : ℤˣ}
    (M : GaussModel b F) {r : ℕ} {E : Fin r → Type} [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (i : Fin M.n) (c₀ : b.O)
    (x y : F) (xc yc : κ) (pc : Pt a) (x' y' : Fin r → Fin M.n → F) (T₀ : Set M.SpecialFibrePlace) (N : GaussModel b F) {k'' : FinitePadicSubfield l} {ρ'' : ℝ} {f'' : ℕ} {R'' : Type}
    [NormedCommRing R''] {P'' : HeightTwoPeriodRing k'' ρ'' f'' R''} (E'' : El P'' b a ε) {rr : ℕ} {S'' : Sv P'' rr} (X' : ModelInDiscsAtInfinity N τ S''.C) (e : Fin M.n → Fin N.n)
    (i' : Fin N.n) (Dsc : Set (Fin (rr + 1))) : Prop :=
  E''.la.1 = b.j c₀ ∧ b.r c₀ = a ∧ (∀ i₀, N.V (e i₀) = M.V i₀) ∧ N.V i' = M.V i ∧ (∀ i'', x ∈ N.V i'' ∧ y ∈ N.V i'') ∧ HasAffineCoordinates₂ pc xc yc ∧
  (∀ i'', N.V i'' ≠ M.V i → N.red i'' x = algebraMap κ (N.Fb i'') xc ∧ N.red i'' y = algebraMap κ (N.Fb i'') yc) ∧
  (∀ j, ∀ n < (0 : ℤ), S''.C.co (X'.ex x) j n = 0 ∧ S''.C.co (X'.ex y) j n = 0) ∧
  (∀ ι i₀ j, (X'.w j).1 = e i₀ → ∀ n < (0 : ℤ), S''.C.co (X'.ex (x' ι i₀)) j n = 0 ∧ S''.C.co (X'.ex (y' ι i₀)) j n = 0) ∧
  (∀ ι (D : HDiv Ω F), ∃ D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) D D') ∧ (∀ ι (D' : HDiv Ω (E ι)), ∃ D'', ZarhinThetaJacobians.IsDivisorPushforward (q ι) D' D'') ∧ (∀ j ∈ Dsc, (X'.w j).1 ∈ Set.range e) ∧
  (∀ i₀, ∀ j ∈ Dsc, (X'.w j).1 = e i₀ → ∀ w, ‖b.j w‖ < 1 → ∃ W, M.PlaceReducesTo₂ (X'.Q j w) ⟨i₀, W⟩ ∧ (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀) ∧
  (∀ ι, ∀ j ∈ Dsc, ∀ w, ‖b.j w‖ < 1 → ∀ D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single (X'.Q j w) 1) D' →
    ∀ Q' ∈ D'.support, ∃ j'' w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X'.Q j'' w'').1) ∧
  (∀ ι, ∀ j ∈ Dsc, ∀ w, ‖b.j w‖ < 1 → ∀ D' D₀, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single (X'.Q j w) 1) D' →
    ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single (X'.Q j 0) 1) D₀ → ∀ j'',
    (D'.sum fun Q' n => if ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X'.Q j'' w'').1 then n else 0) =
    (D₀.sum fun Q' n => if ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X'.Q j'' w'').1 then n else 0))
def TraceReadingsEqualAtComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F)
    (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (cc : Fin r → ℤ) (a' : Pic Ω F →+ Pic Ω F) (i : Fin M.n) (c₀ : b.O)
    (c pc : Pt a) (x y : F) (xc yc : κ) (x' y' : Fin r → Fin M.n → F) (m : ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace)
    (N : GaussModel b F) (k'' : FinitePadicSubfield l) (ρ'' : ℝ) (f'' : ℕ) (R'' : Type) [NormedCommRing R''] (P'' : HeightTwoPeriodRing k'' ρ'' f'' R'') (E'' : El P'' b a ε) (rr : ℕ) (S'' : Sv P'' rr)
    (X' : ModelInDiscsAtInfinity N τ S''.C) (e : Fin M.n → Fin N.n) (i' : Fin N.n) (v' : PtL a (N.Fb i')) (u' : Fin r → ∀ i₀, PtL a (N.Fb (e i₀)))
    (Dsc : Set (Fin (rr + 1))) (Js' : Fin r → Fin M.n → CoverHom E'' S'') (J' : CoverHom E'' S''),
  IsSupersingularParameter l ε a → (∀ ι, IsFunField Ω (E ι)) → (∀ (D : HDiv Ω F) (D' : ∀ ι, HDiv Ω (E ι)) (D'' : Fin r → HDiv Ω F), (∀ ι, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) D (D' ι) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q ι) (D' ι) (D'' ι)) → a' (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ ι, cc ι • D'' ι)) →
  δ < 1 → (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀), (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ m • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀)) →
  (∀ ι i₀, N.LiftsAffineCoordinates a (e i₀) (u' ι i₀) (x' ι i₀) (y' ι i₀)) → N.LiftsAffineCoordinates a i' (v' + ct a c) x y → IsComparisonLevel M p q i c₀ x y xc yc pc x' y' T₀ N E'' X' e i' Dsc →
  (∀ ι i₀, IsInducedByPoint X' E'' (e i₀) (u' ι i₀) (Js' ι i₀)) → IsInducedByPoint X' E'' i' v' J' →
  ∀ y₁ z z', X'.PicardSequenceMapsTo y₁ z → X'.PicardSequenceMapsTo (a' ∘ y₁) z' → (∀ n, ∃ s : Fin (rr + 1) × Ω →₀ ℤ, (∀ qq ∈ s.support, ‖b.j qq.2‖ < 1 ∧ qq.1 ∈ Dsc) ∧ y₁ n = discClassSum X' s) →
    (∑ ι, ∑ i₀, cc ι • Js' ι i₀) z = ((l : ℤ) ^ m) • J' z'
def ComparisonLevelExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (k₁ : FinitePadicSubfield l)
    (r : ℕ) (E : Fin r → Type) [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)] (p q : ∀ ι, F →ₐ[Ω] E ι) (cc : Fin r → ℤ) (a' : Pic Ω F →+ Pic Ω F) (i : Fin M.n) (v : PtL a (M.Fb i)) (c₀ : b.O)
    (c : Pt a) (M' : GaussModel b F) (x y : F) (xc yc : κ) (u : Fin r → ∀ i₀, PtL a (M.Fb i₀)) (x' y' : Fin r → Fin M.n → F) (m : ℕ) (p₀ : Fin r → Fin M.n → Pt (b.j c₀)) (δ : ℝ) (T₀ : Set M.SpecialFibrePlace),
  Ac b.j k τ → IsSupersingularParameter l ε a → k.1 ≤ k₁.1 → M.ActsWithinComponentClasses k₁ τ → b.r c₀ = a → (∀ ι, IsFunField Ω (E ι)) → (∀ (D : HDiv Ω F) (D' : ∀ ι, HDiv Ω (E ι)) (D'' : Fin r → HDiv Ω F), (∀ ι, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) D (D' ι) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q ι) (D' ι) (D'' ι)) → a' (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ ι, cc ι • D'' ι)) →
  δ < 1 → T₀.Finite → M.LiftsAffineCoordinates a i (v + ct a c) x y → M.ValuationRangeLe M' ∧ (∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V) ∧ (∀ i', x ∈ M'.V i' ∧ y ∈ M'.V i') ∧ (∃ pc : Pt a, HasAffineCoordinates₂ pc xc yc) ∧ (∀ i', M'.V i' ≠ M.V i → M'.red i' x = algebraMap κ (M'.Fb i') xc ∧ M'.red i' y = algebraMap κ (M'.Fb i') yc) → (∀ ι i₀, M.LiftsAffineCoordinates a i₀ (u ι i₀) (x' ι i₀) (y' ι i₀)) → (∀ i₀ W, (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ → ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ ι D', ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∃ pt : HPlace Ω (E ι) → Pt (b.j c₀), (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ IsNearValues b Q (x' ι i₀) (y' ι i₀) δ (l ^ m • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀)) →
  ∃ T : Set M.SpecialFibrePlace, T.Finite ∧ ∀ t h, (∀ w ∈ T, M.red w.1 t ∈ w.2.1) → (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) →
    ∃ k₀ : FinitePadicSubfield l, k₁.1 ≤ k₀.1 ∧ ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E' : El P b a ε), k₀.1 ≤ k'.1 → E'.la.1 = b.j c₀ →
      ∀ (rr : ℕ) (S : Sv P rr) (X : ModelInDiscsAtInfinity {M with t := t, ff := h} τ S.C), ∃ (N : GaussModel b F) (k'' : FinitePadicSubfield l) (ρ'' : ℝ) (f'' : ℕ) (R'' : Type) (_ : NormedCommRing R'') (P'' : HeightTwoPeriodRing k'' ρ'' f'' R'') (E'' : El P'' b a ε) (rr' : ℕ) (S'' : Sv P'' rr')
          (X' : ModelInDiscsAtInfinity N τ S''.C) (e : Fin M.n → Fin N.n) (i' : Fin N.n) (v' : PtL a (N.Fb i')) (u' : Fin r → ∀ i₀, PtL a (N.Fb (e i₀))) (pc : Pt a) (Dsc : Set (Fin (rr' + 1))),
          (∀ s, ∃ s', M.V (X.w s).1 = N.V (X'.w s').1 ∧ ∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q (X.w s) ↔ N.PlaceReducesTo₂ Q (X'.w s')) ∧
          (∀ j, ∃ j' ∈ Dsc, (X'.w j').1 = e (X.w j).1 ∧ ∀ z, ‖b.j z‖ < 1 → ∃ z', ‖b.j z'‖ < 1 ∧ X.Q j z = X'.Q j' z') ∧
          IsComparisonLevel M p q i c₀ x y xc yc pc x' y' T₀ N E'' X' e i' Dsc ∧ (∀ ι i₀, N.LiftsAffineCoordinates a (e i₀) (u' ι i₀) (x' ι i₀) (y' ι i₀)) ∧ N.LiftsAffineCoordinates a i' (v' + ct a c) x y
end PadicSections.G.LocalCurveModels
