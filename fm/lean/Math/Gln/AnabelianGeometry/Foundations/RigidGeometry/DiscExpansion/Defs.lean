import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section DiscExpansionExistence
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
structure DiscExpansionDatum (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (r : ℕ) where
  w : Fin (r + 1) → M.SpecialFibrePlace
  ta : Fin (r + 1) → F
  e : F → LaurentCoefficientFamily r ℂ_[l]
  pl : M.IsRationalAction k τ ∧ Function.Injective w ∧ (∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t ∉ w'.2.1 ↔ ∃ j, w j = w') ∧
    ∀ j, M.Gd (w j) ∧ ta j ∈ IntegralOverChart b M.t⁻¹ ∧ IsUnif (w j).2 (M.red _ (ta j)) ∧ e (ta j) j = Pi.single 1 1
  rg : ∀ (K : Type) [NormedCommRing K] (L : Lr r ℂ_[l] K), ∃ ex : F →+* K, ∀ a, L.co (ex a) = e a
  se : ∀ j a, (∀ P, M.PlaceReducesTo₂ P (w j) → a ∈ P.1) → ∃ c : ℕ → Ω, (∀ n : ℕ, b.j (c n) = e a j (n : ℤ)) ∧
    ∀ N : ℕ, ∃ a' : F, (∀ P, M.PlaceReducesTo₂ P (w j) → a' ∈ P.1) ∧
      a - ∑ n ∈ Finset.range N, algebraMap Ω F (c n) * ta j ^ n = ta j ^ N * a'
  xp : (∀ c, e (algebraMap Ω F c) = fun _ i => if i = 0 then b.j c else 0) ∧ ∀ a,
    (∃ k' : FinitePadicSubfield l, ∀ j n, e a j n ∈ k'.1) ∧ (∀ σ, IsIsometryFixingField k σ → ∀ j n, e ((τ σ).σ a) j n = σ (e a j n)) ∧
    ∀ j, (a ∈ M.V (w j).1 ↔ ∀ n, ‖e a j n‖ ≤ 1) ∧ ((∀ P, M.PlaceReducesTo₂ P (w j) → a ∈ P.1) ↔ ∀ n < (0 : ℤ), e a j n = 0) ∧
      (a ∈ M.V (w j).1 → ∀ c : b.O, Val (w j).2 (M.red _ a) (b.r c) ↔ ‖e a j 0 - b.j c‖ < 1 ∧ ∀ n < (0 : ℤ), ‖e a j n‖ < 1)
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
def IsDiscPlaceParametrization (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) : Prop := ∀ j z, ‖b.j z‖ < 1 →
  (∀ P, P = Q j z ↔ M.PlaceReducesTo₂ P (X.w j) ∧ Val P (X.ta j) z) ∧ IsUnif (Q j z) (X.ta j - algebraMap Ω F z) ∧
    ∀ a c, (∀ n < (0 : ℤ), X.e a j n = 0) → Val (Q j z) a c → b.j c = ∑' n : ℕ, X.e a j n * b.j z ^ n
def IsGapPolarFunctionDatum (X : DiscExpansionDatum M k τ r) (D : PolarGapData r (IntegerSubring₃ k)) (fn : PolarIndex r → F) : Prop :=
  (∀ p, X.e (fn p) = fun j n => (D.a p j n : ℂ_[l])) ∧ ∀ a,
    ((∀ j n, HasSum (fun p => po (X.e a) p * (IntegerSubring₃ k).subtype (D.a p j n)) (X.e a j n - if n = 0 then X.e a 0 0 else 0)) ↔
      ∀ P : HPlace Ω F, a ∉ P.1 → ∃ j, M.PlaceReducesTo₂ P (X.w j))
end DiscExpansionExistence
def ExistsDiscExpansion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → ∃ r, Nonempty (DiscExpansionDatum M k' τ r)
def PointsOverDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r), ∃ Q, IsDiscPlaceParametrization X Q
def ExistsGapPolarDatum : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r), ∃ (D : PolarGapData r (IntegerSubring₃ k')) (fn : PolarIndex r → F), IsGapPolarFunctionDatum X D fn
def DiscDivisorClassComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∃ io : M.SameDiscClasses →+ C.toCe.Q, (∀ j z, ‖b.j z‖ < 1 → ∀ h, io ⟨df (Q j z) (Q j 0), h⟩ = C.toCe.cl (C.pt j (b.j z))) ∧
          Function.Injective io ∧ M.SameDiscClasses = AddSubgroup.closure {x | ∃ j z, ‖b.j z‖ < 1 ∧ x = df (Q j z) (Q j 0)}
namespace DiscExpansionExistence
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private lemma coinj {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {x y : K}
    (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by simp [map_sub, h])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
end DiscExpansionExistence
theorem D1_of : ExistsDiscExpansion → PointsOverDiscs → ExistsGapPolarDatum → DiscDivisorClassComparison → D1 := by
  intro hE hP hK hI l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k1, h1⟩ := hE l Ω κ F b M k τ hA hG
  obtain ⟨k2, h2⟩ := hP l Ω κ F b M k τ hA hG
  obtain ⟨k3, h3⟩ := hK l Ω κ F b M k τ hA hG
  obtain ⟨k4, h4⟩ := hI l Ω κ F b M k τ hA hG
  refine ⟨DiscExpansionExistence.sup (DiscExpansionExistence.sup k1 k2) (DiscExpansionExistence.sup k3 k4), fun k' hk => ?_⟩
  have e1 : k1.1 ≤ k'.1 := le_trans (le_trans le_sup_left le_sup_left) hk
  have e2 : k2.1 ≤ k'.1 := le_trans (le_trans le_sup_right le_sup_left) hk
  have e3 : k3.1 ≤ k'.1 := le_trans (le_trans le_sup_left le_sup_right) hk
  have e4 : k4.1 ≤ k'.1 := le_trans (le_trans le_sup_right le_sup_right) hk
  obtain ⟨r, ⟨X⟩⟩ := h1 k' e1
  obtain ⟨Q, hQ⟩ := h2 k' e2 r X
  obtain ⟨D, fn, hD⟩ := h3 k' e3 r X
  refine ⟨r, D, fun K _ C hC => ?_⟩
  obtain ⟨ex, hex⟩ := X.rg K C.toLr
  obtain ⟨io, hio, hinj, hcl⟩ := h4 k' e4 r X Q hQ D fn hD K C hC ex hex
  obtain ⟨hRa, hw, hen, hj⟩ := X.pl
  obtain ⟨hc, hx⟩ := X.xp
  refine ⟨⟨X.w, X.ta, ex, Q, fn, io, ⟨hRa, hC, hw, hen, fun j => ?_⟩, ⟨fun c => ?_, fun p => ?_, fun a => ?_⟩,
    fun j z hz => ?_, ⟨hinj, hcl⟩⟩⟩
  · simp only [hex]; exact hj j
  · apply DiscExpansionExistence.coinj C.toLr
    rw [hex, hc c]; funext j i; rw [C.toLr.cs]
  · rw [hex]; exact hD.1 p
  · refine ⟨?_, ?_⟩
    · rw [(C.ft (ex a)).1]; simp only [hex, hC]; exact hD.2 a
    · simp only [hex]; exact hx a
  · obtain ⟨q1, q2, q3⟩ := hQ j z hz
    refine ⟨q1, q2, fun a c ha hv => ?_, fun h => hio j z hz h⟩
    have ha' : ∀ n < (0 : ℤ), X.e a j n = 0 := fun n hn => by rw [← hex]; exact ha n hn
    rw [q3 a c ha' hv]; simp only [Lr.ev, hex]
end PadicSections.G.LocalCurveModels
