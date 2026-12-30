import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.BoundaryResidues
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.FlatFunctions

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

def TwistedCurveModelExists : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y → ∃ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (U : Set (PadicSections.B.HPlace k L)) (B : Type) (_ : CommRing B) (_ : Algebra O B)
    (M : TwistedRootModel O U B) (tw : U → O), S ⊆ S' ∧ U = {x | c.bl x ∉ S'} ∧ Transcendental ka t ∧ M.π = π ∧ M.p = p ∧ M.f = f ∧ M.N = N ∧ M.ModelRingsAndDegrees K₀ ∧ (∀ z : U, (M.fr z : PadicSections.B.HPlace k L) = c.fr z ∧ M.ev z 1 = 1 ∧
      algebraMap K L t ∈ z.1.1 ∧ r (tw z) = algebraMap k k₁ (vl z.1 (algebraMap K L t)) - y ∧ (∀ h ∈ M.rg z, ∀ h' ∈ M.rg z, M.ev z (h * h') = M.ev z h * M.ev z h') ∧
      ∀ h ∈ M.rg (M.fr z), M.F h ∈ M.rg z ∧ M.ev z (M.F h) = M.ev (M.fr z) h) ∧ (∀ h, ∃ e d, M.HasLinearDegreeGrowthModUniformizer e d h) ∧
    ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L), 0 < n → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
      (∀ a : ka', algebraMap K' L (algebraMap ka' K' a) = algebraMap k L (algebraMap ka' k a)) → Subfield.closure (Set.range (algebraMap K' L) ∪ Set.range (algebraMap k L)) = ⊤ →
      (∀ a : K', c.φ^[n] (algebraMap K' L a) = algebraMap K' L a ^ Nat.card ka') → (∀ x, (c'.bl x).1 = x.1.comap (algebraMap K' L)) →
      (∀ a : K, algebraMap K L a ∈ (algebraMap K' L).range) →
      HasFlatPowerSumsAndTwist U c' M tw n

def TwistedCurveModelOfHypotheses : Prop := FunctionFieldLFunctionRoots₂.CzU → LnE → LinePartialFractionsResidues → LineFrobeniusSplitting → CuE → C1 → C2 → MoE → GmX → BoundaryResidueStatement → CoverInverseBound → TeichmullerFiniteGroupBound → TeichmullerAdditiveMapBound → M1 → TwistedCurveModelExists

section
variable {ka K k L O k₁ R E W : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] [CommRing O] [Field k₁] [Algebra k k₁]
  [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W]
def IsReductionToLiftedPlaneModel (c : GeometricCurveData ka K k L) (S' : Finset (PadicSections.B.HPlace ka K)) (Λ : LineExpansionData O k₁ R E) (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'}) (t : K)
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}) : Prop :=
  ρ (algebraMap K L t) = Ideal.Quotient.mk _ (algebraMap R W Λ.t) ∧ (∃ u : K, ρ (algebraMap K L u) = Ideal.Quotient.mk _ cu.pb.gen ∧ IntermediateField.adjoin ka {t, u} = ⊤) ∧
  (∀ a : k, ρ (algebraMap k L a) = Ideal.Quotient.mk _ (algebraMap O W (Λ.τ (algebraMap k k₁ a)))) ∧
  (∀ x : PadicSections.B.HPlace k L, c.bl x ∉ S' ↔ algebraMap K L t ∈ x.1 ∧ algebraMap k k₁ (vl x (algebraMap K L t)) ∉ cu.β) ∧
  ∀ z, (cu.fr z : PadicSections.B.HPlace k L) = c.fr z ∧ algebraMap K L t ∈ z.1.1 ∧ cu.x z = algebraMap k k₁ (vl z.1 (algebraMap K L t)) ∧
    ∀ (s : L) (h : W), ρ s = Ideal.Quotient.mk _ h → (∀ n : ℤ, Og z.1 s n ↔ ∀ m : ℤ, m < n → Λ.π ∣ Λ.co m (cu.l z h)) ∧
      (s ∈ z.1.1 → Λ.r (Λ.co 0 (cu.l z h)) = algebraMap k k₁ (vl z.1 s))
end

def ExistsTeichmullerLiftedPlaneModel : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∃ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (_ : Algebra O R) (_ : CommRing E) (_ : Algebra O E)
    (Λ : LineExpansionData O k₁ R E) (W : Type) (_ : CommRing W) (_ : Algebra O W) (_ : Algebra R W) (_ : IsScalarTower O R W) (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' ∧ Transcendental ka t ∧ Λ.IsValidLineExpansion ∧ Λ.π = π ∧ Λ.p = p ∧ Λ.f = f ∧ Λ.r = r ∧ Cu.IsValidLineCover Λ cu ∧ IsReductionToLiftedPlaneModel c S' Λ cu t ρ
def FrobeniusSlopeModelProperties : Prop := ForallLineCoverData fun O _ _ _ W Z _ _ _ _ _ _ _ _ _ Λ c => ∀ (B : Subalgebra O W) (M : TwistedRootModel O Z B), IsModelOfLineCover Λ c B M → (∀ z, M.ev z 1 = 1 ∧
  (∀ h ∈ M.rg z, ∀ h' ∈ M.rg z, M.ev z (h * h') = M.ev z h * M.ev z h') ∧ ∀ h ∈ M.rg (M.fr z), M.F h ∈ M.rg z ∧ M.ev z (M.F h) = M.ev (M.fr z) h) ∧ ∀ h, ∃ e d, M.HasLinearDegreeGrowthModUniformizer e d h
def PowerSumsAndTwistFlat : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (S : Finset (PadicSections.B.HPlace ka K)) (p f N : ℕ) (O K₀ k₁ : Type) [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Field K₀] [Algebra O K₀]
  [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k₁) (y : k₁), p.Prime → Nat.card ka = p ^ f → Irreducible π → r π = 0 → Function.Surjective r →
  IsPrimitiveRoot ζ p → Associated ((p : O) ^ f) (π ^ N) → Transcendental k y →
  ∀ (S' : Finset (PadicSections.B.HPlace ka K)) (t : K) (R E : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E]
    (Λ : LineExpansionData O k₁ R E) (W : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (cu : Cu O k₁ R E W {x : PadicSections.B.HPlace k L | c.bl x ∉ S'})
    (ρ : L →+* W ⧸ Ideal.span {algebraMap O W Λ.π}), S ⊆ S' → Transcendental ka t → Λ.IsValidLineExpansion → Λ.π = π → Λ.p = p → Λ.f = f → Λ.r = r → Cu.IsValidLineCover Λ cu → IsReductionToLiftedPlaneModel c S' Λ cu t ρ →
    ∀ (B : Subalgebra O W) (M : TwistedRootModel O {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} B), IsModelOfLineCover Λ cu B M → M.N = N →
    ∀ (n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L), 0 < n → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
      (∀ a : ka', algebraMap K' L (algebraMap ka' K' a) = algebraMap k L (algebraMap ka' k a)) → Subfield.closure (Set.range (algebraMap K' L) ∪ Set.range (algebraMap k L)) = ⊤ →
      (∀ a : K', c.φ^[n] (algebraMap K' L a) = algebraMap K' L a ^ Nat.card ka') → (∀ x, (c'.bl x).1 = x.1.comap (algebraMap K' L)) →
      (∀ a : K, algebraMap K L a ∈ (algebraMap K' L).range) →
      HasFlatPowerSumsAndTwist {x : PadicSections.B.HPlace k L | c.bl x ∉ S'} c' M (fun z => Λ.τ (cu.x z - y)) n

theorem natCast_card_eq_zero_of_algebra_tower {ka k k₁ : Type} [Field ka] [Finite ka] [Field k] [Field k₁] [Algebra ka k] [Algebra k k₁] : ((Nat.card ka : ℕ) : k₁) = 0 := by
  have := Fintype.ofFinite ka
  rw [Nat.card_eq_fintype_card]
  have h0 : ((Fintype.card ka : ℕ) : ka) = 0 := FiniteField.cast_card_eq_zero ka
  have h1 := congrArg (fun x => algebraMap k k₁ (algebraMap ka k x)) h0
  simp only [map_natCast, map_zero] at h1
  exact h1

theorem one_le_of_associated_prime_pow_pow {ka k k₁ O : Type} [Field ka] [Finite ka] [Field k] [Field k₁] [Algebra ka k] [Algebra k k₁] [CommRing O] (r : O →+* k₁) (π : O) (p f N : ℕ)
    (hcard : Nat.card ka = p ^ f) (hN : Associated ((p : O) ^ f) (π ^ N)) : 1 ≤ N := by
  by_contra h0
  have hN0 : N = 0 := by omega
  subst hN0
  rw [pow_zero, associated_one_iff_isUnit] at hN
  have hu := hN.map r
  have h1 : r ((p : O) ^ f) = ((Nat.card ka : ℕ) : k₁) := by rw [hcard]; simp
  rw [h1, natCast_card_eq_zero_of_algebra_tower (k := k)] at hu
  exact not_isUnit_zero hu

theorem twistedCurveModelOfHypotheses_of_liftedPlaneModel (hA : ExistsTeichmullerLiftedPlaneModel) (hB : FrobeniusSlopeModelProperties) (hC : PowerSumsAndTwistFlat) : TwistedCurveModelOfHypotheses := by
  intro _ _ _ _ _ _ _ hMoE hGmX _ _ _ _ _ ka K k L _ _ _ _ _ _ _ _ _ _ _ c g K0 om pi hK hW hpi hok S p f N O K₀ k₁ _ _ _ _ _ _ _ _ _ π ζ _ r y hp hcard hπ hrπ hrs hζ hN hy
  obtain ⟨S', t, R, E, _, _, _, _, _, _, Λ, W, _, _, _, _, cu, ρ, hS, ht, hΛ, hΛπ, hΛp, hΛf, hΛr, hcu, hbr⟩ :=
    hA ka K k L c g K0 om pi hK hW hpi hok S p f N O K₀ k₁ π ζ r y hp hcard hπ hrπ hrs hζ hN hy
  subst hΛπ
  have hN1 : 1 ≤ N := one_le_of_associated_prime_pow_pow (k := k) r Λ.π p f N hcard hN
  obtain ⟨B, M, hMk, hMN⟩ := hMoE O k₁ R E Λ hΛ W _ cu hcu N
  have hGm := hGmX O k₁ R E Λ hΛ W _ cu hcu K₀ B M hMk (hMN ▸ hN1)
  obtain ⟨hev, hLa⟩ := hB O k₁ R E Λ hΛ W _ cu hcu B M hMk
  refine ⟨S', t, {x | c.bl x ∉ S'}, B, inferInstance, inferInstance, M, fun z => Λ.τ (cu.x z - y), hS, rfl, ht, hMk.2.1, hMk.2.2.1.trans hΛp,
    hMk.2.2.2.1.trans hΛf, hMN, hGm, fun z => ⟨?_, (hev z).1, (hbr.2.2.2.2 z).2.1, ?_, (hev z).2.1, (hev z).2.2⟩, hLa, ?_⟩
  · rw [hMk.2.2.2.2.1]; exact (hbr.2.2.2.2 z).1
  · rw [← hΛr, hΛ.2.2.2.2.2.1, (hbr.2.2.2.2 z).2.2.1]
  · intro n ka' K' _ _ _ _ _ c' hn hc' hff h1 h2 h3 h4 h5
    exact hC ka K k L c g K0 om pi hK hW hpi hok S p f N O K₀ k₁ Λ.π ζ r y hp hcard hπ hrπ hrs hζ hN hy S' t R E Λ W cu ρ hS ht hΛ rfl hΛp hΛf hΛr hcu hbr
      B M hMk hMN n ka' K' c' hn hc' hff h1 h2 h3 h4 h5


def ScGOf3 : Prop := ExtendedValuationRingStatement → FlatFunctionClosureStatement → Inf → Aut → V1N → CoeffConditionMonotoneInPlaces → BC0 → BCw → CzE → CzU → TwistedCurveModelExists → E1 → SlopeModelStatement → ScG
