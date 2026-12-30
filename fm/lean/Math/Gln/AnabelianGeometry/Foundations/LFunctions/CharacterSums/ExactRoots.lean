import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.RootsModuloLevel
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
def IsPlaceValueFunction (X : Cv K) (a : ℕ) (dg : X.I → ℕ) (b : HE.Cl K) (Q : ℕ) (f : X.I → kF (K := K) p) : Prop := ∃ c : kF (K := K) p, c ≠ 0 ∧ ∀ (v : X.I) (w : ValuationSubring (HE.Cl K))
  (b₀ : kF (K := K) p), w.comap (algebraMap X.F _) = v.1 → w.valuation (b - (b₀ : HE.Cl K)) < 1 → f v = c ^ dg v * b₀ ^ ((p ^ (a * dg v) - 1) / (Q - 1))
def Ser (X Y : Cv K) (a : ℕ) (bX bY : HE.Cl K) (Q : ℕ) : Prop := X.IsAdmissibleCurve p a ∧ Y.IsAdmissibleCurve p a ∧ ∃ E i₁ dX gX dY gY fX fY D, Eis p E ∧ AreDegreesAndFrobeniusElements p X a dX gX ∧ AreDegreesAndFrobeniusElements p Y a dY gY ∧
  IsPlaceValueFunction p X a dX bX Q fX ∧ IsPlaceValueFunction p Y a dY bY Q fY ∧ EulerProductSeries dX (tc p E ∘ fX) = EulerProductSeries dY (tc p E ∘ fY) * D ∧ ∀ n, ((p : RamifiedWittVector p E (kF (K := K) p)) ^ a) ^ (n - i₁) ∣ PowerSeries.coeff n D
def IsCurveModelOverEmbedding {L : Type} [Field L] (φ : L →+* HE.Cl K) (S : Set (ValuationSubring L)) (X : Cv K) (a : ℕ) : Prop :=
  X.F.toSubfield = SubfieldWithFiniteConstants p (Set.range φ) a ∧ ∀ w, Gd X.F X.S w → w.comap φ ∉ S
def ForallFunctionFieldWithPlaces (P : ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Set (ValuationSubring L)), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (k L : Type)
  [Field k] [Finite k] [CharP k p] [Field L] [Algebra k L], B.IsFunField k L → ∀ S : Set (ValuationSubring L), S.Finite → (∃ v ∈ S, v ≠ ⊤) → P p k L S
def IsUnitOutsidePlaces {L : Type} [Field L] (S : Set (ValuationSubring L)) (b : L) : Prop := b ≠ 0 ∧ ∀ v ∉ S, v.valuation b = 1
def S2H : Prop := ForallFunctionFieldWithPlaces fun p _ k L _ _ _ S => ∀ SV : Set (ValuationSubring (RatFunc k)), SV.Finite → (∃ v ∈ SV, v ≠ ⊤) → ∃ r M : ℕ, 1 ≤ M ∧
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], B.IsFunField ka K → ∀ (φ : L →+* HE.Cl K) (ψ : RatFunc k →+* HE.Cl K) X Y (a N j Q : ℕ) bU bV,
  (∀ c, φ (algebraMap k L c) = ψ (RatFunc.C c)) → IsCurveModelOverEmbedding p φ S X a → IsCurveModelOverEmbedding p ψ SV Y a → 1 ≤ N → p ^ a = (Nat.card k ^ N) ^ j → Q - 1 ∣ Nat.card k ^ N - 1 → IsUnitOutsidePlaces S bU →
  IsUnitOutsidePlaces SV bV → Ser p X Y a (φ bU) (ψ bV) Q → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → MatchedCharacterSumRoots k om SV (bV ^ ((Nat.card k ^ N - 1) / (Q - 1))) S (bU ^ ((Nat.card k ^ N - 1) / (Q - 1))) (Nat.card k ^ N) r M
def RtX : Prop := ForallFunctionFieldWithPlaces fun p _ k _ _ _ _ S => ∃ r : ℕ, ∀ (om : TeichmullerMapData k p) N b, 1 ≤ N → IsUnitOutsidePlaces S b → ∃ α β : Fin r → PadicAlgCl p, (∀ i, ‖α i‖ ≤ 1 ∧
  ‖β i‖ ≤ ‖((Nat.card k ^ N : ℕ) : PadicAlgCl p)‖) ∧ ∀ m, 1 ≤ m → sm k om S (Nat.card k ^ N) m b + ∑ i, α i ^ m = ∑ i, β i ^ m
def Fx : Prop := ForallFunctionFieldWithPlaces fun p _ k _ _ _ _ S => ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ x, x ^ Nat.card k = x → σ x = x) →
  ∀ Q m b, σ (sm k om S Q m b) = sm k om S Q m b
def PadicRootOfUnityOrderBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (f D : ℕ), 1 ≤ f → ∃ M, 1 ≤ M ∧ ∀ ζ : PadicAlgCl p, IsOfFinOrder ζ →
  {x | ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ y, y ^ p ^ f = y → σ y = y) ∧ σ ζ = x}.encard ≤ D → ζ ^ M = 1
def ExactRootsFiniteFieldLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k F : Type) [Field k] [Finite k] [CharP k p] [Field F] [CharP F p] (ι : F ≃+* AlgebraicClosure k)
  (om : TeichmullerMapData k p) (x : F →₀ ℤ) (κ : ℕ), Eis p E → IsAdditiveModMaximalIdeal om → (p : RamifiedWittVector p E F) ^ κ ∣ x.sum (fun c n => n • tc p E c) →
  ‖x.sum fun c n => n • om.om (ι c)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖
def PadicSeriesMultisetLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ Λ' D : PowerSeries (PadicAlgCl p)) (A B A' B' : Multiset (PadicAlgCl p)) (ρ : ℝ) (i₁ : ℕ), 0 < ρ → ρ ≤ 1 →
  HasLogDerivativePowerSums Λ (fun m => (B.map (· ^ m)).sum - (A.map (· ^ m)).sum) → HasLogDerivativePowerSums Λ' (fun m => (B'.map (· ^ m)).sum - (A'.map (· ^ m)).sum) → (∀ x ∈ B', ‖x‖ ≤ ρ) →
  Λ = Λ' * D → (∀ n, ‖PowerSeries.coeff n D‖ ≤ ρ ^ (n - i₁)) → ∀ x ∈ A', ρ < ‖x‖ → x ∈ A


end AffineCurveCorrespondences
end G
end PadicSections
