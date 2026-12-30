import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde
import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces

def evO {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} (m : Multiset (ShiftedCuspidalTerm S)) : Sys k := ev (m.map Subtype.val)
def PowersAreUnramifiedCharacters {k : Type} [Field k] [NumberField k] (κ : Pl k → ℂ) : Prop := ∀ (S : Finset (Pl k)) (j : ℕ), satakeSystemTheory.Cusp S (ch (κ ^ j))
def MulPreservesSpanInjective {X P : Type} (φ : X → P → ℂ) (A : P → ℂ) : Prop := ∀ f ∈ Submodule.span ℂ (Set.range φ), A * f ∈ Submodule.span ℂ (Set.range φ) ∧ (A * f = 0 → f = 0)

section
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M]
def gR (g : K →ₐ[F] M) (a : Sys K) : Sys M := fun u => (a (gU g u)).map (· ^ gF g u)
variable (F) in
abbrev DegreeOnePlacePairs (SM : Finset (Pl M)) : Type := {p : PlaceExponentPair M // p.1 ∉ SM ∧ HasResidueDegreeOne F p.1}
variable (F) in
def fM (SM : Finset (Pl M)) (x : ShiftedCuspidalTerm SM) (p : DegreeOnePlacePairs F SM) : ℂ := fn x.1 p.1
def xi (SM : Finset (Pl M)) (κ : Pl K → ℂ) (o g : K →ₐ[F] M) (p : DegreeOnePlacePairs F SM) : ℂ := (κ (gU g p.1.1) / κ (gU o p.1.1)) ^ (p.1.2 : ℕ)
def ph (SM : Finset (Pl M)) (c D : Sys K) (o g : K →ₐ[F] M) (p : DegreeOnePlacePairs F SM) : ℂ := ps 1 c (gU g p.1.1, p.1.2) * ps 1 D (gU o p.1.1, p.1.2)
def ExcludedPlaceSets (N N₁ : ℕ) (S : Finset (Pl K)) (S₀ : Finset (Pl F)) (S₁ : Finset (Pl K)) (SM : Finset (Pl M)) : Prop := OvN N S ∧ N ∣ N₁ ∧ OvN N₁ S₀ ∧ OvN N₁ S₁ ∧ OvN N₁ SM
def IsLiftOfTerms (o : K →ₐ[F] M) (S : Finset (Pl K)) (SM : Finset (Pl M)) (Dl : ShiftedCuspidalTerm S → Multiset (ShiftedCuspidalTerm SM)) : Prop := ∀ x, ∀ u ∉ SM, evO (Dl x) u = gR o (ev {x.1}) u
variable (F) in
def HasTwistedInductionParameters (S : Finset (Pl K)) (c D : Sys K) (κ : Pl K → ℂ) (Y : ℕ → Multiset (ShiftedCuspidalTerm S)) : Prop := ∀ j, ∀ v ∉ S, HasResidueDegreeOne F v →
  evO (Y j) v = ten ((ind (k := F) K (tw c (κ ^ j)) (v.under (𝓞 F))).map (· / κ v ^ j)) (D v)
end

def St_fs : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (v : Pl F), {w : Pl K | w.under (𝓞 F) = v}.Finite ∧
  ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, w.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank F K
def UnitaryHeckeCharacterPowers : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Finset (Pl k)) (fd : Pl k → ℕ), (∀ u ∈ V, 0 < fd u) → ∃ κ : Pl k → ℂ, Fre V fd κ ∧ PowersAreUnramifiedCharacters κ
def FiniteFibresOfLift : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S T : Finset (Pl k)) (T' : Finset (Pl K)) (b : ℝ × Sys K), S ⊆ T → StAt T T' → Over T T' → IsSum satakeSystemTheory T' {b} →
  {x : ShiftedCuspidalTerm S | ∃ m, IsSum satakeSystemTheory T' m ∧ (∀ w ∉ T', ev m w = res K (ev {x.1}) w) ∧ b ∈ m}.Finite
def TermLiftsExist : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S T : Finset (Pl k)) (T' : Finset (Pl K)), S ⊆ T → StAt T T' → Over T T' →
  ∃ Dl : ShiftedCuspidalTerm S → Multiset (ShiftedCuspidalTerm T'), (∀ x, ∀ w ∉ T', evO (Dl x) w = res K (ev {x.1}) w) ∧ (∀ y, {x | y ∈ Dl x}.Finite) ∧ ∀ x, Dl x ≠ 0
def St_e0 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (S : Finset (Pl K)) (c D : Sys K) (n n' : ℕ) (κ : Pl K → ℂ), OvN N S → HasNonzeroEntriesOfCard S n c → HasNonzeroEntriesOfCard S n' D → PowersAreUnramifiedCharacters κ →
  (∀ j : ℕ, IsAutomorphicAtDegreeOnePlaces F S (tn (res K (ind (k := F) K (tw c (κ ^ j)))) D)) → ∃ Y : ℕ → Multiset (ShiftedCuspidalTerm S), HasTwistedInductionParameters F S c D κ Y ∧ ∀ j, (Y j).card ≤ Module.finrank F K * n * n'
def DegreeOnePlaceGaloisEmbeddings : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (_ : K →ₐ[F] M) (N₁ : ℕ) (SM : Finset (Pl M)), OvN N₁ SM → ∀ u ∉ SM, HasResidueDegreeOne F u →
  ∀ b : Sys K, ind (k := F) K b (u.under (𝓞 F)) = ∑ g : K →ₐ[F] M, b (gU g u)
def St_e1 : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (o : K →ₐ[F] M) (N N₁ : ℕ) S (S₀ : Finset (Pl F)) S₁ (SM : Finset (Pl M)) (c D : Sys K) (κ : Pl K → ℂ) Y Dl, ExcludedPlaceSets N N₁ S S₀ S₁ SM → HasTwistedInductionParameters F S c D κ Y → IsLiftOfTerms o S SM Dl →
  ∀ j, EisensteinSums.sm (fM F SM) ((Y j).bind Dl) = ∑ g, xi SM κ o g ^ j * ph SM c D o g
def St_e2 : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra F K] [Algebra F M] [IsGalois F M] (o : K →ₐ[F] M) (N₁ : ℕ) (S₁ : Finset (Pl K)) (SM : Finset (Pl M)) (κ : Pl K → ℂ), OvN N₁ S₁ → OvN N₁ SM → (∀ g : K →ₐ[F] M, @StF K M _ _ _ _ g.toRingHom.toAlgebra) → PowersAreUnramifiedCharacters κ → (∀ v, κ v ≠ 0) →
  ∃ T : (K →ₐ[F] M) → Equiv.Perm (ShiftedCuspidalTerm SM), (∀ g x, fM F SM (T g x) = xi SM κ o g * fM F SM x) ∧
    ∀ g h x (n : ℕ), 0 < n → (T g ^ n) x = (T h ^ n) x → ∀ u ∉ SM, HasResidueDegreeOne F u → IsOfFinOrder (κ (gU g u) / κ (gU h u))
def TermsLinearlyIndependent : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] (S₀ : Finset (Pl F)) (SM : Finset (Pl M)), ProductsExactOff S₀ → Over S₀ SM → StAt S₀ SM → LinearIndependent ℂ (fM F SM)
def ActionWithSeparatedPowers : Prop := ∀ (X P I : Type) [Fintype I] (φ : X → P → ℂ) (ξ : I → P → ℂ) (T : I → Equiv.Perm X), EisensteinSums.Act φ ξ T → (∀ g h, g ≠ h → EisensteinSums.Fr T g h) → MulPreservesSpanInjective φ (EisensteinSums.DifferenceProduct ξ)
def MultisetSolutionUnique : Prop := ∀ (X P : Type) (φ : X → P → ℂ) (A A' ψ : P → ℂ) (U U' : Multiset X), LinearIndependent ℂ φ → MulPreservesSpanInjective φ A → MulPreservesSpanInjective φ A' → A * EisensteinSums.sm φ U = A * ψ → A' * EisensteinSums.sm φ U' = A' * ψ → U = U'
def MultisetEqOfEscapingBounds : Prop := ∀ (E A : Multiset ℂ) (O : ℕ → Multiset ℂ) (J : Set ℕ), J.Infinite → (∀ j ∈ J, E ≤ A + O j) → E.card = A.card → (∀ z, {j | z ∈ O j}.Finite) → E = A
def St_e4b : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N : ℕ) (S : Finset (Pl K)) (c D : Sys K) (n n' : ℕ) (κ : Pl K → ℂ) (V : Finset (Pl K)), OvN N S → HasNonzeroEntriesOfCard S n c → HasNonzeroEntriesOfCard S n' D → Fre V (fun w => w.asIdeal.inertiaDeg (𝓞 F)) κ →
  ∀ v ∉ S, HasResidueDegreeOne F v → (∀ w : Pl K, w.under (𝓞 F) = v.under (𝓞 F) → w ∈ V) → ∃ O : ℕ → Multiset ℂ, (∀ z, {j | z ∈ O j}.Finite) ∧
    ∀ j, ten ((ind (k := F) K (tw c (κ ^ j)) (v.under (𝓞 F))).map (· / κ v ^ j)) (D v) = ten (c v) (D v) + O j

end GeneralLinearForms.RecurrencesAndSeparation
