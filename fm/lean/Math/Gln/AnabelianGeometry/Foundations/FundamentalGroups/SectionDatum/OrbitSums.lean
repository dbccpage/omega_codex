import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Filter
namespace PadicSections.G.SectionDatumSenTheory
section D
def Big (l : ℕ) (C : Type) [NormedField C] : Prop :=
  IsUltrametricDist C ∧ CompleteSpace C ∧ IsAlgClosed C ∧ ‖(l : C)‖ = (l : ℝ)⁻¹
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C] {B : Type} [Field B]
structure IsTiltOf (O : ValuationSubring B) (sh : B →*₀ C) (θ : WittVector l O →+* C) : Prop where
  mem : ∀ a, a ∈ O ↔ ‖sh a‖ ≤ 1
  th : (∀ a : O, θ (WittVector.teichmuller l a) = sh a) ∧ ∀ w, ‖θ w‖ ≤ 1
  perf : Function.Bijective fun a : B => a ^ l
  sys : ∀ ξ : ℕ → C, (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n
  act : ∀ γ : C ≃+* C, (∀ z, ‖γ z‖ = ‖z‖) → ∃ g : B ≃+* B, ∀ a, sh (g a) = γ (sh a)
def Cls (K : Subfield B) : Prop := ∀ (P : Polynomial B) z, P ≠ 0 → (∀ i, P.coeff i ∈ K) → P.eval z = 0 → z ∈ K
def ClosedSpanOfSubfieldImage (sh : B →*₀ C) (K : Subfield B) : Set C := closure (AddSubgroup.closure (sh '' K) : Set C)
variable {T : Type} [AddCommGroup T]
def IsCrossedHomOn {G : Type} [Group G] (P : G → Prop) (ρ : G → T →+ T) (c : G → T) : Prop :=
  ∀ σ τ, P σ → P τ → ρ (σ * τ) = (ρ σ).comp (ρ τ) ∧ c (σ * τ) = c σ + ρ σ (c τ)
def Fmo (k k' : FinitePadicSubfield l) (ρ : Au l → T →+ T) : Prop := Finite T ∧ (∀ t : T, l • t = 0) ∧ k.1 ≤ k'.1 ∧ IsCrossedHomOn (IsIsometryFixingField k) ρ 0 ∧
  ∀ σ, IsIsometryFixingField k' σ → ρ σ = AddMonoidHom.id T
def CocycleLiftsAlong {T' : Type} [AddCommGroup T'] (L : FinitePadicSubfield l) (ρ' : Au l → T' →+ T') (π : T' →+ T) (c : Au l → T) : Prop :=
  ∃ c', IsCrossedHomOn (IsIsometryFixingField L) ρ' c' ∧ (HoldsOnOpenSubgroup₂ fun σ => c' σ = 0) ∧ ∀ σ, IsIsometryFixingField L σ → π (c' σ) = c σ
def IsBoundedPadicSequence (x : ℕ → ℂ_[l]) : Prop := ∃ K, ∀ i, ‖x i‖ ≤ K
structure IsUltralimit₂ (U : Ultrafilter ℕ) (lm : (ℕ → ℂ_[l]) → C) : Prop where
  rng : ∀ x y, IsBoundedPadicSequence x → IsBoundedPadicSequence y → lm (x + y) = lm x + lm y ∧ lm (x * y) = lm x * lm y
  nrm : ∀ x, IsBoundedPadicSequence x → Tendsto (fun i => ‖x i‖) U (nhds ‖lm x‖)
  sur : ∀ z, ∃ x, IsBoundedPadicSequence x ∧ (∀ i, IsAlgebraic ℚ_[l] (x i)) ∧ lm x = z
  act : ∀ σ : ℕ → Au l, (∀ i, Iso (σ i)) → ∃ γ : C ≃+* C, ∀ x, IsBoundedPadicSequence x → γ (lm x) = lm fun i => σ i (x i)
end D
def ExistsUltralimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
  ∃ (C : Type) (_ : NormedField C) (lm : (ℕ → ℂ_[l]) → C), Big l C ∧ IsUltralimit₂ U lm
def ExistsTilt₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C], Big l C →
  ∃ (B : Type) (_ : Field B) (_ : CharP B l) (O : ValuationSubring B) (sh : B →*₀ C) (θ : WittVector l O →+* C), IsTiltOf O sh θ
def TiltFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ →
  (∀ a b, ‖sh (a + b) - sh a - sh b‖ ≤ (l : ℝ)⁻¹ * max ‖sh a‖ ‖sh b‖) ∧ IsAlgClosed B
def TiltKrasner : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ → ∀ (K : Subfield B) (ϖ : O) (N : ℕ) (w : WittVector l O),
  (∀ a, a ^ l ∈ K → a ∈ K) → (ϖ : B) ∈ K → sh ϖ = l → (∀ i, (w.coeff i : B) ∈ K) → ‖θ w‖ ≤ ((l : ℝ) ^ N)⁻¹ →
  ∃ x y : WittVector l O, (∀ i, (x.coeff i : B) ∈ K ∧ (y.coeff i : B) ∈ K) ∧
    w = (l - WittVector.teichmuller l ϖ) * x + WittVector.teichmuller l ϖ ^ N * y
def Tr : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ → ∀ (K : Subfield B) (ϖ : B) (w : WittVector l O),
  Cls K → sh ϖ = l → w ≠ 0 → θ w = 0 → (∀ i, (w.coeff i : B) ∈ K) → ∀ ε > (0 : ℝ), ∃ a ∈ K, ‖sh (ϖ - a)‖ ≤ ε
def TiltSecondProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ → ∀ (K : Subfield B) (ϖ : B), Cls K → sh ϖ = l →
  (∀ ε > (0 : ℝ), ∃ a ∈ K, ‖sh (ϖ - a)‖ ≤ ε) → ∀ x ∈ ClosedSpanOfSubfieldImage sh K, ∃ a ∈ K, ‖x - sh a‖ ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) * ‖x‖
def TiltThirdProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] (B : Type) [Field B] [CharP B l] (O : ValuationSubring B)
    (sh : B →*₀ C) (θ : WittVector l O →+* C), Big l C → IsTiltOf O sh θ → ∀ K : Subfield B, Cls K →
  (∀ x ∈ ClosedSpanOfSubfieldImage sh K, ∃ a ∈ K, ‖x - sh a‖ ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) * ‖x‖) →
  ∀ (P : Polynomial C) z, P ≠ 0 → (∀ i, P.coeff i ∈ ClosedSpanOfSubfieldImage sh K) → P.eval z = 0 → z ∈ ClosedSpanOfSubfieldImage sh K
def ArtinSchreierOrbitStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (B G T T' : Type) [Field B] [CharP B l] [Group G] [AddCommGroup T] [AddCommGroup T']
    [Finite T'] (a : G →* (B ≃+* B)) (ρ : G → T →+ T) (ρ' : G → T' →+ T') (π : T' →+ T) (c : G → T) (S : Finset B),
    IsAlgClosed B → (∀ t : T', l • t = 0) → Function.Surjective π → IsCrossedHomOn (fun _ => True) ρ c → IsCrossedHomOn (fun _ => True) ρ' 0 →
    (∀ g t, π (ρ' g t) = ρ g (π t)) → (∀ g, ∀ z ∈ S, a g z ∈ S) →
    (∀ g, (∀ z ∈ S, a g z = z) → ρ' g = AddMonoidHom.id T' ∧ c g = 0) →
  ∃ (c' : G → T') (S' : Finset B), IsCrossedHomOn (fun _ => True) ρ' c' ∧ (∀ g, π (c' g) = c g) ∧ (∀ g, ∀ z ∈ S', a g z ∈ S') ∧
    ∀ g, (∀ z ∈ S', a g z = z) → c' g = 0
def FiniteCoverCocycleLifting : Prop := ∀ (l r : ℕ) [Fact l.Prime] (C G T T' : Type) [NormedField C] [Group G] [AddCommGroup T] [AddCommGroup T']
    [Finite T'] (a : G →* (C ≃+* C)) (ρ : G → T →+ T) (ρ' : G → T' →+ T') (π : T' →+ T) (c : G → T) (S : Finset C)
    (z : ℤ_[l] →+* C) (ξ : ℕ → Fin r → C) (Q : MvPolynomial (Fin r) ℤ_[l]), Big l C → (∀ u, ‖z u‖ ≤ 1) →
    (∀ g x, ‖a g x‖ = ‖x‖) → (∀ n j, ξ (n + 1) j ^ l = ξ n j ∧ ∀ g, a g (ξ n j) = ξ n j) →
    MvPolynomial.eval₂ z (ξ 0) Q = 0 → (∃ n, MvPolynomial.eval₂ z (ξ n) Q ≠ 0) →
    (∀ x ∈ S, IsAlgebraic (Subring.closure (Set.range z ∪ Set.range (ξ 0))) x) →
    (∀ t : T', l • t = 0) → Function.Surjective π → IsCrossedHomOn (fun _ => True) ρ c → IsCrossedHomOn (fun _ => True) ρ' 0 →
    (∀ g t, π (ρ' g t) = ρ g (π t)) → (∀ g, (∀ x ∈ S, a g x = x) → ρ' g = AddMonoidHom.id T' ∧ c g = 0) →
  ∃ (c' : G → T') (S' : Finset C), IsCrossedHomOn (fun _ => True) ρ' c' ∧ (∀ g, π (c' g) = c g) ∧ (∀ g, ∀ x ∈ S', a g x ∈ S') ∧
    ∀ g, (∀ x ∈ S', a g x = x) → ρ' g = AddMonoidHom.id T' ∧ c' g = 0
def Lo : Prop := ∀ (l : ℕ) [Fact l.Prime] (C T T' : Type) [NormedField C] [AddCommGroup T] [AddCommGroup T'] [Finite T] [Finite T']
    (U : Ultrafilter ℕ) (lm : (ℕ → ℂ_[l]) → C) (L : ℕ → FinitePadicSubfield l) (ρ' : Au l → T' →+ T') (π : T' →+ T) (c : ℕ → Au l → T)
    (G : Subgroup (ℕ → Au l)) (a : G →* (C ≃+* C)) (ρs : G → T' →+ T') (cs : G → T') (S : Finset C), Big l C → IsUltralimit₂ U lm →
    (∀ σ, σ ∈ G ↔ ∀ i, IsIsometryFixingField (L i) (σ i)) → (∀ g : G, ∀ x, IsBoundedPadicSequence x → a g (lm x) = lm fun i => g.1 i (x i)) →
    (∀ g : G, ∀ᶠ i in U, ρs g = ρ' (g.1 i) ∧ π (cs g) = c i (g.1 i)) → IsCrossedHomOn (fun _ => True) ρs cs →
    (∀ g, ∀ x ∈ S, a g x ∈ S) → (∀ g, (∀ x ∈ S, a g x = x) → ρs g = AddMonoidHom.id T' ∧ cs g = 0) →
  ∀ᶠ i in U, CocycleLiftsAlong (L i) ρ' π (c i)
def ConjugateCurveRootsOfUnity : Prop := ∀ (l d : ℕ) (C : Type) [Field C] [CharZero C] (A : Finset (C × C)) (X Y Z : ℕ → C), l.Prime → 0 < d →
  (∀ u ∈ A, u.1 ≠ 0 ∧ u.2 ≠ 0) → (∀ n, X (n + 1) ^ l = X n ∧ Y (n + 1) ^ l = Y n ∧ Z (n + 1) ^ l = Z n) →
  (∀ n, ∃ u ∈ A, u.1 * X n = (Z n - u.2 * Y n) ^ d) → ∃ j > 0, ∀ n,
    X (n + j) * Z n ^ d = X n * Z (n + j) ^ d ∧ X (n + j) * Y n ^ d = X n * Y (n + j) ^ d ∧ Y (n + j) * Z n = Y n * Z (n + j)
def PowerSubgroupIndex : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), PadicCyclotomicLayer l 1 ≤ k.1 →
  (powMonoidHom l : (k.1)ˣ →* (k.1)ˣ).range.index = l ^ (Module.finrank ℚ_[l] k.1 + 2)
def KummerNormSymmetry₂ : Prop := ∀ (l : ℕ) (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (ζ a b : k) (α : K) (β x : K'),
  l.Prime → IsPrimitiveRoot ζ l → Module.finrank k K = l → Module.finrank k K' = l → α ^ l = algebraMap k K a →
  β ^ l = algebraMap k K' b → α ∉ Set.range (algebraMap k K) → β ∉ Set.range (algebraMap k K') → Algebra.norm k x = a →
  ∃ y : K, Algebra.norm k y = b
def NormGroupLocalClassField : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), l ≠ 2 → PadicCyclotomicLayer l 1 ≤ k.1 → ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧
  ∀ T, IsCosetTransversal₃ (IsIsometryFixingField k) (IsIsometryFixingField k') T → ∀ u ∈ k'.1, ∃ w ∈ k.1, ∏ τ ∈ T, τ u = w ^ l
def ExistsCoboundingCover : Prop := ∀ (l : ℕ) [Fact l.Prime] (k k₁ : FinitePadicSubfield l) (T : Type) [AddCommGroup T] (ρ : Au l → T →+ T), l ≠ 2 → Fmo k k₁ ρ →
  ∃ (k₂ : FinitePadicSubfield l) (T' : Type) (_ : AddCommGroup T') (ρ' : Au l → T' →+ T') (π : T' →+ T), Fmo k k₂ ρ' ∧ Function.Surjective π ∧
    (∀ σ, IsIsometryFixingField k σ → ∀ t, π (ρ' σ t) = ρ σ (π t)) ∧ ∀ c, CocycleLiftsAlong k ρ' π c → ∃ t, ∀ σ, IsIsometryFixingField k σ → c σ = ρ σ t - t
def SingleOrbitSum : Prop := ∀ (l : ℕ) [Fact l.Prime] (k k₂ L : FinitePadicSubfield l) (T T' I : Type) [AddCommGroup T] [AddCommGroup T'] [Fintype I]
    (ρ : Au l → T →+ T) (ρ' : Au l → T' →+ T') (π : T' →+ T) (w : Au l → Equiv.Perm I) (g : Au l → I → T) (i : I),
    Fmo k k₂ ρ' → Function.Surjective π → (∀ σ, IsIsometryFixingField k σ → ∀ t, π (ρ' σ t) = ρ σ (π t)) → k.1 ≤ L.1 →
    (∀ σ τ, IsIsometryFixingField k σ → IsIsometryFixingField k τ → w (σ * τ) = w σ * w τ ∧ ∀ j, g (σ * τ) j = g σ (w τ j) + ρ σ (g τ j)) →
    (∀ j, ∃ σ, IsIsometryFixingField k σ ∧ w σ i = j) → (∀ σ, IsIsometryFixingField k σ → (w σ i = i ↔ IsIsometryFixingField L σ)) →
  CocycleLiftsAlong L ρ' π (fun σ => g σ i) → CocycleLiftsAlong k ρ' π fun σ => ∑ j, g σ j
end PadicSections.G.SectionDatumSenTheory
