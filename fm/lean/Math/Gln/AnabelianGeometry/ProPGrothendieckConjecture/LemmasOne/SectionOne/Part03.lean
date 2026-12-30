import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Val)
open scoped Classical
def NormedRingCondition (l : ℕ) (K : Type) [NormedCommRing K] : Prop := IsCompleteUltrametricRing K ∧ IsUnit (l : K) ∧ ∀ x : K, ‖l * x‖ = ‖x‖ / l
def AdditiveMapCondition {K : Type} [NormedCommRing K] (d : K →+ K) : Prop := Continuous d ∧ ∀ x y, d (x * y) = x * d y + y * d x
def ShortPathIntegrals : Prop := ∀ (l : ℕ) (K : Type) [NormedCommRing K] (c x y x₁ y₁ : K), l.Prime → l ≠ 2 → NormedRingCondition l K → ‖c‖ ≤ 1 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Un ⊤ y → ‖x₁ - x‖ < 1 → ‖y₁ - y‖ < 1 → y ^ 2 = x * (x - 1) * (x - c) → y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - c) →
  ∃ α β : K, (∀ d ω ω₁, AdditiveMapCondition d → d c = 0 → d x = 2 * y * ω → d x₁ = 2 * y₁ * ω₁ → d α = ω₁ - ω ∧ d β = x₁ * ω₁ - x * ω) ∧ ∀ (K' : Type) [NormedCommRing K'] (ψ : K →+* K') (T : Subring K'), NormedRingCondition l K' → (∀ z, ‖ψ z‖ ≤ ‖z‖ ∧ ψ z ∈ T) → IsClosed (T : Set K') →
    ∀ t ∈ T, ∀ v ∈ T, ∀ i ∈ T, ‖i‖ ≤ 1 → (ψ x - t) * i = 1 → v ^ 2 = t * (t - 1) * (t - ψ c) → ∃ G ∈ T, ∀ d ω i₁, AdditiveMapCondition d → (∀ z, d (ψ z) = 0) → d t = 2 * v * ω → d v = (3 * t ^ 2 - 2 * (1 + ψ c) * t + ψ c) * ω → (ψ x₁ - t) * i₁ = 1 →
      ω * ((ψ y₁ + v) * i₁ - (ψ y + v) * i) + d G = ω * (ψ β - t * ψ α)
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  (E : El P b a ε) (S : Sv P r)
def ArePolarPartPrimitives (x y u v : S.K) : Prop := ∀ ω, S.C.de x = 2 * y * ω → S.C.de u - ω ∈ S.C.B ∧ S.C.de v - x * ω ∈ S.C.B
abbrev lg0 (z : S.Z) : S.K := S.V.L (S.at z 0)
structure Fa (I : Type) where
  (x y u v : I → S.K)
  e : I → Fin (r + 1) → ℕ
  J : I → CoverHom E S
  J' : I → E.toSv.Z →ₗ[ℚ_[l]] S.Z
  ok : ∀ i, IsModelMapWithOrders E S (x i) (y i) (e i) ∧ Up E S (x i) (y i) (e i) (J' i) ∧ Un ⊤ (y i) ∧ ArePolarPartPrimitives S (x i) (y i) (u i) (v i)
variable {E S} {S' : Sv P r'} {I I' : Type} [Fintype I] (Φ : Fa E S I) (Φ' : Fa E S' I') (Y : TiltedEllipticCover E B) {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} (X : ModelInDiscsAtInfinity M τ S.C)
def LinkingTerms : Prop := ∀ i j, ∃ T : Tm E S S', T.p 0 = (Φ.x i, Φ.y i) ∧ T.x = Φ'.x j ∧ T.y = Φ'.y j ∧ T.ComputesComposite (Φ.J i) (Φ'.J' j)
def RationalPullbacks : Set (E.toSv.Z →ₗ[ℚ_[l]] S.Z) := {j' | (∀ z, S.V.π (j' z) = j' (E.V.π z)) ∧ ∀ j ∈ InducedHomLattice X E, PadicSections.G.LocalCurveModels.IsInSaturation (AddSubgroup.closure {1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1}) (j ∘ₗ j')}
def FirstAuxCondition₂ : Prop := ∀ n : I → ℤ, ∑ i, n i • Φ.J i = 0 → ∑ i, n i • Φ.J' i = 0
def LatticesFilledFormDefinite : Prop := M.ActsWithinComponentClasses k τ ∧ (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) ∧ (∀ i, Φ.J i ∈ InducedHomLattice X E ∧ Φ.J' i ∈ RationalPullbacks Y X ∧ Φ.J i ∘ₗ Φ.J' i ≠ 0) ∧ (∀ j ∈ InducedHomLattice X E, PadicSections.G.LocalCurveModels.IsInSaturation (AddSubgroup.closure (Set.range Φ.J)) j) ∧ (∀ j ∈ RationalPullbacks Y X, PadicSections.G.LocalCurveModels.IsInSaturation (AddSubgroup.closure (Set.range Φ.J')) j) ∧
  (FirstAuxCondition₂ Φ → ∀ (m : ℕ) (n : Fin m → I → ℤ), ∑ s, (∑ i, n s i • Φ.J i) ∘ₗ (∑ i, n s i • Φ.J' i) = 0 → ∀ s, ∑ i, n s i • Φ.J i = 0)
def ClassesAreLogarithms : Prop := ∃ (e : Fin 2 → E.toSv.Z) (c d : Fin 2 → ℂ_[l]), ∀ i, S.C.h (Φ.u i) = ∑ s, S.C.c (c s) * lg0 S (Φ.J' i (e s)) ∧ S.C.h (Φ.v i) = ∑ s, S.C.c (d s) * lg0 S (Φ.J' i (e s))
variable (M a) in
def MovesOnlyOnPart (i : Fin M.n) (v : ∀ i, PtL a (M.Fb i)) : Prop := IsNonconstantPoint a (v i) ∧ ∃ c : Pt a, ∀ i' ≠ i, v i' = ct a c
def LiftsMaps (v : I → ∀ i, PtL a (M.Fb i)) : Prop := ∀ s, (∃ x ∈ IntegralOverChart b M.t, ∃ y ∈ IntegralOverChart b M.t, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) ∧ (∀ i, M.LiftsAffineCoordinates a i (v s i) x y) ∧ ‖Φ.x s - X.ex x‖ ≤ ρ ∧ ‖Φ.y s - X.ex y‖ ≤ ρ) ∧ ∃ J : Fin M.n → CoverHom E S, (∀ i, IsInducedByPoint X E i (v s i) (J i)) ∧ Φ.J s = ∑ i, J i
variable (M a) in
def FormOfMaps (p : I → Fin M.n) (v : I → ∀ i, PtL a (M.Fb i)) (n n' : I → ℤ) : Pt a →+ Pt a := ∑ s, ∑ t, (n s * n' t) • (pu a (v s (p t))).comp (pl a (v t (p t)))
variable (M a) in
def Sk (p : I → Fin M.n) (v : I → ∀ i, PtL a (M.Fb i)) : Prop := (∀ s, MovesOnlyOnPart a M (p s) (v s)) ∧ ∃ D : Set I, (∀ i u, ∃ N ≠ (0 : ℤ), ∃ n : I → ℤ, support n ⊆ D ∧ ∀ j, ¬ IsNonconstantPoint a (∑ s, n s • v s j - N • Pi.single (M := fun i => PtL a (M.Fb i)) i u j)) ∧
  (∀ n : I → ℤ, support n ⊆ D → (∀ n', FormOfMaps a M p v n' n = 0) ∨ (∀ n', FormOfMaps a M p v n n' = 0) → n = 0) ∧ ∀ Q : ∀ m, (Fin m → I → ℤ) → Prop, (∀ m n, Q m n ↔ (∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, FormOfMaps a M p v (n s) (n s) = 0) →
    (∃ m n, Q m n) → ∃ m n, Q m n ∧ ∀ s j, IsNonconstantPoint a (∑ t, n s t • v t j) → ∃ t, ∃ N ≠ (0 : ℤ), p t = j ∧ ¬ IsNonconstantPoint a (v t j - N • ∑ t, n s t • v t j)
variable {E' : Type} [AddCommGroup E'] [Module ℚ_[l] E'] (τ k) {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E'))
def LatticeMapsAreCorrespondences₂ : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (m n : ℕ) (ι : Fin m → V →ₗ[ℚ_[l]] U) (g : Au l → End ℚ_[l] V) (ψ : V →ₗ[ℚ_[l]] U), finrank ℚ_[l] V = 2 * n →
  (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ∀ v, (ψ (g σ v)).1 = ms T (τ σ) (ψ v) ∧ ∀ i, (ι i (g σ v)).1 = ms T (τ σ) (ι i v)) → (∃ j : Fin (4 * n) → Fin m → L, LinearIndependent ℚ_[l] fun q => ∑ i, (j q i).1 ∘ₗ ι i) →
  (∀ j : Fin (4 * n + 1) → Fin m → L, ¬ LinearIndependent ℤ fun q => ∑ i, (j q i).1 ∘ₗ ι i) → (∀ j' ∈ L, ∃ j : Fin m → L, j' ∘ₗ ψ = ∑ i, (j i).1 ∘ₗ ι i) → ∃ (φ : Fin m → _) (N : ℤ), N ≠ 0 ∧ (∀ i, IsCorrespondence₂ (φ i)) ∧ ∀ v, ∑ i, φ i (T.b (ι i v)) = T.b (N • (ψ v).1)
end
def ForallCurveParameters (T : ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (k : FinitePadicSubfield l), Lw b a ε k → Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] b a ε k Λ, T l Ω κ b a ε k Λ
def DL : Prop := ForallCurveParameters fun _ _ _ _ _ _ _ _ _ _ Λ => ∀ r' (S' : Sv Λ.P r') x y e, IsModelMapWithOrders Λ.E S' x y e → Un ⊤ y → ∃ x₁ y₁ μ, ∃ ω ∈ S'.C.B, ‖x₁ - x‖ < 1 ∧ ‖y₁ - y‖ < 1 ∧ y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - S'.C.c Λ.E.la.1) ∧ S'.C.de x₁ = 2 * y₁ * ω ∧ S'.C.de μ - x₁ * ω ∈ S'.C.B ∧
  ∀ r (S : Sv Λ.P r) (T : Tm Λ.E S S') (W : DoubleSeries S S'), T.x = x → T.e = e → ∃ i, (W.ψ x₁ - W.C.c (T.p 0).1) * i = 1 ∧ ‖i‖ ≤ 1 ∧ (∀ j n, W.C.co i j n ∈ S.C.A) ∧ (W.ψ y₁ + W.C.c (T.p 0).2) * i - W.ψ μ ∈ W.C.B
def ObstructionBilinear : Prop := ForallCurveParameters fun _ _ _ _ _ _ _ _ _ _ Λ => ∀ r' (S' : Sv Λ.P r'), (∀ x y e, IsModelMapWithOrders Λ.E S' x y e → Un ⊤ y → ∃ u v, ArePolarPartPrimitives S' x y u v) ∧ ∀ r (S : Sv Λ.P r) (T : Tm Λ.E S S') (W : DoubleSeries S S') α w u v u' v', T.ComparesIdealsNearOne W α w → Un ⊤ T.y → ArePolarPartPrimitives S (T.p 0).1 (T.p 0).2 u v → ArePolarPartPrimitives S' T.x T.y u' v' →
  ∀ γ, S.C.h (W.la w γ) = S.C.c (po (S'.C.co (S'.C.h u')) γ) * S.C.h v - S.C.c (po (S'.C.co (S'.C.h v')) γ) * S.C.h u
def TorsionRankAndQuaternionAction : Prop := ForallCurveParameters fun l _ _ _ _ _ _ _ _ _ Λ => (∀ e : Fin 3 → Λ.E.toSv.Z, (∀ i, lg0 _ (e i) = 0) → ¬ LinearIndependent ℚ_[l] e) ∧ (∃ e ≠ 0, lg0 Λ.E.toSv e = 0) ∧ ∀ e, lg0 _ e = 0 → (∀ i, lg0 _ (Λ.Y.I i e) = 0) → lg0 _ (Λ.Y.I 0 (Λ.Y.I 1 e)) = 0 → e = 0
def ForallModelCharts (T : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (M : GaussModel b F) τ r (S : Sv Λ.P r), ModelInDiscsAtInfinity M τ S.C → Prop) : Prop :=
  ForallCurveParameters fun l _ Ω κ _ _ b a ε k Λ => ∀ (F : Type) [Field F] [Algebra Ω F] M τ r S X, T l Ω κ F b a ε k Λ M τ r S X
def PullbacksCommuteWithFrobenius : Prop := ForallModelCharts fun _ _ _ _ _ _ _ _ _ _ a _ k Λ M τ _ S X => (∀ x y e J', IsModelMapWithOrders Λ.E S x y e → Up Λ.E S x y e J' → ∀ z, S.V.π (J' z) = J' (Λ.E.V.π z)) ∧
  ((∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) → ∀ j ∈ RationalPullbacks Λ.Y X, ∀ σ, IsIsometryFixingField k σ → j ∘ₗ Λ.E.V.g σ = S.V.g σ ∘ₗ j)
def P0 : Prop := ForallModelCharts fun _ _ _ _ _ _ _ _ _ _ a _ k Λ M τ _ S X => ∀ w, (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) → (∃ j ∈ RationalPullbacks Λ.Y X, ∃ γ, w = S.V.lg γ ∘ j) ∨ (∃ j ∈ InducedHomLattice X Λ.E, ∃ j' ∈ RationalPullbacks Λ.Y X, w = Λ.E.V.lg (0, 0) ∘ j ∘ j') →
  ∀ i, (∀ d : k.1, ∃ e, lg0 _ e = 0 ∧ Λ.E.V.lg (0, 0) (Λ.Y.I i e) ≠ Λ.P.al d * Λ.E.V.lg (0, 0) e) → ∃ c : Fin 2 → k.1, ∀ e, w e = Λ.P.al (c 0) * Λ.E.V.lg (0, 0) e + Λ.P.al (c 1) * Λ.E.V.lg (0, 0) (Λ.Y.I i e)
def PullIsPullback : Prop := ForallModelCharts fun _ _ _ _ _ _ _ _ _ _ a _ _ Λ M _ _ S X => ∀ (U : TiltedModelCover X Λ.Y) (Φ : Fa Λ.E S Unit) v i, MovesOnlyOnPart a M i v → LiftsMaps Φ X (fun _ => v) → ∀ z n, U.mu (Φ.J' () z) n = Pi.single i (pl _ (U.up i (v i)) (Λ.Y.β z n))
def PushPullClaim : Prop := ForallModelCharts fun _ _ _ _ _ _ _ _ _ _ a _ _ Λ M _ _ S X => ∀ (I : Type) [Fintype I] (Φ : Fa Λ.E S I) p v, (∀ s, MovesOnlyOnPart a M (p s) (v s)) → LiftsMaps Φ X v → (∀ s, Φ.J' s ∈ RationalPullbacks Λ.Y X) ∧
  ∀ (m : ℕ) (n n' : Fin m → I → ℤ) (d : ℤ), ∑ s, (∑ i, n s i • Φ.J i) ∘ₗ (∑ i, n' s i • Φ.J' i) = d • LinearMap.id ↔ ∑ s, FormOfMaps a M p v (n s) (n' s) = d • AddMonoidHom.id _
def LatticesFilledClaim : Prop := ForallModelCharts fun _ _ _ _ _ _ _ _ _ _ a _ k Λ M τ _ S X => ∀ (I : Type) [Fintype I] (Φ : Fa Λ.E S I) p v, M.ActsWithinComponentClasses k τ → (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) → Sk a M p v → LiftsMaps Φ X v → LatticesFilledFormDefinite Φ Λ.Y X
def LargerChartWithMaps : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun _ _ _ κ F _ _ _ _ b a _ k τ _ => ∀ (M : GaussModel b F) (Xs : Set κ), Xs.Finite → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ M.t = M.t) → AbsoluteGenusZero.N.IsGoodChart τ a M → ∃ t h, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ t = t) ∧ AbsoluteGenusZero.N.IsGoodChart τ a {M with t := t, ff := h} ∧
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 t ∉ w.2.1) ∧ (∀ (w : M.SpecialFibrePlace) Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ ∃ (n : ℕ) (p : Fin n → _) (v : _), Sk a M p v ∧ ∀ s, GaussModel.IsModelMapAvoiding {M with t := t, ff := h} a (v s) Xs
def LiftsAndTerms : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ _ κ F _ _ _ _ b a ε _ τ _ => ∀ (M : GaussModel b F) (n : ℕ) (v : Fin n → _) (Xs : Set κ), Xs.Finite → (∀ s, M.IsModelMapAvoiding a (v s) Xs) → ∃ (Xo : Set κ) (k₁ : FinitePadicSubfield l), Xo.Finite ∧ ∀ k (Λ : Lw b a ε k) r (S : Sv Λ.P r) (X : ModelInDiscsAtInfinity M τ S.C), k₁.1 ≤ k.1 →
  ∃ Φ : Fa Λ.E S (Fin n), LiftsMaps Φ X v ∧ (∀ s j, Φ.e s j = 0 → ∃ c : b.O, ‖S.C.co (Φ.x s) j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xo) ∧
    ∀ r' (S' : Sv Λ.P r') (I : Type) (Φ' : Fa Λ.E S' I), (∀ s j, Φ'.e s j = 0 → ∃ c : b.O, ‖S'.C.co (Φ'.x s) j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xs) → LinkingTerms Φ Φ'
def ForallPushPullFamilies (T : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (M M' : GaussModel b F) τ r r' (S : Sv Λ.P r) (S' : Sv Λ.P r') (n n' : ℕ),
    ModelInDiscsAtInfinity M τ S.C → ModelInDiscsAtInfinity M' τ S'.C → Fa Λ.E S (Fin n) → Fa Λ.E S' (Fin n') → Prop) : Prop :=
  ForallModelCharts fun l _ Ω κ F _ _ _ _ b a ε k Λ M τ r S X => ∀ M' r' S' X' n n' Φ Φ', LatticesFilledFormDefinite Φ Λ.Y X → LatticesFilledFormDefinite Φ' Λ.Y X' → (n = 0 ↔ n' = 0) → LinkingTerms Φ Φ' → T l Ω κ F b a ε k Λ M M' τ r r' S S' n n' X X' Φ Φ'
def R2 : Prop := ForallPushPullFamilies fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Φ' => ClassesAreLogarithms Φ'
def R3 : Prop := ForallPushPullFamilies fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Φ _ => ClassesAreLogarithms Φ → FirstAuxCondition₂ Φ
def ObstructionVanishes : Prop := ForallPushPullFamilies fun l _ Ω _ F _ _ _ _ _ _ ε k Λ _ _ _ _ _ S S' _ n' X X' Φ Φ' => ClassesAreLogarithms Φ → FirstAuxCondition₂ Φ → ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (m n : ℕ) (ι : Fin m → V →ₗ[ℚ_[l]] S.Z) (g : Au l → End ℚ_[l] V) (j : Fin n' → Fin m → InducedHomLattice X Λ.E),
  finrank ℚ_[l] V = 2 * n → (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ∀ i, ι i ∘ₗ g σ = S.V.g σ ∘ₗ ι i) → (∀ i v, (∃ c : ℕ, l ^ c • S.at (ι i v) 0 = 0) ∧ S.V.π (ι i v) = ((ε : ℤ) * l) ^ Λ.f • ι i v) →
  (∃ j : Fin (4 * n) → Fin m → InducedHomLattice X Λ.E, LinearIndependent ℚ_[l] fun q => ∑ i, (j q i).1 ∘ₗ ι i) → (∀ j : Fin (4 * n + 1) → Fin m → InducedHomLattice X Λ.E, ¬ LinearIndependent ℤ fun q => ∑ i, (j q i).1 ∘ₗ ι i) → (∀ v, lg0 S' (∑ s, Φ'.J' s (∑ i, (j s i).1 (ι i v))) = 0) →
  ∃ (φ : Fin m → Pic Ω F →+ Pic Ω F) (N : ℤ), N ≠ 0 ∧ (∀ i, IsCorrespondence₂ (φ i)) ∧ ∀ v (y : Fin m → ℕ → _), (∀ i, X.PicardSequenceMapsTo (y i) (ι i v) ∧ y i 0 = 0) → X'.PicardSequenceMapsTo (∑ i, φ i ∘ y i) (N • ∑ s, Φ'.J' s (∑ i, (j s i).1 (ι i v)))
def Q8 : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (M : GaussModel b F) (c : AbsoluteGenusZero.N.Lc τ T Λ M), LatticeMapsAreCorrespondences₂ k τ c.lat
def CorrespondenceImplications : Prop := (ShortPathIntegrals → DL → ObstructionBilinear) ∧ (TorsionRankAndQuaternionAction → PullbacksCommuteWithFrobenius → P0) ∧ (PullbacksCommuteWithFrobenius → PullIsPullback → PushPullClaim) ∧ (PushPullClaim → LatticesFilledClaim) ∧ (ObstructionBilinear → LiftsAndTerms) ∧ (ObstructionBilinear → TorsionRankAndQuaternionAction → PullbacksCommuteWithFrobenius → P0 → R2 ∧ R3 ∧ ObstructionVanishes) ∧ (LargerChartWithMaps → LiftsAndTerms → LatticesFilledClaim → R2 → R3 → ObstructionVanishes → Q8)
end ProPGrothendieck.ProPGrothendieckLemmas
