import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F V : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup V] [Module ℚ_[l] V] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  (E : El P b a ε) {S : Sv P r} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} (X : ModelInDiscsAtInfinity M τ S.C) (ι : V →ₗ[ℚ_[l]] S.Z) (g : Au l → End ℚ_[l] V) (n : ℕ)
def HasRationalLatticeLogarithms : Prop := (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) ∧ finrank ℚ_[l] V = 2 * n ∧ (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ι ∘ₗ g σ = S.V.g σ ∘ₗ ι) ∧ (∀ v, lg0 S (ι v) = 0 ∧ S.V.π (ι v) = ((ε : ℤ) * l) ^ f • ι v) ∧
  (∃ T : Submodule ℚ_[l] S.Z, FiniteDimensional ℚ_[l] T ∧ ∀ z, (∀ γ, P.θ (S.V.lg γ z) = 0) → z ∈ T) ∧ (∃ j : Fin (4 * n) → InducedHomLattice X E, LinearIndependent ℚ_[l] fun q => (j q).1 ∘ₗ ι) ∧ (∀ j : Fin (4 * n + 1) → InducedHomLattice X E, ¬ LinearIndependent ℤ fun q => (j q).1 ∘ₗ ι) ∧
  ∃ p : Fin n → PolarIndex r, P.PeriodsIndependent (fun t => (S.V.lg (p t)).comp ι.toAddMonoidHom) ∧ HoldsOnOpenSubgroup₂ fun σ => PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ → ∀ c, IsAlgebraic ℚ_[l] c → ∀ y : Fin n → k.1, ∃ x, (HoldsOnOpenSubgroup₂ fun σ' => S.V.g σ' x - x ∈ ι.range ∧ S.V.π (S.V.g σ' x) = S.V.g σ' (S.V.π x)) ∧
    ∀ t, P.θ (S.V.lg (p t) x) = (2 * c - σ c - σ.symm c) * y t
end
def PointsWithGivenLogarithm : Prop := ForallModelCharts fun l _ _ _ _ _ _ _ _ _ _ _ k _ M τ _ S X => M.ActsWithinComponentClasses k τ → HoldsOnOpenSubgroup₂ fun σ => PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ → ∀ c, IsAlgebraic ℚ_[l] c → ∀ y, S.CoverSeriesCondition y → S.C.h y = y → ∃ (z : S.Z) (Y : _) (N : ℕ), X.PicardSequenceMapsTo Y z ∧ lg0 S z = S.C.c (l ^ N * (2 * c - σ c - σ.symm c)) * y
def SecondAuxCondition₂ : Prop := ForallCurveParameters fun l _ _ _ _ _ _ _ _ _ Λ => ¬ FiniteDimensional ℚ_[l] Λ.E.toSv.Z
def MovedPartInLargerChart : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k : FinitePadicSubfield l) (Λ : AbsoluteGenusZero.N.Lw b a ε k) (M : GaussModel b F) (c : AbsoluteGenusZero.N.Lc τ T Λ M) z (h : (ms T z - 1).range ≤ c.U) (g : Au l → End ℚ_[l] (ms T z - 1).range) (n : ℕ), IsCommutingOrderPrimeAut τ M.t k z → finrank ℚ_[l] (ms T z - 1).range = 2 * n →
  (∀ σ, IsIsometryFixingField k σ → ∀ v, (g σ v).1 = ms T (τ σ) v) → (∃ j : Fin (4 * n) → c.lat, LinearIndependent ℚ_[l] fun i => (j i).1 ∘ₗ Submodule.inclusion h) → ∃ (M' : GaussModel b F) (k₁ : FinitePadicSubfield l), IsGoodChart τ a M' ∧
    ∀ (k' : FinitePadicSubfield l) (Λ' : AbsoluteGenusZero.N.Lw b a ε k') (c' : AbsoluteGenusZero.N.Lc τ T Λ' M'), k₁.1 ≤ k'.1 → ∃ h' : _ ≤ c'.U, HasRationalLatticeLogarithms Λ'.E c'.X (c'.ι ∘ₗ Submodule.inclusion h') g n
def TargetLatticeFillsBound : Prop := ForallModelCharts fun l _ Ω _ _ _ _ _ _ b a ε k Λ M τ _ S X => ∀ (A : Type) [Fintype A] (F V : A → Type) [∀ x, Field (F x)] [∀ x, Algebra Ω (F x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ_[l] (V x)] [∀ x, FiniteDimensional ℚ_[l] (V x)] (M' : ∀ x, GaussModel b (F x)) (τ' : ∀ x, Au l → ConstantPreservingAut₃ Ω (F x)) (r : A → ℕ)
  (S' : ∀ x, Sv Λ.P (r x)) (X' : ∀ x, ModelInDiscsAtInfinity (M' x) (τ' x) (S' x).C) (ι' : ∀ x, V x →ₗ[ℚ_[l]] (S' x).Z) (g : ∀ x, Au l → End ℚ_[l] (V x))
  (n : A → ℕ) (m : ℕ) (ι : (∀ x, V x) →ₗ[ℚ_[l]] Fin m → S.Z), (∀ x, HasRationalLatticeLogarithms (V := V x) Λ.E (X' x) (ι' x) (g x) (n x)) → (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) → Injective ι →
    (∀ v i, lg0 S (ι v i) = 0 ∧ S.V.π (ι v i) = ((ε : ℤ) * l) ^ Λ.f • ι v i ∧ ∀ σ, IsIsometryFixingField k σ → ι (fun x => g x σ (v x)) i = S.V.g σ (ι v i)) → (∀ z : Fin m → S.Z, (∀ i γ, Λ.P.θ (S.V.lg γ (z i)) = 0) → (HoldsOnOpenSubgroup₂ fun σ => S.V.g σ ∘ z - z ∈ ι.range) → z ∈ ι.range) →
      ∃ j : Fin (4 * ∑ x, n x) → Fin m → InducedHomLattice X Λ.E, LinearIndependent ℚ_[l] fun q => ∑ i, (j q i).1 ∘ₗ .proj i ∘ₗ ι
def OfF : Prop := (PointsWithGivenLogarithm → MovedPartInLargerChart) ∧ (TorsionRankAndQuaternionAction → P0 → PullbacksCommuteWithFrobenius → SecondAuxCondition₂ → TargetLatticeFillsBound)
end ProPGrothendieck.ProPGrothendieckLemmas
