import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
set_option autoImplicit false
open IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
def CompletedLocalRingNormal : Prop := ForallCoverPrimesAboveP fun _ _ _ _ _ _ _ _ _ 𝔓 _ => IsDomain (Hat 𝔓) ∧ IsIntegrallyClosed (Hat 𝔓)
def Spc (O : Type) [CommRing O] [IsLocalRing O] {m : ℕ} (J : Set (Fin m)) : Ideal (MvPowerSeries (Fin m) O) :=
  (maximalIdeal O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' J)
def NoetherNormalisationAtPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] (m : ℕ) (R : Type) [CommRing R] [IsDomain R]
  [IsLocalRing R] [CharZero R] (f : MvPowerSeries (Fin m) O →+* R), f.Finite → ∀ (𝔭 : Ideal R) [𝔭.IsPrime], (p : R) ∈ 𝔭 →
  ∃ (n : ℕ) (g : MvPowerSeries (Fin n) O →+* R) (J : Set (Fin n)), g.Finite ∧ Function.Injective g ∧ 𝔭.comap g = Spc O J
def PowerSeriesCompletionNormal : Prop := HatBasic → ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] (m : ℕ) (J : Set (Fin m))
  (𝔮 : Ideal (MvPowerSeries (Fin m) O)) [𝔮.IsPrime], 𝔮 = Spc O J → IsDomain (Hat 𝔮) ∧ IsIntegrallyClosed (Hat 𝔮)
def Red (c : Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] (m : ℕ) (R : Type) [CommRing R]
  [IsDomain R] [IsLocalRing R] (f : MvPowerSeries (Fin m) O →+* R), f.Finite → c ((p : R) = 0) →
  ∀ (𝔭 : Ideal R) [𝔭.IsPrime], (p : R) ∈ 𝔭 → IsReduced (Hat 𝔭)
def CompletionReducedCharZero : Prop := HatBasic → HatFinite → NoetherNormalisationAtPrime → PowerSeriesCompletionNormal → Red Not
def CompletionReducedCharP : Prop := HatBasic → Red id
def NormalOfFlatValuation : Prop := ∀ (T A : Type) [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T] [CommRing A]
  [IsNoetherianRing A] [IsLocalRing A] [IsReduced A] [Algebra T A] [Module.Flat T A] (δ : T), δ ≠ 0 →
  (∀ x : FractionRing A, IsIntegral A x → algebraMap T _ δ * x ∈ (algebraMap A (FractionRing A)).range) →
  (∀ 𝔮 : Ideal T, 𝔮.IsPrime → 𝔮.height = 1 → IsReduced (A ⧸ 𝔮.map (algebraMap T A))) → IsDomain A ∧ IsIntegrallyClosed A
def CompletionNormalOfParts : Prop := HatBasic → HatFinite → NoetherNormalisationAtPrime → PowerSeriesCompletionNormal → Red Not → Red id → NormalOfFlatValuation → CompletedLocalRingNormal
def FrameExC : Prop := CompletedLocalRingNormal → HatBasic → HatFinite → ForallCoverPrimesAboveP fun _ _ O _ _ m T _ _ 𝔓 _ =>
  IsCompleteNoetherianLocal₆ T ∧ Nonempty (Frame O m 𝔓) ∧ ∀ (Φ Ψ : Frame O m 𝔓) (j : Φ.𝕂 →+* Ψ.𝕂), j.comp Φ.e = Ψ.e →
    ∀ i x, j (Φ.D i x) = Ψ.D i (j x)
def NormalCoverEtaleStep : Prop := CompletedLocalRingNormal → HatBasic → HatFinite → ForallCoverPrimesAboveP fun p _ O _ _ m T _ _ 𝔓 _ =>
  ∀ (Φ : Frame O m 𝔓) (h : T), h ≠ 0 → Algebra.Etale (MvPowerSeries (Fin m) O) (Localization.Away h) →
  ∀ (N : ℕ) (x : Hat 𝔓) (d : T), IsUnit x → d ≠ 0 → ∀ a : ℕ → Fin N → T,
    (∀ j i, ∃ z, Φ.eT d * (Φ.e x)⁻¹ * Φ.wedge (Fin.cons (Φ.e x) fun k => Φ.eT (a j k)) i = (p : Φ.𝕂) ^ j * Φ.e z) →
    ∃ a₀, Cluster a a₀ ∧ ∀ i, Φ.wedge (Fin.cons (Φ.e x) fun k => Φ.eT (a₀ k)) i = 0
def NormalCoverAxisCoefficients : Prop := CompletedLocalRingNormal → HatBasic → HatFinite → ForallCoverPrimesAboveP fun p _ O _ _ m T _ _ 𝔓 _ =>
  ∀ (Φ : Frame O m 𝔓) (d : ℕ) (ax : T →+* MvPowerSeries (Fin d) O) (θ : Multiplicative (Fin d → ℤ_[p]) →* _),
    IsUniv (O := O) θ → IsLocalHom ax → (∀ o, ax (algebraMap (MvPowerSeries (Fin m) O) T (MvPowerSeries.C o)) = MvPowerSeries.C o) →
  ∀ h : T, ax h ≠ 0 → Algebra.Etale (MvPowerSeries (Fin m) O) (Localization.Away h) →
  ∀ (N : ℕ) (ξ : Fin 2 × Fin N → Fin d → ℤ_[p]) (ψ : Fin 2 × Fin N → Oˣ) (a : Fin 2 → Fin N → T), LinearIndependent ℤ_[p] ξ →
    (∀ s k, ax (a s k) = (∏ j, (1 - C (MvPowerSeries.C (ψ (s, j) : O) * (θ (.ofAdd (ξ (s, j))) : MvPowerSeries (Fin d) O)) * X)).coeff (k + 1)) →
  ∀ x : Hat 𝔓, (∀ s i, Φ.wedge (Fin.cons (Φ.e x) fun k => Φ.eT (a s k)) i = 0) →
    (∀ i, Φ.D i (Φ.e x) = 0) ∧
    ((∃ q : T[X], q.Monic ∧ q.eval₂ (toHat 𝔓) x = 0) → ∃ q : O[X], q.Monic ∧
      q.eval₂ ((toHat 𝔓).comp ((algebraMap (MvPowerSeries (Fin m) O) T).comp MvPowerSeries.C)) x = 0)
end ArtinGalois.ReciprocityTheoremAssembly
