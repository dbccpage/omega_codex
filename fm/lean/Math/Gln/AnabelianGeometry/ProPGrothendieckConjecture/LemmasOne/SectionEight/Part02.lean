import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Main
noncomputable section
open Classical Filter
namespace ProPGrothendieck.ChordMapOverTilt
open PadicSections.G PadicSections.G.LocalCurveModels PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def TiltSeriesChordHypotheses : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  IsAlgClosed B ∧ ‖(2 : B)‖ = 1 ∧ ‖algebraMap κ B a‖ = 1 ∧ ‖algebraMap κ B a - 1‖ = 1 ∧
  TiltSeries U.C S.C x' ∈ U.C.A ∧ TiltSeries U.C S.C y' ∈ U.C.A ∧ ‖TiltSeries U.C S.C x'‖ ≤ 1 ∧ ‖TiltSeries U.C S.C y'‖ ≤ 1 ∧
  TiltSeries U.C S.C y' ^ 2 = TiltSeries U.C S.C x' * (TiltSeries U.C S.C x' - 1) * (TiltSeries U.C S.C x' - U.C.c (algebraMap κ B a)) ∧
  (∀ j (n : ℤ), n < -(2 * e j : ℤ) → ‖U.C.co (TiltSeries U.C S.C x') j n‖ ≤ 0) ∧
  (∀ j (n : ℤ), n < -(3 * e j : ℤ) → ‖U.C.co (TiltSeries U.C S.C y') j n‖ ≤ 0) ∧
  ∀ j, 0 < e j → ‖U.C.co (TiltSeries U.C S.C x') j (-(2 * e j : ℤ))‖ = 1

def CoverMapOverTiltIsChordMap : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ z n, ((U.ψ (J' z)).1 n : U.C.toCe.Q) = φ (Y.β z n)

def ChordMapClassIsPullback : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ z n (h : φ (Y.β z n) ∈ U.C.toCe.G 1), U.m ⟨φ (Y.β z n), h⟩ = Pi.single i (PadicSections.G.LocalCurveModels.pl _ (U.up i u) (Y.β z n))

def CoverMapIsChordMapModSmall : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ z, ∃ δ < (1 : ℝ), ∀ n, ((U.ψ (J' z)).1 n : U.C.toCe.Q) - φ (Y.β z n) ∈ U.C.toCe.G δ

def ChordMapsTiltComparison : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  ∀ φ, IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ → ∀ δ' < (1 : ℝ), ∀ φS : PadicSections.G.LocalCurveModels.Pt E.la.1 → S.C.toCe.Q,
  (∀ p ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup E.la.1 1, φS p ∈ S.C.toCe.G 1 ∧ (p ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup E.la.1 ρ → φS p ∈ S.C.toCe.G δ') ∧ ∀ p' ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup E.la.1 1, φS (p + p') - φS p - φS p' ∈ S.C.toCe.G δ') →
  (∀ p₀ p₁ x₀ y₀ x₁ y₁, PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ p₀ x₀ y₀ → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ p₁ x₁ y₁ → PadicSections.G.LocalCurveModels.IsAwayFromConstantTerms S x' e x₀ → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
    φS (p₁ - p₀) + S.C.toCe.cl (PadicSections.G.LocalCurveModels.ep S x' y' x₀ y₀ x₁ y₁) ∈ S.C.toCe.G δ') →
  ∃ δ₂ < (1 : ℝ), ρ ≤ δ₂ ∧ δ' ≤ δ₂ ∧ ∀ z n, ∃ (v : S.K) (v' : U.K), PadicSections.G.LocalCurveModels.U1 v ∧ PadicSections.G.LocalCurveModels.U1 v' ∧
    φS (E.γ (E.toSv.at z n)) - S.C.toCe.cl v ∈ S.C.toCe.G δ₂ ∧ φ (Y.β z n) - U.C.toCe.cl v' ∈ U.C.toCe.G δ₂ ∧
    ∀ j i, ‖U.C.co v' j i - Y.fl (S.C.co v j i)‖ ≤ δ₂

def ZeroPointsClassIsPullback : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  ∀ (p₀ p₁ : PadicSections.G.LocalCurveModels.Pt (algebraMap κ B a)) (x₀ y₀ x₁ y₁ : B), PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ p₀ x₀ y₀ → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ p₁ x₁ y₁ →
    IsChordBasePoint U.C (TiltSeries U.C S.C x') e x₀ y₀ → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → p₁ ≠ p₀ →
  ∀ s : Fin (r + 1) × B →₀ ℕ, IsChordRootData U.C (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e x₀ y₀ x₁ y₁ s →
    (s.sum fun q m => (m : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1 (PadicSections.G.LocalCurveModels.df (U.Q q.1 q.2) (U.Q q.1 0))) =
      Pi.single (M := fun i' => Pic B (U.L i')) i (PadicSections.G.LocalCurveModels.pl _ (U.up i u) (p₀ - p₁))

def CoverMapClassIsPullback : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : PadicSections.G.LocalCurveModels.El P b a ε) (Y : PadicSections.G.LocalCurveModels.TiltedEllipticCover E B) (M : PadicSections.G.LocalCurveModels.GaussModel b F) τ (S : PadicSections.G.LocalCurveModels.Sv P r) (X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C) (U : PadicSections.G.LocalCurveModels.TiltedModelCover X Y) i u (x y : F), x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → y ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → PadicSections.G.LocalCurveModels.IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) → ∀ x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), ‖x' - X.ex x‖ ≤ ρ → ‖y' - X.ex y‖ ≤ ρ → PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e → PadicSections.G.LocalCurveModels.Up E S x' y' e J' →
  ∀ z n, U.mu (J' z) n = Pi.single i (PadicSections.G.LocalCurveModels.pl _ (U.up i u) (Y.β z n))

theorem mx_holds₃ : TiltSeriesChordHypotheses := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  obtain ⟨hl2, hSs, -, -, ⟨c₀, hcj, hcr⟩, -, -⟩ := E.ok
  have hOk := hSs.1
  have hTt := Y.tt.1
  have hι : S.C.ι = (PadicSections.G.LocalCurveModels.IntegerSubring₃ k).subtype := S.V.md.1
  have h2 : ‖(2 : B)‖ = 1 := by
    have h3 := norm_algebraMap_residue_eq_one Y 2 (by
      rw [show ((2 : b.O) : Ω) = 2 from rfl, map_ofNat]; exact norm_two_padicComplex_eq_one₂ l hl2)
    rwa [map_ofNat, map_ofNat] at h3
  have hla : ‖algebraMap κ B a‖ = 1 := by
    rw [← hcr]; exact norm_algebraMap_residue_eq_one Y c₀ (norm_eq_one_of_residue_ne_zero₃ b c₀ (by rw [hcr]; exact hOk.2.1))
  have hla' : ‖algebraMap κ B a - 1‖ = 1 := by
    have hd : b.r (c₀ - 1) ≠ 0 := by rw [map_sub, map_one, hcr]; exact sub_ne_zero.2 hOk.2.2
    have h3 := norm_algebraMap_residue_eq_one Y (c₀ - 1) (norm_eq_one_of_residue_ne_zero₃ b _ hd)
    rwa [map_sub, map_one, hcr, map_sub, map_one] at h3
  have hx'1 : ‖x'‖ ≤ 1 := hSh.2.2.1
  have hy'1 : ‖y'‖ ≤ 1 := hSh.2.2.2.1
  have hokx : HasIntegralCoefficients S.C x' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).1, norm_coeff_le_one_of_norm_le_one S.C hx'1 j n⟩
  have hoky : HasIntegralCoefficients S.C y' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).2.1, norm_coeff_le_one_of_norm_le_one S.C hy'1 j n⟩
  have hla0 : (E.la : ℂ_[l]) ∈ PadicSections.G.LocalCurveModels.IntegerSubring₃ k := E.la.2
  have h1o : (1 : ℂ_[l]) ∈ PadicSections.G.LocalCurveModels.IntegerSubring₃ k := Subring.one_mem _
  have hιla : U.C.ι ⟨(E.la : ℂ_[l]), hla0⟩ = algebraMap κ B a := by
    rw [tilt_coeffMap_eq_algebraMap_residue U hla0 c₀ hcj, hcr]
  have hyp455 := hasIntegralCoefficients_const S.C h1o
  have hokl := hasIntegralCoefficients_const S.C hla0
  have hM1 : TiltSeries U.C S.C (S.C.c 1) = 1 := by
    rw [tiltSeries_const U.C S.C h1o, show (⟨1, h1o⟩ : PadicSections.G.LocalCurveModels.IntegerSubring₃ k) = 1 from rfl, map_one, map_one]
  have heq := congrArg (TiltSeries U.C S.C) hSh.2.2.2.2.1
  have hc1 : (1 : S.K) = S.C.c 1 := (map_one S.C.c).symm
  rw [sq, tiltSeries_mul U.C S.C hoky hoky, hc1,
    tiltSeries_mul U.C S.C (hasIntegralCoefficients_mul S.C hokx (hasIntegralCoefficients_sub S.C hokx hyp455)) (hasIntegralCoefficients_sub S.C hokx hokl),
    tiltSeries_mul U.C S.C hokx (hasIntegralCoefficients_sub S.C hokx hyp455), tiltSeries_sub U.C S.C hokx hyp455,
    tiltSeries_sub U.C S.C hokx hokl, hM1, tiltSeries_const U.C S.C hla0, hιla] at heq
  refine ⟨hTt.ul.2.1, h2, hla, hla', tiltSeries_mem_affine_subring U.C S.C hι hokx hSh.1, tiltSeries_mem_affine_subring U.C S.C hι hoky hSh.2.1,
    norm_tiltSeries_le_one U.C S.C hokx, norm_tiltSeries_le_one U.C S.C hoky, by rw [sq]; exact heq, fun j n hn => ?_, fun j n hn => ?_, fun j hj => ?_⟩
  · rw [coeff_tiltSeries U.C S.C hokx, toIntegerSubring_of_mem (hokx j n), tilt_coeffMap_eq_zero_of_norm_lt_one U (hokx j n) (((hSh.2.2.2.2.2 j).1 n).2.2.1 hn),
      norm_zero]
  · rw [coeff_tiltSeries U.C S.C hoky, toIntegerSubring_of_mem (hoky j n), tilt_coeffMap_eq_zero_of_norm_lt_one U (hoky j n) (((hSh.2.2.2.2.2 j).1 n).2.2.2 hn),
      norm_zero]
  · rw [coeff_tiltSeries U.C S.C hokx, toIntegerSubring_of_mem (hokx j _)]
    exact norm_tilt_coeffMap_eq_one U (hokx j _) ((hSh.2.2.2.2.2 j).2 hj)

theorem mq_of_mfa_of_mfp (hFa : TiltMapFlatCoefficients) (hFp : ChordMapsTiltComparison) : CoverMapIsChordMapModSmall := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ z
  obtain ⟨δ', hδ', φS, h1, h2, h3⟩ := hUp ρ P.ul.2.2.2.1
  obtain ⟨δ₂, hδ₂, hρ, hd', hF⟩ := hFp l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ δ' hδ' φS (fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).2.2⟩) h3
  refine ⟨δ₂, hδ₂, fun n => ?_⟩
  obtain ⟨v, v', hv, hv', e1, e2, ec⟩ := hF z n
  have a1 : S.at (J' z) n - S.C.toCe.cl v ∈ S.C.toCe.G δ₂ := by
    have h4 := add_mem (ringClassFiltration_mono S.C.toCe hd' (h2 z n)) e1
    rwa [sub_add_sub_cancel] at h4
  have b1 := hFa l f r k ρ R Ω κ F B P b a ε E Y M τ S X U (J' z) n δ₂ v v' hρ hδ₂ hv hv' a1 ec
  have h5 := sub_mem b1 e2
  rwa [sub_sub_sub_cancel_right] at h5

theorem ma_of_n2_of_mq (hN2 : PadicSections.G.LocalCurveModels.N2) (hMq : CoverMapIsChordMapModSmall) : CoverMapOverTiltIsChordMap := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ z n
  obtain ⟨δ, hδ, hq⟩ := hMq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ z
  have hp : l.Prime := Fact.out
  have hbe := Y.be
  have hβ : ∀ m, Y.β z m ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) 1 := ((hbe.2.1 (Y.β z)).1 ⟨z, rfl⟩).2
  have hSy : Y.β z ∈ PadicSections.G.LocalCurveModels.CompatibleDivisionSequences l (PadicSections.G.LocalCurveModels.Pt (algebraMap κ B a)) := ((hbe.2.1 (Y.β z)).1 ⟨z, rfl⟩).1
  have hadd : ∀ p ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) 1, ∀ p' ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) 1, φ (p + p') = φ p + φ p' := fun p hp p' hp' => by
    have h := eq_zero_of_mem_filtration_zero₂ U.C.toCe ((hφ.1 p hp).2.2 p' hp')
    rw [sub_sub, sub_eq_zero] at h
    exact h
  have hsm : ∀ (m : ℕ) (p : PadicSections.G.LocalCurveModels.Pt (algebraMap κ B a)), p ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) 1 → φ (m • p) = m • φ p := by
    intro m p hp
    induction m with
    | zero =>
      have h := hadd 0 (zero_mem _) 0 (zero_mem _)
      rw [add_zero] at h
      have h2 : φ 0 + 0 = φ 0 + φ 0 := by rw [add_zero]; exact h
      simpa using (add_left_cancel h2).symm
    | succ m ih => rw [succ_nsmul, hadd _ (AddSubgroup.nsmul_mem _ hp m) _ hp, ih, succ_nsmul]
  have hG : ∀ m, φ (Y.β z m) ∈ U.C.toCe.G 1 := fun m => (hφ.1 _ (hβ m)).1
  have hsy : ∀ m, l • Y.β z (m + 1) = Y.β z m := fun m => by
    have h := congrFun (AddMonoidHom.mem_ker.1 hSy) m
    simpa [sub_eq_zero, LinearMap.funLeft] using h
  let s : U.C.toCe.Z l := ⟨fun m => ⟨φ (Y.β z m), hG m⟩, by
    apply AddMonoidHom.mem_ker.2
    funext m
    apply Subtype.ext
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
      AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Function.comp, AddSubgroup.coe_sub,
      AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    rw [← hsm l _ (hβ _), hsy, sub_self]⟩
  have hl : ‖(l : U.K)‖ < 1 := by
    have hc : CharP κ l := (U.xt.1 i).2.1
    have h0 : (l : U.K) = 0 := by
      rw [← map_natCast U.C.c l, ← map_natCast (algebraMap κ B) l, CharP.cast_eq_zero, map_zero, map_zero]
    rw [h0, norm_zero]; exact zero_lt_one
  have heq := system_eq_of_sub_mem_filtration hN2 hp U.C.toCe hl (U.ψ (J' z)) s δ hδ hq
  rw [heq]

theorem coverMapClassIsPullback_of (hP : ChordMapOnCovers) (hMx : TiltSeriesChordHypotheses) (hMa : CoverMapOverTiltIsChordMap) (hMb : ChordMapClassIsPullback) : CoverMapClassIsPullback := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp z n
  obtain ⟨hAlg, h2, hla1, hla2, hxA, hyA, hxn, hyn, heq, ht2, ht3, hlead⟩ :=
    hMx l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  obtain ⟨φ, hφ1, hφ2⟩ := hP r (PadicSections.G.LocalCurveModels.IntegerSubring₃ k) B U.K S.D U.C (algebraMap κ B a) _ _ e 0 hAlg le_rfl zero_lt_one h2 hla1 hla2 hxA hyA
    hxn hyn heq ht2 ht3 hlead
  have hph : IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ := ⟨hφ1, hφ2⟩
  have ha := hMa l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hph z n
  have hG : φ (Y.β z n) ∈ U.C.toCe.G 1 := by rw [← ha]; exact ((U.ψ (J' z)).1 n).2
  have hb := hMb l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hph z n hG
  have he : (U.ψ (J' z)).1 n = ⟨φ (Y.β z n), hG⟩ := Subtype.ext ha
  unfold PadicSections.G.LocalCurveModels.TiltedModelCover.mu
  rw [he]
  exact hb

end ProPGrothendieck.ChordMapOverTilt
