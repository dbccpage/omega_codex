import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FactorizationStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
structure CorrespondenceLevel {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F]
    [Algebra Ω F'] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F)
    (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F') (φ : Pic Ω F →+ Pic Ω F) (φ' : Pic Ω F' →+ Pic Ω F')
    (θ : ℂ_[l]) (N : ℕ) (ζ ζ' : ConstantPreservingAut₃ Ω F) where
  k1 : FinitePadicSubfield l
  rh : ℝ
  f : ℕ
  R : Type
  nR : NormedCommRing R
  P : HeightTwoPeriodRing k1 rh f R
  E : El P b a ε
  B : Type
  nB : NormedField B
  aB : Algebra κ B
  Y : TiltedEllipticCover E B
  r : ℕ
  r' : ℕ
  S : Sv P r
  S' : Sv P r'
  X : ModelInDiscsAtInfinity M τ S.C
  X' : ModelInDiscsAtInfinity M' τ' S'.C
  io : Vp T φ θ →ₗ[ℚ_[l]] S.Z
  io' : Vp T' φ' (N * θ) →ₗ[ℚ_[l]] S'.Z
  ok : GoodChartCondition M k k1 τ a ∧ GoodChartCondition M' k k1 τ' a ∧ IsSourceData T M k k1 τ φ θ ζ ζ' ∧ CoverInclusionCondition X T io ∧ CoverInclusionCondition X' T' io' ∧
    ∀ v, S'.V.π (io' v) = ((ε : ℤ) * l) ^ f • io' v
attribute [instance] CorrespondenceLevel.nR CorrespondenceLevel.nB CorrespondenceLevel.aB
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {M : GaussModel b F} {M' : GaussModel b F'} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
  {T : PicardTorsionBasis l Ω F} {T' : PicardTorsionBasis l Ω F'} {φ : Pic Ω F →+ Pic Ω F} {φ' : Pic Ω F' →+ Pic Ω F'} {θ : ℂ_[l]} {N : ℕ} {ζ ζ' : ConstantPreservingAut₃ Ω F}
def IsAdaptedChart (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) (ζ : ConstantPreservingAut₃ Ω F) : Prop :=
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ M.t = M.t) ∧ ζ.σ M.t = M.t ∧ (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) ∧
  ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → M.ActsWithinComponentClasses k' τ ∧ ∃ n u u' N, IsRationalDualBasisFamily (n := n) M k' τ a u u' N
def HasFixedTargetChart (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ' : Au l → ConstantPreservingAut₃ Ω F') (a : κ) (ε : ℤˣ) (φ' : Pic Ω F' →+ Pic Ω F') : Prop :=
  (∀ σ, IsIsometryFixingField k σ → (τ' σ).σ M'.t = M'.t) ∧ ∃ k₀ : FinitePadicSubfield l, k.1 ≤ k₀.1 ∧
  ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E : El P b a ε), k₀.1 ≤ k'.1 →
    M'.ActsWithinComponentClasses k' τ' ∧ (∃ n u u' N, IsRationalDualBasisFamily (n := n) M' k' τ' a u u' N) ∧
    ∃ (r : ℕ) (S : Sv P r) (X : ModelInDiscsAtInfinity M' τ' S.C), ∀ j ∈ InducedHomLattice X E, ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ),
      ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (φ' ∘ y) z' → j' z = N • j z'
def ValuesAtInfinityMem (M' : GaussModel b F') {n : Fin M'.n → ℕ} (u : ∀ i, Fin (n i) → PtL a (M'.Fb i)) (Xs : Set κ) : Prop :=
  0 ∈ Xs ∧ ∀ (s : Σ i, Fin (n i)) (W : HPlace κ (M'.Fb s.1)) c y', M'.red s.1 M'.t ∉ W.1 → HasAffineCoordinates₂ (vp a (u s.1 s.2) W) c y' → c ∈ Xs
def LevelPointRelation (L : CorrespondenceLevel b a ε M M' k τ τ' T T' φ φ' θ N ζ ζ') {n : Fin M'.n → ℕ}
    (u' : ∀ i, Fin (n i) → PtL a (M'.Fb i)) (ps : Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ))
    (v : (Σ i, Fin (n i)) → ∀ i, PtL a (M.Fb i)) (Ns : (Σ i, Fin (n i)) → ℤ) : Prop :=
  ∀ s (J : CoverHom L.E L.S') (Jv : Fin M.n → CoverHom L.E L.S), IsInducedByPoint L.X' L.E s.1 (u' s.1 s.2) J → (∀ i, IsInducedByPoint L.X L.E i (v s i) (Jv i)) →
    Ns s • (J ∘ₗ L.io' ∘ₗ ps) = (∑ i, Jv i) ∘ₗ L.io
def LevelPointIndependence (L : CorrespondenceLevel b a ε M M' k τ τ' T T' φ φ' θ N ζ ζ') {m : ℕ} (w : Fin m → ∀ i, PtL a (M.Fb i)) : Prop :=
  ∀ Jw : Fin m → Fin M.n → CoverHom L.E L.S, (∀ q i, IsInducedByPoint L.X L.E i (w q i) (Jw q i)) →
    LinearIndependent ℚ_[l] fun q => (∑ i, Jw q i) ∘ₗ L.io
end D

def ExistsLevelAbove : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F X : Type) [Field Ω] [Field F] [Field X] [Algebra Ω F] [Algebra Ω X]
    (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l) τ τ' (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω X) a a' (θ : ℂ_[l]) (N d : ℕ) (A : ArtinSchreierPicard.PicardTorsionPairMatrix T)
    (B : Fin d → ArtinSchreierPicard.PicardTorsionPairMatrix T') (ρ : Au l → ArtinSchreierPicard.M2 l), l ≠ 2 →
  ArtinSchreierPicard.Lo j k τ T a θ → ArtinSchreierPicard.IsTwistedFamilyMember k τ a θ → T.mt a * A = θ • A → Ac j k τ' → ArtinSchreierPicard.Cor a' → N ≠ 0 → ArtinSchreierPicard.ColumnsSpanEigenspace T' a' (N * θ) B →
  B ≠ 0 → (∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T'.m (τ' σ) * T'.mt a' = T'.mt a' * T'.m (τ' σ) ∧
    ∀ n, T'.m (τ' σ) * B n = B n * ρ σ) → A ≠ 0 →
  ∀ (κ : Type) [Field κ] (b : ConstantFieldWithResidueMap l Ω κ), b.j = j → ∀ (ζ ζ' : ConstantPreservingAut₃ Ω F) (k₁ : FinitePadicSubfield l),
    (∀ (M : GaussModel b F) (k' : FinitePadicSubfield l), ζ.σ M.t = M.t → k₁.1 ≤ k'.1 → IsSourceData T M k k' τ a θ ζ ζ') →
  ∀ (e : κ) (ε : ℤˣ), IsSupersingularParameter l ε e → ∀ (M : GaussModel b F) (M' : GaussModel b X), IsAdaptedChart M k τ e ζ → HasFixedTargetChart M' k τ' e ε a' →
  ∀ g g', IsActionFamily T k τ a θ g → IsActionFamily T' k τ' a' (N * θ) g' → ∀ ks : FinitePadicSubfield l,
  ∃ L : CorrespondenceLevel b e ε M M' k τ τ' T T' a a' θ N ζ ζ', ks.1 ≤ L.k1.1 ∧ ActionFamilyCondition k g (minpoly ℚ_[l] θ).natDegree ∧
    Vp T a θ = LinearMap.range (mq T (Pic.push ζ') - 1) ∧
    Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding L.X L.E L.io : Set (Vp T a θ →ₗ[ℚ_[l]] L.E.toSv.Z))) =
      4 * (minpoly ℚ_[l] θ).natDegree ∧
    (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g (some σ))) = chi σ ^ (minpoly ℚ_[l] θ).natDegree) ∧
    ∃ ps : Vp T a θ →ₗ[ℚ_[l]] Vp T' a' (N * θ), ps ≠ 0 ∧ N • (ps ∘ₗ g none) = g' none ∘ₗ ps ∧
      (∀ σ, IsIsometryFixingField k σ → ps ∘ₗ g (some σ) = g' (some σ) ∘ₗ ps) ∧
      ∀ jj ∈ InducedHomLattice L.X' L.E, IsInSaturation (MapSubgroupAlongEmbedding L.X L.E L.io) (jj ∘ₗ L.io' ∘ₗ ps)
def ExistsLevelPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F F' : Type) [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    (φ : Pic Ω F →+ Pic Ω F) (φ' : Pic Ω F' →+ Pic Ω F') (θ : ℂ_[l]) (N : ℕ) (ζ ζ' : ConstantPreservingAut₃ Ω F)
    (L : CorrespondenceLevel b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ') (g : ℕ) (ps : Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)),
  l ≠ 2 → IsSupersingularParameter l ε e →
  Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding L.X L.E L.io : Set (Vp T φ θ →ₗ[ℚ_[l]] L.E.toSv.Z))) = 4 * g →
  (∀ jj ∈ InducedHomLattice L.X' L.E, IsInSaturation (MapSubgroupAlongEmbedding L.X L.E L.io) (jj ∘ₗ L.io' ∘ₗ ps)) →
  ∀ (n : Fin M'.n → ℕ) (u u' : ∀ i, Fin (n i) → PtL e (M'.Fb i)) (N0 : ℕ), IsRationalDualBasisFamily M' L.k1 τ' e u u' N0 →
  ∃ (v : (Σ i, Fin (n i)) → ∀ i, PtL e (M.Fb i)) (w : Fin (4 * g) → ∀ i, PtL e (M.Fb i)) (Ns : (Σ i, Fin (n i)) → ℤ)
    (Xs : Set κ), (∀ s, Ns s ≠ 0) ∧ LevelPointRelation L u' ps v Ns ∧ LevelPointIndependence L w ∧ Xs.Finite ∧ ValuesAtInfinityMem M' u Xs
def ExistsChartChange : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (ζ : ConstantPreservingAut₃ Ω F) (M : GaussModel b F),
  l ≠ 2 → IsSupersingularParameter l ε e → Ac b.j k τ → OnK ζ 1 → IsAdaptedChart M k τ e ζ →
  ∀ (ι : Type) [Fintype ι] (v : ι → ∀ i, PtL e (M.Fb i)) (Xs : Set κ), Xs.Finite →
  ∃ (t2 : F) (h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U),
    IsAdaptedChart {M with t := t2, ff := h} k τ e ζ ∧ (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 t2 ∉ w.2.1) ∧
    (∀ (w : M.SpecialFibrePlace) (Q : HPlace Ω F), GaussModel.PlaceReducesTo₂ {M with t := t2, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧
    ∃ (Nv : ι → ℤ) (c : ι → Pt e), (∀ x, Nv x ≠ 0) ∧
      ∀ x, GaussModel.IsModelMapAvoiding {M with t := t2, ff := h} e (fun i => Nv x • v x i + ct e (c x)) Xs
def LevelTransfer : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F F' : Type) [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    (φ : Pic Ω F →+ Pic Ω F) (φ' : Pic Ω F' →+ Pic Ω F') (θ : ℂ_[l]) (N : ℕ) (ζ ζ' : ConstantPreservingAut₃ Ω F) (t2 : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U),
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.red w.1 t2 ∉ w.2.1) →
  (∀ (w : M.SpecialFibrePlace) (Q : HPlace Ω F), GaussModel.PlaceReducesTo₂ {M with t := t2, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) →
  ∀ (L : CorrespondenceLevel b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ')
    (L2 : CorrespondenceLevel b e ε {M with t := t2, ff := h} M' k τ τ' T T' φ φ' θ N ζ ζ')
    (n : Fin M'.n → ℕ) (u u' : ∀ i, Fin (n i) → PtL e (M'.Fb i)) (N0 : ℕ) (ps : Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ))
    (v : (Σ i, Fin (n i)) → ∀ i, PtL e (M.Fb i)) (Ns : (Σ i, Fin (n i)) → ℤ) (m : ℕ) (w : Fin m → ∀ i, PtL e (M.Fb i)),
  l ≠ 2 → IsSupersingularParameter l ε e → IsRationalDualBasisFamily M' L.k1 τ' e u u' N0 → IsRationalDualBasisFamily M' L2.k1 τ' e u u' N0 →
  LevelPointRelation L u' ps v Ns → LevelPointIndependence L w → LevelPointRelation L2 u' ps v Ns ∧ LevelPointIndependence L2 w
def LevelConclusion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F F' : Type) [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    (φ : Pic Ω F →+ Pic Ω F) (φ' : Pic Ω F' →+ Pic Ω F') (θ : ℂ_[l]) (N : ℕ) (ζ ζ' : ConstantPreservingAut₃ Ω F)
    (n : Fin M'.n → ℕ) (u u' : ∀ i, Fin (n i) → PtL e (M'.Fb i)) (N0 : ℕ) (ps : Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ))
    (g : Option (Au l) → Module.End ℚ_[l] (Vp T φ θ)) (v : (Σ i, Fin (n i)) → ∀ i, PtL e (M.Fb i))
    (Ns : (Σ i, Fin (n i)) → ℤ) (w : Fin (4 * (minpoly ℚ_[l] θ).natDegree) → ∀ i, PtL e (M.Fb i)) (Xs : Set κ)
    (Nv : (Σ i, Fin (n i)) → ℤ) (cv : (Σ i, Fin (n i)) → Pt e) (Nw : Fin (4 * (minpoly ℚ_[l] θ).natDegree) → ℤ)
    (cw : Fin (4 * (minpoly ℚ_[l] θ).natDegree) → Pt e),
  l ≠ 2 → IsSupersingularParameter l ε e → (∀ s, Ns s ≠ 0) → (∀ s, Nv s ≠ 0) → (∀ q, Nw q ≠ 0) →
  (∀ s, GaussModel.IsModelMapAvoiding M e (fun i => Nv s • v s i + ct e (cv s)) Xs) → (∀ q, GaussModel.IsModelMapAvoiding M e (fun i => Nw q • w q i + ct e (cw q)) Xs) →
  Xs.Finite → Ac b.j k τ → ValuesAtInfinityMem M' u Xs → IsActionFamily T k τ φ θ g → ActionFamilyCondition k g (minpoly ℚ_[l] θ).natDegree →
  (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g (some σ))) = chi σ ^ (minpoly ℚ_[l] θ).natDegree) →
  Vp T φ θ = LinearMap.range (mq T (Pic.push ζ') - 1) →
  ∃ k₀ : FinitePadicSubfield l, ∀ L : CorrespondenceLevel b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ', k₀.1 ≤ L.k1.1 → IsRationalDualBasisFamily M' L.k1 τ' e u u' N0 →
    LevelPointRelation L u' ps v Ns → LevelPointIndependence L w →
    ∃ (φc : Pic Ω F →+ Pic Ω F') (N' : ℤ), N' ≠ 0 ∧ IsCorrespondence₂ φc ∧ ∀ x, x ∈ Vp T φ θ →
      ∃ h : (mq T (Pic.push ζ') - 1) x ∈ Vp T φ θ, φc (T.b x) = T'.b (N' • (ps ⟨(mq T (Pic.push ζ') - 1) x, h⟩).1)
def ExistsLevelField : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (ks : FinitePadicSubfield l),
  l ≠ 2 → IsSupersingularParameter l ε e → ∃ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) (_ : NormedCommRing R) (P : HeightTwoPeriodRing k' ρ f R),
    ks.1 ≤ k'.1 ∧ Nonempty (El P b e ε)
def CorrespondenceFromLevelSteps : Prop := M0 → E4 → GoodChartStatement → ExistsLevelField → ExistsLevelAbove → ExistsLevelPoints → ExistsChartChange → LevelTransfer → LevelConclusion → ExistsCorrespondenceForAutomorphism
end PadicSections.G.LocalCurveModels
