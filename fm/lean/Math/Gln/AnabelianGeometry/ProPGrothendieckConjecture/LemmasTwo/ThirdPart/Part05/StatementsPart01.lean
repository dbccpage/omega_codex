import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
def lS (z : S.Z) : S.K := S.V.L (S.at z 0)
def lE (e : E.toSv.Z) : ℂ_[l] := po (E.C.co (lS E.toSv e)) (0, 0)
def HasPolarPartOfPrimitive (x y Λ : S.K) : Prop := ∃ η, S.C.de x = 2 * y * η ∧ S.C.de y = (3 * x ^ 2 - 2 * (1 + S.C.c E.la.1) * x + S.C.c E.la.1) * η ∧ S.C.de Λ - η ∈ S.C.B
variable {E} {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B) (s : Fin 2)
def MovesTorsion : Prop := ∃ e, E.toSv.at e 0 = 0 ∧ lE E (Y.I s e) ≠ 0
def be (e e' : E.toSv.Z) : ℂ_[l] := lE E e * lE E (Y.I s e') - lE E (Y.I s e) * lE E e'
end
def ForallEllipticLiftData (T : ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ B : Type) [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B] (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε), TiltedEllipticCover E B → Prop) : Prop :=
  ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ B : Type) [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B] P b a ε E Y, T l f k ρ R Ω κ B P b a ε E Y
def LiftTorsionPullback : Prop := ForallEllipticLiftData fun l _ _ _ _ _ _ _ _ _ _ _ _ _ P _ _ _ E _ => ∀ e, E.toSv.at e 0 = 0 → ∃ c : ℂ_[l], ∀ r (S : Sv P r) x y n J', IsModelMapWithOrders E S x y n → Up E S x y n J' → (∃ Λ, HasPolarPartOfPrimitive E S x y Λ) ∧ ∀ Λ, HasPolarPartOfPrimitive E S x y Λ → lS S (J' e) = S.C.c c * S.C.h Λ
def CurveTorsionPushedDown : Prop := ∃ s : ℤˣ, ForallEllipticLiftData fun _ _ _ _ _ _ Ω _ _ _ _ _ _ _ P b a _ E _ => ∀ r (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) i u (x y : F) x' y' n J Λ ω, x ∈ IntegralOverChart b M.t → y ∈ IntegralOverChart b M.t → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u (M.red i x) (M.red i y) → IsNonconstantPoint a u →
  (∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0) → ‖x' - X.ex x‖ < 1 → ‖y' - X.ex y‖ < 1 → IsModelMapWithOrders E S x' y' n → IsInducedByPoint X E i u J → HasPolarPartOfPrimitive E S x' y' Λ → CoverSeriesMapCondition S ω → ∀ z, S.at z 0 = 0 → lE E (J z) = (s : ℤ) * S.C.re (Λ * ω z)
def CoverMapsHaveTwoPeriods : Prop := ForallEllipticLiftData fun l _ _ k _ _ _ _ _ _ _ _ _ _ P _ _ _ E Y => (∃ s, MovesTorsion Y s) ∧ ∀ s, MovesTorsion Y s → ∀ r (S : Sv P r) (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z), E.C.toCe.IsRadiusContinuous S.C.toCe J'.toAddMonoidHom → (∀ σ, IsIsometryFixingField k σ → J' ∘ₗ E.V.g σ = S.V.g σ ∘ₗ J') →
  ∃ v w, ∀ e, lS S (J' e) = S.C.c (lE E e) * v + S.C.c (lE E (Y.I s e)) * w
def PushPullAdjoint : Prop := ∀ (l : ℕ) (κ F : Type) [Field κ] [Field F] [Algebra κ F] (a : κ) ε (u v : PtL a F), IsConstantFieldExtension₄ l κ F κ F → IsSupersingularParameter l ε a → IsNonconstantPoint a u → IsNonconstantPoint a v → ∀ p,
  pu a u (pl a v p) + pu a v (pl a u p) = (H.dg a (u + v) - H.dg a u - H.dg a v) • p
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : AbsoluteGenusZero.N.Lw b a ε k} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {M : GaussModel b F} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
abbrev LAdicHomSpace := Submodule.span ℚ_[l] (c.lat : Set (c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z))
def IsDegreeForm (q : LinearMap.BilinForm ℚ_[l] (LAdicHomSpace c)) : Prop := q.IsSymm ∧ ∀ (u : ∀ i, PtL a (M.Fb i)) (J : Fin M.n → CoverHom Λ.E c.S) (j : LAdicHomSpace c), (∀ i, IsInducedByPoint c.X Λ.E i (u i) (J i)) → j.1 = (∑ i, J i) ∘ₗ c.ι → q j j = ∑ i, H.dg a (u i)
variable (a k τ M) in
def ModelMapsSpan : Prop := ∀ i (u : PtL a (M.Fb i)), PadicSections.G.LocalCurveModels.IsInSaturation (.closure {v | ¬ IsNonconstantPoint a v ∨ ∃ x ∈ IntegralOverChart b M.t, ∃ y ∈ IntegralOverChart b M.t, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) ∧ PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ v (M.red i x) (M.red i y) ∧ ∀ i' ≠ i, M.red i' x = 0 ∧ M.red i' y = 0}) u
def AreDualBases (q : LinearMap.BilinForm ℚ_[l] (LAdicHomSpace c)) {n : ℕ} (x x' : Fin n → LAdicHomSpace c) : Prop := ∀ j, j = ∑ i, q j (x i) • x' i
end
def ForallDualBasisData (R : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (k : FinitePadicSubfield l) (Λ : AbsoluteGenusZero.N.Lw b a ε k) (τ : Au l → ConstantPreservingAut₃ Ω F) (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (c : AbsoluteGenusZero.N.Lc τ T Λ M),
    LinearMap.BilinForm ℚ_[l] (LAdicHomSpace c) → ∀ n, (Fin n → LAdicHomSpace c) → (Fin n → LAdicHomSpace c) → Prop) : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ Ω κ F _ _ _ _ b a ε _ τ T => ∀ k Λ M c q n x x', ModelMapsSpan a k τ M → IsDegreeForm c q → AreDualBases c q x x' → R l Ω κ F b a ε k Λ τ T M c q n x x'
def BlockTorsionIsotropic : Prop := ForallDualBasisData fun l _ _ _ _ _ _ _ _ _ _ ε _ Λ _ _ _ c _ _ x x' => ∀ s, MovesTorsion Λ.Y s → ∀ v w : c.U, c.S.V.π (c.ι v) = ((ε : ℤ) * l) ^ Λ.f • c.ι v → ∑ i, be Λ.Y s ((x i).1 v) ((x' i).1 w) = 0
set_option synthInstance.maxHeartbeats 200000 in
def TorsionIsOwnAnnihilatorOnNewPart : Prop := ForallDualBasisData fun l _ _ _ _ _ _ _ _ _ _ _ k Λ τ T M c _ _ x x' => ∀ s, MovesTorsion Λ.Y s → ∀ z (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (h : V ≤ c.U) (g : Au l → End ℚ_[l] V) (m : ℕ), AbsoluteGenusZero.N.IsCommutingOrderPrimeAut τ M.t k z → V = (ms T z - 1).range → finrank ℚ_[l] V = 2 * m →
  (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ m ∧ ∀ v, (g σ v).1 = ms T (τ σ) v) → (∃ j : Fin (4 * m) → c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z, (∀ i, j i ∈ c.lat) ∧ LinearIndependent ℚ_[l] fun i => j i ∘ₗ Submodule.inclusion h) →
  ∀ y : LAdicHomSpace c →ₗ[ℚ_[l]] Λ.E.toSv.Z, (∀ t (j j' : LAdicHomSpace c), j'.1 = Λ.Y.I t ∘ₗ j.1 → y j' = Λ.Y.I t (y j)) → (∀ j : LAdicHomSpace c, j.1 ∘ₗ Submodule.inclusion h = 0 → y j = 0) → (∀ w : V, ∑ i, be Λ.Y s (y (x i)) ((x' i).1 ⟨w, h w.2⟩) = 0) → ∃ v : V, ∀ j : LAdicHomSpace c, y j = j.1 ⟨v, h v.2⟩
def DegreeFormExists : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun _ _ _ _ F _ _ _ _ b a ε _ τ T => ∀ k (Λ : AbsoluteGenusZero.N.Lw b a ε k) (M : GaussModel b F) (c : AbsoluteGenusZero.N.Lc τ T Λ M), ∃ q, IsDegreeForm c q ∧ ∃ (n : ℕ) (x x' : Fin n → LAdicHomSpace c), AreDualBases c q x x'
def SpanningCharts : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ _ _ F _ _ _ _ b a _ _ τ _ => ∀ (M : GaussModel b F) (T : Set M.SpecialFibrePlace), T.Finite → ∃ T' : Set M.SpecialFibrePlace, T'.Finite ∧ Disjoint T T' ∧ ∀ t h, (∀ w ∈ T', M.red w.1 t ∉ w.2.1) → ∃ k₀ : FinitePadicSubfield l, ∀ k : FinitePadicSubfield l, k₀.1 ≤ k.1 → ModelMapsSpan a k τ {M with t := t, ff := h}
def OfF : Prop := (AbsoluteGenusZero.N.ZeroMapOnlyConstants → DegreeFormExists) ∧ (AbsoluteGenusZero.N.ZeroMapOnlyConstants → LiftTorsionPullback → CurveTorsionPushedDown → CoverMapsHaveTwoPeriods → PushPullAdjoint → BlockTorsionIsotropic ∧ TorsionIsOwnAnnihilatorOnNewPart)
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
