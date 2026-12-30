import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable (F) in
abbrev HermitianSymmetricDomain : Type := {ζ : UniformisedCompactification.PlacewiseMatrixTwo F // UniformisedCompactification.InDom ζ}
def moebiusAction (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (ζ : UniformisedCompactification.PlacewiseMatrixTwo F) : UniformisedCompactification.PlacewiseMatrixTwo F := fun w =>
  ((g.map w.embedding).toBlocks₁₁ * ζ w + (g.map w.embedding).toBlocks₁₂) *
    ((g.map w.embedding).toBlocks₂₁ * ζ w + (g.map w.embedding).toBlocks₂₂)⁻¹
def Kof (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : Subgroup (GUa F) := (i.K).map c.eG.toMonoidHom
def HermitianDomainQuotientInputs : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC), UnitaryLift.Unr F →
  ∃ (_ : MulAction (GUq F) (HermitianSymmetricDomain F)) (_ : MulAction (GUq F) (GUa F ⧸ Kof c i))
    (u : HermitianSymmetricDomain F → (GUa F ⧸ Kof c i) → UniformisedCohomology.Pts S.f),
    UniformisedCohomology.Unif S.f (GUq F) (HermitianSymmetricDomain F) (GUa F ⧸ Kof c i) u ∧ UniformisedCohomology.Orient (GUq F) (HermitianSymmetricDomain F) ∧
    (∀ (γ : GUq F) (ζ : HermitianSymmetricDomain F), (γ • ζ).1 = moebiusAction γ.1.val ζ.1) ∧
    (∀ (γ : GUq F) (x : GUa F), ∃ h : rationalToAdelicGL₆ γ.1 * x.1 ∈ GUa F, γ • (x : GUa F ⧸ Kof c i) = ((⟨_, h⟩ : GUa F) : GUa F ⧸ Kof c i)) ∧
    ∀ ζ (x : GUa F), PtOf c i S (UniformisedCompactification.standardFrame₂ ζ.1) x (u ζ x).1
def HkU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i i' : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC) (S' : MiddleDegreeVanishing.SG.Sh i' c.sC) (δ : c.D.G) (a : S'.X ⟶ S.X),
  (∀ (p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' ℂ) (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (y : Sp ℂ ⟶ S'.X), MiddleDegreeVanishing.SG.Rel δ p p' →
    MiddleDegreeVanishing.SG.IsImageAtLevel₃ i' p o → MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p' o' → y ≫ S'.c = S'.pt (RingHom.id ℂ) o → y ≫ a ≫ S.c = S.pt (RingHom.id ℂ) o') →
  MiddleDegreeVanishing.SG.Entry → ∀ Z (x : GUa F) y, UniformisedCompactification.IsNeg Z → PtOf c i' S' Z x y → PtOf c i S Z (x * c.eG δ) (y ≫ a)
def SmU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC), UnitaryLift.Unr F → SmoothOfRelativeDimension (4 * Fintype.card (InfinitePlace F)) S.f
def IsUniformisedPointOver (c : UnitarySimilitudeSetting F) {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} (S : MiddleDegreeVanishing.SG.Sh i s₀)
    (ψ : R →+* ℂ) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (y : Sp ℂ ⟶ S.X) : Prop := y ≫ S.f = specMapOfRingHom₂ ψ ∧
  ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ), MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o ∧ IsUniformisedBy₄ c p Z x ∧ y ≫ S.c = S.pt ψ o
def AutomorphyFactorUniformisation : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] (s₀ : 𝓞 c.k →+* R) (ψ : R →+* ℂ) (S : MiddleDegreeVanishing.SG.Sh i s₀) (ω : UnitaryShimuraModels.Coc S.X)
  (_ : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (XC : EtaleCohomologyTheory.SmallScheme₂) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ S.X), UnitaryLift.Unr F → Function.Injective s₀ →
  Function.Injective ψ → ψ.comp s₀ = c.sC → i.Ok s₀ → 10 ≤ i.n → i.r = 0 → IsPullback b fC S.f (specMapOfRingHom₂ ψ) →
  ∃ (u : UniformisedCompactification.Unif F fC ω b) (xj : u.J → GUa F), (∀ j Z, UniformisedCompactification.IsNeg Z → IsUniformisedPointOver c S ψ Z (xj j) (u.π j Z ≫ b)) ∧
    ∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₆ γ * (xj j).1 = (xj j).1 * k.1
def IsReps (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) {J : Type} (x : J → GUa F) : Prop :=
  (∀ g : GUa F, ∃ j, ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₆ γ * (x j).1 * k.1) ∧
  ∀ j j', ∀ γ ∈ GUq F, ∀ k ∈ Kof c i, (x j).1 = rationalToAdelicGL₆ γ * (x j').1 * k.1 → j = j'
def rationalAdelicLatticeSet (c : UnitarySimilitudeSetting F) (x : GUa F) : Set (UnitaryLift.EvenUnitaryIndex 2 → F) := {y | c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y) ∈ c.D.Λ}
def coFr (Z : UniformisedCompactification.Frame₃ F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) : InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2 → ℂ
  | (w, Sum.inl r) => ((fun s => v w (Sum.inl s)) -
      ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) *ᵥ fun s => v w (Sum.inr s)) r
  | (w, Sum.inr r) => ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (v w))) r
def PhiAt (c : UnitarySimilitudeSetting F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
    {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (a : ω.I) (y : Sp ℂ ⟶ S.X)
    (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (φ : ℂ) : Prop :=
  ∀ (χ : Γ(S.X, ω.U a) →+* ℂ) (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (e₁ : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
    (bs : Fin c.D.g → e₁.V) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (t : UnitaryShimuraModels.AbS.Hom p.X v.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : _)
    (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (d : p.X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
    (Dt : d.V →ₗ[ℂ] e₁.V) (bs' : Fin c.D.g → d.V),
    y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec → (o.u a).IsNaiveObjectBaseChange₃ χ v g → UnitaryShimuraModels.IsTangentBaseChange χ (o.d a) e₁ g (o.f a) bs → MiddleDegreeVanishing.SG.IsLevelImageBy i p v t →
    UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e → (∀ z, jR (fun w => FrameComplexStructure₄ Z w *ᵥ z w) = -(I • jR z)) →
    (∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z))).1 =
      (e.symm (jR (archimedeanEmbeddingVector₂ z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) →
    UnitaryShimuraModels.IsLieDifferentialOfUniformization d Γ e ℓ → UnitaryShimuraModels.AbS.Lie.IsDifferentialOf d e₁ t Dt → (∀ r, Dt (bs' r) = bs r) →
    φ = (∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (jR.symm (ℓ (bs' r))) (ε r')).det
def CoverUniformisation₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i i' : MiddleDegreeVanishing.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : MiddleDegreeVanishing.SG.Sh i s₀) (S' : MiddleDegreeVanishing.SG.Sh i' s₀)
  (p : S'.X ⟶ S.X) (ω : UnitaryShimuraModels.Coc S.X) (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (XC : EtaleCohomologyTheory.SmallScheme₂) (gC : XC ⟶ Sp ℂ) (b' : XC ⟶ S'.X)
  (J : Type) [Fintype J] (x : J → GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2), UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → i'.Ok s₀ → 10 ≤ i.n → 10 ≤ i'.n → i.r = 0 →
  i'.K ≤ i.K → MiddleDegreeVanishing.SG.HeckePointDescription S S' 1 p → IsPullback b' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ)) → IsReps c i' x →
  ∃ (u : UniformisedCompactification.Unif F gC ω (b' ≫ p)) (e : u.J ≃ J), (∀ j Z, UniformisedCompactification.IsNeg Z → IsUniformisedPointOver c S' (algebraMap R ℂ) Z (x (e j)) (u.π j Z ≫ b')) ∧
    (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i', rationalToAdelicGL₆ γ * (x (e j)).1 = (x (e j)).1 * k.1) ∧
    (∀ a j Z, UniformisedCompactification.IsNeg Z → PhiAt c ε o a (u.π j Z ≫ b' ≫ p) Z (x (e j)) (u.φ a j Z)) ∧
    ∀ a j Z, UniformisedCompactification.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b' ≫ p) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0
def AdaptU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i i' : MiddleDegreeVanishing.SG.Lev c.D)
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : MiddleDegreeVanishing.SG.Sh i s₀)
  (S' : MiddleDegreeVanishing.SG.Sh i' s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (l : ℕ) (cor : UniformisedCompactification.Cor l S.f ω) (e : cor.Y ≅ S'.X)
  (π : i.K →* cor.Δ) (δ : c.D.G) (XC : EtaleCohomologyTheory.SmallScheme₂) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ S.X) (u : UniformisedCompactification.Unif F fC ω b)
  (xj : u.J → GUa F) (j : u.J) (g' a : GL (UnitaryLift.EvenUnitaryIndex 2) F) (one : Bool) (T : ℕ)
  (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2),
  UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → i'.Ok s₀ →
  10 ≤ i.n → 10 ≤ i'.n → i.r = 0 → IsPullback b fC S.f (specMapOfRingHom₂ (algebraMap R ℂ)) →
  IsReps c i xj → (∀ j Z, UniformisedCompactification.IsNeg Z → IsUniformisedPointOver c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) →
  (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F), γ ∈ u.Γ j ↔ γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₆ γ * (xj j).1 = (xj j).1 * k.1) →
  (∀ a j Z, UniformisedCompactification.IsNeg Z → PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) →
  (∀ a j Z, UniformisedCompactification.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0) →
  i'.K ≤ i.K → (∀ k ∈ i'.K, δ⁻¹ * k * δ ∈ i.K) →
  MiddleDegreeVanishing.SG.HeckePointDescription S S' 1 (e.inv ≫ cor.p₁) → MiddleDegreeVanishing.SG.HeckePointDescription S S' δ (e.inv ≫ cor.p₂) → Function.Surjective π →
  (∀ x, π x = 1 ↔ x.1 ∈ i'.K) → (∀ x : i.K, MiddleDegreeVanishing.SG.HeckePointDescription S' S' (x.1⁻¹) (e.inv ≫ cor.σ (π x) ≫ e.hom)) →
  (∀ x : i.K, δ⁻¹ * x.1 * δ ∈ i.K → π x ∈ cor.Δ') → MiddleDegreeVanishing.SG.ThetaDet o cor.p₁ cor.p₂ cor.θ → MiddleDegreeVanishing.SG.ThetaRel S' o e cor.p₁ cor.p₂ cor.θ δ →
  UniformisedCompactification.IsUni a → a.val = UniformisedCompactification.leviElement g' one T → (c.eG δ).1 = ((xj j).1)⁻¹ * rationalToAdelicGL₆ a⁻¹ * (xj j).1 →
  (∀ γ ∈ u.Γ j, (∀ v, γ.val *ᵥ v ∈ UniformisedCompactification.cuspSubspace₂ g' one ↔ v ∈ UniformisedCompactification.cuspSubspace₂ g' one) →
    ∃ k ∈ Kof c i, rationalToAdelicGL₆ (a * γ * a⁻¹) * (xj j).1 = (xj j).1 * k.1) →
  cor.Adapted u j g' one T
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace HermitianDomainMoebiusAction
open MatrixMoebiusCocycle
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem emb_star (φ : F →+* ℂ) (a : F) : φ (star a) = (starRingEnd ℂ) (φ a) :=
  IsCMField.complexEmbedding_complexConj F φ a
theorem hyperbolicForm_map_eq_splitForm (φ : F →+* ℂ) : (UnitaryLift.EvenFormMatrix 2 F).map φ = UniformisedCompactification.Sfm ℂ := by
  simp [UnitaryLift.EvenFormMatrix, UniformisedCompactification.Sfm, fromBlocks_map]
def fac (γ : GUq F) : ℚ := γ.2.choose
theorem fac_pos (γ : GUq F) : 0 < fac γ := γ.2.choose_spec.1
theorem fac_spec (γ : GUq F) : γ.1.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.1.val = (fac γ : F) • UnitaryLift.EvenFormMatrix 2 F := γ.2.choose_spec.2
theorem emb_sim (γ : GUq F) (w : InfinitePlace F) :
    (γ.1.val.map w.embedding)ᴴ * UniformisedCompactification.Sfm ℂ * γ.1.val.map w.embedding = (((fac γ : ℝ)) : ℂ) • UniformisedCompactification.Sfm ℂ := by
  rw [← conjTranspose_map _ (fun a => emb_star w.embedding a), ← hyperbolicForm_map_eq_splitForm w.embedding, ← Matrix.map_mul,
    ← Matrix.map_mul, fac_spec]
  ext i j; simp
theorem bot_ne (γ : GUq F) (w : InfinitePlace F) (z : Matrix (Fin 2) (Fin 2) ℂ) (hz : (-(z + zᴴ)).PosDef) :
    (automorphyFactor (γ.1.val.map w.embedding) z).det ≠ 0 :=
  (neg_step _ _ (by exact_mod_cast fac_pos γ) (emb_sim γ w) z hz).1
theorem moebiusAction_dom (γ : GUq F) (ζ : HermitianSymmetricDomain F) : UniformisedCompactification.InDom (moebiusAction γ.1.val ζ.1) := fun w =>
  (neg_step _ _ (by exact_mod_cast fac_pos γ) (emb_sim γ w) _ (ζ.2 w)).2
def moebiusMulActionDomain : MulAction (GUq F) (HermitianSymmetricDomain F) where
  smul γ ζ := ⟨moebiusAction γ.1.val ζ.1, moebiusAction_dom γ ζ⟩
  one_smul ζ := Subtype.ext (by
    funext w
    show complexMoebiusMap ((1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val.map w.embedding) (ζ.1 w) = ζ.1 w
    have h11 : toBlocks₁₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 1 := by ext i j; simp [toBlocks₁₁, one_apply]
    have h12 : toBlocks₁₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 0 := by ext i j; simp [toBlocks₁₂, one_apply]
    have h21 : toBlocks₂₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 0 := by ext i j; simp [toBlocks₂₁, one_apply]
    have h22 : toBlocks₂₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 1 := by ext i j; simp [toBlocks₂₂, one_apply]
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    simp [complexMoebiusMap, h11, h12, h21, h22])
  mul_smul γ δ ζ := Subtype.ext (by
    funext w
    show complexMoebiusMap ((γ * δ).1.val.map w.embedding) (ζ.1 w) =
      complexMoebiusMap (γ.1.val.map w.embedding) (complexMoebiusMap (δ.1.val.map w.embedding) (ζ.1 w))
    rw [show (γ * δ).1.val.map w.embedding = γ.1.val.map w.embedding * δ.1.val.map w.embedding by
      simp [Matrix.map_mul]]
    exact complexMoebiusMap_mul₂ _ _ _ (bot_ne δ w _ (ζ.2 w)))
end HermitianDomainMoebiusAction
end MiddleDegreeVanishing
end
end
section
open Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace GeneralLinearPathConnected
variable {n : Type} [Fintype n] [DecidableEq n]
def unitOfDetNeZero (M : Matrix n n ℂ) (h : M.det ≠ 0) : GL n ℂ := nonsingInvUnit M (isUnit_iff_ne_zero.2 h)
theorem inv_cont {X : Type} [TopologicalSpace X] {M : X → Matrix n n ℂ} (hM : Continuous M)
    (hd : ∀ x, (M x).det ≠ 0) : Continuous fun x => (M x)⁻¹ :=
  continuous_iff_continuousAt.2 fun x => (continuousAt_matrix_inv _
    (NormedRing.inverse_continuousAt (Units.mk0 _ (hd x)))).comp hM.continuousAt
theorem continuous_unitOfDetNeZero {X : Type} [TopologicalSpace X] {M : X → Matrix n n ℂ} (hM : Continuous M)
    (hd : ∀ x, (M x).det ≠ 0) : Continuous fun x => unitOfDetNeZero (M x) (hd x) :=
  Units.continuous_iff.2 ⟨hM, inv_cont hM hd⟩
theorem joined_sub (H : Subgroup (GL n ℂ)) (a b : H) (M : unitInterval → Matrix n n ℂ) (hM : Continuous M)
    (hd : ∀ t, (M t).det ≠ 0) (hH : ∀ t, unitOfDetNeZero (M t) (hd t) ∈ H) (h0 : M 0 = a.1.val) (h1 : M 1 = b.1.val) :
    Joined a b :=
  ⟨{ toFun := fun t => ⟨_, hH t⟩
     continuous_toFun := (continuous_unitOfDetNeZero hM hd).subtype_mk _
     source' := Subtype.ext (Units.ext h0)
     target' := Subtype.ext (Units.ext h1) }⟩
def lineM (A : Matrix n n ℂ) (t : ℂ) : Matrix n n ℂ := (1 - t) • (1 : Matrix n n ℂ) + t • A
theorem continuous_lineMatrix (A : Matrix n n ℂ) : Continuous (lineM A) := by
  unfold lineM; fun_prop
theorem bad_countable (A : Matrix n n ℂ) : {t : ℂ | (lineM A t).det = 0}.Countable := by
  set p : Polynomial ℂ := (((1 : Polynomial ℂ) - Polynomial.X) • (1 : Matrix n n (Polynomial ℂ)) +
    (Polynomial.X : Polynomial ℂ) • A.map (Polynomial.C : ℂ →+* Polynomial ℂ)).det
  have ev : ∀ t, (lineM A t).det = p.eval t := fun t => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [lineM, h] <;> ring
  have hp : p ≠ 0 := fun h => by
    have e0 : (lineM A 0).det = 1 := by simp [lineM]
    rw [ev, h, Polynomial.eval_zero] at e0
    exact zero_ne_one e0
  refine (p.roots.toFinset.finite_toSet.countable).mono fun t ht => ?_
  simp only [Set.mem_ofPred_eq, ev] at ht
  simpa [Polynomial.mem_roots hp] using ht
theorem gl_path (A : GL n ℂ) : ∃ M : unitInterval → Matrix n n ℂ, Continuous M ∧ (∀ t, (M t).det ≠ 0) ∧
    M 0 = 1 ∧ M 1 = A.val := by
  have hc : IsPathConnected {t : ℂ | (lineM A.val t).det = 0}ᶜ :=
    (bad_countable A.val).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∈ {t : ℂ | (lineM A.val t).det = 0}ᶜ := by simp [lineM]
  have h1 : (1 : ℂ) ∈ {t : ℂ | (lineM A.val t).det = 0}ᶜ := by
    simpa [lineM] using (isUnit_iff_ne_zero.1 (A.isUnit.map (detMonoidHom)))
  obtain hj := hc.joinedIn 0 h0 1 h1
  refine ⟨fun t => lineM A.val (hj.somePath t), (continuous_lineMatrix _).comp hj.somePath.continuous,
    fun t => hj.somePath_mem t, by simp [lineM], by simp [lineM]⟩
end GeneralLinearPathConnected
end MiddleDegreeVanishing
end
end
section
open Matrix Topology ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace UnitaryTwoPathConnected
def unitaryMatrixOfRow (α β l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![α, β; -(l * conj β), l * conj α]
theorem unitaryMatrixOfRow_unitary (α β l : ℂ) (h1 : conj α * α + conj β * β = 1) (h2 : conj l * l = 1) :
    (unitaryMatrixOfRow α β l)ᴴ * unitaryMatrixOfRow α β l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryMatrixOfRow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination (conj β * β) * h2 + h1
  · linear_combination (-(conj α * β)) * h2
  · linear_combination (-(conj β * α)) * h2
  · linear_combination (conj α * α) * h2 + h1
theorem continuous_unitaryMatrixOfRow {X : Type} [TopologicalSpace X] {α β l : X → ℂ} (ha : Continuous α) (hb : Continuous β)
    (hl : Continuous l) : Continuous fun x => unitaryMatrixOfRow (α x) (β x) (l x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [unitaryMatrixOfRow] <;> fun_prop
theorem eq_unitaryMatrixOfRow (u : Matrix (Fin 2) (Fin 2) ℂ) (hu : uᴴ * u = 1) : u = unitaryMatrixOfRow (u 0 0) (u 0 1) u.det := by
  have hadj : u.adjugate = u.det • uᴴ := by
    calc u.adjugate = (uᴴ * u) * u.adjugate := by rw [hu, Matrix.one_mul]
      _ = uᴴ * (u * u.adjugate) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have e := fun i j => congrFun (congrFun hadj i) j
  simp only [adjugate_fin_two, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] at e
  have e10 := e 1 0
  have e11 := e 0 0
  simp at e10 e11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitaryMatrixOfRow]
  · linear_combination -e10
  · linear_combination e11
theorem normSq_c (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
theorem u2_path (u : Matrix (Fin 2) (Fin 2) ℂ) (hu : uᴴ * u = 1) : ∃ M : unitInterval → Matrix (Fin 2) (Fin 2) ℂ,
    Continuous M ∧ (∀ t, (M t)ᴴ * M t = 1) ∧ M 0 = 1 ∧ M 1 = u := by
  have hu' : u * uᴴ = 1 := mul_eq_one_comm.1 hu
  have hab : Complex.normSq (u 0 0) + Complex.normSq (u 0 1) = 1 := by
    have := congrFun (congrFun hu' 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at this
    have e : ((Complex.normSq (u 0 0) + Complex.normSq (u 0 1) : ℝ) : ℂ) = 1 := by
      push_cast; rw [← normSq_c, ← normSq_c]; linear_combination this
    exact_mod_cast e
  have hd : ‖u.det‖ = 1 := by
    have := congrArg Matrix.det hu
    rw [det_mul, det_conjTranspose, det_one] at this
    have e : ((‖u.det‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_pow, ← Complex.conj_mul']; simpa using this
    have e' : ‖u.det‖ ^ 2 = 1 := by exact_mod_cast e
    nlinarith [norm_nonneg u.det]
  have hc : IsPathConnected ({(0 : ℂ × ℂ)}ᶜ : Set (ℂ × ℂ)) :=
    (Set.countable_singleton _).isPathConnected_compl_of_one_lt_rank
      (by rw [rank_prod', Complex.rank_real_complex]; norm_num)
  have h1 : (u 0 0, u 0 1) ∈ ({(0 : ℂ × ℂ)}ᶜ : Set (ℂ × ℂ)) := fun h => by
    simp only [Set.mem_singleton_iff, Prod.mk_eq_zero] at h
    rw [h.1, h.2] at hab; simp at hab
  obtain hj := hc.joinedIn ((1 : ℂ), (0 : ℂ)) (by simp) _ h1
  set v := hj.somePath
  have hv : ∀ t, 0 < Complex.normSq (v t).1 + Complex.normSq (v t).2 := fun t => by
    have := hj.somePath_mem t
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at this
    by_contra hn
    have h0 : Complex.normSq (v t).1 = 0 ∧ Complex.normSq (v t).2 = 0 := by
      constructor <;> linarith [Complex.normSq_nonneg (v t).1, Complex.normSq_nonneg (v t).2]
    exact this (Prod.ext (Complex.normSq_eq_zero.1 h0.1) (Complex.normSq_eq_zero.1 h0.2))
  set r : unitInterval → ℂ := fun t => ((Real.sqrt (Complex.normSq (v t).1 + Complex.normSq (v t).2) : ℝ) : ℂ)
  have hr : ∀ t, r t ≠ 0 := fun t => by
    simp only [r, ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 (hv t)).ne'
  have hrr : ∀ t, conj (r t) * r t = (Complex.normSq (v t).1 : ℂ) + Complex.normSq (v t).2 := fun t => by
    simp only [r, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hv t).le]; push_cast; ring
  have hrc : Continuous r := by fun_prop
  refine ⟨fun t => unitaryMatrixOfRow ((v t).1 / r t) ((v t).2 / r t) (Complex.exp (((t : ℝ) * Complex.arg u.det : ℝ) * Complex.I)),
    continuous_unitaryMatrixOfRow ((continuous_fst.comp v.continuous).div hrc hr) ((continuous_snd.comp v.continuous).div hrc hr)
      (by fun_prop), fun t => unitaryMatrixOfRow_unitary _ _ _ ?_ ?_, ?_, ?_⟩
  · rw [map_div₀, map_div₀, div_mul_div_comm, div_mul_div_comm, ← add_div, normSq_c, normSq_c, hrr,
      div_self]
    rw [← hrr]; exact mul_ne_zero ((map_ne_zero _).2 (hr t)) (hr t)
  · rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
  · have e0 : v 0 = ((1 : ℂ), (0 : ℂ)) := v.source
    have r0 : r 0 = 1 := by simp [r, e0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [unitaryMatrixOfRow, e0, r0]
  · have e1 : v 1 = (u 0 0, u 0 1) := v.target
    have r1 : r 1 = 1 := by simp [r, e1, hab]
    have l1 : Complex.exp ((((1 : unitInterval) : ℝ) * Complex.arg u.det : ℝ) * Complex.I) = u.det := by
      have := Complex.norm_mul_exp_arg_mul_I u.det
      rw [hd] at this; simpa using this
    show unitaryMatrixOfRow ((v 1).1 / r 1) ((v 1).2 / r 1) (Complex.exp ((((1 : unitInterval) : ℝ) * Complex.arg u.det : ℝ) *
      Complex.I)) = u
    rw [l1, e1, r1, div_one, div_one]
    exact (eq_unitaryMatrixOfRow u hu).symm
end UnitaryTwoPathConnected
end MiddleDegreeVanishing
end
end
section
open Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace ComplexSimilitudePaths
open MatrixMoebiusCocycle GeneralLinearPathConnected
def PositiveSimilitudeGroup : Subgroup (GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) where
  carrier := {g | ∃ c : ℝ, 0 < c ∧ g.valᴴ * UniformisedCompactification.Sfm ℂ * g.val = (c : ℂ) • UniformisedCompactification.Sfm ℂ}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨μ, h0, hμ⟩ ⟨ν, h1, hν⟩
    refine ⟨μ * ν, mul_pos h0 h1, ?_⟩
    rw [Units.val_mul, conjTranspose_mul, show b.valᴴ * a.valᴴ * UniformisedCompactification.Sfm ℂ * (a.val * b.val) =
      b.valᴴ * (a.valᴴ * UniformisedCompactification.Sfm ℂ * a.val) * b.val by simp only [Matrix.mul_assoc], hμ, Matrix.mul_smul,
      Matrix.smul_mul, hν, smul_smul]
    push_cast; ring_nf
  inv_mem' := by
    rintro a ⟨μ, h0, hμ⟩
    refine ⟨μ⁻¹, inv_pos.2 h0, ?_⟩
    have e : (a⁻¹).valᴴ * (a.valᴴ * UniformisedCompactification.Sfm ℂ * a.val) * (a⁻¹).val = UniformisedCompactification.Sfm ℂ := by
      have h1 : (a⁻¹).valᴴ * a.valᴴ = 1 := by
        rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
      have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((a⁻¹).valᴴ * a.valᴴ) * UniformisedCompactification.Sfm ℂ * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hμ, Matrix.mul_smul, Matrix.smul_mul] at e
    have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    calc _ = ((μ⁻¹ : ℝ) : ℂ) • (μ : ℂ) • ((a⁻¹).valᴴ * UniformisedCompactification.Sfm ℂ * (a⁻¹).val) := by
          rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hμ', one_smul]
      _ = _ := by rw [e]
abbrev blk (a b c d : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := fromBlocks a b c d
theorem blk_mul (a b c d a' b' c' d' : Matrix (Fin 2) (Fin 2) ℂ) :
    blk a b c d * blk a' b' c' d' = blk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  fromBlocks_multiply _ _ _ _ _ _ _ _
theorem blockMatrix_conjTranspose₂ (a b c d : Matrix (Fin 2) (Fin 2) ℂ) : (blk a b c d)ᴴ = blk aᴴ cᴴ bᴴ dᴴ := fromBlocks_conjTranspose _ _ _ _
theorem splitForm_eq_blockMatrix : UniformisedCompactification.Sfm ℂ = blk 0 1 1 0 := rfl
theorem blk_one : blk 1 0 0 1 = 1 := fromBlocks_one
theorem blk_cont {X : Type} [TopologicalSpace X] {a b c d : X → Matrix (Fin 2) (Fin 2) ℂ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) : Continuous fun x => blk (a x) (b x) (c x) (d x) :=
  Continuous.matrix_fromBlocks ha hb hc hd
theorem splitForm_det_ne_zero₂ : (UniformisedCompactification.Sfm ℂ).det ≠ 0 := by
  have h : UniformisedCompactification.Sfm ℂ * UniformisedCompactification.Sfm ℂ = 1 := by rw [splitForm_eq_blockMatrix, blk_mul]; simp
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this
theorem det_ne_of_sim (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : Mᴴ * UniformisedCompactification.Sfm ℂ * M = c • UniformisedCompactification.Sfm ℂ) : M.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, mul_zero, det_smul] at this
  exact mul_ne_zero (pow_ne_zero _ hc) splitForm_det_ne_zero₂ this.symm
theorem joinedSim (a b : PositiveSimilitudeGroup) (M : unitInterval → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hM : Continuous M)
    (c : unitInterval → ℝ) (hc : ∀ t, 0 < c t) (hS : ∀ t, (M t)ᴴ * UniformisedCompactification.Sfm ℂ * M t = (c t : ℂ) • UniformisedCompactification.Sfm ℂ)
    (h0 : M 0 = a.1.val) (h1 : M 1 = b.1.val) : Joined a b :=
  joined_sub PositiveSimilitudeGroup a b M hM (fun t => det_ne_of_sim _ _ (by exact_mod_cast (hc t).ne') (hS t))
    (fun t => ⟨c t, hc t, hS t⟩) h0 h1
end ComplexSimilitudePaths
end MiddleDegreeVanishing
end
end
section
open Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace ScalarParabolicPaths
open MatrixMoebiusCocycle GeneralLinearPathConnected ComplexSimilitudePaths
def scM (s : ℝ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := (s : ℂ) • 1
theorem scalarMatrix_similitude₂ (s : ℝ) : (scM s)ᴴ * UniformisedCompactification.Sfm ℂ * scM s = ((s ^ 2 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ := by
  rw [scM, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  simp [pow_two]
def scU (s : ℝ) (hs : 0 < s) : PositiveSimilitudeGroup := ⟨unitOfDetNeZero (scM s) (det_ne_of_sim _ ((s ^ 2 : ℝ) : ℂ) (by
  exact_mod_cast (pow_pos hs 2).ne') (scalarMatrix_similitude₂ s)), ⟨s ^ 2, pow_pos hs 2, scalarMatrix_similitude₂ s⟩⟩
theorem joined_one_scalarSimilitude₂ (s : ℝ) (hs : 0 < s) : Joined (1 : PositiveSimilitudeGroup) (scU s hs) := by
  have hp : ∀ t : unitInterval, 0 < 1 + (t : ℝ) * (s - 1) := fun t => by
    rcases lt_or_ge (t : ℝ) 1 with h | h
    · nlinarith [t.2.1, mul_nonneg t.2.1 hs.le]
    · have : (t : ℝ) = 1 := le_antisymm t.2.2 h
      rw [this]; linarith
  refine joinedSim 1 _ (fun t => scM (1 + (t : ℝ) * (s - 1))) (by unfold scM; fun_prop)
    (fun t => (1 + (t : ℝ) * (s - 1)) ^ 2) (fun t => pow_pos (hp t) 2) (fun t => scalarMatrix_similitude₂ _) ?_ ?_
  · simp [scM]
  · show scM (1 + ((1 : unitInterval) : ℝ) * (s - 1)) = scM s
    simp
def siegelParabolicElement (A K : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := blk A (K * (Aᴴ)⁻¹) 0 (Aᴴ)⁻¹
theorem isUnit_det_conjTranspose₂ {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0) : IsUnit (Aᴴ).det := by
  rw [det_conjTranspose]; exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hA)
theorem par_sim (A K : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) (hK : Kᴴ + K = 0) :
    (siegelParabolicElement A K)ᴴ * UniformisedCompactification.Sfm ℂ * siegelParabolicElement A K = ((1 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ := by
  have hAH := isUnit_det_conjTranspose₂ hA
  have h1 : Aᴴ * (Aᴴ)⁻¹ = 1 := mul_nonsing_inv _ hAH
  have h2 : ((Aᴴ)⁻¹)ᴴ * A = 1 := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  have hB : ((Aᴴ)⁻¹)ᴴ * (K * (Aᴴ)⁻¹) + (K * (Aᴴ)⁻¹)ᴴ * (Aᴴ)⁻¹ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, add_comm K, hK]
    simp
  rw [siegelParabolicElement, blockMatrix_conjTranspose₂, splitForm_eq_blockMatrix, blk_mul, blk_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, conjTranspose_zero]
  rw [h1, h2, hB]
  simp
theorem complexMoebiusMap_siegelParabolicElement (A K : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : complexMoebiusMap (siegelParabolicElement A K) (-1) = -(A * Aᴴ) + K := by
  have hAH := isUnit_det_conjTranspose₂ hA
  simp only [complexMoebiusMap, siegelParabolicElement, blk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add]
  rw [nonsing_inv_nonsing_inv _ hAH, Matrix.add_mul, Matrix.mul_assoc K, nonsing_inv_mul _ hAH, Matrix.mul_one]
  simp
theorem par_joined (A : GL (Fin 2) ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : Kᴴ + K = 0) (g : PositiveSimilitudeGroup)
    (hg : g.1.val = siegelParabolicElement A.val K) : Joined 1 g := by
  obtain ⟨M, hM, hd, h0, h1⟩ := gl_path A
  have hi : Continuous fun t => ((M t)ᴴ)⁻¹ := inv_cont hM.matrix_conjTranspose fun t => (isUnit_det_conjTranspose₂ (hd t)).ne_zero
  refine joinedSim 1 g (fun t => siegelParabolicElement (M t) (((t : ℝ) : ℂ) • K))
    (blk_cont hM (((by fun_prop : Continuous fun t : unitInterval => ((t : ℝ) : ℂ) • K)).matrix_mul hi)
      continuous_const hi) (fun _ => 1) (fun _ => one_pos) (fun t => par_sim _ _ (hd t) ?_) ?_ ?_
  · rw [conjTranspose_smul]; simp only [Complex.star_def, Complex.conj_ofReal]; rw [← smul_add, hK, smul_zero]
  · simp [siegelParabolicElement, h0]
  · simp [siegelParabolicElement, h1, hg]
end ScalarParabolicPaths
end MiddleDegreeVanishing
end
end
section
open Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace BlockDiagonalPaths
open MatrixMoebiusCocycle GeneralLinearPathConnected UnitaryTwoPathConnected ComplexSimilitudePaths
def c0 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := blk 1 (-1) 1 1
def sP : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := blk 1 0 0 (-1)
theorem cayleyMatrix_conjTranspose₂ : c0ᴴ = blk 1 1 (-1) 1 := by rw [c0, blockMatrix_conjTranspose₂]; simp
theorem two_blk : (2 : ℂ) • blk 1 0 0 1 = blk ((2 : ℂ) • 1) 0 0 ((2 : ℂ) • 1) := by
  rw [fromBlocks_smul]; simp
theorem cayleyMatrix_conjTranspose_mul_self₂ : c0ᴴ * c0 = (2 : ℂ) • 1 := by
  rw [cayleyMatrix_conjTranspose₂, c0, blk_mul, ← blk_one, two_blk]
  congr 1 <;> simp [two_smul]
theorem cayleyMatrix_mul_conjTranspose₂ : c0 * c0ᴴ = (2 : ℂ) • 1 := by
  rw [cayleyMatrix_conjTranspose₂, c0, blk_mul, ← blk_one, two_blk]
  congr 1 <;> simp [two_smul]
theorem cayleyMatrix_congr_splitForm : c0ᴴ * UniformisedCompactification.Sfm ℂ * c0 = (2 : ℂ) • sP := by
  rw [cayleyMatrix_conjTranspose₂, c0, splitForm_eq_blockMatrix, blk_mul, blk_mul, sP, fromBlocks_smul]
  congr 1 <;> simp [two_smul]
theorem cayleyMatrix_congr_signatureForm : c0 * sP * c0ᴴ = (2 : ℂ) • UniformisedCompactification.Sfm ℂ := by
  rw [cayleyMatrix_conjTranspose₂, c0, sP, splitForm_eq_blockMatrix, blk_mul, blk_mul, fromBlocks_smul]
  congr 1 <;> simp [two_smul]
def kdM (a d : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := (1 / 2 : ℂ) • (c0 * blk a 0 0 d * c0ᴴ)
theorem blockDiagonal_preserves_signatureForm (a d : Matrix (Fin 2) (Fin 2) ℂ) (ha : aᴴ * a = 1) (hd : dᴴ * d = 1) :
    (blk a 0 0 d)ᴴ * sP * blk a 0 0 d = sP := by
  rw [blockMatrix_conjTranspose₂, sP, blk_mul, blk_mul]
  simp [ha, hd]
theorem unitaryPairMatrix_isometry (a d : Matrix (Fin 2) (Fin 2) ℂ) (ha : aᴴ * a = 1) (hd : dᴴ * d = 1) :
    (kdM a d)ᴴ * UniformisedCompactification.Sfm ℂ * kdM a d = ((1 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ := by
  have hct : (kdM a d)ᴴ = (1 / 2 : ℂ) • (c0 * (blk a 0 0 d)ᴴ * c0ᴴ) := by
    rw [kdM, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp
  have e : (c0 * (blk a 0 0 d)ᴴ * c0ᴴ) * UniformisedCompactification.Sfm ℂ * (c0 * blk a 0 0 d * c0ᴴ) =
      c0 * (blk a 0 0 d)ᴴ * (c0ᴴ * UniformisedCompactification.Sfm ℂ * c0) * blk a 0 0 d * c0ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hct, kdM, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e, cayleyMatrix_congr_splitForm]
  have e2 : c0 * (blk a 0 0 d)ᴴ * ((2 : ℂ) • sP) * blk a 0 0 d * c0ᴴ =
      (2 : ℂ) • (c0 * ((blk a 0 0 d)ᴴ * sP * blk a 0 0 d) * c0ᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e2, blockDiagonal_preserves_signatureForm a d ha hd, cayleyMatrix_congr_signatureForm, smul_smul, smul_smul, smul_smul]
  norm_num
theorem unitaryPairMatrix_one : kdM 1 1 = 1 := by
  rw [kdM, blk_one, Matrix.mul_one, cayleyMatrix_mul_conjTranspose₂, smul_smul]; norm_num
theorem joined_one_unitaryPairMatrix (a d : Matrix (Fin 2) (Fin 2) ℂ) (ha : aᴴ * a = 1) (hd : dᴴ * d = 1) (g : PositiveSimilitudeGroup)
    (hg : g.1.val = kdM a d) : Joined 1 g := by
  obtain ⟨Ma, ca, ua, a0, a1⟩ := u2_path a ha
  obtain ⟨Md, cd, ud, d0, d1⟩ := u2_path d hd
  refine joinedSim 1 g (fun t => kdM (Ma t) (Md t)) ?_ (fun _ => 1) (fun _ => one_pos)
    (fun t => unitaryPairMatrix_isometry _ _ (ua t) (ud t)) (by simp [a0, d0, unitaryPairMatrix_one]) (by simp [a1, d1, hg])
  have hb : Continuous fun t => blk (Ma t) 0 0 (Md t) := blk_cont ca continuous_const continuous_const cd
  have hc : Continuous fun t => c0 * blk (Ma t) 0 0 (Md t) * c0ᴴ :=
    (continuous_const.matrix_mul hb).matrix_mul continuous_const
  exact hc.const_smul (1 / 2 : ℂ)
end BlockDiagonalPaths
end MiddleDegreeVanishing
end
end
section
open Matrix Topology
set_option linter.unusedSectionVars false
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace StabilizerBlockForm
open MatrixMoebiusCocycle GeneralLinearPathConnected UnitaryTwoPathConnected ComplexSimilitudePaths BlockDiagonalPaths
theorem smul_rows (N M : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) : s • stackedBlocks N M = stackedBlocks (s • N) (s • M) := by
  ext (i | i) j <;> simp
theorem blk_rows (a b c d X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    blk a b c d * stackedBlocks X Y = stackedBlocks (a * X + b * Y) (c * X + d * Y) := fromBlocks_mul_fromRows _ _ _ _ _ _
theorem c0_inv (k : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) :
    (1 / 2 : ℂ) • (c0 * ((1 / 2 : ℂ) • (c0ᴴ * k * c0)) * c0ᴴ) = k := by
  have e : c0 * (c0ᴴ * k * c0) * c0ᴴ = (c0 * c0ᴴ) * k * (c0 * c0ᴴ) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, e, cayleyMatrix_mul_conjTranspose₂, smul_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  norm_num
theorem cayleyConj_preserves_signatureForm (k : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hk : kᴴ * UniformisedCompactification.Sfm ℂ * k = ((1 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ) :
    ((1 / 2 : ℂ) • (c0ᴴ * k * c0))ᴴ * sP * ((1 / 2 : ℂ) • (c0ᴴ * k * c0)) = sP := by
  have hct : ((1 / 2 : ℂ) • (c0ᴴ * k * c0))ᴴ = (1 / 2 : ℂ) • (c0ᴴ * kᴴ * c0) := by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp
  have e : (c0ᴴ * kᴴ * c0) * sP * (c0ᴴ * k * c0) = c0ᴴ * kᴴ * (c0 * sP * c0ᴴ) * k * c0 := by
    simp only [Matrix.mul_assoc]
  have e2 : c0ᴴ * kᴴ * ((2 : ℂ) • UniformisedCompactification.Sfm ℂ) * k * c0 = (2 : ℂ) • (c0ᴴ * (kᴴ * UniformisedCompactification.Sfm ℂ * k) * c0) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hct, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, e, cayleyMatrix_congr_signatureForm, e2, hk]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [cayleyMatrix_congr_splitForm, smul_smul]
  norm_num
theorem stab_form (k : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hk : kᴴ * UniformisedCompactification.Sfm ℂ * k = ((1 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ)
    (hb : (automorphyFactor k (-1)).det ≠ 0) (hm : complexMoebiusMap k (-1) = -1) :
    ∃ a d : Matrix (Fin 2) (Fin 2) ℂ, aᴴ * a = 1 ∧ dᴴ * d = 1 ∧ k = kdM a d := by
  have hN : k.toBlocks₁₁ * (-1) + k.toBlocks₁₂ = -automorphyFactor k (-1) := by
    have e : (k.toBlocks₁₁ * (-1) + k.toBlocks₁₂) * (automorphyFactor k (-1))⁻¹ * automorphyFactor k (-1) = -1 * automorphyFactor k (-1) :=
      congrArg (· * automorphyFactor k (-1)) hm
    rwa [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hb), Matrix.mul_one, Matrix.neg_mul,
      Matrix.one_mul] at e
  set M := automorphyFactor k (-1) with hM
  set k' := (1 / 2 : ℂ) • (c0ᴴ * k * c0) with hk'
  have hr : k' * stackedBlocks 0 1 = stackedBlocks 0 M := by
    have e1 : c0 * stackedBlocks 0 1 = stackedBlocks (-1) 1 := by rw [c0, blk_rows]; simp
    have e2 : k * stackedBlocks (-1) 1 = stackedBlocks (-M) M := by rw [mul_rows, hN]
    have e3 : c0ᴴ * stackedBlocks (-M) M = stackedBlocks 0 ((2 : ℂ) • M) := by rw [cayleyMatrix_conjTranspose₂, blk_rows]; simp [two_smul]
    rw [hk', Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, e1, e2, e3, smul_rows]
    simp [smul_smul]
  rw [mul_rows] at hr
  obtain ⟨r1, r2⟩ := fromRows_inj hr
  have hb12 : k'.toBlocks₁₂ = 0 := by simpa using r1
  have hb22 : k'.toBlocks₂₂ = M := by simpa [automorphyFactor] using r2
  have hkb : k' = blk k'.toBlocks₁₁ 0 k'.toBlocks₂₁ M := by
    conv_lhs => rw [← fromBlocks_toBlocks k', hb12, hb22]
  have hS := cayleyConj_preserves_signatureForm k hk
  rw [← hk', hkb, blockMatrix_conjTranspose₂, sP, blk_mul, blk_mul] at hS
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
    Matrix.mul_neg, Matrix.neg_mul] at hS
  obtain ⟨s1, s2, s3, s4⟩ := fromBlocks_inj.1 hS
  have hd : Mᴴ * M = 1 := neg_injective s4
  have hd' : M * Mᴴ = 1 := mul_eq_one_comm.1 hd
  have hc : k'.toBlocks₂₁ = 0 := by
    have h3 := neg_eq_zero.1 s3
    calc k'.toBlocks₂₁ = (M * Mᴴ) * k'.toBlocks₂₁ := by rw [hd', Matrix.one_mul]
      _ = M * (Mᴴ * k'.toBlocks₂₁) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h3, Matrix.mul_zero]
  have ha : (k'.toBlocks₁₁)ᴴ * k'.toBlocks₁₁ = 1 := by rw [hc] at s1; simpa using s1
  have hk2 : k' = blk k'.toBlocks₁₁ 0 0 M := by
    calc k' = _ := hkb
      _ = _ := by rw [hc]
  refine ⟨_, M, ha, hd, ?_⟩
  rw [kdM, ← hk2]
  exact (c0_inv k).symm
theorem posDef_factor_mul_conjTranspose (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.PosDef) : ∃ A : GL (Fin 2) ℂ, A.val * A.valᴴ = P := by
  have hH := hP.1
  have spec : P = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
      diagonal (fun k => (hH.eigenvalues k : ℂ)) * star (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  set U := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  set s : Fin 2 → ℂ := fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)
  set B : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal s
  have e : diagonal s * (diagonal s)ᴴ = diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext k
    simp only [s, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_pos k).le]
  have hB : B * Bᴴ = P := by
    calc B * Bᴴ = U * (diagonal s * (diagonal s)ᴴ) * star U := by
          simp only [B, conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = P := by rw [e]; exact spec.symm
  have hd : B.det ≠ 0 := by
    intro h
    have e := congrArg Matrix.det hB
    rw [det_mul, h, zero_mul] at e
    exact hP.det_pos.ne e
  exact ⟨unitOfDetNeZero B hd, hB⟩
end StabilizerBlockForm
end MiddleDegreeVanishing
end
end
section
open Matrix Topology
set_option linter.unusedSectionVars false
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace SimilitudeGroupConnected
open MatrixMoebiusCocycle GeneralLinearPathConnected ComplexSimilitudePaths ScalarParabolicPaths BlockDiagonalPaths StabilizerBlockForm
theorem complexMoebiusMap_one₂ (z : Matrix (Fin 2) (Fin 2) ℂ) : complexMoebiusMap 1 z = z := by
  have h11 : toBlocks₁₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 1 := by ext i j; simp [toBlocks₁₁, one_apply]
  have h12 : toBlocks₁₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 0 := by ext i j; simp [toBlocks₁₂, one_apply]
  have h21 : toBlocks₂₁ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 0 := by ext i j; simp [toBlocks₂₁, one_apply]
  have h22 : toBlocks₂₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) = 1 := by ext i j; simp [toBlocks₂₂, one_apply]
  simp [complexMoebiusMap, h11, h12, h21, h22]
theorem neg_one_dom : (-((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ)).PosDef := by
  have e : -((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [two_smul]
  rw [e]
  exact Matrix.PosDef.one.smul two_pos
abbrev IsSplitFormIsometry₂ (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) : Prop := Mᴴ * UniformisedCompactification.Sfm ℂ * M = ((1 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ
theorem iso_mul {a b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (ha : IsSplitFormIsometry₂ a) (hb : IsSplitFormIsometry₂ b) : IsSplitFormIsometry₂ (a * b) := by
  show (a * b)ᴴ * UniformisedCompactification.Sfm ℂ * (a * b) = _
  rw [conjTranspose_mul, show bᴴ * aᴴ * UniformisedCompactification.Sfm ℂ * (a * b) = bᴴ * (aᴴ * UniformisedCompactification.Sfm ℂ * a) * b by
    simp only [Matrix.mul_assoc], ha]
  have hb' : bᴴ * UniformisedCompactification.Sfm ℂ * b = ((1 : ℝ) : ℂ) • UniformisedCompactification.Sfm ℂ := hb
  simp only [Complex.ofReal_one, one_smul] at hb' ⊢
  exact hb'
theorem iso_inv (p : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) (h : IsSplitFormIsometry₂ p.val) : IsSplitFormIsometry₂ (p⁻¹).val := by
  have h1 : (p⁻¹).valᴴ * p.valᴴ = 1 := by
    rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
  have h2 : p.val * (p⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : (p⁻¹).valᴴ * (p.valᴴ * UniformisedCompactification.Sfm ℂ * p.val) * (p⁻¹).val = UniformisedCompactification.Sfm ℂ := by
    calc _ = ((p⁻¹).valᴴ * p.valᴴ) * UniformisedCompactification.Sfm ℂ * (p.val * (p⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  rw [h] at e
  show (p⁻¹).valᴴ * UniformisedCompactification.Sfm ℂ * (p⁻¹).val = _
  simpa using e
theorem sc_mul (s : ℝ) (hs : 0 < s) : scU s hs * scU s⁻¹ (inv_pos.2 hs) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show scM s * scM s⁻¹ = 1
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [scM, scM, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ this, one_smul]
theorem scale_iso (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (c : ℝ) (hc : 0 < c)
    (hS : gᴴ * UniformisedCompactification.Sfm ℂ * g = (c : ℂ) • UniformisedCompactification.Sfm ℂ) : IsSplitFormIsometry₂ (scM (Real.sqrt c)⁻¹ * g) := by
  have hs : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hss : (Real.sqrt c : ℂ) * Real.sqrt c = c := by exact_mod_cast Real.mul_self_sqrt hc.le
  have e : scM (Real.sqrt c)⁻¹ * g = ((Real.sqrt c : ℂ))⁻¹ • g := by simp [scM]
  show (scM (Real.sqrt c)⁻¹ * g)ᴴ * UniformisedCompactification.Sfm ℂ * (scM (Real.sqrt c)⁻¹ * g) = _
  rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hS, smul_smul, smul_smul]
  congr 1
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one]
  field_simp
  rw [sq, hss]
theorem sim_joined (g : PositiveSimilitudeGroup) : Joined 1 g := by
  obtain ⟨c, hc, hS⟩ := g.2
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsi := inv_pos.2 hs
  set g₁ : PositiveSimilitudeGroup := scU (Real.sqrt c)⁻¹ hsi * g with hg₁
  have hG : IsSplitFormIsometry₂ g₁.1.val := scale_iso g.1.val c hc hS
  have hn := neg_one_dom
  obtain ⟨hb1, hz⟩ := neg_step g₁.1.val 1 one_pos hG (-1) hn
  set z := complexMoebiusMap g₁.1.val (-1) with hzdef
  obtain ⟨A, hA⟩ := posDef_factor_mul_conjTranspose ((1 / 2 : ℝ) • (-(z + zᴴ))) (hz.smul (by norm_num))
  have hAd : A.val.det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit)
  set K : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (z - zᴴ) with hKdef
  have hK : Kᴴ + K = 0 := by
    rw [hKdef, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp
    ring
  have hzK : -(A.val * A.valᴴ) + K = z := by
    rw [hA, hKdef]
    ext i j
    simp
    ring
  have hps : IsSplitFormIsometry₂ (siegelParabolicElement A.val K) := par_sim A.val K hAd hK
  set p : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ := unitOfDetNeZero (siegelParabolicElement A.val K) (det_ne_of_sim _ _ (by simp) hps) with hp
  have hpS : p ∈ PositiveSimilitudeGroup := ⟨1, one_pos, hps⟩
  have hpj : Joined (1 : PositiveSimilitudeGroup) ⟨p, hpS⟩ := par_joined A K hK _ rfl
  have hzp : complexMoebiusMap p.val (-1) = z := by
    rw [show p.val = siegelParabolicElement A.val K from rfl, complexMoebiusMap_siegelParabolicElement _ _ hAd, hzK]
  have hbp := (neg_step p.val 1 one_pos hps (-1) hn).1
  set k : PositiveSimilitudeGroup := (⟨p, hpS⟩ : PositiveSimilitudeGroup)⁻¹ * g₁ with hk
  have hkv : k.1.val = (p⁻¹).val * g₁.1.val := rfl
  have hkS : IsSplitFormIsometry₂ k.1.val := by rw [hkv]; exact iso_mul (iso_inv p hps) hG
  have hbk := (neg_step k.1.val 1 one_pos hkS (-1) hn).1
  have hmk : complexMoebiusMap k.1.val (-1) = -1 := by
    rw [hkv, complexMoebiusMap_mul₂ _ _ _ hb1, ← hzdef, ← hzp, ← complexMoebiusMap_mul₂ _ _ _ hbp, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, complexMoebiusMap_one₂]
  obtain ⟨a, d, ha, hd, hke⟩ := stab_form k.1.val hkS hbk hmk
  have hkj := joined_one_unitaryPairMatrix a d ha hd k hke
  have hg1 : (⟨p, hpS⟩ : PositiveSimilitudeGroup) * k = g₁ := by rw [hk, mul_inv_cancel_left]
  have hgg : g = scU (Real.sqrt c) hs * g₁ := by rw [hg₁, ← mul_assoc, sc_mul, one_mul]
  have hfin := (joined_one_scalarSimilitude₂ _ hs).mul (hpj.mul hkj)
  rw [hg1, ← hgg] at hfin
  simpa using hfin
end SimilitudeGroupConnected
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace NegativeFrameRationalAction
open MatrixMoebiusCocycle HermitianDomainMoebiusAction RationalStabilizerTriviality
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem neg_std (ζ : HermitianSymmetricDomain F) : UniformisedCompactification.IsNeg (UniformisedCompactification.standardFrame₂ ζ.1) := fun w => by
  show (-((stackedBlocks (ζ.1 w) 1)ᴴ * UniformisedCompactification.Sfm ℂ * stackedBlocks (ζ.1 w) 1)).PosDef
  rw [form_std, add_comm]; exact ζ.2 w
theorem frame_iff (γ : GUq F) (ζ ζ' : HermitianSymmetricDomain F) :
    (∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ UniformisedCompactification.standardFrame₂ ζ'.1 = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.1.val (UniformisedCompactification.standardFrame₂ ζ.1)) hh) ↔
      ζ'.1 = moebiusAction γ.1.val ζ.1 := by
  constructor
  · rintro ⟨hh, -, e⟩
    funext w
    exact ((rows_iff _ _ _ _ (bot_ne γ w _ (ζ.2 w))).1 (congrFun e w)).2
  · intro e
    refine ⟨fun w => (automorphyFactor (γ.1.val.map w.embedding) (ζ.1 w))⁻¹, ?_,
      funext fun w => (rows_iff _ _ _ _ (bot_ne γ w _ (ζ.2 w))).2 ⟨rfl, congrFun e w⟩⟩
    exact Finset.prod_ne_zero_iff.2 fun w _ =>
      (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (bot_ne γ w _ (ζ.2 w)))).ne_zero
theorem std_of_neg (Z : UniformisedCompactification.Frame₃ F) (hZ : UniformisedCompactification.IsNeg Z) :
    ∃ ζ : HermitianSymmetricDomain F, ∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧
      UniformisedCompactification.standardFrame₂ ζ.1 = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z) hh := by
  have hZw : ∀ w, Z w = stackedBlocks (Z w).toRows₁ (Z w).toRows₂ := fun w => (fromRows_toRows _).symm
  have hn : ∀ w, (Z w).toRows₂.det ≠ 0 ∧
      (-((Z w).toRows₁ * ((Z w).toRows₂)⁻¹ + ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹)ᴴ)).PosDef := fun w =>
    neg_rows _ _ (by rw [← form_rows, ← hZw]; exact hZ w)
  refine ⟨⟨fun w => (Z w).toRows₁ * ((Z w).toRows₂)⁻¹, fun w => (hn w).2⟩, fun w => ((Z w).toRows₂)⁻¹,
    Finset.prod_ne_zero_iff.2 fun w _ => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hn w).1)).ne_zero, ?_⟩
  funext w
  show stackedBlocks _ 1 = (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val.map w.embedding * Z w * _
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hZw w, rows_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hn w).1)]
def qUnit (c : ℚ) (hc : c ≠ 0) : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ where
  val := ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F), Subring.le_topologicalClosure _ ⟨c, by simp⟩⟩
  inv := ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F), Subring.le_topologicalClosure _ ⟨c⁻¹, by simp⟩⟩
  val_inv := Subtype.ext (by
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) = 1
    rw [← map_mul, ← Rat.cast_mul, mul_inv_cancel₀ hc, Rat.cast_one, map_one])
  inv_val := Subtype.ext (by
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) = 1
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc, Rat.cast_one, map_one])
theorem rat_mem (γ : GUq F) : rationalToAdelicGL₆ γ.1 ∈ GUa F := by
  refine ⟨qUnit (fac γ) (fac_pos γ).ne', ?_⟩
  have e : (rationalToAdelicGL₆ γ.1).val = γ.1.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  have s : (UnitaryLift.EvenFormMatrix 2 F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
  rw [e, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), ← s, ← Matrix.map_mul, ← Matrix.map_mul, fac_spec]
  ext a b; simp [qUnit]
def iota : GUq F →* GUa F where
  toFun γ := ⟨rationalToAdelicGL₆ γ.1, rat_mem γ⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) a.1 b.1)
def leftActionAdelicQuotient (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) : MulAction (GUq F) (GUa F ⧸ Kof c i) := MulAction.compHom _ iota
theorem smul_iff (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (γ : GUq F) (q q' : GUa F ⧸ Kof c i) :
    (leftActionAdelicQuotient c i).smul γ q = q' ↔ ∃ k ∈ Kof c i, q'.out.1 = rationalToAdelicGL₆ γ.1 * q.out.1 * k.1 := by
  conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  show ((iota γ * q.out : GUa F) : GUa F ⧸ Kof c i) = q'.out ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    show q'.out.1 = rationalToAdelicGL₆ γ.1 * q.out.1 * ((iota γ * q.out)⁻¹ * q'.out).1
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul]
    simp [iota, mul_assoc]
  · rintro ⟨k, hk, e⟩
    have e' : q'.out = iota γ * q.out * k := Subtype.ext e
    rw [e']; simpa [mul_assoc] using hk
end NegativeFrameRationalAction
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
def UniformisationLocalHomeomorph₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC), UnitaryLift.Unr F → ∀ u : HermitianSymmetricDomain F → GUa F → UniformisedCohomology.Pts S.f,
  (∀ ζ x, PtOf c i S (UniformisedCompactification.standardFrame₂ ζ.1) x (u ζ x).1) → ∀ x, IsLocalHomeomorph fun ζ => u ζ x
def OrU : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], ∃ (H : Type) (_ : Group H)
  (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : MulAction H (HermitianSymmetricDomain F)) (_ : ContinuousSMul H (HermitianSymmetricDomain F))
  (ρ : GUq F →* H), ∀ g, (∀ x : HermitianSymmetricDomain F, (ρ g • x).1 = moebiusAction g.1.val x.1) ∧ Joined 1 (ρ g)
namespace UniformizationMapSurjective
open MatrixMoebiusCocycle HermitianDomainMoebiusAction RationalStabilizerTriviality NegativeFrameRationalAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def uP (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (S : MiddleDegreeVanishing.SG.Sh i c.sC)
    (ζ : HermitianSymmetricDomain F) (q : GUa F ⧸ Kof c i) : UniformisedCohomology.Pts S.f :=
  ⟨(pt_ex us en lc c i S _ q.out (neg_std ζ)).choose, (pt_ex us en lc c i S _ q.out (neg_std ζ)).choose_spec.1⟩
variable {us : UniformisationSurjective₄} {en : MiddleDegreeVanishing.SG.Entry} {lc : MiddleDegreeVanishing.SG.LevelStructureCalculus} {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {S : MiddleDegreeVanishing.SG.Sh i c.sC}
theorem uP_spec (ζ : HermitianSymmetricDomain F) (q : GUa F ⧸ Kof c i) : PtOf c i S (UniformisedCompactification.standardFrame₂ ζ.1) q.out (uP us en lc c i S ζ q).1 :=
  (pt_ex us en lc c i S _ q.out (neg_std ζ)).choose_spec
theorem frame_one (Z : UniformisedCompactification.Frame₃ F) :
    ∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z) hh :=
  ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], by funext w; simp [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF]⟩
theorem uP_mk (ui : UnIff) (ζ : HermitianSymmetricDomain F) (x : GUa F) :
    PtOf c i S (UniformisedCompactification.standardFrame₂ ζ.1) x (uP us en lc c i S ζ (x : GUa F ⧸ Kof c i)).1 := by
  obtain ⟨y, hy⟩ := pt_ex us en lc c i S _ x (neg_std ζ)
  have hk : ((x : GUa F ⧸ Kof c i).out)⁻¹ * x ∈ Kof c i := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have e : (uP us en lc c i S ζ (x : GUa F ⧸ Kof c i)).1 = y :=
    (pt_eq_iff ui lc c i S (neg_std ζ) (neg_std ζ) (uP_spec _ _) hy).2
      ⟨1, (GUq F).one_mem, frame_one _, _, hk, by simp [rationalToAdelicGL₆]⟩
  rw [e]; exact hy
theorem fib (ui : UnIff) (ζ ζ' : HermitianSymmetricDomain F) (q q' : GUa F ⧸ Kof c i) :
    uP us en lc c i S ζ q = uP us en lc c i S ζ' q' ↔
      ∃ g : GUq F, moebiusMulActionDomain.smul g ζ = ζ' ∧ (leftActionAdelicQuotient c i).smul g q = q' := by
  have ex : ∀ a b : UniformisedCohomology.Pts S.f, a = b ↔ a.1 = b.1 := fun a b => Subtype.ext_iff
  rw [ex, pt_eq_iff ui lc c i S (neg_std ζ) (neg_std ζ') (uP_spec _ _) (uP_spec _ _)]
  constructor
  · rintro ⟨γ, hγ, hf, hk⟩
    exact ⟨⟨γ, hγ⟩, Subtype.ext ((frame_iff ⟨γ, hγ⟩ ζ ζ').1 hf).symm, (smul_iff c i _ q q').2 hk⟩
  · rintro ⟨g, e1, e2⟩
    exact ⟨g.1, g.2, (frame_iff g ζ ζ').2 (congrArg Subtype.val e1).symm, (smul_iff c i g q q').1 e2⟩
theorem fre (ui : UnIff) (hs : UniformisationSurjective₄) (rc : MiddleDegreeVanishing.SG.RelCalc) (g : GUq F) (ζ : HermitianSymmetricDomain F) (q : GUa F ⧸ Kof c i)
    (h1 : moebiusMulActionDomain.smul g ζ = ζ) (h2 : (leftActionAdelicQuotient c i).smul g q = q) : g = 1 := by
  obtain ⟨k, hk, e⟩ := (smul_iff c i g q q).1 h2
  exact Subtype.ext (fix_one ui hs rc c i (neg_std ζ) q.out g.2
    ((frame_iff g ζ ζ).2 (congrArg Subtype.val h1).symm) hk e)
theorem srj (ui : UnIff) (ue : UniformisationExists₃) (hF : UnitaryLift.Unr F) (y : UniformisedCohomology.Pts S.f) :
    ∃ ζ q, uP us en lc c i S ζ q = y := by
  have hy2 : y.1 ≫ S.c ≫ S.π = 𝟙 _ := y.2
  obtain ⟨o, ho⟩ := S.pt_surj (RingHom.id ℂ) (y.1 ≫ S.c) (by rw [Category.assoc, hy2]; exact (Spec.map_id _).symm)
  have hadm := (S.adm (RingHom.id ℂ) o Function.injective_id).1 ⟨y.1, ho.symm⟩
  obtain ⟨p, hp⟩ := ((lc _ c.D ℂ c.sC i (isUnit_discriminant₆ c)).1 o).1 (by simpa using hadm)
  obtain ⟨Z, x, hZ, hu⟩ := ue F c p hF
  obtain ⟨ζ, hh, hd, e⟩ := std_of_neg Z hZ
  refine ⟨ζ, x, Subtype.ext ?_⟩
  exact ((pt_eq_iff ui lc c i S hZ (neg_std ζ) ⟨y.2, p, o, hp, hu, ho.symm⟩ (uP_mk ui ζ x)).2
    ⟨1, (GUq F).one_mem, ⟨hh, hd, e⟩, 1, (Kof c i).one_mem, by simp [rationalToAdelicGL₆]⟩).symm
end UniformizationMapSurjective
theorem hermitianDomainQuotientInputs_of (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (rc : MiddleDegreeVanishing.SG.RelCalc)
    (lo : UniformisationLocalHomeomorph₂) (ori : OrU) : HermitianDomainQuotientInputs := by
  intro F _ _ _ c i S hF
  let A1 : MulAction (GUq F) (HermitianSymmetricDomain F) := HermitianDomainMoebiusAction.moebiusMulActionDomain
  let A2 : MulAction (GUq F) (GUa F ⧸ Kof c i) := NegativeFrameRationalAction.leftActionAdelicQuotient c i
  refine ⟨A1, A2, UniformizationMapSurjective.uP us en lc c i S, ⟨fun q => ?_, UniformizationMapSurjective.srj ui ue hF,
    fun ζ q ζ' q' => UniformizationMapSurjective.fib ui ζ ζ' q q', fun g ζ q => UniformizationMapSurjective.fre ui us rc g ζ q⟩, ?_, fun γ ζ => rfl,
    fun γ x => ⟨(NegativeFrameRationalAction.iota γ * x).2, rfl⟩, fun ζ x => UniformizationMapSurjective.uP_mk ui ζ x⟩
  · have := lo F c i S hF (fun ζ x => UniformizationMapSurjective.uP us en lc c i S ζ x) (fun ζ x => UniformizationMapSurjective.uP_mk ui ζ x) q.out
    simpa only [QuotientGroup.out_eq'] using this
  · obtain ⟨H, i1, i2, i3, i4, i5, ρ, hρ⟩ := ori F
    exact ⟨H, i1, i2, i3, i4, i5, ρ, fun g => ⟨fun x => Subtype.ext ((hρ g).1 x), (hρ g).2⟩⟩
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Topology
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace ComplexSimilitudes
open MatrixMoebiusCocycle HermitianDomainMoebiusAction GeneralLinearPathConnected ComplexSimilitudePaths SimilitudeGroupConnected
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev SimilitudeProductAtInfinity (F : Type) [Field F] [NumberField F] [IsCMField F] : Type := InfinitePlace F → PositiveSimilitudeGroup
theorem step (g : PositiveSimilitudeGroup) (z : Matrix (Fin 2) (Fin 2) ℂ) (hz : (-(z + zᴴ)).PosDef) :
    (automorphyFactor g.1.val z).det ≠ 0 ∧ (-(complexMoebiusMap g.1.val z + (complexMoebiusMap g.1.val z)ᴴ)).PosDef :=
  neg_step _ g.2.choose g.2.choose_spec.1 g.2.choose_spec.2 z hz
def productMoebiusAction₂ : MulAction (SimilitudeProductAtInfinity F) (HermitianSymmetricDomain F) where
  smul h ζ := ⟨fun w => complexMoebiusMap (h w).1.val (ζ.1 w), fun w => (step (h w) _ (ζ.2 w)).2⟩
  one_smul ζ := Subtype.ext (funext fun w => complexMoebiusMap_one₂ (ζ.1 w))
  mul_smul _ b ζ := Subtype.ext (funext fun w => complexMoebiusMap_mul₂ _ _ _ (step (b w) _ (ζ.2 w)).1)
theorem continuous_complexMoebiusMap₂ {X : Type} [TopologicalSpace X] {G : X → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ}
    {z : X → Matrix (Fin 2) (Fin 2) ℂ} (hG : Continuous G) (hz : Continuous z)
    (hd : ∀ x, (automorphyFactor (G x) (z x)).det ≠ 0) : Continuous fun x => complexMoebiusMap (G x) (z x) := by
  have h11 : Continuous fun x => (G x).toBlocks₁₁ := hG.matrix_submatrix _ _
  have h12 : Continuous fun x => (G x).toBlocks₁₂ := hG.matrix_submatrix _ _
  have h21 : Continuous fun x => (G x).toBlocks₂₁ := hG.matrix_submatrix _ _
  have h22 : Continuous fun x => (G x).toBlocks₂₂ := hG.matrix_submatrix _ _
  have hb : Continuous fun x => automorphyFactor (G x) (z x) := (h21.matrix_mul hz).add h22
  exact ((h11.matrix_mul hz).add h12).matrix_mul (inv_cont hb hd)
theorem cts : @ContinuousSMul (SimilitudeProductAtInfinity F) (HermitianSymmetricDomain F) productMoebiusAction₂.toSMul _ _ := by
  let _ := productMoebiusAction₂ (F := F)
  refine ⟨Continuous.subtype_mk (continuous_pi fun w => ?_) _⟩
  refine continuous_complexMoebiusMap₂ (G := fun p : SimilitudeProductAtInfinity F × HermitianSymmetricDomain F => (p.1 w).1.val) (z := fun p => p.2.1 w) ?_ ?_ fun p => ?_
  · exact Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst))
  · exact (continuous_apply w).comp (continuous_subtype_val.comp continuous_snd)
  · exact (step (p.1 w) _ (p.2.2 w)).1
def rho : GUq F →* SimilitudeProductAtInfinity F where
  toFun γ := fun w => ⟨Matrix.GeneralLinearGroup.map w.embedding γ.1,
    ⟨fac γ, by exact_mod_cast fac_pos γ, emb_sim γ w⟩⟩
  map_one' := funext fun w => Subtype.ext (map_one _)
  map_mul' a b := funext fun w => Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map w.embedding) a.1 b.1)
end ComplexSimilitudes
theorem orientU : OrU := fun F _ _ _ => ⟨ComplexSimilitudes.SimilitudeProductAtInfinity F, inferInstance, inferInstance, inferInstance, ComplexSimilitudes.productMoebiusAction₂,
  ComplexSimilitudes.cts, ComplexSimilitudes.rho, fun g => ⟨fun _ => rfl, ⟨Path.pi fun w => (SimilitudeGroupConnected.sim_joined (ComplexSimilitudes.rho g w)).somePath⟩⟩⟩
theorem vbU (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (rc : MiddleDegreeVanishing.SG.RelCalc)
    (lo : UniformisationLocalHomeomorph₂) : HermitianDomainQuotientInputs := hermitianDomainQuotientInputs_of ui us ue en lc rc lo orientU
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS)
open _root_.UnitaryShimuraModels.AbS
open MiddleDegreeVanishing
noncomputable section
namespace UniformisedCompactification
def PhiData : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (R : Type)
  [CommRing R] (s₀ : 𝓞 c.k →+* R) (ψ : R →+* ℂ) (S : MiddleDegreeVanishing.SG.Sh i s₀) (ω : UnitaryShimuraModels.Coc S.X) (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (a : ω.I)
  (y : Sp ℂ ⟶ S.X) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (ob : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ),
  ⊤ ≤ y ⁻¹ᵁ ω.U a → y ≫ S.f = specMapOfRingHom₂ ψ → MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p ob → IsUniformisedBy₄ c p Z x → y ≫ S.c = S.pt ψ ob →
  ∃ (χ : Γ(S.X, ω.U a) →+* ℂ) (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (e₁ : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
    (bs : Module.Basis (Fin c.D.g) ℂ e₁.V) (t : Hom p.X v.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : _)
    (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (d : p.X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
    (Dt : d.V ≃ₗ[ℂ] e₁.V),
    y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ∧ χ.comp (o.str a) = ψ ∧ (o.u a).IsNaiveObjectBaseChange₃ χ v g ∧ UnitaryShimuraModels.IsTangentBaseChange χ (o.d a) e₁ g (o.f a) bs ∧
    MiddleDegreeVanishing.SG.IsLevelImageBy i p v t ∧ UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ z, jR (fun w => FrameComplexStructure₄ Z w *ᵥ z w) = -(I • jR z)) ∧
    (∀ z, jR (archimedeanEmbeddingVector₂ z) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z) ∈ c.D.Λ) ∧ (∀ z ∈ Γ, ∃ z', jR (archimedeanEmbeddingVector₂ z') = z) ∧
    (∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z))).1 =
      (e.symm (jR (archimedeanEmbeddingVector₂ z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
    UnitaryShimuraModels.IsLieDifferentialOfUniformization d Γ e ℓ ∧ Lie.IsDifferentialOf d e₁ t (Dt : d.V →ₗ[ℂ] e₁.V)
end UniformisedCompactification
end
end
section
open NumberField Matrix CategoryTheory
open MiddleDegreeVanishing
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
def rationalPointsInAdelicGL : Subgroup (GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
  (GUq F).map (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
def levelToAdelicMatrix : i.K →* GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := (GUa F).subtype.comp (c.eG.toMonoidHom.comp i.K.subtype)
theorem eKh_apply (k : i.K) : levelToAdelicMatrix c i k = (c.eG k.1).1 := rfl
theorem eKh_mem (k : i.K) : ∃ k' ∈ Kof c i, k'.1 = levelToAdelicMatrix c i k := ⟨c.eG k.1, ⟨k.1, k.2, rfl⟩, rfl⟩
def conjugateLevelHom (x : GUa F) : i.K →* GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := (MulAut.conj x.1).toMonoidHom.comp (levelToAdelicMatrix c i)
theorem conjugateLevelHom_apply (x : GUa F) (k : i.K) : conjugateLevelHom c i x k = x.1 * levelToAdelicMatrix c i k * x.1⁻¹ := rfl
variable {c i} {J : Type} (xj : J → GUa F) {Δ : Type} [Group Δ] (π : i.K →* Δ)
def LevelRationalStabilizer (j : J) : Subgroup i.K := (rationalPointsInAdelicGL (F := F)).comap (conjugateLevelHom c i (xj j))
def DeckRationalStabilizer (j : J) : Subgroup Δ := (LevelRationalStabilizer xj j).map π
abbrev ComponentIndex₂ : Type := Σ j : J, Quotient (QuotientGroup.rightRel (DeckRationalStabilizer xj π j))
instance [Finite J] [Finite Δ] : Finite (ComponentIndex₂ xj π) := inferInstance
variable {π}
def kapRep (hπ : Function.Surjective π) (m : ComponentIndex₂ xj π) : i.K :=
  if m.2 = Quotient.mk _ 1 then 1 else Function.surjInv hπ m.2.out
theorem kap_spec (hπ : Function.Surjective π) (m : ComponentIndex₂ xj π) : Quotient.mk _ (π (kapRep xj hπ m)) = m.2 := by
  unfold kapRep
  split_ifs with h
  · rw [map_one, h]
  · rw [Function.surjInv_eq hπ]; exact Quotient.out_eq _
theorem kap_one (hπ : Function.Surjective π) (j : J) : kapRep xj hπ ⟨j, Quotient.mk _ 1⟩ = 1 := by
  simp [kapRep]
def xRep (hπ : Function.Surjective π) (m : ComponentIndex₂ xj π) : GUa F := xj m.1 * c.eG (kapRep xj hπ m).1
theorem componentRepresentative_val (hπ : Function.Surjective π) (m : ComponentIndex₂ xj π) : (xRep xj hπ m).1 = (xj m.1).1 * levelToAdelicMatrix c i (kapRep xj hπ m) := rfl
theorem xRep_mk_one₂ (hπ : Function.Surjective π) (j : J) : xRep xj hπ ⟨j, Quotient.mk _ 1⟩ = xj j := by
  simp [xRep, kap_one]
theorem mem_levelRationalStabilizer₂ {j : J} {k : i.K} : k ∈ LevelRationalStabilizer xj j ↔ ∃ γ ∈ GUq F, rationalToAdelicGL₆ γ = (xj j).1 * levelToAdelicMatrix c i k * (xj j).1⁻¹ := by
  simp only [LevelRationalStabilizer, Subgroup.mem_comap, rationalPointsInAdelicGL, Subgroup.mem_map, conjugateLevelHom_apply]
theorem quotEq {j : J} {d d' : Δ} : (Quotient.mk (QuotientGroup.rightRel (DeckRationalStabilizer xj π j)) d = Quotient.mk _ d') ↔
    d' * d⁻¹ ∈ DeckRationalStabilizer xj π j := by
  rw [Quotient.eq]; exact QuotientGroup.rightRel_apply
end UniformisedCompactification.UniformizationStabilizerGroups

namespace UniformisedCompactification.UniformizationStabilizerGroups
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i i' : MiddleDegreeVanishing.SG.Lev c.D}
  {J : Type} {xj : J → GUa F} {Δ : Type} [Group Δ] {π : i.K →* Δ}
theorem exists_mem_levelSubgroup_iff_levelToAdelicMatrix {g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} : (∃ k ∈ Kof c i, k.1 = g) ↔ ∃ k : i.K, levelToAdelicMatrix c i k = g := by
  constructor
  · rintro ⟨k, ⟨k0, hk0, rfl⟩, rfl⟩; exact ⟨⟨k0, hk0⟩, rfl⟩
  · rintro ⟨k, rfl⟩; exact eKh_mem c i k
theorem reps (hR : IsReps c i xj) (hπ : Function.Surjective π) (hker : ∀ x, π x = 1 ↔ x.1 ∈ i'.K)
    (hKK : i'.K ≤ i.K) : IsReps c i' (xRep xj hπ) := by
  constructor
  · intro g
    obtain ⟨j, γ, hγ, k, hk, hg⟩ := hR.1 g
    obtain ⟨k0, hk0⟩ := exists_mem_levelSubgroup_iff_levelToAdelicMatrix.1 ⟨k, hk, rfl⟩
    rw [← hk0] at hg
    set m : ComponentIndex₂ xj π := ⟨j, Quotient.mk _ (π k0)⟩
    have hm := kap_spec xj hπ m
    set κ := kapRep xj hπ m
    obtain ⟨h1, hh1, he⟩ := (quotEq xj).1 hm
    obtain ⟨γ1, hγ1, e1⟩ := (mem_levelRationalStabilizer₂ xj).1 hh1
    set t := κ⁻¹ * h1⁻¹ * k0
    have ht : π t = 1 := by simp [t, he]
    refine ⟨m, γ * γ1, (GUq F).mul_mem hγ hγ1, c.eG t.1, ⟨t.1, (hker t).1 ht, rfl⟩, ?_⟩
    have hk0 : k0 = h1 * κ * t := by simp only [t]; group
    rw [hg, componentRepresentative_val, show (c.eG t.1).1 = levelToAdelicMatrix c i t from rfl, show rationalToAdelicGL₆ (γ * γ1) = rationalToAdelicGL₆ γ * rationalToAdelicGL₆ γ1 from map_mul _ _ _,
      e1, hk0, map_mul, map_mul]
    simp only [m]; group
    rfl
  · intro m1 m2 γ hγ k hk he
    obtain ⟨k1, hk1, hk1e⟩ := hk
    set k0 : i.K := ⟨k1, hKK hk1⟩
    have hk0' : k0.1 ∈ i'.K := hk1
    have hk0 : levelToAdelicMatrix c i k0 = k.1 := by rw [← hk1e]; rfl
    rw [componentRepresentative_val, componentRepresentative_val, ← hk0] at he
    set κ1 := kapRep xj hπ m1
    set κ2 := kapRep xj hπ m2
    have hj : m1.1 = m2.1 := by
      obtain ⟨kk, hkk, hkke⟩ := eKh_mem c i (κ2 * k0 * κ1⁻¹)
      refine hR.2 m1.1 m2.1 γ hγ kk hkk ?_
      rw [hkke, map_mul, map_mul, map_inv, ← mul_assoc, eq_mul_inv_iff_mul_eq, he]
      simp only [mul_assoc]
    obtain ⟨j1, q1⟩ := m1
    obtain ⟨j2, q2⟩ := m2
    dsimp only at hj
    subst hj
    have h2 := kap_spec xj hπ ⟨j1, q1⟩
    have h3 := kap_spec xj hπ ⟨j1, q2⟩
    have hmem : κ1 * k0⁻¹ * κ2⁻¹ ∈ LevelRationalStabilizer xj j1 := by
      refine (mem_levelRationalStabilizer₂ xj).2 ⟨γ, hγ, ?_⟩
      rw [map_mul, map_mul, map_inv, map_inv]
      have : rationalToAdelicGL₆ γ = (xj j1).1 * levelToAdelicMatrix c i κ1 * (levelToAdelicMatrix c i κ2 * levelToAdelicMatrix c i k0)⁻¹ * (xj j1).1⁻¹ := by
        rw [he]; group
      rw [this]; group
    have hpk : π k0 = 1 := (hker k0).2 hk0'
    have : π κ1 * (π κ2)⁻¹ ∈ DeckRationalStabilizer xj π j1 := ⟨_, hmem, by simp [hpk]⟩
    have e := (quotEq xj).2 this
    simp only at h2 h3
    rw [h2, h3] at e
    rw [e]
end UniformisedCompactification.UniformizationStabilizerGroups
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open MiddleDegreeVanishing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i i' : MiddleDegreeVanishing.SG.Lev c.D}
  {R : Type} [CommRing R] [Algebra R ℂ] {s₀ : 𝓞 c.k →+* R}
theorem decomp {J : Type} (xj : J → GUa F) {Δ : Type} [Group Δ] {π : i.K →* Δ} (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 1 ↔ x.1 ∈ i'.K) (j : J) (k0 : i.K) : ∃ m : ComponentIndex₂ xj π, m.1 = j ∧ ∃ h1 ∈ LevelRationalStabilizer xj j,
    ∃ t : i.K, t.1 ∈ i'.K ∧ k0 = h1 * kapRep xj hπ m * t := by
  set m : ComponentIndex₂ xj π := ⟨j, Quotient.mk _ (π k0)⟩
  obtain ⟨h1, hh1, he⟩ := (quotEq xj).1 (kap_spec xj hπ m)
  refine ⟨m, rfl, h1, hh1, (kapRep xj hπ m)⁻¹ * h1⁻¹ * k0, (hker _).1 ?_, by group⟩
  simp [he]
theorem uni_mem {a : GL (UnitaryLift.EvenUnitaryIndex 2) F} (ha : UniformisedCompactification.IsUni a) : a ∈ GUq F :=
  ⟨1, one_pos, by rw [Rat.cast_one, one_smul]; exact ha⟩
theorem isUnit_discriminant_of_algebraMap_comp_eq (hsC : (algebraMap R ℂ).comp s₀ = c.sC) (hok : i.Ok s₀) : IsUnit (c.sC c.D.dis) := by
  rw [← hsC]; exact hok.2.2.map (algebraMap R ℂ)
theorem same_pt (ui : UnIff) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hsC : (algebraMap R ℂ).comp s₀ = c.sC) (hok : i.Ok s₀)
    {S : MiddleDegreeVanishing.SG.Sh i s₀} {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {y y' : Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z)
    (hZ' : UniformisedCompactification.IsNeg Z') (hy : IsUniformisedPointOver c S (algebraMap R ℂ) Z x y) (hy' : IsUniformisedPointOver c S (algebraMap R ℂ) Z' x' y')
    (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (hγ : γ ∈ GUq F) (h : UniformisedCompactification.PlacewiseMatrixTwo F) (hh : UniformisedCompactification.detProd h ≠ 0)
    (hZZ : Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) (k : i.K) (hx : x'.1 = rationalToAdelicGL₆ γ * x.1 * levelToAdelicMatrix c i k) : y = y' := by
  obtain ⟨-, p, o, hl, hu, hc⟩ := hy
  obtain ⟨-, p', o', hl', hu', hc'⟩ := hy'
  have hr : MiddleDegreeVanishing.SG.Rel k.1 p p' := (ui F c p p' Z Z' x x' k.1 hZ hZ' hu hu').2 ⟨γ, hγ, ⟨h, hh, hZZ⟩, hx⟩
  have hi : o.Iso o' := ((lc c.k c.D ℂ c.sC i (isUnit_discriminant_of_algebraMap_comp_eq hsC hok)).2.2 p p' o o' hl hl').2 ⟨k.1, k.2, hr⟩
  have e : y ≫ S.c = y' ≫ S.c := by rw [hc, hc', (S.pt_iff _ o o').2 hi]
  have := S.cl
  exact (cancel_mono S.c).1 e
theorem img_pt (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (hsC : (algebraMap R ℂ).comp s₀ = c.sC)
    (hψ : Function.Injective (algebraMap R ℂ))
    {S : MiddleDegreeVanishing.SG.Sh i s₀} {S' : MiddleDegreeVanishing.SG.Sh i' s₀} {f : S'.X ⟶ S.X} {δ : c.D.G} (hf : MiddleDegreeVanishing.SG.HeckePointDescription S S' δ f)
    {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} {y : Sp ℂ ⟶ S'.X} (hZ : UniformisedCompactification.IsNeg Z) (hy : IsUniformisedPointOver c S' (algebraMap R ℂ) Z x y) :
    IsUniformisedPointOver c S (algebraMap R ℂ) Z (x * c.eG δ) (y ≫ f) := by
  obtain ⟨hy0, p, o, hl, hu, hc⟩ := hy
  obtain ⟨p', hu'⟩ := us F c Z (x * c.eG δ) hZ
  obtain ⟨o', hl'⟩ := en _ c.D ℂ c.sC i p'
  have H := hf.2 ℂ (algebraMap R ℂ)
  rw [hsC] at H
  have e := H p p' o o' y hψ (RelOfUniformization.rel_of_uniformised_translate ui c δ hZ hu hu') hl hl' hc
  refine ⟨?_, p', o', hl', hu', by rw [Category.assoc]; exact e⟩
  rw [Category.assoc, hf.1, hy0]
end UniformisedCompactification.UniformizationStabilizerGroups
end
end
