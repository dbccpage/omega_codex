import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.FiniteExtensionForm

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor IsPrincipalDivisorOf IsArtinSchreierCurve)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F F' E : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] [AddCommGroup E] [Module ℚ_[l] E] (b : ConstantFieldWithResidueMap l Ω κ)
def AutLiesOver (s : ConstantPreservingAut₃ Ω F) (σ : Au l) : Prop := ∃ g, OnK s g ∧ ∀ c, b.j (g c) = σ (b.j c)
abbrev ms (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F) := mq T (Pic.push s)
def IsTailOverDisc (z : ConstantPreservingAut₃ Ω F) (x w : F) : Prop := Transcendental Ω x ∧ z.σ x = x ∧ (∃ c, ‖b.j c‖ < 1 ∧ z.σ w = 1 + w + c • w) ∧ (∃ U, LiesOverGaussPoint₂ b x U ∧ w ∈ U) ∧ ∀ U, LiesOverGaussPoint₂ b x U → w ∈ U → U.valuation (w ^ l - w - x ^ 2) < 1
variable (C : Cy l (Au l) E) (τ : Au l → ConstantPreservingAut₃ Ω F) {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)) (t : F)
def IsStableMapLattice : Prop := IndependenceExtendsToPadics L ∧ (∀ j ∈ L, ∀ i, C.q i ∘ₗ j ∈ L) ∧ (∀ σ ∈ C.H, ∃ g : End ℚ_[l] U, (∀ v, (g v).1 = ms T (τ σ) v) ∧ ∀ j ∈ L, j ∘ₗ g = C.t σ ∘ₗ j) ∧
  ∀ σ ∈ C.I, ∀ s, AutLiesOver b s σ → s.σ t = t → ∃ g : End ℚ_[l] U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ L, C.t σ⁻¹ ∘ₗ j ∘ₗ g ∈ L
def DetectsFullImages : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℚ_[l] M] [FiniteDimensional ℚ_[l] M] (g : Au l → End ℚ_[l] M) (ψ : M →ₗ[ℚ_[l]] Fin T.w → ℚ_[l]), C.AttainsHomBound g → (∀ σ ∈ C.H, ψ ∘ₗ g σ = ms T (τ σ) ∘ₗ ψ) →
  ∀ x, ∃ h : ψ x ∈ U, (∀ j ∈ L, j ⟨_, h⟩ = 0) → ψ x = 0
def IsCorrespondenceStable (a : Pic Ω F →+ Pic Ω F) : Prop := ∀ g : End ℚ_[l] U, (∀ v, (g v).1 = mq T a v) → ∀ j ∈ L, j ∘ₗ g ∈ L
def HasTailMap₂ (z : ConstantPreservingAut₃ Ω F) (x w : F) : Prop := ∃ j ∈ L, j ≠ 0 ∧ (∀ v : U, ms T z v = v → j v = 0) ∧ ∀ σ ∈ C.I, ∀ s, AutLiesOver b s σ → s.σ t = t → s.σ x = x → s.σ w = w → ∀ v v' : U, v'.1 = ms T s v → j v' = C.t σ (j v)
variable (τ' : Au l → ConstantPreservingAut₃ Ω F') {T' : PicardTorsionBasis l Ω F'} {U' : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])} (L' : Submodule (RationalSubfieldOfPadics l) (U' →ₗ[ℚ_[l]] E))
def LatticeMapsAreCorrespondences (k : FinitePadicSubfield l) (z : ConstantPreservingAut₃ Ω F) : Prop := ∀ (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (h : V ≤ U) (g : Au l → End ℚ_[l] V) (n : ℕ) (ψ : V →ₗ[ℚ_[l]] U'), V = (ms T z - 1).range → finrank ℚ_[l] V = 2 * n →
  (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ∀ v, (g σ v).1 = ms T (τ σ) v ∧ (ψ (g σ v)).1 = ms T' (τ' σ) (ψ v)) → (∃ j : Fin (4 * n) → L, LinearIndependent ℚ_[l] fun i => (j i).1 ∘ₗ Submodule.inclusion h) →
  (∀ j' ∈ L', ∃ j ∈ L, j' ∘ₗ ψ = j ∘ₗ Submodule.inclusion h) → ∃ φ, ∃ N ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v v' : V, v'.1 = (ms T z - 1) v → φ (T.b v) = T'.b (N • (ψ v').1)
def IsCommutingOrderPrimeAut (k : FinitePadicSubfield l) (z : ConstantPreservingAut₃ Ω F) : Prop := OnK z 1 ∧ z.σ ^ l = 1 ∧ z.σ t = t ∧ ∀ σ, IsIsometryFixingField k σ → (τ σ).σ * z.σ = z.σ * (τ σ).σ
variable (a : κ) (ε : ℤˣ)
structure Lw (k : FinitePadicSubfield l) where
  ρ : ℝ
  f : ℕ
  R : Type
  nR : NormedCommRing R
  P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R
  E : El P b a ε
  B : Type
  nB : NormedField B
  aB : Algebra κ B
  Y : TiltedEllipticCover E B
attribute [instance] Lw.nR Lw.nB Lw.aB
variable {b a ε} {k : FinitePadicSubfield l} (Λ : Lw b a ε k) (M : GaussModel b F) (T)
structure Lc where
  r : ℕ
  S : Sv Λ.P r
  X : ModelInDiscsAtInfinity M τ S.C
  U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])
  ι : U →ₗ[ℚ_[l]] S.Z
  ok : (∀ v, v ∈ U ↔ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) ∧ CoverInclusionCondition X T ι ∧ M.ActsWithinComponentClasses k τ ∧ ∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N
variable {τ Λ M T} in
def Lc.lat (c : Lc τ T Λ M) : Submodule (RationalSubfieldOfPadics l) (c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z) := Submodule.span _ (MapSubgroupAlongEmbedding c.X Λ.E c.ι)
def Lw.IsCompatibleCyclotomicDatum (k₀ : FinitePadicSubfield l) (C : Cy l (Au l) Λ.E.toSv.Z) : Prop := FieldPairCondition k₀ k ∧ C.q = Λ.Y.I ∧ ∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ) ∧ (σ ∈ C.H → C.t σ = Λ.E.V.g σ) ∧
  (σ ∈ C.I → Λ.E.C.LiftsCoefficientMap Λ.E.C σ Λ.ρ (C.t σ).toAddMonoidHom)
variable (a) in
def IsGoodChart : Prop := (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) ∧ ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → M.ActsWithinComponentClasses k' τ ∧ ∃ n u u' N, IsRationalDualBasisFamily (n := n) M k' τ a u u' N
def IsRationalCorrespondence₂ (A : End ℚ_[l] (Fin T.w → ℚ_[l])) : Prop := ∃ a, ∃ N ≠ (0 : ℤ), Cor a ∧ mq T a = N • A
end
def ForAllCurveActions (T : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F], ConstantFieldWithResidueMap l Ω κ → κ → ℤˣ → FinitePadicSubfield l → (Au l → ConstantPreservingAut₃ Ω F) → PicardTorsionBasis l Ω F → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) a ε k τ T₀, l ≠ 2 → IsSupersingularParameter l ε a → Ac b.j k τ → T l Ω κ F b a ε k τ T₀
def Q0 : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b a ε _ τ T => ∀ (t x : F) (n : ℕ) (a' : Fin n → _), Transcendental Ω t → Transcendental Ω x → (∀ i, Cor (a' i)) → ∀ k₀ : FinitePadicSubfield l, ∃ M : GaussModel b F,
  M.t ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k₀.1})) ∧ (∀ U, LiesOverGaussPoint₂ b x U → U ∈ Set.range M.V) ∧ IsGoodChart τ a M ∧ ∃ k₂ : FinitePadicSubfield l, ∀ k : FinitePadicSubfield l, k₂.1 ≤ k.1 → ∀ (Λ : Lw b a ε k) (c : Lc τ T Λ M) i, IsCorrespondenceStable c.lat (a' i)
def Q1 : Prop := ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => (∀ k₀ k₁ : FinitePadicSubfield l, ∃ k : FinitePadicSubfield l, FieldPairCondition k₀ k ∧ k₁.1 ≤ k.1 ∧ Nonempty (Lw b a ε k)) ∧
  ∀ M : GaussModel b F, IsGoodChart τ a M → ∃ k₂ : FinitePadicSubfield l, ∀ k : FinitePadicSubfield l, k₂.1 ≤ k.1 → ∀ Λ : Lw b a ε k, Nonempty (Lc τ T Λ M)
def Q2 : Prop := ForAllCurveActions fun l _ _ _ _ _ _ _ _ b a ε _ _ _ => ∀ (k₀ k : FinitePadicSubfield l) (Λ : Lw b a ε k), FieldPairCondition k₀ k → ∃ C, Λ.IsCompatibleCyclotomicDatum k₀ C
def Q3 : Prop := ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k₀ k : FinitePadicSubfield l) (Λ : Lw b a ε k) C (M : GaussModel b F) (c : Lc τ T Λ M), Λ.IsCompatibleCyclotomicDatum k₀ C → IsStableMapLattice b C τ c.lat M.t
def Q4 : Prop := ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k₀ k : FinitePadicSubfield l) (Λ : Lw b a ε k) C (M : GaussModel b F) (c : Lc τ T Λ M), Λ.IsCompatibleCyclotomicDatum k₀ C → DetectsFullImages C τ c.lat ∧
  ∀ (W : Type) [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] g (ψ : W →ₗ[ℚ_[l]] c.S.Z), C.AttainsHomBound g → (∀ σ ∈ C.H, ψ ∘ₗ g σ = c.S.V.g σ ∘ₗ ψ) → ∀ x, c.S.V.π (ψ x) = ((ε : ℤ) * l) ^ Λ.f • ψ x
def ZeroMapOnlyConstants : Prop := ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (M : GaussModel b F) (c : Lc τ T Λ M) (u : ∀ i, PtL a (M.Fb i)) (J : Fin M.n → CoverHom Λ.E c.S), (∀ i, IsInducedByPoint c.X Λ.E i (u i) (J i)) → (∑ i, J i) ∘ₗ c.ι = 0 → ∀ i, ¬ IsNonconstantPoint a (u i)
def ArtinSchreierMapConstantTrace : Prop := ∀ (l : ℕ) (κ F : Type) [Field κ] [Field F] [Algebra κ F] (a : κ) ε (x w : F), IsSupersingularParameter l ε a → PadicSections.V.IsAlgebraicOverFiniteField κ → IsArtinSchreierCurve (k := κ) l x w → ∃ (s : F →ₐ[κ] F) (u : PtL a F), s x = x ∧ s w = w + 1 ∧ IsNonconstantPoint a u ∧
  ¬ IsNonconstantPoint a (∑ i ∈ Finset.range l, H.mp a (s ^ i) u)
def Q5 : Prop := ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k₀ k : FinitePadicSubfield l) (Λ : Lw b a ε k) C (M : GaussModel b F) (c : Lc τ T Λ M) z x w, Λ.IsCompatibleCyclotomicDatum k₀ C → IsCommutingOrderPrimeAut τ M.t k z → IsTailOverDisc b z x w → (∀ U, LiesOverGaussPoint₂ b x U → U ∈ Set.range M.V) → HasTailMap₂ b C c.lat M.t z x w
def Q6 : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b a ε _ τ T => ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (M : GaussModel b F) (M' : GaussModel b F') (c : Lc τ T Λ M) (c' : Lc τ' T' Λ M') z,
  IsCommutingOrderPrimeAut τ M.t k z → LatticeMapsAreCorrespondences τ c.lat τ' c'.lat k z
def CurveActionAssembly : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b _ _ k₁ τ T => ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (k₀ : FinitePadicSubfield l) (t x w : F) z (t' : F') (n : ℕ) (a' : Fin n → _), Ac b.j k₁ τ' → Transcendental Ω t → Transcendental Ω t' →
  IsCommutingOrderPrimeAut τ t k₁ z → IsTailOverDisc b z x w → (∀ i, Cor (a' i)) → ∃ (k : FinitePadicSubfield l) (E : Type) (_ : AddCommGroup E) (_ : Module ℚ_[l] E) (C : Cy l (Au l) E) (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E))
    (U' : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])) (L' : Submodule (RationalSubfieldOfPadics l) (U' →ₗ[ℚ_[l]] E)), k₁.1 ≤ k.1 ∧ (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) ∧ IsStableMapLattice b C τ L t ∧ HasTailMap₂ b C L t z x w ∧
    IsStableMapLattice b C τ' L' t' ∧ DetectsFullImages C τ' L' ∧ (∀ i, IsCorrespondenceStable L' (a' i)) ∧ LatticeMapsAreCorrespondences τ L τ' L' k z
def CurveActionMainStatement : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b _ _ k₁ τ T => ∀ (G : Type) [Group G] (π : G →* Au l) (s : G → ConstantPreservingAut₃ Ω F) (k₀ : FinitePadicSubfield l) (d : G) (m N : ℕ) (t x w : F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (g : G →* End ℚ_[l] V)
    (I : Set G), I = {γ | PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π γ)} → Transcendental Ω t → (∀ γ, AutLiesOver b (s γ) (π γ) ∧ (s γ).σ t = t ∧ (∀ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ) ∧ Commute (s γ).σ (s d).σ ∧ ∀ v, (g γ v).1 = ms T (s γ) v) →
  π d = 1 → (s d).σ ^ l ^ (m + 1) = 1 → (∀ σ, IsIsometryFixingField k₁ σ → ∃ γ, π γ = σ ∧ s γ = τ σ) → V = (ms T (s (d ^ l ^ m)) - 1).range → finrank ℚ_[l] V ≤ N * (l ^ m * (l - 1)) → IsTailOverDisc b (s (d ^ l ^ m)) x w →
  (∃ γ : Fin N → I, ∀ i j, i ≠ j → ∃ σ ∈ I, ∃ a : Fin N → ℕ, ¬ a i ≡ a j [MOD l ^ (m + 1)] ∧ ∀ e δ, δ = d ^ a e * (γ e * σ ^ N * (γ e).1⁻¹) → (s δ).σ x = x ∧ (s δ).σ w = w) →
  finrank ℚ_[l] V = N * (l ^ m * (l - 1)) ∧ (∀ W : Submodule ℚ_[l] V, (∀ γ, ∀ v ∈ W, g γ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
  (∀ A : Subalgebra ℚ_[l] (End ℚ_[l] V), IsField A → g d ∈ A → (∀ f ∈ A, ∀ γ, g γ * f * g γ⁻¹ ∈ A ∧ (IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → Commute f (g γ))) → A ≤ Algebra.adjoin ℚ_[l] {g d}) ∧
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (t' : F') (r : ℕ) (Ψ : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] Fin r → Fin T'.w → ℚ_[l])), Ac b.j k₁ τ' → Transcendental Ω t' → Ψ ≠ ⊥ →
    (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i)) →
    (∀ γ ∈ I, ∃ (s' : ConstantPreservingAut₃ Ω F') (A : Fin r → Fin r → End ℚ_[l] (Fin T'.w → ℚ_[l])), AutLiesOver b s' (π γ) ∧ s'.σ t' = t' ∧ (∀ i j, IsRationalCorrespondence₂ T' (A i j)) ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ j, ms T' s' (A i j (ψ v j))) ∧
      ∀ y j, (fun i => ms T' s' (A i j y)) ∈ ⨆ ψ ∈ Ψ, ψ.range) → ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ i, ∃ φ, ∃ n ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (n • ψ v i)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (ξ : ℕ → Qb p) {C : IntermediateField (Qb p) F} (T : PicardTorsionBasis p (Qb p) C) (e : (Fin T.w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C)
def IsKummerMap₂ : Prop := (∀ n, IsPrimitiveRoot (ξ n) (p ^ n) ∧ ξ (n + 1) ^ p = ξ n) ∧ ∀ v (n : ℕ) (D : HDiv (Qb p) C) (f : C) (y : F), T.b v = QuotientAddGroup.mk D → IsPrincipalDivisorOf f (p ^ n • D) → y ^ p ^ n = f →
  ∀ u, ∃ a : ℕ, ‖(e v).1 u - a / p ^ n‖ ≤ 1 ∧ u.1 y = ξ n ^ a • y
end
def CurveKummerClassStatement : Prop := ForAllCurveSubfields fun p _ _ _ _ C => IsFunField (Qb p) C ∧ ∀ ξ : ℕ → Qb p, (∀ n, IsPrimitiveRoot (ξ n) (p ^ n) ∧ ξ (n + 1) ^ p = ξ n) → ∀ T : PicardTorsionBasis p (Qb p) C, ∃ e, IsKummerMap₂ ξ T e
def KummerMapNaturality : Prop := ForAllCurveSubfields fun p _ F _ _ C => ∀ ξ (T : PicardTorsionBasis p (Qb p) C) e (a : ConstantPreservingAutomorphisms (Qb p) F) (s : ConstantPreservingAut₃ (Qb p) C), IsKummerMap₂ ξ T e → (∀ z : C, a.1.1 z = s.σ z) → ∀ v,
  CarriesFunctionTo a.1.1 (((cyclotomicCharacter (Qb p) p a.1.2 : ℤ_[p]ˣ) : ℤ_[p]) • (e v).1) (e (ms T s v)).1
def AutomorphismSumsCorrespondences : Prop := ForAllCurveSubfields fun p _ _ _ _ C => ∀ ξ (T : PicardTorsionBasis p (Qb p) C) e, IsKummerMap₂ ξ T e → ∀ A ∈ RationalSpanOfAutomorphismsOver p id, ∀ B : End ℚ_[p] (Fin T.w → ℚ_[p]), (∀ v x, Gof (e v).1 x → Gof (e (B v)).1 (A x)) → IsRationalCorrespondence₂ T B
def ConstantsAndNormalCovering : Prop := ForAllCurveSubfields fun p _ F _ _ C => (∃ (κ : Type) (_ : Field κ) (b : ConstantFieldWithResidueMap p (Qb p) κ) (i : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p →* Au p), b.j = algebraMap _ _ ∧ (∀ σ c, i σ c = σ • c) ∧ ∀ σ, Iso σ ↔ σ ∈ i.range) ∧
  ∀ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k → ∃ (X : IntermediateField (Qb p) F) (t : X), C ≤ X ∧ Cv X ∅ ∧ Transcendental (Qb p) t ∧ ∀ g : RingAut (Qb p), (∀ c ∈ k, g c = c) →
    ∃ (a : ConstantPreservingAutomorphisms (Qb p) F) (s : ConstantPreservingAut₃ (Qb p) X), a.1.2 = g ∧ s.σ t = t ∧ ∀ z : X, a.1.1 z = s.σ z
def OfQ : Prop := (ZeroMapOnlyConstants → ArtinSchreierMapConstantTrace → Q5) ∧ (Q1 → Q2 → Q4 → Q6) ∧ (Q0 → Q1 → Q2 → Q3 → Q4 → Q5 → Q6 → CurveActionAssembly) ∧ (S1 → S2 → S3 → S4 → S5 → S6 → CurveActionAssembly → CurveActionMainStatement) ∧ (CompleteCurveMapsFreeValues → CurveKummerClassStatement) ∧ (GermsNatural → CurveKummerClassStatement → AutomorphismSumsCorrespondences) ∧
  (CompleteCurveMapsFreeValues → GermsNatural → CurveAutomorphismExtensionFacts → V0 → V1 → CurveKummerClassStatement → KummerMapNaturality → AutomorphismSumsCorrespondences → ConstantsAndNormalCovering → CurveActionMainStatement → ArtinSchreierDiscRankConsequence)
end ProPGrothendieck.AbsoluteGenusZero.N
