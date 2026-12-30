import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.DomainDimension
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PrincipalLevels
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.WeakLefschetz
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.FixedPointsInvolution
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def principalLevelOfType₂ {k : Type} [Field k] [NumberField k] (D : MiddleDegreeVanishing.SG.Dat k) (n t : ℕ) (hn : 3 ≤ n) (ht : 4 ≤ t) : MiddleDegreeVanishing.SG.Lev D := ⟨n, t, 0, 1, Fin.elim0, hn, ht, one_pos, fun s => s.elim0⟩
def UniEnd : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  ∃ (c : UnitarySimilitudeSetting F) (g : UnitarySimilitudeLevelData F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F),
    (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₆ (eΓ γ).1, h⟩) ∧ (∀ x : ArithmeticGroupCohomology.UUa F, (e𝒢 (g.ε x)).1 = x.1) ∧
    ∀ (n t : ℕ) (hn : 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType₂ c.D n t (by omega) ht) ∧
    ∀ S : MiddleDegreeVanishing.SG.Sh (principalLevelOfType₂ c.D n t (by omega) ht) c.sC, ∃ (V : UniformisedComplexVariety₂ g n) (e : V.X ≅ S.X) (eD : V.D ≃ₜ HermitianSymmetricDomain F),
      e.hom ≫ S.f = V.j ≫ V.f ∧ (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) ∧
      ∀ ζ (x : g.𝒢), PtOf c (principalLevelOfType₂ c.D n t (by omega) ht) S (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom)
def LocEnd : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F), UnitaryLift.Unr F →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (s : 𝓞 c.k →+* R), (ℓ : R) ∈ IsLocalRing.maximalIdeal R →
  ∃ (L : SplitPlaceIdempotents₂ c.D.O c.D.I) (u : c.D.I → AdelicSymplecticBasics.Pl F), L.l = ℓ ∧ MiddleDegreeVanishing.SG.OvL L s ∧
    (∀ j, (ℓ : 𝓞 F) ∈ (u j).asIdeal ∧ (c.eO (L.e j) : 𝓞 F) - 1 ∈ (u j).asIdeal ∧
      ∀ j', j' ≠ j → (c.eO (L.e j') : 𝓞 F) ∈ (u j).asIdeal) ∧
    (∀ j, UnitaryLift.cP (u j) = u (L.c j)) ∧ Function.Injective u ∧
    ∀ j, ∃ W : MiddleDegreeVanishing.SG.LocalDataAtPlace₂ c.D L j (u j),
      (∀ (jl : GL (Fin 4) (AdelicSymplecticBasics.Fv F (u j)) →* ArithmeticGroupCohomology.UUa F), ArithmeticGroupCohomology.IsUnitaryLocalEmbedding (u j) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1) ∧
      ∀ (n t : ℕ) (hn : 10 ≤ n) (ht : 4 ≤ t), ¬ ℓ ∣ n → ∀ δ ∈ UnitarySimilitudeShimura.KOs (u j) 4,
        W.inc δ ∈ (principalLevelOfType₂ c.D n t (by omega) ht).K
def ExistsCMPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D),
  UnitaryLift.Unr F → ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (β : UnitaryShimuraModels.AbS.End p.X) (j : c.D.I) (m : ℕ), 0 < m ∧
    β * β - ((m * c.D.t₀ : ℤ) : UnitaryShimuraModels.AbS.End p.X) * β + ((m ^ 2 * c.D.m₀ : ℤ) : UnitaryShimuraModels.AbS.End p.X) = 0 ∧
    ∃ (d : p.X.Lie) (Dβ : Module.End ℂ d.V), UnitaryShimuraModels.AbS.Lie.IsDifferentialOf d d (UnitaryShimuraModels.AbS.End.h β) Dβ ∧
      Dβ = ((m : ℂ) * c.sC (c.D.τ j (c.D.a : c.D.O))) • (1 : Module.End ℂ d.V)
def Orb : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (U : Set S.X), UnitaryLift.Unr F → IsClopen U → U.Nonempty →
  ∃ (δ : c.D.G) (p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (y : Sp ℂ ⟶ S.X), MiddleDegreeVanishing.SG.Rel δ p p' ∧ MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p' o ∧
    y ≫ S.f = 𝟙 _ ∧ y ≫ S.c = S.pt (RingHom.id ℂ) o ∧ y (IsLocalRing.closedPoint ℂ) ∈ U
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
def IsHeckeCorrespondenceComplex : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (g : UnitarySimilitudeLevelData F) (e𝒢 : g.𝒢 ≃* GUa F)
  (eΓ : g.Γ ≃* GUq F) (n t : ℕ) (hn : 10 ≤ n) (h3 : 3 ≤ n) (ht : 4 ≤ t) (V : UniformisedComplexVariety₂ g n)
  (SX : MiddleDegreeVanishing.SG.Sh (principalLevelOfType₂ c.D n t h3 ht) c.sC) (e : V.X ≅ SX.X) (eD : V.D ≃ₜ HermitianSymmetricDomain F)
  (L : SplitPlaceIdempotents₂ c.D.O c.D.I) (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [CharZero O₀]
  (s₀ : 𝓞 c.k →+* O₀) (inj : Function.Injective s₀) (ok : (principalLevelOfType₂ c.D n t h3 ht).Ok s₀) (ov : MiddleDegreeVanishing.SG.OvL L s₀)
  (hn' : ¬ L.l ∣ n) (ht' : ¬ L.l ∣ t) (hm' : ¬ L.l ∣ 1) (S : MiddleDegreeVanishing.SG.Sh (principalLevelOfType₂ c.D n t h3 ht) s₀)
  [SmoothOfRelativeDimension c.D.g S.f] (Xb : EtaleCohomologyTheory.SmallScheme₂) (fb : Xb ⟶ Sp O₀) (proj : EtaleCohomologyTheory.IsProj fb) (jX : S.X ⟶ Xb)
  [IsOpenImmersion jX] (jf : jX ≫ fb = S.f) (s : O₀ →+* ℂ) (a : SX.X ⟶ S.X) (w : c.D.I) (u : AdelicSymplecticBasics.Pl F)
  (lw : MiddleDegreeVanishing.SG.LocalDataAtPlace₂ c.D L w u) (j : ℕ)
  (J : MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrespondenceScheme₂ ⟨c.k, c.D, principalLevelOfType₂ c.D n t h3 ht, L, O₀, s₀, inj, ok, ov, hn', ht', hm', S, Xb, fb, proj, jX, jf⟩ w j)
  (δ : GL (Fin 4) (AdelicSymplecticBasics.Fv F u)) (C' : EtaleCohomologyTheory.SmallScheme₂) (bC : C' ⟶ J.C) (c₁ c₂ : C' ⟶ V.X),
  UnitaryLift.Unr F → (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType₂ c.D n t h3 ht) → e.hom ≫ SX.f = V.j ≫ V.f →
  (∀ x : ArithmeticGroupCohomology.UUa F, (e𝒢 (g.ε x)).1 = x.1) → Function.Injective s → s.comp s₀ = c.sC → IsPullback a SX.f S.f (specMapOfRingHom₂ s) →
  (∀ (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ (principalLevelOfType₂ c.D n t h3 ht) ℂ) (y : Sp ℂ ⟶ SX.X), y ≫ SX.c = SX.pt (RingHom.id ℂ) o →
    y ≫ a ≫ S.c = S.pt s o) →
  (∀ ζ (x : g.𝒢), PtOf c (principalLevelOfType₂ c.D n t h3 ht) SX (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom)) →
  (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) →
  (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₆ (eΓ γ).1, h⟩) →
  (∀ (jl : GL (Fin 4) (AdelicSymplecticBasics.Fv F u) →* ArithmeticGroupCohomology.UUa F), ArithmeticGroupCohomology.IsUnitaryLocalEmbedding u jl → ∀ δ, (c.eG (lw.inc δ)).1 = (jl δ).1) →
  1 ≤ j → j ≤ 4 → δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u 4 j → c₂ ≫ V.j ≫ V.f = c₁ ≫ V.j ≫ V.f → IsPullback bC c₂ J.c₂ (e.hom ≫ a) → c₁ ≫ e.hom ≫ a = bC ≫ J.c₁ →
  MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrGeometricPoints → MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrLegsFiniteEtale → V.IsHeckeCorrespondence (e𝒢.symm (c.eG (lw.inc δ))) c₁ c₂
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
def GrpEx : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F), HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  ∃ (g : UnitarySimilitudeLevelData F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F),
    (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₆ (eΓ γ).1, h⟩) ∧ (∀ x : ArithmeticGroupCohomology.UUa F, (e𝒢 (g.ε x)).1 = x.1) ∧
    ∀ (n t : ℕ) (hn : 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType₂ c.D n t (by omega) ht)
namespace UniformisedVarietyConstruction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
section transport
variable {G G' D S S' : Type} [Group G] [Group G'] [TopologicalSpace D] [MulAction G D]
theorem orient_comp (e : G' →* G) (h : UniformisedCohomology.Orient G D) : @UniformisedCohomology.Orient G' D _ _ (MulAction.compHom D e) := by
  obtain ⟨H, i1, i2, i3, i4, i5, ρ, hρ⟩ := h
  exact ⟨H, i1, i2, i3, i4, i5, ρ.comp e, fun g => hρ (e g)⟩
theorem unif_comp {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ Sp ℂ} [MulAction G S] [MulAction G' S'] (e : G' ≃* G) (φ : S' ≃ S)
    (hφ : ∀ (g : G') s, φ (g • s) = e g • φ s) {u : D → S → UniformisedCohomology.Pts f} (h : UniformisedCohomology.Unif f G D S u) :
    @UniformisedCohomology.Unif X f G' D S' _ _ (MulAction.compHom D e.toMonoidHom) _ (fun x s => u x (φ s)) := by
  let := MulAction.compHom D e.toMonoidHom
  have hD : ∀ (g : G') (x : D), g • x = e g • x := fun _ _ => rfl
  refine ⟨fun s => h.loc (φ s), fun y => ?_, fun x s x' s' => ?_, fun g x s h1 h2 => ?_⟩
  · obtain ⟨x, s, hs⟩ := h.srj y
    exact ⟨x, φ.symm s, by simpa using hs⟩
  · rw [h.fib]
    constructor
    · rintro ⟨γ, h1, h2⟩
      refine ⟨e.symm γ, by rw [hD]; simpa using h1, φ.injective ?_⟩
      rw [hφ]
      simpa using h2
    · rintro ⟨γ, h1, h2⟩
      exact ⟨e γ, h1, by rw [← hφ, h2]⟩
  · have := h.fre (e g) x (φ s) h1 (by rw [← hφ, h2])
    exact e.injective (by simpa using this)
def qEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) (K : Subgroup A) (L : Subgroup B) (h : K.map e.toMonoidHom = L) :
    A ⧸ K ≃ B ⧸ L :=
  Quotient.congr e.toEquiv fun a b => by
    subst h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    show _ ↔ (e a)⁻¹ * e b ∈ _
    rw [← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem e.injective).symm
end transport
def mkVar {g : UnitarySimilitudeLevelData F} {n : ℕ} (eΓ : g.Γ ≃* GUq F) {T : Type} [MulAction (GUq F) (HermitianSymmetricDomain F)] [MulAction (GUq F) T]
    (φ : g.𝒢 ⧸ g.K n ≃ T) (hφ : ∀ (γ : g.Γ) s, φ (γ • s) = eΓ γ • φ s) {X Xb : EtaleCohomologyTheory.SmallScheme₂} (j : X ⟶ Xb) (hj : IsOpenImmersion j)
    (f : Xb ⟶ Sp ℂ) (hs : SmoothOfRelativeDimension (2 * Module.finrank ℚ F) (j ≫ f)) (proj : EtaleCohomologyTheory.IsProj f)
    (u : HermitianSymmetricDomain F → T → UniformisedCohomology.Pts (j ≫ f)) (hu : UniformisedCohomology.Unif (j ≫ f) (GUq F) (HermitianSymmetricDomain F) T u) (ho : UniformisedCohomology.Orient (GUq F) (HermitianSymmetricDomain F)) :
    UniformisedComplexVariety₂ g n where
  X := X
  Xb := Xb
  j := j
  op := hj
  f := f
  sm := hs
  proj := proj
  D := HermitianSymmetricDomain F
  top := inferInstance
  act := MulAction.compHom _ eΓ.toMonoidHom
  cell := NegativeRealPartHermitian.dom_cell F
  ori := orient_comp eΓ.toMonoidHom ho
  u := fun x s => u x (φ s)
  unif := unif_comp eΓ φ hφ hu
theorem var_core {g : UnitarySimilitudeLevelData F} {n : ℕ} (eΓ : g.Γ ≃* GUq F) {T : Type} [MulAction (GUq F) (HermitianSymmetricDomain F)] [MulAction (GUq F) T]
    (φ : g.𝒢 ⧸ g.K n ≃ T) (hφ : ∀ (γ : g.Γ) s, φ (γ • s) = eΓ γ • φ s) {X Xb : EtaleCohomologyTheory.SmallScheme₂} (j : X ⟶ Xb) (hj : IsOpenImmersion j)
    (f : Xb ⟶ Sp ℂ) (f₀ : X ⟶ Sp ℂ) (hjf : j ≫ f = f₀) (hs : SmoothOfRelativeDimension (2 * Module.finrank ℚ F) f₀)
    (proj : EtaleCohomologyTheory.IsProj f) (u : HermitianSymmetricDomain F → T → UniformisedCohomology.Pts f₀) (hu : UniformisedCohomology.Unif f₀ (GUq F) (HermitianSymmetricDomain F) T u)
    (ho : UniformisedCohomology.Orient (GUq F) (HermitianSymmetricDomain F)) (hm : ∀ (γ : GUq F) (ζ : HermitianSymmetricDomain F), (γ • ζ).1 = moebiusAction γ.1.val ζ.1) :
    ∃ (V : UniformisedComplexVariety₂ g n) (e : V.X ≅ X) (eD : V.D ≃ₜ HermitianSymmetricDomain F), e.hom ≫ f₀ = V.j ≫ V.f ∧
      (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) ∧
      ∀ ζ s, (V.u ζ s).1 ≫ e.hom = (u (eD ζ) (φ s)).1 := by
  subst hjf
  refine ⟨mkVar eΓ φ hφ j hj f hs proj u hu ho, Iso.refl _, Homeomorph.refl _, ?_, fun γ ζ => hm _ _, fun ζ s => ?_⟩
  · exact Category.id_comp _
  · exact Category.comp_id _
theorem quasiProjective_closedImmersion_comp {R : Type} [CommRing R] {X M : EtaleCohomologyTheory.SmallScheme₂} (c : X ⟶ M) (π : M ⟶ Sp R) (hc : IsClosedImmersion c)
    (h : UnitaryShimuraModels.IsFiniteOverQuasiProjective π) : UnitaryShimuraModels.IsFiniteOverQuasiProjective (c ≫ π) := by
  obtain ⟨m, N, a, j, hf, hi, hq, e⟩ := h
  exact ⟨m, N, c ≫ a, j, inferInstance, hi, hq, by rw [Category.assoc, e]⟩
theorem var_of (hV : HermitianDomainQuotientInputs) (hS : SmU) (hC : UniformisedCompactification.Cmp) (c : UnitarySimilitudeSetting F) (hu : UnitaryLift.Unr F) {g : UnitarySimilitudeLevelData F} (e𝒢 : g.𝒢 ≃* GUa F)
    (eΓ : g.Γ ≃* GUq F) (h1 : ∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₆ (eΓ γ).1, h⟩) {n : ℕ} (i : MiddleDegreeVanishing.SG.Lev c.D)
    (hK : (g.K n).map e𝒢.toMonoidHom = Kof c i) (S : MiddleDegreeVanishing.SG.Sh i c.sC) :
    ∃ (V : UniformisedComplexVariety₂ g n) (e : V.X ≅ S.X) (eD : V.D ≃ₜ HermitianSymmetricDomain F), e.hom ≫ S.f = V.j ≫ V.f ∧
      (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) ∧
      ∀ ζ (x : g.𝒢), PtOf c i S (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom) := by
  obtain ⟨_, _, u, hU, ho, hm, ha, hp⟩ := hV F c i S hu
  have sm : SmoothOfRelativeDimension (2 * Module.finrank ℚ F) S.f := by
    have e : 2 * Module.finrank ℚ F = 4 * Fintype.card (InfinitePlace F) := by
      rw [NegativeRealPartHermitian.finrank_eq]
      ring
    rw [e]
    exact hS F c i S hu
  have qp := quasiProjective_closedImmersion_comp S.c S.π S.cl S.qp
  obtain ⟨Xb, f, j, hj, hP, hjf⟩ := hC ℂ S.X S.f qp (UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj _ qp)
  let φ := qEquiv e𝒢 (g.K n) (Kof c i) hK
  have hφ : ∀ (γ : g.Γ) s, φ (γ • s) = eΓ γ • φ s := by
    intro γ s
    induction s using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨h', e1⟩ := h1 γ
    obtain ⟨h'', e2⟩ := ha (eΓ γ) (e𝒢 x)
    show ((e𝒢 (g.ι γ * x) : GUa F) : GUa F ⧸ Kof c i) = eΓ γ • ((e𝒢 x : GUa F) : GUa F ⧸ Kof c i)
    rw [e2, map_mul, e1]
    rfl
  obtain ⟨V, e, eD, h2, h3, h4⟩ := var_core eΓ φ hφ j hj f S.f hjf sm hP u hU ho hm
  refine ⟨V, e, eD, h2, h3, fun ζ x => ?_⟩
  rw [h4]
  exact hp (eD ζ) (e𝒢 x)
end UniformisedVarietyConstruction
theorem uniEnd (hG : GrpEx) (hV : HermitianDomainQuotientInputs) (hS : SmU) (hE : UnitarySettingExists) (hC : UniformisedCompactification.Cmp) : UniEnd := by
  intro F _ _ _ hq hu
  obtain ⟨c⟩ := hE F hu (NegativeRealPartHermitian.exists_trace_one_norm_int hq)
  obtain ⟨g, e𝒢, eΓ, h1, h2, h3⟩ := hG F c hq hu
  exact ⟨c, g, e𝒢, eΓ, h1, h2, fun n t hn ht => ⟨h3 n t hn ht,
    fun S => UniformisedVarietyConstruction.var_of hV hS hC c hu e𝒢 eΓ h1 _ (h3 n t hn ht) S⟩⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace MiddleDegreeVanishing
def OrdAll : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ)
  (s₀ : 𝓞 c.k →+* R) (S : MiddleDegreeVanishing.SG.Sh i s₀) [SmoothOfRelativeDimension c.D.g S.f], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  Function.Injective ψ → (σ.comp ψ).comp s₀ = c.sC → i.Ok s₀ →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ →
  (ℓ : 𝒪) ∈ maximalIdeal 𝒪 → ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp (ResidueField 𝒪)) (a : Z ⟶ S.X),
  IsPullback a h S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)) → ∀ U : Set Z, IsClopen U → U.Nonempty →
  ∃ (z : Sp (ResidueField 𝒪) ⟶ Z) (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i (ResidueField 𝒪)), z ≫ h = 𝟙 _ ∧ z (closedPoint _) ∈ U ∧
    z ≫ a ≫ S.c = S.pt ((residue 𝒪).comp ρ) v ∧ Nat.card {x : v.X.P (ResidueField 𝒪) // ℓ • x = 0} = ℓ ^ c.D.g
def AlgebraicValuationRingsAbovePrime : Prop := (∀ ℓ : ℕ, ℓ.Prime → ∃ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
    (_ : EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)), (ℓ : 𝒪) ∈ maximalIdeal 𝒪) ∧
  ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicClosure ℚ) (r : R), ψ r ≠ 0 →
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ 𝒪 : ValuationSubring (AlgebraicClosure ℚ), (ℓ : 𝒪) ∈ maximalIdeal 𝒪 →
      ∃ ρ : R →+* 𝒪, 𝒪.subtype.comp ρ = ψ ∧ IsUnit (ρ r)
def InjOf (p : ℕ) [Fact p.Prime] : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (n : ℕ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ)
  [SmoothOfRelativeDimension n h] (U₀ : Z.Opens), (p : κ) ≠ 0 → UniformisedCompactification.IsFibreCompactification p n h U₀ →
  ∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ Z) [IsClosedImmersion i], Set.range i = (U₀ : Set Z)ᶜ →
    ∀ b : ℤ, b < n → Function.Injective (EtaleCohomologyTheory.puL (ZMod p) i b)
def InjOfOf : Prop := ∀ (p : ℕ) [Fact p.Prime], EtaleDuality.ProjectiveCorrespondenceStatement (ZMod p) p → InjOf p
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace NumberFieldLocalDvr
abbrev AlgebraicNumbers₃ : Type := AlgebraicClosure ℚ
theorem exists_sQ {k : Type} [Field k] [NumberField k] (sC : 𝓞 k →+* ℂ) (h : Function.Injective sC) :
    ∃ (sQ : 𝓞 k →+* AlgebraicNumbers₃) (σ : AlgebraicNumbers₃ →+* ℂ), σ.comp sQ = sC := by
  let f : k →+* ℂ := IsFractionRing.lift h
  have hf : ∀ x : 𝓞 k, f (algebraMap _ k x) = sC x := IsFractionRing.lift_algebraMap h
  let e : k →ₐ[ℚ] AlgebraicNumbers₃ := IsAlgClosed.lift
  let _ : Algebra k AlgebraicNumbers₃ := e.toRingHom.toAlgebra
  let _ : Algebra k ℂ := f.toAlgebra
  have : IsScalarTower ℚ k AlgebraicNumbers₃ := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : Algebra.IsAlgebraic k AlgebraicNumbers₃ := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let σ : AlgebraicNumbers₃ →ₐ[k] ℂ := IsAlgClosed.lift
  refine ⟨e.toRingHom.comp (algebraMap (𝓞 k) k), σ.toRingHom, RingHom.ext fun x => ?_⟩
  exact (σ.commutes _).trans (hf x)
theorem g_eq {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) :
    c.D.g = 2 * Module.finrank ℚ F := by
  rw [← c.D.rk, ← RingOfIntegers.rank F]
  exact congrArg _ (c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq)
theorem card_I {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) :
    Fintype.card c.D.I = Module.finrank ℚ F := by
  rw [c.D.cardI, ← RingOfIntegers.rank F]
  exact c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq
theorem places_le {F : Type} [Field F] [NumberField F] {l : ℕ} (pl : l.Prime) (s : Finset (AdelicSymplecticBasics.Pl F))
    (hs : ∀ w ∈ s, (l : 𝓞 F) ∈ w.asIdeal) : s.card ≤ Module.finrank ℚ F := by
  have : Fact l.Prime := ⟨pl⟩
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have mem : ∀ w : AdelicSymplecticBasics.Pl F, (l : 𝓞 F) ∈ w.asIdeal →
      w.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := fun w hw => by
    rw [IsDedekindDomain.mem_primesOverFinset_iff hne]
    refine ⟨w.isPrime, ⟨hM.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) ?_⟩⟩
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simpa using hw
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hne)
  exact Finset.card_le_card_of_injOn (fun w => w.asIdeal) (fun w hw => mem w (hs w hw))
    (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
theorem cover_places {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) {l : ℕ} (pl : l.Prime)
    (u : c.D.I → AdelicSymplecticBasics.Pl F) (hi : Function.Injective u) (hu : ∀ j, (l : 𝓞 F) ∈ (u j).asIdeal)
    (w : AdelicSymplecticBasics.Pl F) (hw : (l : 𝓞 F) ∈ w.asIdeal) : ∃ j, u j = w := by
  by_contra hc
  have hn : w ∉ Finset.univ.image u := by simpa using hc
  have := places_le pl (insert w (Finset.univ.image u)) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hw
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hu j)
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hi, Finset.card_univ, card_I] at this
  omega
theorem exists_isMinusculeDiagonal {F : Type} [Field F] [NumberField F] {l : ℕ} (w : AdelicSymplecticBasics.Pl F)
    (h : Valued.v (l : AdelicSymplecticBasics.Fv F w) = WithZero.exp (-1 : ℤ)) (i : ℕ) : ∃ δ, IsMinusculeDiagonal₂ w i δ := by
  have h0 : (l : AdelicSymplecticBasics.Fv F w) ≠ 0 := fun e => by
    rw [e, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  have hd : (Matrix.diagonal fun r : Fin 4 => if r.val < i then (l : AdelicSymplecticBasics.Fv F w) else 1).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
    split_ifs
    · exact h0
    · exact one_ne_zero
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, _, h, rfl⟩
theorem exists_nf (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicNumbers₃) :
    ∃ K : IntermediateField ℚ AlgebraicNumbers₃, FiniteDimensional ℚ K ∧ ∀ x, ψ x ∈ K := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  refine ⟨IntermediateField.adjoin ℚ (ψ '' s), ?_, fun x => ?_⟩
  · have : Finite (ψ '' (s : Set R)) := (s.finite_toSet.image _).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  · have hx : x ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
    | algebraMap z => simpa using intCast_mem _ z
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
theorem locDVR (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicNumbers₃)
    (hψ : Function.Injective ψ) (𝒪 : ValuationSubring AlgebraicNumbers₃) (ρ : R →+* 𝒪) (hρ : 𝒪.subtype.comp ρ = ψ) (l : ℕ)
    (hl : l.Prime) (hm : (l : 𝒪) ∈ maximalIdeal 𝒪) :
    ∃ (O₀ : Type) (_ : CommRing O₀) (_ : IsDomain O₀) (_ : IsDiscreteValuationRing O₀) (_ : CharZero O₀)
      (_ : Algebra R O₀) (M₀ : Submonoid R) (_ : IsLocalization M₀ O₀) (r₀ : O₀ →+* 𝒪), IsLocalHom r₀ ∧
      Function.Injective r₀ ∧ r₀.comp (algebraMap R O₀) = ρ ∧ Function.Injective (algebraMap R O₀) ∧ SG.HasValuesInNumberField r₀ ∧
      (∀ x : AlgebraicNumbers₃, IsAlgebraic (𝒪.subtype.comp r₀).range x) ∧ (l : O₀) ∈ maximalIdeal O₀ := by
  have hψρ : ∀ x, ((ρ x : 𝒪) : AlgebraicNumbers₃) = ψ x := fun x => by rw [← hρ]; rfl
  have hρi : Function.Injective ρ := fun x y h => hψ (by rw [← hψρ, ← hψρ, h])
  let P : Ideal R := (maximalIdeal 𝒪).comap ρ
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hlP : (l : R) ∈ P := by simpa [P, Ideal.mem_comap] using hm
  have hcz : CharZero R := ψ.charZero
  have hne : P ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hlP
    exact hl.ne_zero (Nat.cast_eq_zero.1 hlP)
  let O₀ := Localization.AtPrime P
  have hd : IsDomain O₀ := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hv : IsDiscreteValuationRing O₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hne O₀
  have hinj : Function.Injective (algebraMap R O₀) := IsLocalization.injective O₀ P.primeCompl_le_nonZeroDivisors
  have hc0 : CharZero O₀ := charZero_of_injective_ringHom hinj
  have hu : ∀ y : P.primeCompl, IsUnit (ρ y) := fun y => by
    by_contra hy
    exact y.2 (show ρ y ∈ maximalIdeal 𝒪 from hy)
  let r₀ : O₀ →+* 𝒪 := IsLocalization.lift hu
  have hr : r₀.comp (algebraMap R O₀) = ρ := IsLocalization.lift_comp hu
  have hr' : ∀ a, r₀ (algebraMap R O₀ a) = ρ a := fun a => RingHom.congr_fun hr a
  have key : ∀ x : O₀, ∃ (a : R) (s : P.primeCompl), x * algebraMap R O₀ s = algebraMap R O₀ a := fun x => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj P.primeCompl x
    exact ⟨a, s, h⟩
  have hsu : ∀ s : P.primeCompl, IsUnit (algebraMap R O₀ s) := IsLocalization.map_units O₀
  refine ⟨O₀, inferInstance, hd, hv, hc0, inferInstance, P.primeCompl, inferInstance, r₀, ⟨fun x hx => ?_⟩, ?_, hr, hinj, ?_, ?_, ?_⟩
  · obtain ⟨a, s, h⟩ := key x
    have h1 : r₀ x * ρ s = ρ a := by rw [← hr' a, ← h, map_mul, hr']
    have h2 : IsUnit (ρ a) := h1 ▸ hx.mul (hu s)
    have h3 : a ∈ P.primeCompl := fun h' => (show ρ a ∈ maximalIdeal 𝒪 from h') h2
    exact isUnit_of_mul_isUnit_left (h ▸ hsu ⟨a, h3⟩)
  · refine (injective_iff_map_eq_zero r₀).2 fun x hx => ?_
    obtain ⟨a, s, h⟩ := key x
    have h1 : ρ a = 0 := by rw [← hr' a, ← h, map_mul, hx, zero_mul]
    have h2 : a = 0 := hρi (h1.trans (map_zero ρ).symm)
    rw [h2, map_zero] at h
    exact ((hsu s).mul_left_eq_zero).1 h
  · obtain ⟨K, hK, hx⟩ := exists_nf R ψ
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨a, s, h⟩ := key x
    have h1 : ((r₀ x : 𝒪) : AlgebraicNumbers₃) * ψ s = ψ a := by
      rw [← hψρ, ← hψρ, ← hr' a, ← h, map_mul, hr']; rfl
    have h2 : ψ s ≠ 0 := fun e => (hu s).ne_zero (Subtype.ext (by rw [hψρ, e]; rfl))
    rw [eq_div_of_mul_eq h2 h1]
    exact div_mem (hx a) (hx s)
  · intro x
    have h1 : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers₃).2 (Algebra.IsAlgebraic.isAlgebraic x)
    exact h1.extendScalars (RingHom.injective_int (algebraMap ℤ (𝒪.subtype.comp r₀).range))
  · intro h
    have h1 : IsUnit (r₀ (l : O₀)) := IsUnit.map r₀ h
    rw [map_natCast] at h1
    exact hm h1
end NumberFieldLocalDvr
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceComplexBaseChange
theorem specMap_comp_specMap₁₃ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := by
  rw [← Spec.map_comp]; rfl
theorem top_le_pre {κ : Type} [Field κ] {Z : SmallScheme₂} (x : Sp κ ⟶ Z) (U : Z.Opens) :
    ⊤ ≤ x ⁻¹ᵁ U ↔ x (closedPoint κ) ∈ U := by
  constructor
  · intro h
    exact h (show closedPoint κ ∈ (⊤ : (Sp κ).Opens) from trivial)
  · intro h y _
    have hy : y = closedPoint κ := Subsingleton.elim _ _
    rw [hy]; exact h
theorem base_ex {𝒞 : Type*} [Category 𝒞] {E X Y Z W P : 𝒞} {g : E ⟶ X} {fe : E ⟶ Y} {f : X ⟶ Z} {m : Y ⟶ Z}
    (h : IsPullback g fe f m) {s : W ⟶ Y} {j : P ⟶ X} {q : P ⟶ W} (o : IsPullback j q f (s ≫ m)) :
    ∃ b : P ⟶ E, IsPullback b q fe s ∧ b ≫ g = j := by
  have hw : j ≫ f = (q ≫ s) ≫ m := by rw [Category.assoc]; exact o.w
  refine ⟨h.lift j (q ≫ s) hw, ?_, h.lift_fst _ _ _⟩
  exact IsPullback.of_right (by rw [h.lift_fst]; exact o) (h.lift_snd _ _ _) h
theorem isPullback_iso_hom_comp₂ {𝒞 : Type*} [Category 𝒞] {P P' X Y Z : 𝒞} {b : P ⟶ X} {f : P ⟶ Y} {g : X ⟶ Z} {k : Y ⟶ Z}
    (h : IsPullback b f g k) (e : P' ≅ P) {f' : P' ⟶ Y} (hf : e.hom ≫ f = f') : IsPullback (e.hom ≫ b) f' g k :=
  IsPullback.of_iso h e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← hf]) (by simp) (by simp)
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {n : ℕ}
theorem correspondence_legs_comp_eq {A : SmoothAmbientOverTrait O K n} (T : GenericallyEtaleCorrespondence A) : T.d₁ ≫ A.fe = T.d₂ ≫ A.fe := by
  have := EtaleCohomologyTheory.Trait.op (O := O) (K := K)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, Category.assoc, ← A.sqe.w, reassoc_of% T.w₁, T.ov,
    reassoc_of% T.sq₂.w]
theorem correspondenceBaseChange₂_ex {A : SmoothAmbientOverTrait O K n} (T : GenericallyEtaleCorrespondence A) {X : SmallScheme₂} {L : Type} [CommRing L] (fX : X ⟶ Sp L) (σ : K →+* L)
    (b : X ⟶ A.Xe) (hb : IsPullback b fX A.fe (specMapOfRingHom₂ σ)) : ∃ cb : CorrespondenceBaseChange₂ T.d₁ T.d₂ b, cb.c₁ ≫ fX = cb.c₂ ≫ fX := by
  have hc : (pullback.fst T.d₂ b ≫ T.d₁) ≫ A.fe = (pullback.snd T.d₂ b ≫ fX) ≫ specMapOfRingHom₂ σ := by
    rw [Category.assoc, correspondence_legs_comp_eq, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hb.w]
  exact ⟨⟨_, pullback.fst _ _, hb.lift _ _ hc, pullback.snd _ _, IsPullback.of_hasPullback _ _, hb.lift_fst _ _ _⟩,
    hb.lift_snd _ _ _⟩
end
theorem bridge {k : Type} [Field k] [NumberField k] {D : SG.Dat k} {i : SG.Lev D} {R R' : Type} [CommRing R]
    [CommRing R'] {s₀ : 𝓞 k →+* R} {s₀' : 𝓞 k →+* R'} (S : SG.Sh i s₀) (S' : SG.Sh i s₀') (jM : S'.M ⟶ S.M)
    (j : S'.X ⟶ S.X) (φ : R →+* R') (hjc : j ≫ S.c = S'.c ≫ jM)
    (hpt : ∀ (T : Type) [CommRing T] (s : R' →+* T) (u : SG.NaiveModuliObject₃ i T), S'.pt s u ≫ jM = S.pt (s.comp φ) u)
    {T : Type} [CommRing T] (s : R' →+* T) (x : Sp T ⟶ S'.X) (hx : x ≫ S'.f = specMapOfRingHom₂ s) (v : SG.NaiveModuliObject₃ i T) :
    x ≫ S'.c = S'.pt s v ↔ x ≫ j ≫ S.c = S.pt (s.comp φ) v := by
  constructor
  · intro h
    rw [hjc, ← Category.assoc, h, hpt]
  · intro h
    obtain ⟨u, hu⟩ := S'.pt_surj s (x ≫ S'.c) (by simpa [SG.Sh.f] using hx)
    have h1 : S.pt (s.comp φ) u = S.pt (s.comp φ) v := by
      rw [← hpt, hu, Category.assoc, ← hjc, h]
    rw [← hu]
    exact (S'.pt_iff s u v).2 ((S.pt_iff _ u v).1 h1)
end CorrespondenceComplexBaseChange
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
def PackOf : Prop := UniEnd → LocEnd → IsHeckeCorrespondenceComplex → MiddleDegreeVanishing.SG.WeakLefschetzDataAtPrincipalLevels → MiddleDegreeVanishing.SG.ShEx → HeckeCorrespondence.CorLoc → HeckeCorrespondence.HeckeCorrGeometricPoints → HeckeCorrespondence.HeckeCorrLegsFiniteEtale → HeckeCorrespondence.ObjAt →
  HeckeCorrespondence.ClosedPointsClosure → OrdAll → AlgebraicValuationRingsAbovePrime → UniformisedCompactification.Cmp → (∀ (p : ℕ) [Fact p.Prime], EtaleDuality.StS (ZMod p) p ∧ InjOf p) → Pack
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
namespace AlgebraicClosureValuationRings
open EtaleCohomologyTheory.Van
abbrev RatAlgebraicClosure₂ : Type := AlgebraicClosure ℚ
theorem valuationSubring_prime_eq_bot_or_maximalIdeal (P : Ideal (𝓞 RatAlgebraicClosure₂)) [P.IsMaximal] (𝔭 : Ideal (Tr.VS P)) (h𝔭 : 𝔭.IsPrime) :
    𝔭 = ⊥ ∨ 𝔭 = maximalIdeal (Tr.VS P) := by
  rcases Tr.two P (𝔭.comap (Tr.eqv P)) (Ideal.comap_isPrime _ _) with h0 | h1
  · left
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h : (Tr.eqv P).symm x ∈ 𝔭.comap (Tr.eqv P) := by
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]; exact hx
    rw [h0, Ideal.mem_bot] at h
    simpa using h
  · right
    refine le_antisymm (le_maximalIdeal h𝔭.ne_top) fun x hx => ?_
    have h : (Tr.eqv P).symm x ∈ maximalIdeal (UnitarySimilitudeShimura.ClosureValuationRing P) := by
      simpa [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] using hx
    rw [← h1, Ideal.mem_comap] at h
    simpa using h
theorem isOpenImmersion_specMap_valuationSubring (P : Ideal (𝓞 RatAlgebraicClosure₂)) [P.IsMaximal] : IsOpenImmersion (specMapOfRingHom₂ (algebraMap (Tr.VS P) RatAlgebraicClosure₂)) := by
  have hT := trait_OP' P
  have := hT.op
  let e : Tr.VS P ≃+* UnitarySimilitudeShimura.ClosureValuationRing P := (Tr.eqv P).symm
  have hc : algebraMap (Tr.VS P) RatAlgebraicClosure₂ = (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing P) RatAlgebraicClosure₂).comp (e : Tr.VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P) := by
    ext x
    obtain ⟨y, rfl⟩ := (Tr.eqv P).surjective x
    simp [e]
    rfl
  have hi : IsIso (CommRingCat.ofHom (e : Tr.VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P)) := inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  have hs : specMapOfRingHom₂ (algebraMap (Tr.VS P) RatAlgebraicClosure₂) =
      specMapOfRingHom₂ (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing P) RatAlgebraicClosure₂) ≫ specMapOfRingHom₂ (e : Tr.VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P) := by
    rw [hc, specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, CommRingCat.ofHom_comp]
  rw [hs]
  infer_instance
theorem trait_valuationSubring₂ (P : Ideal (𝓞 RatAlgebraicClosure₂)) [P.IsMaximal] : EtaleCohomologyTheory.Trait (Tr.VS P) RatAlgebraicClosure₂ := by
  have hc : IsAlgClosed (ResidueField (Tr.VS P)) := ValuationSubring.isAlgClosed_residueField _
  exact {
    toHenselianLocalRing := ValuationSubring.henselianLocalRing_of_isAlgClosed _
    sep := inferInstance
    dom := inferInstance
    fr := inferInstance
    icl := inferInstance
    cl := inferInstance
    cl' := hc
    two := valuationSubring_prime_eq_bot_or_maximalIdeal P
    op := isOpenImmersion_specMap_valuationSubring P }
theorem trait_exists (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ (𝒪 : ValuationSubring RatAlgebraicClosure₂) (_ : EtaleCohomologyTheory.Trait 𝒪 RatAlgebraicClosure₂),
    (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  have hmx : (Ideal.span {(ℓ : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
  have hk : RingHom.ker (algebraMap ℤ (𝓞 RatAlgebraicClosure₂)) ≤ Ideal.span {(ℓ : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int (algebraMap ℤ (𝓞 RatAlgebraicClosure₂)))]
    exact bot_le
  obtain ⟨P, hP, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 RatAlgebraicClosure₂) (Ideal.span {(ℓ : ℤ)}) hk
  have hmem : (ℓ : 𝓞 RatAlgebraicClosure₂) ∈ P := by
    have h : (ℓ : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 RatAlgebraicClosure₂)) := hc ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using h
  refine ⟨Tr.VS P, trait_valuationSubring₂ P, ?_⟩
  have h1 : algebraMap (𝓞 RatAlgebraicClosure₂) (UnitarySimilitudeShimura.ClosureValuationRing P) ℓ ∈ maximalIdeal (UnitarySimilitudeShimura.ClosureValuationRing P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 hmem
  rw [map_natCast, mem_maximalIdeal, mem_nonunits_iff] at h1
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  refine h1 ?_
  have h2 := hu.map (Tr.eqv P).symm
  rwa [map_natCast] at h2
theorem unit_int (𝒪 : ValuationSubring RatAlgebraicClosure₂) {ℓ : ℕ} (hℓ : ℓ.Prime) (hm : (ℓ : 𝒪) ∈ maximalIdeal 𝒪) {N : ℤ}
    (hd : ¬ (ℓ : ℤ) ∣ N) : IsUnit (N : 𝒪) := by
  by_contra h
  have hN : (N : 𝒪) ∈ maximalIdeal 𝒪 := (mem_maximalIdeal _).2 h
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 hℓ).irreducible.coprime_iff_not_dvd.2 hd
  have h1 := congrArg (Int.cast : ℤ → 𝒪) huv
  push_cast at h1
  exact (maximalIdeal.isMaximal 𝒪).ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ add_mem (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hN)))
theorem mem_of_int (𝒪 : ValuationSubring RatAlgebraicClosure₂) {x : RatAlgebraicClosure₂} (h : IsIntegral ℤ x) : x ∈ 𝒪 := by
  have h' : IsIntegral 𝒪 x := h.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact hy ▸ y.2
theorem exists_den (T : Finset RatAlgebraicClosure₂) : ∃ N : ℤ, N ≠ 0 ∧ ∀ x ∈ T, IsIntegral ℤ ((N : RatAlgebraicClosure₂) * x) := by
  have hI : ∀ n : ℤ, IsIntegral ℤ (n : RatAlgebraicClosure₂) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := RatAlgebraicClosure₂) (x := n)
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N, hN, h⟩ := ih
    obtain ⟨y, hy, hz⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ RatAlgebraicClosure₂).2
      (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
    have hz' : IsIntegral ℤ ((y : RatAlgebraicClosure₂) * a) := by simpa [zsmul_eq_mul] using hz
    refine ⟨N * y, mul_ne_zero hN hy, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Int.cast_mul, mul_assoc]
      exact (hI N).mul hz'
    · rw [Int.cast_mul, mul_comm (N : RatAlgebraicClosure₂), mul_assoc]
      exact (hI y).mul (h x hx)
theorem range_mem {R : Type} [CommRing R] (ψ : R →+* RatAlgebraicClosure₂) {s : Finset R} (hs : Algebra.adjoin ℤ (s : Set R) = ⊤)
    (𝒪 : ValuationSubring RatAlgebraicClosure₂) (h : ∀ x ∈ s, ψ x ∈ 𝒪) (r : R) : ψ r ∈ 𝒪 := by
  have hr : r ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap n => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
theorem unit_almost (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (ψ : R →+* RatAlgebraicClosure₂) (r : R) (hr : ψ r ≠ 0) :
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ 𝒪 : ValuationSubring RatAlgebraicClosure₂, (ℓ : 𝒪) ∈ maximalIdeal 𝒪 →
      ∃ ρ : R →+* 𝒪, 𝒪.subtype.comp ρ = ψ ∧ IsUnit (ρ r) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  obtain ⟨N, hN, hI⟩ := exists_den (insert (ψ r)⁻¹ (s.image ψ))
  refine ⟨N.natAbs.primeFactors, fun ℓ hℓ hb 𝒪 hm => ?_⟩
  have hd : ¬ (ℓ : ℤ) ∣ N := fun h =>
    hb (Nat.mem_primeFactors.2 ⟨hℓ, Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 hN⟩)
  obtain ⟨v, hv⟩ := (unit_int 𝒪 hℓ hm hd).exists_left_inv
  have hv' : (v : RatAlgebraicClosure₂) * (N : RatAlgebraicClosure₂) = 1 := by simpa using congrArg (Subtype.val) hv
  have hmem : ∀ x ∈ insert (ψ r)⁻¹ (s.image ψ), x ∈ 𝒪 := fun x hx => by
    have h1 := mul_mem v.2 (mem_of_int 𝒪 (hI x hx))
    rwa [← mul_assoc, hv', one_mul] at h1
  have hR := range_mem ψ hs 𝒪 fun x hx => hmem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hx))
  refine ⟨ψ.codRestrict 𝒪 hR, by ext; rfl, IsUnit.of_mul_eq_one ⟨(ψ r)⁻¹, hmem _ (Finset.mem_insert_self _ _)⟩ ?_⟩
  exact Subtype.ext (mul_inv_cancel₀ hr)
end AlgebraicClosureValuationRings
theorem traitQ : AlgebraicValuationRingsAbovePrime := ⟨AlgebraicClosureValuationRings.trait_exists, fun R _ _ ψ r hr => AlgebraicClosureValuationRings.unit_almost R ψ r hr⟩
theorem injOfOf : InjOfOf := by
  intro p _ hV κ _ _ n Z h _ U₀ hl hC Y₀ i _ hi b hb
  have := IdealConjugateAction.coefZMod p
  exact DerivedPatching.weakLefschetz_holds (ZMod p) p n hV κ hl Z h U₀ hC i hi b hb
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F)
def LL : AddSubgroup (FiniteAdelicVectors F) := (c.D.Λ.toAddSubgroup).map c.eV.toAddMonoidHom
theorem mem_adelicLattice_iff₃ {x : FiniteAdelicVectors F} : x ∈ LL c ↔ c.eV.symm x ∈ c.D.Λ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : c.eV.symm (c.eV y) = y := c.eV.symm_apply_apply y
    rw [show c.eV.toAddMonoidHom y = c.eV y from rfl, this]; exact hy
  · intro h; exact ⟨_, h, c.eV.apply_symm_apply x⟩
theorem map_mem_adelicLattice_iff {y : c.D.V} : c.eV y ∈ LL c ↔ y ∈ c.D.Λ := by rw [mem_adelicLattice_iff₃, c.eV.symm_apply_apply]
theorem eV_smul (b : c.D.O) (y : c.D.V) : c.eV (b • y) = ga (c.eO b) • c.eV y := c.eV_lin b y
theorem integer_smul_mem_adelicLattice (b : 𝓞 F) (x : FiniteAdelicVectors F) (h : x ∈ LL c) : ga b • x ∈ LL c := by
  obtain ⟨y, hy, rfl⟩ := h
  have := eV_smul c (c.eO.symm b) y
  rw [c.eO.apply_symm_apply] at this
  show ga b • c.eV y ∈ _
  rw [← this, map_mem_adelicLattice_iff]
  exact c.D.Λ.smul_mem _ hy
theorem rat_zero {V K : Type} [AddCommGroup V] [Module ℚ V] [Field K] [CharZero K] (f : V →+ K) (q : ℚ) (y : V)
    (h : f y = 0) : f (q • y) = 0 := by
  have e : q.den • (q • y) = q.num • y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Rat.den_mul_eq_num]
  have h2 := congrArg f e
  rw [map_nsmul, map_zsmul, h, smul_zero, nsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 q.den_nz)
theorem char0 (w : Pl F) : CharZero (Fv F w) := charZero_of_injective_algebraMap (algebraMap F (Fv F w)).injective
def localCoordinateHom (w : Pl F) (i : UnitaryLift.EvenUnitaryIndex 2) : c.D.V →+ Fv F w :=
  (AutomorphicRepresentationsGL.ev w).toAddMonoidHom.comp ((Pi.evalAddMonoidHom (fun _ => AutomorphicRepresentationsGL.FiniteAdeles₄ F) i).comp c.eV.toAddMonoidHom)
theorem localCoordinate_apply₂ (w : Pl F) (i) (y) : localCoordinateHom c w i y = AutomorphicRepresentationsGL.ev w (c.eV y i) := rfl
def VoS (w : Pl F) : Submodule ℚ c.D.V where
  carrier := {y | ∀ i, AutomorphicRepresentationsGL.ev w (c.eV y i) = 0 ∧ AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV y i) = 0}
  add_mem' {a b} ha hb i :=
    ⟨show localCoordinateHom c w i (a + b) = 0 by
      rw [map_add, show localCoordinateHom c w i a = 0 from (ha i).1, show localCoordinateHom c w i b = 0 from (hb i).1, add_zero],
    show localCoordinateHom c (UnitaryLift.cP w) i (a + b) = 0 by
      rw [map_add, show localCoordinateHom c (UnitaryLift.cP w) i a = 0 from (ha i).2, show localCoordinateHom c (UnitaryLift.cP w) i b = 0 from (hb i).2, add_zero]⟩
  zero_mem' i := ⟨show localCoordinateHom c w i 0 = 0 from map_zero _, show localCoordinateHom c (UnitaryLift.cP w) i 0 = 0 from map_zero _⟩
  smul_mem' q y h i := by
    have := char0 w
    have := char0 (UnitaryLift.cP w)
    exact ⟨rat_zero (localCoordinateHom c w i) q y (h i).1, rat_zero (localCoordinateHom c (UnitaryLift.cP w) i) q y (h i).2⟩
theorem mem_vanishingAtPlacePair_iff₂ {w : Pl F} {y : c.D.V} :
    y ∈ VoS c w ↔ ∀ i, AutomorphicRepresentationsGL.ev w (c.eV y i) = 0 ∧ AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV y i) = 0 := Iff.rfl
def i1 (w : Pl F) : (Fin 4 → Fv F w) →+ c.D.V := c.eV.symm.toAddMonoidHom.comp (LocalVectorEmbedding w)
def i2 (w : Pl F) : (Fin 4 → Fv F w) →+ c.D.V := c.eV.symm.toAddMonoidHom.comp (T.comp (LocalVectorEmbedding w))
theorem eV_i1 (w : Pl F) (a) : c.eV (i1 c w a) = LocalVectorEmbedding w a := c.eV.apply_symm_apply _
theorem eV_i2 (w : Pl F) (a) : c.eV (i2 c w a) = T (LocalVectorEmbedding w a) := c.eV.apply_symm_apply _
def cwG (w : Pl F) : c.D.G →* MiddleDegreeVanishing.LocalGL4 w :=
  (ArithmeticGroupCohomology.reindexGLFour.toMonoidHom.comp (ArithmeticGroupCohomology.localComponentGL w)).comp ((Subgroup.subtype _).comp c.eG.toMonoidHom)
theorem G1 (w : Pl F) (γ : c.D.G) (a) : γ • i1 c w a = i1 c w ((cwG c w γ).val *ᵥ a) := by
  apply c.eV.injective
  rw [c.groupEquiv_smul, eV_i1, eV_i1, mulVec_localVectorEmbedding, cm_gl]
  rfl
theorem G2 (w : Pl F) (γ : c.D.G) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F)
    (h : (c.eG γ).1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (c.eG γ).1.val = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (a) :
    γ • i2 c w a = i2 c w (AutomorphicRepresentationsGL.ev w (star ν) • ((cwG c w γ)⁻¹.val)ᵀ *ᵥ a) := by
  have e : cm w ((((c.eG γ).1)⁻¹).val)ᵀ = ((cwG c w γ)⁻¹.val)ᵀ := cm_inv w _
  apply c.eV.injective
  rw [c.groupEquiv_smul, eV_i2, eV_i2, mulVec_T _ ν h, mulVec_localVectorEmbedding, e, ← smul_localVectorEmbedding, T_smul, star_star]
def unitaryToSimilitudeGroup : ArithmeticGroupCohomology.UUa F →* MiddleDegreeVanishing.GUa F where
  toFun x := ⟨x.1, 1, by simpa using conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose₂ x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def localGLEmbedding₂ (w : Pl F) (hw : UnitaryLift.cP w ≠ w) : MiddleDegreeVanishing.LocalGL4 w →* c.D.G :=
  c.eG.symm.toMonoidHom.comp (unitaryToSimilitudeGroup.comp (LocallySymmetricDeRham.UnitaryAsFixedPoints.jU w hw))
theorem coe_equiv_localGLEmbedding (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ) : (c.eG (localGLEmbedding₂ c w hw δ)).1 = (LocallySymmetricDeRham.UnitaryAsFixedPoints.jU w hw δ).1 := by
  have : c.eG (localGLEmbedding₂ c w hw δ) = unitaryToSimilitudeGroup (LocallySymmetricDeRham.UnitaryAsFixedPoints.jU w hw δ) := c.eG.apply_symm_apply _
  rw [this]; rfl
theorem localComponent_localGLEmbedding₂ (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ) : cwG c w (localGLEmbedding₂ c w hw δ) = δ := by
  show ArithmeticGroupCohomology.reindexGLFour (ArithmeticGroupCohomology.localComponentGL w (c.eG (localGLEmbedding₂ c w hw δ)).1) = δ
  rw [coe_equiv_localGLEmbedding]
  exact (LocallySymmetricDeRham.UnitaryAsFixedPoints.isLocUU_localUnitaryEmbedding w hw).self δ
theorem localGLEmbedding_smul_eq_mulVec (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : MiddleDegreeVanishing.LocalGL4 w) (a) :
    localGLEmbedding₂ c w hw δ • i1 c w a = i1 c w (δ.val *ᵥ a) := by rw [G1, localComponent_localGLEmbedding₂]
theorem localGLEmbedding_smul_eq_inv_transpose_mulVec (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : MiddleDegreeVanishing.LocalGL4 w) (a) :
    localGLEmbedding₂ c w hw δ • i2 c w a = i2 c w ((δ⁻¹.val)ᵀ *ᵥ a) := by
  rw [G2 c w _ 1 (by rw [coe_equiv_localGLEmbedding, one_smul]; exact conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose₂ _ (LocallySymmetricDeRham.UnitaryAsFixedPoints.jU w hw δ).2), localComponent_localGLEmbedding₂]
  simp
theorem ev_mulVec (p : Pl F) (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (x : FiniteAdelicVectors F) (i) :
    AutomorphicRepresentationsGL.ev p ((g.val *ᵥ x) i) = ((ArithmeticGroupCohomology.localComponentGL p g).val *ᵥ fun k => AutomorphicRepresentationsGL.ev p (x k)) i :=
  RingHom.map_mulVec (AutomorphicRepresentationsGL.ev p) g.val x i
theorem localGLEmbedding_smul_of_vanishing (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : MiddleDegreeVanishing.LocalGL4 w) (z) (hz : z ∈ VoS c w) : localGLEmbedding₂ c w hw δ • z = z := by
  apply c.eV.injective
  rw [c.groupEquiv_smul, coe_equiv_localGLEmbedding]
  funext i
  refine AutomorphicRepresentationsGL.ext_ev fun p => ?_
  rw [ev_mulVec]
  by_cases h1 : p = w
  · subst h1
    have : (fun k => AutomorphicRepresentationsGL.ev p (c.eV z k)) = 0 := funext fun k => (hz k).1
    rw [this, mulVec_zero]; exact ((hz i).1).symm
  by_cases h2 : p = UnitaryLift.cP w
  · subst h2
    have : (fun k => AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV z k)) = 0 := funext fun k => (hz k).2
    rw [this, mulVec_zero]; exact ((hz i).2).symm
  have h3 : ArithmeticGroupCohomology.localComponentGL p (LocallySymmetricDeRham.UnitaryAsFixedPoints.jU w hw δ).1 = 1 := ArithmeticGroupCohomology.reindexGLFour.injective (by
    rw [map_one]; exact (LocallySymmetricDeRham.UnitaryAsFixedPoints.isLocUU_localUnitaryEmbedding w hw).other δ p h1 h2)
  rw [h3]
  simp
theorem cw0 (w : Pl F) (γ : c.D.G) (z) (hz : z ∈ VoS c w) : γ • z ∈ VoS c w := fun i => by
  rw [c.groupEquiv_smul, ev_mulVec, ev_mulVec]
  have h1 : (fun k => AutomorphicRepresentationsGL.ev w (c.eV z k)) = 0 := funext fun k => (hz k).1
  have h2 : (fun k => AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV z k)) = 0 := funext fun k => (hz k).2
  rw [h1, h2, mulVec_zero, mulVec_zero]
  exact ⟨rfl, rfl⟩
theorem form_inv (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (x y : FiniteAdelicVectors F) :
    star (g.val *ᵥ x) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ (g.val *ᵥ y)) = star x ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ y) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]
theorem sim_inc (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : MiddleDegreeVanishing.LocalGL4 w) (y y') :
    c.D.ψ (localGLEmbedding₂ c w hw δ • y) (localGLEmbedding₂ c w hw δ • y') = c.D.ψ y y' := by
  rw [c.ψ_eq, c.ψ_eq, c.groupEquiv_smul, c.groupEquiv_smul, coe_equiv_localGLEmbedding,
    form_inv _ (conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose₂ _ (LocallySymmetricDeRham.UnitaryAsFixedPoints.jU w hw δ).2)]
end ModularityOverCMFields.LocallySupportedAdeles
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
theorem le_exp {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_le
  have e := WithZero.exp_log h0
  generalize WithZero.log x = m at e
  subst e
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  exact WithZero.exp_le_exp.2 (by omega)
section loc
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
theorem scale (a : MiddleDegreeVanishing.VLf u) : ∃ n : ℕ, ∀ s : DefiniteUnitaryGroup.Ew E u, Valued.v s ≤ WithZero.exp (-(n : ℤ)) → MiddleDegreeVanishing.IsIntegralVector₄ (s • a) := by
  refine ⟨∑ i, (WithZero.log (Valued.v (a i))).toNat, fun s hs i => ?_⟩
  set n := ∑ i, (WithZero.log (Valued.v (a i))).toNat with hn
  have hb : Valued.v (a i) ≤ WithZero.exp (n : ℤ) := by
    by_cases h0 : Valued.v (a i) = 0
    · rw [h0]; exact zero_le
    have h1 : (WithZero.log (Valued.v (a i))).toNat ≤ n :=
      Finset.single_le_sum (f := fun i => (WithZero.log (Valued.v (a i))).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← WithZero.exp_log h0]
    exact WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (WithZero.log (Valued.v (a i))); omega)
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  calc _ ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (n : ℤ) := by gcongr
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
theorem int_mul {M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} (hM : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ M) {a : MiddleDegreeVanishing.VLf u} (ha : MiddleDegreeVanishing.IsIntegralVector₄ a) :
    MiddleDegreeVanishing.IsIntegralVector₄ (M *ᵥ a) := fun i => by
  show Valued.v (∑ k, M i k * a k) ≤ 1
  refine Valuation.map_sum_le Valued.v fun k _ => ?_
  rw [map_mul]
  exact mul_le_one' (hM i k) (ha k)
theorem int_sub {a b : MiddleDegreeVanishing.VLf u} (ha : MiddleDegreeVanishing.IsIntegralVector₄ a) (hb : MiddleDegreeVanishing.IsIntegralVector₄ b) : MiddleDegreeVanishing.IsIntegralVector₄ (a - b) := fun i => by
  show Valued.v (a i - b i) ≤ 1
  exact Valuation.map_sub_le Valued.v (ha i) (hb i)
theorem int_back {δ : MiddleDegreeVanishing.LocalGL4 u} (h : δ ∈ UnitarySimilitudeShimura.KOs u 4) (a : MiddleDegreeVanishing.VLf u) : MiddleDegreeVanishing.IsIntegralVector₄ (δ.val *ᵥ a) ↔ MiddleDegreeVanishing.IsIntegralVector₄ a := by
  obtain ⟨h1, h2⟩ := (UnitarySimilitudeShimura.B1.mem_integralGL₂ u 4).1 h
  refine ⟨fun ha => ?_, int_mul h1⟩
  have := int_mul h2 ha
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
theorem int_back' {δ : MiddleDegreeVanishing.LocalGL4 u} (h : δ ∈ UnitarySimilitudeShimura.KOs u 4) (a : MiddleDegreeVanishing.VLf u) : MiddleDegreeVanishing.IsIntegralVector₄ ((δ⁻¹.val)ᵀ *ᵥ a) ↔ MiddleDegreeVanishing.IsIntegralVector₄ a := by
  obtain ⟨h1, h2⟩ := (UnitarySimilitudeShimura.B1.mem_integralGL₂ u 4).1 h
  have t1 : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (δ.val)ᵀ := fun i j => h1 j i
  have t2 : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (δ⁻¹.val)ᵀ := fun i j => h2 j i
  refine ⟨fun ha => ?_, int_mul t2⟩
  have := int_mul t1 ha
  rwa [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one, one_mulVec] at this
theorem int_nat {n : ℕ} (hu : Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew E u) = 1) {a : MiddleDegreeVanishing.VLf u} (h : MiddleDegreeVanishing.IsIntegralVector₄ (n • a)) : MiddleDegreeVanishing.IsIntegralVector₄ a := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, hu, one_mul] at this
theorem lev_mem {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {L : MiddleDegreeVanishing.SplitPlaceIdempotents₂ D.O D.I} {j : D.I}
    (W : MiddleDegreeVanishing.SG.LocalDataAtPlace₂ D L j u) (i : MiddleDegreeVanishing.SG.Lev D) (hr : Fin i.r → False) (hu : Valued.v ((i.n : ℕ) : DefiniteUnitaryGroup.Ew E u) = 1)
    {δ : MiddleDegreeVanishing.LocalGL4 u} (hδ : δ ∈ UnitarySimilitudeShimura.KOs u 4) : W.inc δ ∈ i.K := by
  have hn : 0 < i.n := by have := i.hn; omega
  refine ⟨fun y => ?_, fun q => ?_, fun s => (hr s).elim⟩
  · obtain ⟨a, b, z, hz, rfl⟩ := W.dec y
    rw [smul_add, smul_add, W.inc₁, W.inc₂, W.inc₀ δ z hz, W.mem _ _ _ hz, W.mem _ _ _ hz, int_back hδ, int_back' hδ]
  · set y : D.V := ((i.n : ℚ))⁻¹ • D.e q with hy
    have hy1 : i.n • y = D.e q := by
      rw [hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    obtain ⟨a, b, z, hz, e⟩ := W.dec y
    have hm : W.ι₁ (i.n • a) + W.ι₂ (i.n • b) + i.n • z ∈ D.Λ := by
      rw [map_nsmul, map_nsmul, ← smul_add, ← smul_add, ← e, hy1]; exact D.e_mem q
    obtain ⟨ha, hb, -⟩ := (W.mem _ _ _ (nsmul_mem hz _)).1 hm
    have ha' := int_nat hu ha
    have hb' := int_nat hu hb
    have e2 : W.inc δ • y - y = W.ι₁ (δ.val *ᵥ a - a) + W.ι₂ ((δ⁻¹.val)ᵀ *ᵥ b - b) + 0 := by
      rw [e, smul_add, smul_add, W.inc₁, W.inc₂, W.inc₀ δ z hz, map_sub, map_sub]; abel
    rw [e2, W.mem _ _ _ (zero_mem _)]
    exact ⟨int_sub ((int_back hδ a).2 ha') ha', int_sub ((int_back' hδ b).2 hb') hb', D.Λ.zero_mem⟩
end loc
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F)
theorem localVectorEmbedding_mem_adelicLattice {w : Pl F} (g : IsStandardLatticeAt₂ (LL c) w) {a : MiddleDegreeVanishing.VLf w} (h : MiddleDegreeVanishing.IsIntegralVector₄ a) : LocalVectorEmbedding w a ∈ LL c :=
  g.sup _ (fun i => by rw [ev_localVectorEmbedding]; exact h _) fun p hp i => ev_localVectorEmbedding_of_ne hp _ _
theorem map_localVectorEmbedding_mem_adelicLattice {w : Pl F} (g : IsStandardLatticeAt₂ (LL c) (UnitaryLift.cP w)) {a : MiddleDegreeVanishing.VLf w} (h : MiddleDegreeVanishing.IsIntegralVector₄ a) : T (LocalVectorEmbedding w a) ∈ LL c :=
  g.sup _ (fun i => by rw [T_apply, val_star, ev_localVectorEmbedding]; exact h _) fun p hp i =>
    ev_involution_localVectorEmbedding_of_ne (fun e => hp (by rw [← e]; exact (AutomorphyLiftingStatement.cPl_cPl p).symm)) _ _
theorem mem_dec {w : Pl F} (hw : UnitaryLift.cP w ≠ w) (g0 : IsStandardLatticeAt₂ (LL c) w) (g1 : IsStandardLatticeAt₂ (LL c) (UnitaryLift.cP w)) (a b : MiddleDegreeVanishing.VLf w)
    (z : c.D.V) (hz : z ∈ VoS c w) :
    i1 c w a + i2 c w b + z ∈ c.D.Λ ↔ MiddleDegreeVanishing.IsIntegralVector₄ a ∧ MiddleDegreeVanishing.IsIntegralVector₄ b ∧ z ∈ c.D.Λ := by
  constructor
  · intro h
    have hx := (map_mem_adelicLattice_iff c).2 h
    rw [map_add, map_add, eV_i1, eV_i2] at hx
    have ha : MiddleDegreeVanishing.IsIntegralVector₄ a := fun q => by
      have := g0.int _ hx (ArithmeticGroupCohomology.ix4.symm q)
      rw [Pi.add_apply, Pi.add_apply, (AutomorphicRepresentationsGL.ev w).map_add, (AutomorphicRepresentationsGL.ev w).map_add, ev_localVectorEmbedding, ev_involution_localVectorEmbedding_of_ne hw, (hz _).1, Equiv.apply_symm_apply,
        add_zero, add_zero] at this
      exact this
    have hb : MiddleDegreeVanishing.IsIntegralVector₄ b := fun q => by
      have := g1.int _ hx (ArithmeticGroupCohomology.ix4.symm q).swap
      rw [Pi.add_apply, Pi.add_apply, (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w)).map_add, (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w)).map_add, ev_localVectorEmbedding_of_ne hw, zero_add, (hz _).2, add_zero, T_apply, val_star,
        ev_localVectorEmbedding, Sum.swap_swap, Equiv.apply_symm_apply] at this
      exact this
    refine ⟨ha, hb, ?_⟩
    have e : z = (i1 c w a + i2 c w b + z) - i1 c w a - i2 c w b := by abel
    rw [e]
    exact sub_mem (sub_mem h ((map_mem_adelicLattice_iff c).1 (by rw [eV_i1]; exact localVectorEmbedding_mem_adelicLattice c g0 ha)))
      ((map_mem_adelicLattice_iff c).1 (by rw [eV_i2]; exact map_localVectorEmbedding_mem_adelicLattice c g1 hb))
  · rintro ⟨ha, hb, hz'⟩
    exact add_mem (add_mem ((map_mem_adelicLattice_iff c).1 (by rw [eV_i1]; exact localVectorEmbedding_mem_adelicLattice c g0 ha))
      ((map_mem_adelicLattice_iff c).1 (by rw [eV_i2]; exact map_localVectorEmbedding_mem_adelicLattice c g1 hb))) hz'
theorem nat_pow_smul_eq_integer_pow_smul (x : FiniteAdelicVectors F) (l n : ℕ) : (l ^ n) • x = ga ((l : 𝓞 F) ^ n) • x := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  simp
theorem valuation_pow_le_exp_neg (n : ℕ) {v : Pl F} {t : 𝓞 F} (h : Valued.v (cf v t) ≤ WithZero.exp (-1 : ℤ)) :
    Valued.v (AutomorphicRepresentationsGL.ev v (ga (t ^ n))) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [ev_integerToAdele, map_pow, map_pow]
  calc _ ≤ WithZero.exp (-1 : ℤ) ^ n := pow_le_pow_left' h n
    _ = _ := by rw [← WithZero.exp_nsmul]; simp
theorem integer_smul_map_localVectorEmbedding (t : 𝓞 F) (w : Pl F) (a) : ga t • T (LocalVectorEmbedding w a) = T (LocalVectorEmbedding w (AutomorphicRepresentationsGL.ev w (star (ga t)) • a)) := by
  rw [← smul_localVectorEmbedding, T_smul, star_star]
def mkW (L : MiddleDegreeVanishing.SplitPlaceIdempotents₂ c.D.O c.D.I) (j : c.D.I) (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (deg : MiddleDegreeVanishing.DegOne w L.l)
    (g0 : IsStandardLatticeAt₂ (LL c) w) (g1 : IsStandardLatticeAt₂ (LL c) (UnitaryLift.cP w))
    (hl : Valued.v (cf w (L.l : 𝓞 F)) ≤ WithZero.exp (-1 : ℤ))
    (hl' : Valued.v (cf (UnitaryLift.cP w) (L.l : 𝓞 F)) ≤ WithZero.exp (-1 : ℤ))
    (h₁ : Valued.v (cf w (c.eO (1 - L.e j))) ≤ WithZero.exp (-1 : ℤ))
    (h₂ : Valued.v (cf (UnitaryLift.cP w) (c.eO (1 - L.e (L.c j)))) ≤ WithZero.exp (-1 : ℤ))
    (hoff : ∀ z ∈ VoS c w, ∃ b : c.D.O, L.IsUnitAtPlace₂ j b ∧ L.IsUnitAtPlace₂ (L.c j) b ∧ b • z ∈ c.D.Λ) : MiddleDegreeVanishing.SG.LocalDataAtPlace₂ c.D L j w where
  deg := deg
  ι₁ := i1 c w
  ι₂ := i2 c w
  Vo := VoS c w
  dec y := by
    obtain ⟨a, b, h⟩ := dec_AX hw (c.eV y)
    refine ⟨a, b, y - i1 c w a - i2 c w b, fun i => ?_, by abel⟩
    rw [map_sub, map_sub, eV_i1, eV_i2]
    exact h i
  mem := fun a b z hz => mem_dec c hw g0 g1 a b z hz
  pr₁ a := by
    obtain ⟨n, hn⟩ := scale a
    refine ⟨n, (map_mem_adelicLattice_iff c).1 ?_, (map_mem_adelicLattice_iff c).1 ?_⟩
    · rw [map_nsmul, eV_i1, nat_pow_smul_eq_integer_pow_smul, smul_localVectorEmbedding]
      exact localVectorEmbedding_mem_adelicLattice c g0 (hn _ (valuation_pow_le_exp_neg n hl))
    · rw [eV_smul, eV_i1, map_pow, smul_localVectorEmbedding]
      exact localVectorEmbedding_mem_adelicLattice c g0 (hn _ (valuation_pow_le_exp_neg n h₁))
  pr₂ a := by
    obtain ⟨n, hn⟩ := scale a
    refine ⟨n, (map_mem_adelicLattice_iff c).1 ?_, (map_mem_adelicLattice_iff c).1 ?_⟩
    · rw [map_nsmul, eV_i2, nat_pow_smul_eq_integer_pow_smul, integer_smul_map_localVectorEmbedding]
      exact map_localVectorEmbedding_mem_adelicLattice c g1 (hn _ (by
        have := valuation_pow_le_exp_neg n hl'
        rwa [← val_star' ] at this))
    · rw [eV_smul, eV_i2, map_pow, integer_smul_map_localVectorEmbedding]
      exact map_localVectorEmbedding_mem_adelicLattice c g1 (hn _ (by
        have := valuation_pow_le_exp_neg n h₂
        rwa [← val_star'] at this))
  off := hoff
  inc := localGLEmbedding₂ c w hw
  inc₁ := localGLEmbedding_smul_eq_mulVec c w hw
  inc₂ := localGLEmbedding_smul_eq_inv_transpose_mulVec c w hw
  inc₀ := localGLEmbedding_smul_of_vanishing c w hw
  sim := sim_inc c w hw
  cw := cwG c w
  cw₁ := G1 c w
  cw₂ γ := by
    obtain ⟨ν, h⟩ := (c.eG γ).2
    exact ⟨_, G2 c w γ _ h⟩
  cw₀ γ z hz := cw0 c w γ z hz
end ModularityOverCMFields.LocallySupportedAdeles
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F)
structure PS (l : ℕ) (u : c.D.I → Pl F) (e : c.D.I → 𝓞 F) : Prop where
  hl : l.Prime
  card : Fintype.card c.D.I = Module.finrank ℤ (𝓞 F)
  inj : Function.Injective u
  mem : ∀ j, (l : 𝓞 F) ∈ (u j).asIdeal
  cardResidueField₂ : ∀ j, Nat.card (𝓞 F ⧸ (u j).asIdeal) = l
  conjugation₂ : ∀ j, UnitaryLift.cP (u j) = u (c.D.cI j)
  cc : ∀ j, c.D.cI (c.D.cI j) = j
  idem : ∀ j j', e j' - (if j = j' then 1 else 0) ∈ (u j).asIdeal
variable {c} {l : ℕ} {u : c.D.I → Pl F} {e : c.D.I → 𝓞 F}
theorem PS.e_in (P : PS c l u e) {j j' : c.D.I} (h : j ≠ j') : e j' ∈ (u j).asIdeal := by
  simpa [h] using P.idem j j'
theorem PS.e_one (P : PS c l u e) (j : c.D.I) : e j - 1 ∈ (u j).asIdeal := by
  simpa using P.idem j j
theorem PS.e_not (P : PS c l u e) (j : c.D.I) : e j ∉ (u j).asIdeal := fun h => (u j).isPrime.ne_top
  ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h (P.e_one j)))
theorem PS.dvd (P : PS c l u e) {x : 𝓞 F} (hx : ∀ j, x ∈ (u j).asIdeal) : ∃ b, x = l * b :=
  mem_l P.card P.hl P.inj P.mem P.cardResidueField₂ hx
theorem equiv_star_eq_ringOfIntegersComplexConj (b : c.D.O) : c.eO (star b) = IsCMField.ringOfIntegersComplexConj F (c.eO b) :=
  RingOfIntegers.ext (c.orderEquiv_star b)
def mkL (P : PS c l u e) : MiddleDegreeVanishing.SplitPlaceIdempotents₂ c.D.O c.D.I where
  l := l
  prime := P.hl
  c := c.D.cI
  cc := P.cc
  c_ne := c.D.cI_ne
  e j := c.eO.symm (e j)
  e_sum := by
    obtain ⟨b, hb⟩ := P.dvd (x := ∑ j, e j - 1) fun j' => by
      have h : ∑ j, e j - 1 = ∑ j, (e j - if j' = j then 1 else 0) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [h]
      exact Ideal.sum_mem _ fun j _ => P.idem j' j
    refine ⟨c.eO.symm b, c.eO.injective ?_⟩
    simp only [map_sum, map_add, map_one, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    linear_combination hb
  e_orth w w' h := by
    obtain ⟨b, hb⟩ := P.dvd (x := e w * e w') fun j => by
      by_cases h1 : j = w
      · subst h1; exact Ideal.mul_mem_left _ _ (P.e_in h)
      · exact Ideal.mul_mem_right _ _ (P.e_in h1)
    refine ⟨c.eO.symm b, c.eO.injective ?_⟩
    simp only [map_mul, map_natCast, RingEquiv.apply_symm_apply]
    exact hb
  e_star w := by
    obtain ⟨b, hb⟩ := P.dvd (x := IsCMField.ringOfIntegersComplexConj F (e w) - e (c.D.cI w)) fun j => by
      have hA : e w - (if c.D.cI j = w then 1 else 0) ∈ (UnitaryLift.cP (u j)).asIdeal := by
        rw [P.conjugation₂]; exact P.idem _ _
      have hA' : IsCMField.ringOfIntegersComplexConj F (e w - (if c.D.cI j = w then 1 else 0)) ∈ (u j).asIdeal := hA
      have hB := P.idem j (c.D.cI w)
      have ht : (j = c.D.cI w) ↔ c.D.cI j = w :=
        ⟨fun h => by rw [h, P.cc], fun h => by rw [← h, P.cc]⟩
      have e1 : (if j = c.D.cI w then (1 : 𝓞 F) else 0) = if c.D.cI j = w then 1 else 0 := by simp only [ht]
      rw [e1] at hB
      have e2 : IsCMField.ringOfIntegersComplexConj F (e w) - e (c.D.cI w) =
          IsCMField.ringOfIntegersComplexConj F (e w - (if c.D.cI j = w then 1 else 0)) -
            (e (c.D.cI w) - if c.D.cI j = w then 1 else 0) := by
        rw [map_sub]
        split_ifs <;> simp
      rw [e2]
      exact sub_mem hA' hB
    refine ⟨c.eO.symm b, c.eO.injective ?_⟩
    rw [equiv_star_eq_ringOfIntegersComplexConj]
    simp only [map_add, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    linear_combination hb
  split w b := by
    obtain ⟨n, hn⟩ := int_rep P.hl (P.cardResidueField₂ w) (c.eO b)
    obtain ⟨b₀, hb⟩ := P.dvd (x := (c.eO b - n) * e w) fun j => by
      by_cases h1 : j = w
      · subst h1; exact Ideal.mul_mem_right _ _ hn
      · exact Ideal.mul_mem_left _ _ (P.e_in h1)
    refine ⟨n, c.eO.symm b₀, c.eO.injective ?_⟩
    simp only [map_add, map_mul, map_natCast, map_intCast, RingEquiv.apply_symm_apply]
    linear_combination hb
  e_ne w b h := by
    have h2 := congrArg c.eO h
    simp only [map_mul, map_natCast, RingEquiv.apply_symm_apply] at h2
    exact P.e_not w (by rw [h2]; exact Ideal.mul_mem_right _ _ (P.mem w))
theorem mkL_e (P : PS c l u e) (j) : c.eO ((mkL P).e j) = e j := c.eO.apply_symm_apply _
theorem unit_of_notMem_asIdeal (P : PS c l u e) {j : c.D.I} {b : c.D.O} (h : c.eO b ∉ (u j).asIdeal) : (mkL P).IsUnitAtPlace₂ j b := fun b' h' => by
  have h2 := congrArg c.eO h'
  rw [map_mul, map_mul, mkL_e, map_natCast] at h2
  have h3 : c.eO b * e j ∈ (u j).asIdeal := by
    rw [h2]; exact Ideal.mul_mem_right _ _ (P.mem j)
  exact ((u j).isPrime.mem_or_mem h3).elim h (P.e_not j)
end ModularityOverCMFields.LocallySupportedAdeles
end
end
section
open NumberField Matrix IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : MiddleDegreeVanishing.UnitarySimilitudeSetting F} {l : ℕ} {u : c.D.I → Pl F} {e : c.D.I → 𝓞 F}
theorem W_at (P : PS c l u e) {N C : ℕ} (hN : ∀ x ∈ IntegralAdelicLattice₃ F, N • x ∈ LL c) (hC : ∀ x ∈ LL c, C • x ∈ IntegralAdelicLattice₃ F)
    (hcop : l.Coprime (N * C)) (hs : MiddleDegreeVanishing.SplitsCompletelyIn F l) (j : c.D.I) :
    ∃ W : MiddleDegreeVanishing.SG.LocalDataAtPlace₂ c.D (mkL P) j (u j),
      (∀ (jl : GL (Fin 4) (AdelicSymplecticBasics.Fv F (u j)) →* ArithmeticGroupCohomology.UUa F), ArithmeticGroupCohomology.IsUnitaryLocalEmbedding (u j) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1) ∧
      ∀ (n t : ℕ) (hn : 10 ≤ n) (ht : 4 ≤ t), ¬ l ∣ n → ∀ δ ∈ UnitarySimilitudeShimura.KOs (u j) 4,
        W.inc δ ∈ (MiddleDegreeVanishing.principalLevelOfType₂ c.D n t (by omega) ht).K := by
  have hc : UnitaryLift.cP (u j) = u (c.D.cI j) := P.conjugation₂ j
  have hw : UnitaryLift.cP (u j) ≠ u j := by rw [hc]; exact P.inj.ne (c.D.cI_ne j)
  have m1 := P.mem j
  have m2 : (l : 𝓞 F) ∈ (UnitaryLift.cP (u j)).asIdeal := by rw [hc]; exact P.mem _
  have g0 := isStandardLatticeAt_of_coprime₂ hN hC hcop m1
  have g1 := isStandardLatticeAt_of_coprime₂ hN hC hcop m2
  have vl : ∀ v : Pl F, (l : 𝓞 F) ∈ v.asIdeal → Valued.v (cf v (l : 𝓞 F)) = WithZero.exp (-1 : ℤ) := fun v hv => by
    rw [map_natCast]; exact (hs v hv).2
  have hoff : ∀ z ∈ VoS c (u j), ∃ b : c.D.O, (mkL P).IsUnitAtPlace₂ j b ∧ (mkL P).IsUnitAtPlace₂ ((mkL P).c j) b ∧ b • z ∈ c.D.Λ := by
    intro z hz
    have i1 : e (c.D.cI j) ∈ (u j).asIdeal := P.e_in (c.D.cI_ne j).symm
    have i2 : e j ∈ (u (c.D.cI j)).asIdeal := P.e_in (c.D.cI_ne j)
    have not0 : e j + e (c.D.cI j) ∉ (u j).asIdeal := fun h =>
      P.e_not j (by simpa using sub_mem h i1)
    have not1 : e j + e (c.D.cI j) ∉ (UnitaryLift.cP (u j)).asIdeal := fun h => by
      rw [hc] at h
      exact P.e_not (c.D.cI j) (by simpa using sub_mem h i2)
    have hε : ∀ v : Pl F, (l : 𝓞 F) ∈ v.asIdeal → v ≠ u j → v ≠ UnitaryLift.cP (u j) →
        Valued.v (cf v (e j + e (c.D.cI j))) ≤ Valued.v (cf v (l : 𝓞 F)) := fun v hv v0 v1 => by
      obtain ⟨p, rfl⟩ := exists_eq_place_of_mem_asIdeal P.card P.hl P.inj P.mem P.cardResidueField₂ v hv
      rw [vl _ hv]
      refine le_exp (valuation_integerToLocal_lt_one (Ideal.add_mem _ (P.e_in fun h => v0 (by rw [h])) (P.e_in fun h => v1 (by rw [hc, h]))))
    obtain ⟨n, h0, hn⟩ := c.D.tors z
    obtain ⟨b, b0, b1, hb⟩ := off_AX (integer_smul_mem_adelicLattice c) hN hC P.hl hcop m1 m2 _ not0 not1 hε (c.eV z) hz
      ⟨n, h0, by rw [← map_nsmul]; exact (map_mem_adelicLattice_iff c).2 hn⟩
    refine ⟨c.eO.symm b, unit_of_notMem_asIdeal P (by rwa [c.eO.apply_symm_apply]),
      unit_of_notMem_asIdeal P (j := c.D.cI j) (by rw [c.eO.apply_symm_apply, ← hc]; exact b1), (map_mem_adelicLattice_iff c).1 ?_⟩
    rw [eV_smul, c.eO.apply_symm_apply]
    exact hb
  refine ⟨mkW c (mkL P) j (u j) hw ⟨P.cardResidueField₂ j, (hs _ m1).2⟩ g0 g1 (vl _ m1).le (vl _ m2).le ?_ ?_ hoff, ?_, ?_⟩
  · refine le_exp (valuation_integerToLocal_lt_one ?_)
    rw [map_sub, map_one, mkL_e, ← neg_sub]
    exact neg_mem (P.e_one j)
  · refine le_exp (valuation_integerToLocal_lt_one ?_)
    rw [map_sub, map_one, mkL_e, hc, ← neg_sub]
    exact neg_mem (P.e_one _)
  · intro jl hjl δ
    have e' := (LocallySymmetricDeRham.localUnitaryEmbedding_holds F (u j) hw).unique (LocallySymmetricDeRham.UnitaryAsFixedPoints.isLocUU_localUnitaryEmbedding _ hw) hjl
    show (c.eG (localGLEmbedding₂ c (u j) hw δ)).1 = _
    rw [coe_equiv_localGLEmbedding, e']
  · intro n t hn ht hd δ hδ
    refine lev_mem _ _ Fin.elim0 ?_ hδ
    show Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew F (u j)) = 1
    rw [← map_natCast (cf (u j))]
    exact valuation_integerToLocal_eq_one (nat_not_mem ((Nat.Prime.coprime_iff_not_dvd P.hl).2 hd) m1)
theorem datum_discriminant_ne_zero₃ (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) : c.D.dis ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast c.D.dZ_ne_zero) (Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun j' h => ?_)
  exact sub_ne_zero.2 fun e => (Finset.mem_erase.1 h).1 (c.D.sep e).symm
theorem discriminant_mem_of_sub_mem (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (J : Ideal (𝓞 c.k)) {j j' : c.D.I} (h : j ≠ j') (hd : c.D.τ j c.D.α - c.D.τ j' c.D.α ∈ J) :
    c.D.dis ∈ J := by
  obtain ⟨q, hq⟩ : c.D.τ j c.D.α - c.D.τ j' c.D.α ∣ ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩)
  obtain ⟨q', hq'⟩ : ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α) ∣
      ∏ j, ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α) :=
    Finset.dvd_prod_of_mem (fun j => ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α)) (Finset.mem_univ j)
  show (c.D.dZ : 𝓞 c.k) * _ ∈ J
  rw [hq', hq]
  exact J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_right _ hd))
end ModularityOverCMFields.LocallySupportedAdeles
open ModularityOverCMFields.LocallySupportedAdeles in
theorem MiddleDegreeVanishing.locEnd : MiddleDegreeVanishing.LocEnd := by
  intro F _ _ _ c _
  have tors : ∀ y : FiniteAdelicVectors F, ∃ n : ℕ, 0 < n ∧ n • y ∈ LL c := fun y => by
    obtain ⟨n, h0, h⟩ := c.D.tors (c.eV.symm y)
    refine ⟨n, h0, ?_⟩
    have := (map_mem_adelicLattice_iff c).2 h
    rwa [map_nsmul, c.eV.apply_symm_apply] at this
  obtain ⟨N, C, hN0, hC0, hN, hC⟩ := lat_bounds (LL c) c.Λ_open c.Λ_cpt tors
  have hA : Ideal.absNorm (Ideal.span {c.D.dis}) ≠ 0 := fun h => by
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h; exact datum_discriminant_ne_zero₃ c h
  refine ⟨(N * C).primeFactors ∪ (Ideal.absNorm (Ideal.span {c.D.dis})).primeFactors, fun l hl hb hs R _ _ s hlR => ?_⟩
  have hcop : l.Coprime (N * C) := (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => hb (Finset.mem_union_left _
    (Nat.mem_primeFactors.2 ⟨hl, h, (mul_pos hN0 hC0).ne'⟩))
  have hcop2 : l.Coprime (Ideal.absNorm (Ideal.span {c.D.dis})) := (Nat.Prime.coprime_iff_not_dvd hl).2 fun h =>
    hb (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hl, h, hA⟩))
  let f : c.D.I → (𝓞 F →+* R) := fun j => (s.comp (c.D.τ j)).comp (c.eO.symm : 𝓞 F →+* c.D.O)
  have fl : ∀ j, f j (l : 𝓞 F) ∈ maximalIdeal R := fun j => by rw [map_natCast]; exact hlR
  have hbot : ∀ j, Ideal.comap (f j) (maximalIdeal R) ≠ ⊥ := fun j h => by
    have h1 : (l : 𝓞 F) ∈ Ideal.comap (f j) (maximalIdeal R) := fl j
    rw [h, Ideal.mem_bot] at h1
    exact hl.ne_zero (by exact_mod_cast h1)
  let u : c.D.I → Pl F := fun j => ⟨Ideal.comap (f j) (maximalIdeal R), Ideal.comap_isPrime _ _, hbot j⟩
  have hmem : ∀ j, (l : 𝓞 F) ∈ (u j).asIdeal := fl
  have hcrd : ∀ j, Nat.card (𝓞 F ⧸ (u j).asIdeal) = l := fun j => (hs (u j) (hmem j)).1
  have hinj : Function.Injective u := by
    intro j j' hjj
    by_contra hne
    have heq : (u j).asIdeal = (u j').asIdeal := congrArg _ hjj
    obtain ⟨n, hn⟩ := int_rep hl (hcrd j) (c.eO c.D.α)
    have a1 : f j (c.eO c.D.α - n) ∈ maximalIdeal R := hn
    have a2 : f j' (c.eO c.D.α - n) ∈ maximalIdeal R :=
      (show c.eO c.D.α - n ∈ (u j').asIdeal from heq ▸ hn)
    have a3 := sub_mem a1 a2
    have a4 : s (c.D.τ j c.D.α - c.D.τ j' c.D.α) ∈ maximalIdeal R := by
      have e1 : ∀ q, f q (c.eO c.D.α) = s (c.D.τ q c.D.α) := fun q => by
        show s (c.D.τ q (c.eO.symm (c.eO c.D.α))) = _
        rw [c.eO.symm_apply_apply]
      rw [map_sub, map_sub, e1, e1, map_intCast, map_intCast, sub_sub_sub_cancel_right] at a3
      rwa [map_sub]
    have a5 := discriminant_mem_of_sub_mem c (Ideal.comap s (maximalIdeal R)) hne a4
    refine cop_false (Ideal.comap s (maximalIdeal R)) (Ideal.comap_ne_top _ (maximalIdeal.isMaximal R).ne_top) hcop2 ?_ ?_
    · show s (l : 𝓞 c.k) ∈ maximalIdeal R
      rw [map_natCast]; exact hlR
    · exact (Ideal.span_singleton_le_iff_mem _).2 a5 (Ideal.absNorm_mem _)
  have hcnj : ∀ j, UnitaryLift.cP (u j) = u (c.D.cI j) := fun j => IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => by
    have e1 : f (c.D.cI j) x = f j (IsCMField.ringOfIntegersComplexConj F x) := by
      show s (c.D.τ (c.D.cI j) (c.eO.symm x)) = s (c.D.τ j (c.eO.symm (IsCMField.ringOfIntegersComplexConj F x)))
      rw [c.D.τ_c]
      congr 2
      exact c.eO.injective (by rw [equiv_star_eq_ringOfIntegersComplexConj]; simp)
    show f j (IsCMField.ringOfIntegersComplexConj F x) ∈ maximalIdeal R ↔ f (c.D.cI j) x ∈ maximalIdeal R
    rw [e1])
  have hcc : ∀ j, c.D.cI (c.D.cI j) = j := fun j => c.D.sep (by
    show c.D.τ (c.D.cI (c.D.cI j)) c.D.α = c.D.τ j c.D.α
    rw [c.D.τ_c, c.D.τ_c, star_star])
  have hcard : Fintype.card c.D.I = Module.finrank ℤ (𝓞 F) :=
    c.D.cardI.trans (LinearEquiv.finrank_eq c.eO.toAddEquiv.toIntLinearEquiv)
  obtain ⟨e, he⟩ := exists_chinese_remainder_delta hinj
  have P : PS c l u e := ⟨hl, hcard, hinj, hmem, hcrd, hcnj, hcc, he⟩
  refine ⟨mkL P, u, rfl, ⟨hlR, fun _ => rfl, fun j j' => ?_⟩, fun j => ⟨hmem j, ?_, fun j' h => ?_⟩, hcnj, hinj,
    fun j => W_at P hN hC hcop hs j⟩
  · have h1 : f j (e j' - if j = j' then 1 else 0) ∈ maximalIdeal R := he j j'
    have h2 : s (c.D.τ j ((mkL P).e j')) = f j (e j') := rfl
    rw [h2]
    rw [map_sub] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  · rw [mkL_e]; exact P.e_one j
  · rw [mkL_e]; exact P.e_in h.symm
end
end
