import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
class CHaus (T : Type) [TopologicalSpace T] : Prop extends CompactSpace T, T2Space T
abbrev SpecContinuousFunctions (T : Type) [TopologicalSpace T] : SmallScheme₂ := Sp C(T, ℂ)
section
variable {T T' T'' : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace T''] {X Y : SmallScheme₂}
def spc (φ : C(T', T)) : SpecContinuousFunctions T' ⟶ SpecContinuousFunctions T := specMapOfRingHom₂ (ContinuousMap.compRightAlgHom ℂ ℂ φ).toRingHom
def evalPoint (t : T) : Sp ℂ ⟶ SpecContinuousFunctions T := specMapOfRingHom₂ (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom
variable (T) in
def specStructureMap : SpecContinuousFunctions T ⟶ Sp ℂ := specMapOfRingHom₂ (algebraMap ℂ C(T, ℂ))
theorem spc_comp_spc (ψ : C(T'', T')) (φ : C(T', T)) : spc ψ ≫ spc φ = spc (φ.comp ψ) := by
  unfold spc specMapOfRingHom₂; rw [← Spec.map_comp]; rfl
theorem spc_id_eq_id : spc (ContinuousMap.id T) = 𝟙 _ := by
  unfold spc specMapOfRingHom₂; rw [← Spec.map_id]; rfl
theorem evc_comp_spc (φ : C(T', T)) (t : T') : evalPoint t ≫ spc φ = evalPoint (φ t) := by
  unfold spc evalPoint specMapOfRingHom₂; rw [← Spec.map_comp]; rfl
theorem spc_comp_stc (φ : C(T', T)) : spc φ ≫ specStructureMap T = specStructureMap T' := by
  unfold spc specStructureMap specMapOfRingHom₂; rw [← Spec.map_comp]; rfl
theorem evalPoint_comp_structMap (t : T) : evalPoint t ≫ specStructureMap T = 𝟙 _ := by
  unfold evalPoint specStructureMap specMapOfRingHom₂; rw [← Spec.map_comp, ← Spec.map_id]; rfl
def incl (A : Set T) : C(A, T) := ⟨Subtype.val, continuous_subtype_val⟩
theorem CHaus.closed [CHaus T] {A : Set T} (h : IsClosed A) : CHaus A :=
  { toCompactSpace := isCompact_iff_compactSpace.1 h.isCompact }
def Pts (f : X ⟶ Sp ℂ) : Type := {x : Sp ℂ ⟶ X // x ≫ f = 𝟙 _}
def Pts.pt {f : X ⟶ Sp ℂ} (x : Pts f) : X := x.1 (IsLocalRing.closedPoint ℂ)
def Pts.Val {f : X ⟶ Sp ℂ} (x : Pts f) (U : X.Opens) (a : Γ(X, U)) (c : ℂ) : Prop :=
  ∃ h : ⊤ ≤ x.1 ⁻¹ᵁ U, (Scheme.ΓSpecIso (.of ℂ)).hom (x.1.appLE U ⊤ h a) = c
instance (f : X ⟶ Sp ℂ) : TopologicalSpace (Pts f) := TopologicalSpace.generateFrom
  {O | ∃ (U : X.Opens) (a : Γ(X, U)) (W : Set ℂ), IsOpen W ∧ O = {x | ∃ c ∈ W, x.Val U a c}}
def Pts.map {f : X ⟶ Sp ℂ} {f' : Y ⟶ Sp ℂ} (g : X ⟶ Y) (h : g ≫ f' = f) (x : Pts f) : Pts f' :=
  ⟨x.1 ≫ g, by rw [Category.assoc, h, x.2]⟩
structure IsAnalyticModel (f : X ⟶ Sp ℂ) (ε : SpecContinuousFunctions T ⟶ X) : Prop where
  ovr : ε ≫ f = specStructureMap T
  inj : ∀ t t' : T, evalPoint t ≫ ε = evalPoint t' ≫ ε → t = t'
  surj : ∀ x : Pts f, ∃ t : T, evalPoint t ≫ ε = x.1
def IsAnalyticModel.pts {f : X ⟶ Sp ℂ} {ε : SpecContinuousFunctions T ⟶ X} (h : IsAnalyticModel f ε) (t : T) : Pts f :=
  ⟨evalPoint t ≫ ε, by rw [Category.assoc, h.ovr, evalPoint_comp_structMap]⟩
variable {Λ : Type} [CommRing Λ]
def ZeroAtClosedPoints (K : D Λ (SpecContinuousFunctions T)) : Prop := ∀ t : T, IsZero ((derivedEtalePullback Λ (evalPoint t)).obj K)
def CartesianAtClosedPoints {f : SpecContinuousFunctions T ⟶ Y} {n : ℤ} {K : D Λ (SpecContinuousFunctions T)} {L : D Λ Y} (a : DerivedArrowOver f n K L) : Prop :=
  ∀ t : T, ((DerivedArrowOver.cartesianArrow (evalPoint t) K).comp a (evalPoint t ≫ f) n).IsCartesianOfDegree
variable (Λ T) in
def CohomologicalDimLE (k : ℕ) : Prop := ∀ (F : Sh Λ (SpecContinuousFunctions T)) (n : ℤ), k < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n)
end
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
section calculus
variable (Λ : Type) [CommRing Λ]
def VanishingOfZeroAtClosedPoints : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (K : D Λ (SpecContinuousFunctions T)), Bdd K → ZeroAtClosedPoints K →
  ∀ n, Subsingleton (EtaleHypercohomology K n)
def ClosedPointIsoCriterion : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (n : ℤ) (K L : D Λ (SpecContinuousFunctions T)) (a : DerivedArrowOver (𝟙 _) n K L),
  Bdd K → Bdd L → CartesianAtClosedPoints a → a.Acyc
def TopologicalProperBaseChange : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T))
  (n : ℤ) (K' : D Λ (SpecContinuousFunctions T')) (K : D Λ (SpecContinuousFunctions T)) (a : DerivedArrowOver (spc φ) n K' K), Bdd K' → Bdd K →
  (∀ t : T, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CHaus Y) (ι : C(Y, T')), Function.Injective ι ∧
    Set.range ι = φ ⁻¹' {t} ∧ ∀ (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t)
      (b : DerivedArrowOver (specStructureMap Y) n ((derivedEtalePullback Λ (spc ι)).obj K') ((derivedEtalePullback Λ (evalPoint t)).obj K)),
      b.comp (DerivedArrowOver.cartesianArrow (evalPoint t) K) (specStructureMap Y ≫ evalPoint t) n = (DerivedArrowOver.cartesianArrow (spc ι) K').comp a (specStructureMap Y ≫ evalPoint t) n h → b.Acyc) →
  a.Acyc
def PushforwardStalkAcyclic : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T))
  (n : ℤ) (K' : D Λ (SpecContinuousFunctions T')) (K : D Λ (SpecContinuousFunctions T)) (a : DerivedArrowOver (spc φ) n K' K), Bdd K' → a.IsPush →
  ∀ (t : T) (Y : Type) [TopologicalSpace Y] [CHaus Y] (ι : C(Y, T')), Function.Injective ι →
    Set.range ι = φ ⁻¹' {t} → ∀ (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t)
      (b : DerivedArrowOver (specStructureMap Y) n ((derivedEtalePullback Λ (spc ι)).obj K') ((derivedEtalePullback Λ (evalPoint t)).obj K)),
      b.comp (DerivedArrowOver.cartesianArrow (evalPoint t) K) (specStructureMap Y ≫ evalPoint t) n = (DerivedArrowOver.cartesianArrow (spc ι) K').comp a (specStructureMap Y ≫ evalPoint t) n h → b.Acyc
def CohomologyTautness : Prop := ∀ (T Y : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace Y] [CHaus Y] (ι : C(Y, T))
  (K : D Λ (SpecContinuousFunctions T)) (n : ℤ) (c : EtaleHypercohomology K n), Function.Injective ι → Bdd K → (DerivedArrowOver.cartesianArrow (spc ι) K).act c n = 0 →
  ∃ U : Set T, IsOpen U ∧ Set.range ι ⊆ U ∧ ∀ (W : Type) [TopologicalSpace W] [CHaus W] (ψ : C(W, T)),
    Set.range ψ ⊆ U → (DerivedArrowOver.cartesianArrow (spc ψ) K).act c n = 0
def ClosedMayerVietoris : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (A B : Set T) (K : D Λ (SpecContinuousFunctions T)) (n : ℤ)
  (c : EtaleHypercohomology K (n + 1)), IsClosed A → IsClosed B → A ∪ B = Set.univ → Bdd K →
  (DerivedArrowOver.cartesianArrow (spc (incl A)) K).act c (n + 1) = 0 → (DerivedArrowOver.cartesianArrow (spc (incl B)) K).act c (n + 1) = 0 →
  ∃ η : PullbackHypercohomologyAlong K (spc (incl (A ∩ B))) n, ∀ (T' W U V : Type) [TopologicalSpace T'] [CHaus T'] [TopologicalSpace W] [CHaus W]
    [TopologicalSpace U] [CHaus U] [TopologicalSpace V] [CHaus V] (φ : C(T', T)) (κ : C(W, T')) (ψ : C(W, (A ∩ B : Set T)))
    (α : C(U, T')) (β : C(V, T')) (κα : C(W, U)) (κβ : C(W, V)), Function.Injective κ → Set.range κ = φ ⁻¹' (A ∩ B) →
    Function.Injective α → Set.range α = φ ⁻¹' A → Function.Injective β → Set.range β = φ ⁻¹' B →
    ∀ (hα : α.comp κα = κ) (hβ : β.comp κβ = κ) (h : spc ψ ≫ spc (incl (A ∩ B)) = spc (φ.comp κ)),
    ∀ (x : PullbackHypercohomologyAlong K (spc (φ.comp α)) n) (y : PullbackHypercohomologyAlong K (spc (φ.comp β)) n),
    η.res (spc ψ) (spc (φ.comp κ)) h = x.res (spc κα) (spc (φ.comp κ)) (by rw [spc_comp_spc, ContinuousMap.comp_assoc, hα]) -
      y.res (spc κβ) (spc (φ.comp κ)) (by rw [spc_comp_spc, ContinuousMap.comp_assoc, hβ]) →
    (DerivedArrowOver.cartesianArrow (spc φ) K).act c (n + 1) = 0
def InverseLimitContinuity : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (I : Type) [Preorder I] [IsDirectedOrder I] [Nonempty I]
  (R : I → Type) [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] (π : ∀ i, C(T, R i))
  (ρ : ∀ i j, i ≤ j → C(R j, R i)), (∀ i, Function.Surjective (π i)) → (∀ i j h, (ρ i j h).comp (π j) = π i) →
  (∀ t t', (∀ i, π i t = π i t') → t = t') → ∀ (M : ModuleCat.{0} Λ) (n : ℤ)
  (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (SpecContinuousFunctions T)).obj M)) n), ∃ (i : I) (c' : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (SpecContinuousFunctions (R i))).obj M)) n),
    (DerivedArrowOver.cst (spc (π i)) M).act c' n = c
def ConstantCoeffHZero : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] [ConnectedSpace T] (M : ModuleCat.{0} Λ),
  Function.Bijective fun c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M)) 0 => (DerivedArrowOver.cst (specStructureMap T) M).act c 0
def ConstantCoeffHOne : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (M : ModuleCat.{0} Λ)
  (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (SpecContinuousFunctions T)).obj M)) 1), ∃ (ι : Type) (_ : Finite ι) (U : ι → Set T) (z : ι → ι → T → M),
  (∀ i, IsOpen (U i)) ∧ (∀ t, ∃ i, t ∈ U i) ∧
  (∀ i j, IsLocallyConstant fun t : (U i ∩ U j : Set T) => z i j t) ∧
  (∀ i j k t, t ∈ U i → t ∈ U j → t ∈ U k → z i j t + z j k t = z i k t) ∧
  ∀ (T' : Type) [TopologicalSpace T'] [CHaus T'] (φ : C(T', T)) (b : ι → T' → M),
    (∀ i, IsLocallyConstant fun t : (φ ⁻¹' U i : Set T') => b i t) →
    (∀ i j t, φ t ∈ U i → φ t ∈ U j → z i j (φ t) = b i t - b j t) → (DerivedArrowOver.cst (spc φ) M).act c 1 = 0
def CohDimTotallyDisconnected : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] [TotallyDisconnectedSpace T], CohomologicalDimLE T Λ 0
def CohDimEuclideanSubspace : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (k : ℕ) (φ : C(T, Fin k → ℝ)),
  Function.Injective φ → CohomologicalDimLE T Λ k
def CohDimFibreBound : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T))
  (a b : ℕ), CohomologicalDimLE T Λ a → (∀ t, CohomologicalDimLE (φ ⁻¹' {t} : Set T') Λ b) → CohomologicalDimLE T' Λ (a + b)
end calculus
section an
def StFun : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (Y : SmallScheme₂)
  (f : Y ⟶ Sp ℂ) [IsSeparated f] (ε : SpecContinuousFunctions T ⟶ Y) (ε' : SpecContinuousFunctions T' ⟶ Y), IsAnalyticModel f ε → ε' ≫ f = specStructureMap T' →
  ∃ φ : C(T', T), spc φ ≫ ε = ε'
def StHomeo : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (X : SmallScheme₂) (f : X ⟶ Sp ℂ) [IsSeparated f]
  (ε : SpecContinuousFunctions T ⟶ X) (h : IsAnalyticModel f ε), IsHomeomorph h.pts
def StPtsMap : Prop := (∀ (X Y : SmallScheme₂) (f : X ⟶ Sp ℂ) (f' : Y ⟶ Sp ℂ) (g : X ⟶ Y) (h : g ≫ f' = f),
  Continuous (Pts.map g h)) ∧ ∀ (X Y : SmallScheme₂) (f' : Y ⟶ Sp ℂ) (g : X ⟶ Y) [IsOpenImmersion g],
  Topology.IsOpenEmbedding (Pts.map (f := g ≫ f') g rfl)
def StInt : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (X Y : SmallScheme₂) (f : X ⟶ Sp ℂ) (ε : SpecContinuousFunctions T ⟶ X)
  (ν : Y ⟶ X) [IsIntegralHom ν], IsAnalyticModel f ε → ∃ (T' : Type) (_ : TopologicalSpace T') (_ : CHaus T')
  (ε' : SpecContinuousFunctions T' ⟶ Y) (φ : C(T', T)), IsAnalyticModel (ν ≫ f) ε' ∧ spc φ ≫ ε = ε' ≫ ν ∧
    ∀ t, TotallyDisconnectedSpace (φ ⁻¹' {t} : Set T')
def ProjectiveSpaceAnalytification : Prop := ∀ M : ℕ, ∃ (T : Type) (_ : TopologicalSpace T) (_ : CHaus T) (ε : SpecContinuousFunctions T ⟶ _),
  IsAnalyticModel (ProjSpace.π ℂ M) ε ∧ ∃ (k : ℕ) (φ : C(T, Fin k → ℝ)), Function.Injective φ
variable (Λ : Type) [CommRing Λ]
def StRel : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (X Y Z : SmallScheme₂)
  [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) (p : X ⟶ Y) [QuasiCompact p] [IsSeparated p] (ε : SpecContinuousFunctions T ⟶ Y) (ε' : SpecContinuousFunctions T' ⟶ X) (φ : C(T', T)) (a : Z ⟶ X) (b : Z ⟶ SpecContinuousFunctions T)
  (r : SpecContinuousFunctions T' ⟶ Z), UniversalPushforwardBaseChange Λ p → IsAnalyticModel f ε → IsAnalyticModel (p ≫ f) ε' → IsPullback a b p ε → r ≫ a = ε' → r ≫ b = spc φ →
  (∀ (y : Pts f) (F : SmallScheme₂) (i : F ⟶ X) (q : F ⟶ Sp ℂ), IsPullback i q p y.1 →
    ∀ (W : Type) [TopologicalSpace W] [CHaus W] (e : SpecContinuousFunctions W ⟶ F), IsAnalyticModel q e → AcycMap Λ e) → AcycMap Λ r
def Cmp {X : SmallScheme₂} (f : X ⟶ Sp ℂ) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CHaus T] (ε : SpecContinuousFunctions T ⟶ X), IsAnalyticModel f ε → AcycMap Λ ε
def ComparisonIntegralOverComplex : Prop := ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ) [IsIntegralHom f], Cmp Λ f
def ComparisonProjectiveLine (n : ℕ) [Tor Λ n] : Prop := ∀ Q : P1 (Sp ℂ), Cmp Λ Q.p
def StCAll (n : ℕ) [Tor Λ n] : Prop := ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f → Cmp Λ f
def StEx : Prop := ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f →
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : CHaus T) (ε : SpecContinuousFunctions T ⟶ X), IsAnalyticModel f ε ∧ ∃ k, CohomologicalDimLE T Λ k
end an
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClosedPointAgreement

theorem eqIdeal {A : Type} [CommRing A] {Y S : SmallScheme₂} (s : Y ⟶ S) [IsSeparated s] (p q : Sp A ⟶ Y)
    (h : p ≫ s = q ≫ s) : ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (u : A →+* B),
      specMapOfRingHom₂ u ≫ p = specMapOfRingHom₂ u ≫ q ↔ ∀ a ∈ I, u a = 0 := by
  let X' : Over S := Over.mk (p ≫ s)
  let Y' : Over S := Over.mk s
  let f' : X' ⟶ Y' := Over.homMk p
  let g' : X' ⟶ Y' := Over.homMk q h.symm
  have : IsSeparated Y'.hom := ‹_›
  have hc : IsClosedImmersion (equalizer.ι f' g').left := inferInstance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1 hc
  have hcond : (equalizer.ι f' g').left ≫ p = (equalizer.ι f' g').left ≫ q :=
    congr($(equalizer.condition f' g').left)
  refine ⟨I, fun B _ u => ⟨fun hu a ha => ?_, fun hk => ?_⟩⟩
  · let W : Over S := Over.mk (specMapOfRingHom₂ u ≫ p ≫ s)
    let i' : W ⟶ X' := Over.homMk (specMapOfRingHom₂ u) (by simp [W, X'])
    have hh : i' ≫ f' = i' ≫ g' := by
      ext1
      exact hu
    have h1 : (equalizer.lift i' hh).left ≫ (equalizer.ι f' g').left = specMapOfRingHom₂ u :=
      congr($(equalizer.lift_ι i' hh).left)
    have h2 : Spec.map (Spec.preimage ((equalizer.lift i' hh).left ≫ e.hom)) =
      (equalizer.lift i' hh).left ≫ e.hom := Spec.map_preimage _
    have h3 : specMapOfRingHom₂ u = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        Spec.preimage ((equalizer.lift i' hh).left ≫ e.hom)) := by
      rw [Spec.map_comp, h2, ← h1, he, Category.assoc]
    have h4 := Spec.map_injective h3
    have h5 : u a = (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        Spec.preimage ((equalizer.lift i' hh).left ≫ e.hom)) a := by
      rw [← h4]; rfl
    rw [h5]
    have h6 : (Ideal.Quotient.mk I) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    simp [h6]
  · have h1 : specMapOfRingHom₂ u = (specMapOfRingHom₂ (Ideal.Quotient.lift I u hk) ≫ e.inv) ≫ (equalizer.ι f' g').left := by
      rw [he, Category.assoc, e.inv_hom_id_assoc]
      unfold specMapOfRingHom₂
      rw [← Spec.map_comp]
      rfl
    rw [h1]
    simp only [Category.assoc]
    rw [hcond]

theorem hom_ext_evalPoint {T : Type} [TopologicalSpace T] {Y S : SmallScheme₂} (s : Y ⟶ S) [IsSeparated s]
    (p q : SpecContinuousFunctions T ⟶ Y) (h : p ≫ s = q ≫ s) (H : ∀ t : T, evalPoint t ≫ p = evalPoint t ≫ q) : p = q := by
  obtain ⟨I, hI⟩ := eqIdeal s p q h
  have hz : ∀ a ∈ I, a = 0 := fun a ha => by
    ext t
    exact (hI ℂ (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom).1 (H t) a ha
  have := (hI _ (RingHom.id _)).2 (fun a ha => hz a ha)
  have e : specMapOfRingHom₂ (RingHom.id C(T, ℂ)) = 𝟙 _ := by
    unfold specMapOfRingHom₂
    exact Spec.map_id _
  rwa [e, Category.id_comp, Category.id_comp] at this

theorem closed_pairs {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] {Y S : SmallScheme₂} (s : Y ⟶ S)
    [IsSeparated s] (p : SpecContinuousFunctions T ⟶ Y) (q : SpecContinuousFunctions T' ⟶ Y)
    (h' : spc (ContinuousMap.fst : C(T × T', T)) ≫ p ≫ s = spc (ContinuousMap.snd : C(T × T', T')) ≫ q ≫ s) :
    IsClosed {x : T × T' | evalPoint x.1 ≫ p = evalPoint x.2 ≫ q} := by
  obtain ⟨I, hI⟩ := eqIdeal s (spc (ContinuousMap.fst : C(T × T', T)) ≫ p)
    (spc (ContinuousMap.snd : C(T × T', T')) ≫ q) (by simpa using h')
  have : {x : T × T' | evalPoint x.1 ≫ p = evalPoint x.2 ≫ q} = ⋂ a ∈ I, {x : T × T' | a x = 0} := by
    ext x
    have e1 := evc_comp_spc (ContinuousMap.fst : C(T × T', T)) x
    have e2 := evc_comp_spc (ContinuousMap.snd : C(T × T', T')) x
    have := hI ℂ (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom
    change evalPoint x ≫ _ = evalPoint x ≫ _ ↔ _ at this
    rw [← Category.assoc, ← Category.assoc, e1, e2] at this
    simpa using this
  rw [this]
  exact isClosed_biInter fun a _ => _root_.isClosed_eq a.continuous continuous_const

end ClosedPointAgreement

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TopologicalSpace
noncomputable section
namespace UniformisedCohomology
namespace ComplexPointValues
variable {X Y : SmallScheme₂}

theorem val_map {f : X ⟶ Sp ℂ} {f' : Y ⟶ Sp ℂ} (g : X ⟶ Y) (hg : g ≫ f' = f) (x : Pts f)
    (V : Y.Opens) (U : X.Opens) (e : U = g ⁻¹ᵁ V) (b : Γ(Y, V)) (c : ℂ) :
    (Pts.map g hg x).Val V b c ↔ x.Val U (g.appLE V U e.le b) c := by
  subst e
  have key : ∀ (h : ⊤ ≤ x.1 ⁻¹ᵁ (g ⁻¹ᵁ V)) (h' : ⊤ ≤ (x.1 ≫ g) ⁻¹ᵁ V),
      x.1.appLE (g ⁻¹ᵁ V) ⊤ h (g.appLE V (g ⁻¹ᵁ V) le_rfl b) = (x.1 ≫ g).appLE V ⊤ h' b := by
    intro h h'
    rw [← Scheme.Hom.appLE_comp_appLE x.1 g V (g ⁻¹ᵁ V) ⊤ le_rfl h]
    rfl
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨h, by rw [key h h]; exact hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨h, by rw [← hc, key h h]; rfl⟩

theorem exists_val {f : X ⟶ Sp ℂ} (x : Pts f) (U : X.Opens) (a : Γ(X, U)) :
    (∃ c ∈ (Set.univ : Set ℂ), x.Val U a c) ↔ ⊤ ≤ x.1 ⁻¹ᵁ U :=
  ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, trivial, h, rfl⟩⟩

theorem cont_map {f : X ⟶ Sp ℂ} {f' : Y ⟶ Sp ℂ} (g : X ⟶ Y) (hg : g ≫ f' = f) :
    Continuous (Pts.map g hg) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, b, W, hW, rfl⟩
  refine isOpen_generateFrom_of_mem ⟨g ⁻¹ᵁ V, g.appLE V (g ⁻¹ᵁ V) le_rfl b, W, hW, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact exists_congr fun c => and_congr_right fun _ => val_map g hg x V _ rfl b c

theorem inj_map {f' : Y ⟶ Sp ℂ} (g : X ⟶ Y) [IsOpenImmersion g] :
    Function.Injective (Pts.map (f := g ≫ f') g rfl) := by
  intro x y h
  apply Subtype.ext
  rw [← cancel_mono g]
  exact congrArg Subtype.val h

theorem range_map {f' : Y ⟶ Sp ℂ} (g : X ⟶ Y) [IsOpenImmersion g] :
    Set.range (Pts.map (f := g ≫ f') g rfl) =
      {y | ∃ c ∈ (Set.univ : Set ℂ), y.Val g.opensRange 1 c} := by
  ext y
  simp only [Set.mem_ofPred_eq, exists_val]
  constructor
  · rintro ⟨x, rfl⟩ p _
    exact ⟨x.1 p, rfl⟩
  · intro h
    have hr : Set.range y.1 ⊆ Set.range g := by
      rintro _ ⟨p, rfl⟩
      exact h (show p ∈ (⊤ : (Sp ℂ).Opens) from trivial)
    have hl := IsOpenImmersion.lift_fac g y.1 hr
    exact ⟨⟨IsOpenImmersion.lift g y.1 hr, by
      rw [← Category.assoc, hl, y.2]⟩, Subtype.ext hl⟩

theorem ind_map {f' : Y ⟶ Sp ℂ} (g : X ⟶ Y) [IsOpenImmersion g] :
    Topology.IsInducing (Pts.map (f := g ≫ f') g rfl) := by
  refine ⟨le_antisymm (cont_map g rfl).le_induced ?_⟩
  refine le_generateFrom ?_
  rintro _ ⟨U, a, W, hW, rfl⟩
  refine ⟨{y | ∃ c ∈ W, y.Val (g ''ᵁ U) ((g.appIso U).inv a) c},
    isOpen_generateFrom_of_mem ⟨_, _, W, hW, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [val_map g rfl x (g ''ᵁ U) U (g.preimage_image_eq U).symm]
  have : g.appLE (g ''ᵁ U) U (g.preimage_image_eq U).symm.le ((g.appIso U).inv a) = a := by
    rw [← Scheme.Hom.appIso_hom']
    simp
  rw [this]

end ComplexPointValues

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TopologicalSpace
noncomputable section
namespace UniformisedCohomology
namespace EvaluationPointContinuity
variable {X : SmallScheme₂} {T : Type} [TopologicalSpace T]

def evalAt (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* ℂ :=
  (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

theorem val_iff {f : X ⟶ Sp ℂ} (x : Pts f) (U : X.Opens) (a : Γ(X, U)) (c : ℂ) :
    x.Val U a c ↔ ∃ h, evalAt x.1 U h a = c := Iff.rfl

theorem evalAt_res (x : Sp ℂ ⟶ X) {B U : X.Opens} (hBU : B ≤ U) (hB : ⊤ ≤ x ⁻¹ᵁ B) (hU : ⊤ ≤ x ⁻¹ᵁ U)
    (a : Γ(X, U)) : evalAt x B hB (X.presheaf.map (homOfLE hBU).op a) = evalAt x U hU a := by
  have := Scheme.Hom.map_appLE x hB (homOfLE hBU).op
  unfold evalAt
  rw [← this]
  rfl

theorem evalAt_top (t : T) (r : Γ(SpecContinuousFunctions T, ⊤)) (h : ⊤ ≤ evalPoint t ⁻¹ᵁ (⊤ : (SpecContinuousFunctions T).Opens)) :
    evalAt (evalPoint t) ⊤ h r = ((Scheme.ΓSpecIso (.of C(T, ℂ))).hom r) t := by
  have h1 : (evalPoint t).appLE ⊤ ⊤ h = (evalPoint t).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom)
  unfold evalAt
  rw [h1]
  exact congr($h2 r)

theorem top_le_of_mem (x : Sp ℂ ⟶ X) (B : X.Opens) (h : x (IsLocalRing.closedPoint ℂ) ∈ B) :
    ⊤ ≤ x ⁻¹ᵁ B := by
  intro p _
  have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [this]
  exact h

theorem top_le_basicOpen (t : T) (r : Γ(SpecContinuousFunctions T, ⊤))
    (h : ((Scheme.ΓSpecIso (.of C(T, ℂ))).hom r) t ≠ 0) :
    ⊤ ≤ evalPoint t ⁻¹ᵁ (SpecContinuousFunctions T).basicOpen r := by
  have ht : ⊤ ≤ evalPoint t ⁻¹ᵁ (⊤ : (SpecContinuousFunctions T).Opens) := fun _ _ => trivial
  have h0 : evalAt (evalPoint t) ⊤ ht r ≠ 0 := by rwa [evalAt_top]
  have hu : IsUnit ((evalPoint t).app ⊤ r) := by
    have h1 : (evalPoint t).appLE ⊤ ⊤ ht = (evalPoint t).app ⊤ := by
      rw [Scheme.Hom.app_eq_appLE]
      rfl
    have h2 : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom ((evalPoint t).app ⊤ r)) := by
      have : evalAt (evalPoint t) ⊤ ht r = (Scheme.ΓSpecIso (.of ℂ)).hom ((evalPoint t).app ⊤ r) := by
        rw [← h1]; rfl
      rw [← this]
      exact h0.isUnit
    have h3 := h2.map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
    have h4 : (Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom ((evalPoint t).app ⊤ r)) =
        (evalPoint t).app ⊤ r := by simp
    rwa [h4] at h3
  rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hu]
  exact ht

def evalComplexPoint (t : T) : Pts (specStructureMap T) := ⟨evalPoint t, evalPoint_comp_structMap t⟩

theorem cont_evalComplexPoint : Continuous (evalComplexPoint (T := T)) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, a, W, hW, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨c, hcW, hU, hc⟩
  have hx : (evalPoint t) (IsLocalRing.closedPoint ℂ) ∈ U := hU (show _ ∈ (⊤ : (Sp ℂ).Opens) from trivial)
  obtain ⟨r, hrU, hxr⟩ := (isAffineOpen_top (SpecContinuousFunctions T)).exists_basicOpen_le ⟨_, hx⟩ trivial
  have hBt : ⊤ ≤ evalPoint t ⁻¹ᵁ (SpecContinuousFunctions T).basicOpen r := top_le_of_mem _ _ hxr
  obtain ⟨n, ρ, hz⟩ := IsLocalization.Away.surj r ((SpecContinuousFunctions T).presheaf.map (homOfLE hrU).op a)
  let G : C(T, ℂ) := (Scheme.ΓSpecIso (.of C(T, ℂ))).hom r
  let H : C(T, ℂ) := (Scheme.ΓSpecIso (.of C(T, ℂ))).hom ρ
  have e1 : ∀ (t' : T) (hB : ⊤ ≤ evalPoint t' ⁻¹ᵁ (SpecContinuousFunctions T).basicOpen r) (s : Γ(SpecContinuousFunctions T, ⊤)),
      evalAt (evalPoint t') _ hB (algebraMap _ _ s) = ((Scheme.ΓSpecIso (.of C(T, ℂ))).hom s) t' := fun t' hB s =>
    (evalAt_res (evalPoint t') le_top hB (fun _ _ => trivial) s).trans (evalAt_top t' s _)
  have val : ∀ (t' : T) (hB : ⊤ ≤ evalPoint t' ⁻¹ᵁ (SpecContinuousFunctions T).basicOpen r),
      evalAt (evalPoint t') _ hB ((SpecContinuousFunctions T).presheaf.map (homOfLE hrU).op a) * (G t') ^ n = H t' := by
    intro t' hB
    have := congrArg (evalAt (evalPoint t') _ hB) hz
    rwa [map_mul, map_pow, e1, e1] at this
  have hGt : G t ≠ 0 := by
    have h1 : IsUnit (algebraMap _ Γ(SpecContinuousFunctions T, (SpecContinuousFunctions T).basicOpen r) r) := IsLocalization.Away.algebraMap_isUnit r
    have h2 := h1.map (evalAt (evalPoint t) _ hBt)
    rw [e1] at h2
    exact h2.ne_zero
  have hc' : H t / (G t) ^ n = c := by
    rw [← val t hBt, evalAt_res (evalPoint t) hrU hBt hU, mul_div_assoc, div_self (pow_ne_zero _ hGt), mul_one]
    exact hc
  refine ⟨{t' | G t' ≠ 0} ∩ (fun t' => H t' / (G t') ^ n) ⁻¹' W, ?_, ?_, ?_⟩
  · rintro t' ⟨h1, h2⟩
    have hB := top_le_basicOpen t' r h1
    have hU' : ⊤ ≤ evalPoint t' ⁻¹ᵁ U := hB.trans fun p hp => hrU hp
    refine ⟨_, h2, (val_iff (evalComplexPoint t') U a _).2 ⟨hU', ?_⟩⟩
    change evalAt (evalPoint t') U hU' a = H t' / G t' ^ n
    rw [← evalAt_res (evalPoint t') hrU hB hU', ← val t' hB, mul_div_assoc, div_self (pow_ne_zero _ h1), mul_one]
  · refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun G.continuous continuous_const) hW
    exact H.continuous.continuousOn.div (G.continuous.pow n).continuousOn
      fun t' h => pow_ne_zero _ h
  · exact ⟨hGt, by simpa [hc'] using hcW⟩

end EvaluationPointContinuity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace UniformisedCohomology
namespace ComplexPointsHausdorff
open EvaluationPointContinuity

theorem sepIdeal {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] {X : SmallScheme₂}
    (f : X ⟶ Sp ℂ) [IsSeparated f] (i : Sp R ⟶ X) (j : Sp S ⟶ X)
    (hi : i ≫ f = specMapOfRingHom₂ (algebraMap ℂ R)) (hj : j ≫ f = specMapOfRingHom₂ (algebraMap ℂ S)) :
    ∃ I : Ideal (R ⊗[ℂ] S), ∀ (α : R →ₐ[ℂ] ℂ) (β : S →ₐ[ℂ] ℂ),
      specMapOfRingHom₂ α.toRingHom ≫ i = specMapOfRingHom₂ β.toRingHom ≫ j ↔
        ∀ F ∈ I, Algebra.TensorProduct.productMap α β F = 0 := by
  let il : R →+* R ⊗[ℂ] S := Algebra.TensorProduct.includeLeftRingHom
  let ir : S →+* R ⊗[ℂ] S := (Algebra.TensorProduct.includeRight : S →ₐ[ℂ] R ⊗[ℂ] S).toRingHom
  have m : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C),
      specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ (b.comp a) := by
    intro A B C _ _ _ a b
    unfold specMapOfRingHom₂
    rw [← Spec.map_comp]
    rfl
  obtain ⟨I, hI⟩ := ClosedPointAgreement.eqIdeal f (specMapOfRingHom₂ il ≫ i) (specMapOfRingHom₂ ir ≫ j) (by
    rw [Category.assoc, Category.assoc, hi, hj, m, m]
    congr 1
    ext c
    simp [il, ir, Algebra.TensorProduct.algebraMap_apply])
  refine ⟨I, fun α β => ?_⟩
  have h := hI ℂ (Algebra.TensorProduct.productMap α β).toRingHom
  rw [← Category.assoc, ← Category.assoc, m, m] at h
  have e1 : ((Algebra.TensorProduct.productMap α β).toRingHom).comp il = α.toRingHom := by
    ext a
    simp [il]
  have e2 : ((Algebra.TensorProduct.productMap α β).toRingHom).comp ir = β.toRingHom := by
    ext a
    simp [ir]
  rw [e1, e2] at h
  exact h

theorem cont_tensor {R S P Q : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [TopologicalSpace P] [TopologicalSpace Q] (α : P → R →ₐ[ℂ] ℂ) (β : Q → S →ₐ[ℂ] ℂ)
    (hα : ∀ a, Continuous fun z => α z a) (hβ : ∀ b, Continuous fun z => β z b) (F : R ⊗[ℂ] S) :
    Continuous fun w : P × Q => Algebra.TensorProduct.productMap (α w.1) (β w.2) F := by
  induction F using TensorProduct.induction_on with
  | zero => simpa using continuous_const
  | tmul a b =>
    simp only [Algebra.TensorProduct.productMap_apply_tmul]
    exact ((hα a).comp continuous_fst).mul ((hβ b).comp continuous_snd)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

variable {X : SmallScheme₂}

theorem le_pre (f : X ⟶ Sp ℂ) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial

def constR (f : X ⟶ Sp ℂ) (U : X.Opens) : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appLE ⊤ U (le_pre f U)).hom

theorem fromSpec_top_spec_complex : (isAffineOpen_top (Sp ℂ)).fromSpec = Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv := by
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

theorem fromSpec_over (f : X ⟶ Sp ℂ) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = specMapOfRingHom₂ (constR f U) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Sp ℂ)) hU (le_pre f U)
  rw [fromSpec_top_spec_complex] at h
  rw [← h, ← Spec.map_comp]
  rfl

theorem factor (z : Sp ℂ ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ z ⁻¹ᵁ U) :
    specMapOfRingHom₂ (evalAt z U h) ≫ hU.fromSpec = z := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec z hU (isAffineOpen_top (Sp ℂ)) h
  rw [fromSpec_top_spec_complex] at h1
  have h2 : specMapOfRingHom₂ (evalAt z U h) = Spec.map (Scheme.ΓSpecIso (.of ℂ)).hom ≫ Spec.map (z.appLE U ⊤ h) := by
    rw [← Spec.map_comp]
    rfl
  rw [h2, Category.assoc, h1, ← Category.assoc, ← Spec.map_comp]
  simp

theorem evalAt_constR {f : X ⟶ Sp ℂ} (z : Pts f) (U : X.Opens) (h : ⊤ ≤ z.1 ⁻¹ᵁ U) (c : ℂ) :
    evalAt z.1 U h (constR f U c) = c := by
  have key : ∀ (g : Sp ℂ ⟶ Sp ℂ) (_ : g = 𝟙 _) (e : ⊤ ≤ g ⁻¹ᵁ ⊤), g.appLE ⊤ ⊤ e = 𝟙 _ := by
    rintro _ rfl e
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact (Sp ℂ).presheaf.map_id (op ⊤)
  have h2 : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (f.appLE ⊤ U (le_pre f U) ≫ z.1.appLE U ⊤ h) ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE z.1 f ⊤ U ⊤ (le_pre f U) h, key _ z.2]
    simp
  exact congr($h2 c)

abbrev PtsOn (f : X ⟶ Sp ℂ) (U : X.Opens) : Type := {z : Pts f // ⊤ ≤ z.1 ⁻¹ᵁ U}

theorem open_dom (f : X ⟶ Sp ℂ) (U : X.Opens) : IsOpen {z : Pts f | ⊤ ≤ z.1 ⁻¹ᵁ U} := by
  refine isOpen_generateFrom_of_mem ⟨U, 1, Set.univ, isOpen_univ, ?_⟩
  ext z
  exact (ComplexPointValues.exists_val z U 1).symm

theorem continuous_evalAt₂ (f : X ⟶ Sp ℂ) (U : X.Opens) (a : Γ(X, U)) :
    Continuous fun z : PtsOn f U => evalAt z.1.1 U z.2 a := by
  rw [continuous_def]
  intro W hW
  have : (fun z : PtsOn f U => evalAt z.1.1 U z.2 a) ⁻¹' W =
      Subtype.val ⁻¹' {z : Pts f | ∃ c ∈ W, z.Val U a c} := by
    ext z
    constructor
    · intro h
      exact ⟨_, h, z.2, rfl⟩
    · rintro ⟨c, hc, _, rfl⟩
      exact hc
  rw [this]
  have hW' : IsOpen {z : Pts f | ∃ c ∈ W, z.Val U a c} :=
    isOpen_generateFrom_of_mem ⟨U, a, W, hW, rfl⟩
  exact hW'.preimage continuous_subtype_val

theorem sep_pair (f : X ⟶ Sp ℂ) [IsSeparated f] (x y : Pts f) (hne : x ≠ y) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) :
    ∃ N N' : Set (Pts f), IsOpen N ∧ IsOpen N' ∧ x ∈ N ∧ y ∈ N' ∧ Disjoint N N' := by
  let _ : Algebra ℂ Γ(X, U) := (constR f U).toAlgebra
  let _ : Algebra ℂ Γ(X, V) := (constR f V).toAlgebra
  let αU : PtsOn f U → Γ(X, U) →ₐ[ℂ] ℂ := fun z =>
    { evalAt z.1.1 U z.2 with commutes' := fun c => evalAt_constR z.1 U z.2 c }
  let αV : PtsOn f V → Γ(X, V) →ₐ[ℂ] ℂ := fun z =>
    { evalAt z.1.1 V z.2 with commutes' := fun c => evalAt_constR z.1 V z.2 c }
  obtain ⟨I, hI⟩ := sepIdeal (R := Γ(X, U)) (S := Γ(X, V)) f hU.fromSpec hV.fromSpec
    (fromSpec_over f hU) (fromSpec_over f hV)
  have fU : ∀ z : PtsOn f U, specMapOfRingHom₂ (αU z).toRingHom ≫ hU.fromSpec = z.1.1 := fun z => factor z.1.1 hU z.2
  have fV : ∀ z : PtsOn f V, specMapOfRingHom₂ (αV z).toRingHom ≫ hV.fromSpec = z.1.1 := fun z => factor z.1.1 hV z.2
  have hF : ∃ F ∈ I, Algebra.TensorProduct.productMap (αU ⟨x, hx⟩) (αV ⟨y, hy⟩) F ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := (hI (αU ⟨x, hx⟩) (αV ⟨y, hy⟩)).2 hcon
    rw [fU, fV] at this
    exact hne (Subtype.ext this)
  obtain ⟨F, hFI, hF0⟩ := hF
  have hc := cont_tensor αU αV (continuous_evalAt₂ f U) (continuous_evalAt₂ f V) F
  have hO := isOpen_ne_fun hc (continuous_const (y := (0 : ℂ)))
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hO ⟨x, hx⟩ ⟨y, hy⟩ hF0
  refine ⟨Subtype.val '' u, Subtype.val '' v, (open_dom f U).isOpenMap_subtype_val _ hu,
    (open_dom f V).isOpenMap_subtype_val _ hv, ⟨_, hxu, rfl⟩, ⟨_, hyv, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨⟨z1, h1⟩, hz1, rfl⟩ ⟨⟨z2, h2⟩, hz2, e⟩
  obtain rfl : z2 = z1 := e
  have hne0 := huv (Set.mk_mem_prod hz1 hz2)
  exact hne0 ((hI _ _).1 (by rw [fU, fV]) F hFI)

theorem t2_pts (f : X ⟶ Sp ℂ) [IsSeparated f] : T2Space (Pts f) := by
  refine ⟨fun x y hne => ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x.pt) (U := ⊤) trivial
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := y.pt) (U := ⊤) trivial
  exact sep_pair f x y hne hU hV (top_le_of_mem _ _ hxU) (top_le_of_mem _ _ hyV)

end ComplexPointsHausdorff
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory TopologicalSpace
noncomputable section
namespace UniformisedCohomology

theorem stFun : StFun := by
  intro T T' _ _ _ _ Y f _ ε ε' h h'
  have ex : ∀ t' : T', ∃ t : T, evalPoint t ≫ ε = evalPoint t' ≫ ε' := fun t' =>
    h.surj ⟨evalPoint t' ≫ ε', by rw [Category.assoc, h', evalPoint_comp_structMap]⟩
  choose φ hφ using ex
  have hG := ClosedPointAgreement.closed_pairs f ε ε' (by
    rw [h.ovr, h', spc_comp_stc, spc_comp_stc])
  have cont : Continuous φ := by
    rw [continuous_iff_isClosed]
    intro C hC
    have e : φ ⁻¹' C = Prod.snd '' ({x : T × T' | evalPoint x.1 ≫ ε = evalPoint x.2 ≫ ε'} ∩ Prod.fst ⁻¹' C) := by
      ext t'
      constructor
      · intro ht
        exact ⟨(φ t', t'), ⟨hφ t', ht⟩, rfl⟩
      · rintro ⟨⟨t, b⟩, ⟨h1, h2⟩, rfl⟩
        have : t = φ b := h.inj _ _ (h1.trans (hφ b).symm)
        change φ b ∈ C
        rw [← this]
        exact h2
    rw [e]
    exact ((hG.inter (hC.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  refine ⟨⟨φ, cont⟩, ClosedPointAgreement.hom_ext_evalPoint f _ _ ?_ ?_⟩
  · rw [Category.assoc, h.ovr, spc_comp_stc, h']
  · intro t
    rw [← Category.assoc, evc_comp_spc]
    exact hφ t

theorem stPtsMap : StPtsMap := by
  refine ⟨fun X Y f f' g h => ComplexPointValues.cont_map g h, fun X Y f' g _ => ?_⟩
  refine ⟨⟨ComplexPointValues.ind_map g, ComplexPointValues.inj_map g⟩, ?_⟩
  rw [ComplexPointValues.range_map g]
  exact isOpen_generateFrom_of_mem ⟨_, _, _, isOpen_univ, rfl⟩

theorem stHomeo : StHomeo := by
  intro T _ _ X f _ ε h
  have := ComplexPointsHausdorff.t2_pts f
  refine isHomeomorph_iff_continuous_bijective.2 ⟨?_, ?_, ?_⟩
  · exact (ComplexPointValues.cont_map ε h.ovr).comp EvaluationPointContinuity.cont_evalComplexPoint
  · intro t t' e
    exact h.inj t t' (congrArg Subtype.val e)
  · intro x
    obtain ⟨t, ht⟩ := h.surj x
    exact ⟨t, Subtype.ext ht⟩

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
structure LocalHomeoOver (T : Type) [TopologicalSpace T] where
  E : Type
  [tE : TopologicalSpace E]
  q : E → T
  loc : IsLocalHomeomorph q
attribute [instance] LocalHomeoOver.tE
variable {T : Type} [TopologicalSpace T]
def CPt (V : (SpecContinuousFunctions T).Etale) : Type := {v : Sp ℂ ⟶ V.left // ∃ t : T, v ≫ eh V = evalPoint t}
instance (V : (SpecContinuousFunctions T).Etale) : TopologicalSpace (CPt V) :=
  TopologicalSpace.induced (fun v : CPt V => v.1 (IsLocalRing.closedPoint ℂ)) inferInstance
def CPt.tp {V : (SpecContinuousFunctions T).Etale} (v : CPt V) : T := Classical.choose v.2
theorem CPt.complexPoint_comp_eq_evalPoint {V : (SpecContinuousFunctions T).Etale} (v : CPt V) : v.1 ≫ eh V = evalPoint v.tp := Classical.choose_spec v.2
def CPt.map {V V' : (SpecContinuousFunctions T).Etale} (a : V' ⟶ V) (v : CPt V') : CPt V :=
  ⟨v.1 ≫ a.left, ⟨v.tp, by rw [Category.assoc, e_w, v.complexPoint_comp_eq_evalPoint]⟩⟩
variable (Λ : Type) [CommRing Λ]
def Good (q : LocalHomeoOver T) {V : (SpecContinuousFunctions T).Etale} (f : CPt V → (q.E →₀ Λ)) : Prop :=
  ∀ v₀ : CPt V, ∃ (O : Set (CPt V)) (U : Set T) (n : ℕ) (σ : Fin n → T → q.E) (c : Fin n → Λ),
    IsOpen O ∧ v₀ ∈ O ∧ IsOpen U ∧ (∀ v ∈ O, v.tp ∈ U) ∧ (∀ i, ContinuousOn (σ i) U ∧ ∀ t ∈ U, q.q (σ i t) = t) ∧
    ∀ v ∈ O, f v = ∑ i, Finsupp.single (σ i v.tp) (c i)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
variable {T : Type} [TopologicalSpace T] [CHaus T]
theorem evalPoint_inj {t t' : T} (h : evalPoint t = evalPoint t') : t = t' := by
  by_contra hne
  have h1 : (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom = (ContinuousMap.evalAlgHom ℂ ℂ t').toRingHom := by
    have := Spec.map_injective h
    exact congrArg CommRingCat.Hom.hom this
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := t))
    (isClosed_singleton (x := t')) (Set.disjoint_singleton.2 hne)
  have e := congrArg (fun φ : C(T, ℂ) →+* ℂ => φ ((ContinuousMap.mk Complex.ofReal Complex.continuous_ofReal).comp f)) h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ContinuousMap.evalAlgHom_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk] at e
  rw [hf0 rfl, hf1 rfl] at e
  norm_num at e
theorem CPt.basePoint_map {V V' : (SpecContinuousFunctions T).Etale} (a : V' ⟶ V) (v : CPt V') : (CPt.map a v).tp = v.tp := by
  apply evalPoint_inj
  rw [← CPt.complexPoint_comp_eq_evalPoint, ← v.complexPoint_comp_eq_evalPoint]
  show (v.1 ≫ a.left) ≫ eh V = _
  rw [Category.assoc, e_w]
theorem CPt.continuous_map {V V' : (SpecContinuousFunctions T).Etale} (a : V' ⟶ V) : Continuous (CPt.map a) := by
  refine continuous_induced_rng.2 ?_
  exact a.left.continuous.comp continuous_induced_dom
variable (Λ : Type) [CommRing Λ]
def goodSub (q : LocalHomeoOver T) (V : (SpecContinuousFunctions T).Etale) : Submodule Λ (CPt V → (q.E →₀ Λ)) where
  carrier := {f | Good Λ q f}
  zero_mem' v₀ := ⟨Set.univ, Set.univ, 0, Fin.elim0, Fin.elim0, isOpen_univ, trivial, isOpen_univ,
    fun _ _ => trivial, fun i => i.elim0, fun _ _ => by simp⟩
  add_mem' {f g} hf hg v₀ := by
    obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf v₀
    obtain ⟨O', U', n', σ', c', hO', hv', hU', hOU', hσ', he'⟩ := hg v₀
    refine ⟨O ∩ O', U ∩ U', n + n', Fin.append σ σ', Fin.append c c', hO.inter hO', ⟨hv, hv'⟩, hU.inter hU',
      fun v h => ⟨hOU v h.1, hOU' v h.2⟩, fun i => ?_, fun v h => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact ⟨(hσ i).1.mono Set.inter_subset_left, fun t ht => (hσ i).2 t ht.1⟩
      · simp only [Fin.append_right]
        exact ⟨(hσ' i).1.mono Set.inter_subset_right, fun t ht => (hσ' i).2 t ht.2⟩
    · simp only [Pi.add_apply, he v h.1, he' v h.2, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  smul_mem' r f hf v₀ := by
    obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf v₀
    refine ⟨O, U, n, σ, r • c, hO, hv, hU, hOU, hσ, fun v h => ?_⟩
    simp only [Pi.smul_apply, he v h, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
theorem good_map (q : LocalHomeoOver T) {V V' : (SpecContinuousFunctions T).Etale} (a : V' ⟶ V) {f : CPt V → (q.E →₀ Λ)} (hf : Good Λ q f) :
    Good Λ q (f ∘ CPt.map a) := by
  intro v₀
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf (CPt.map a v₀)
  refine ⟨CPt.map a ⁻¹' O, U, n, σ, c, hO.preimage (CPt.continuous_map a), hv, hU,
    fun v h => by rw [← CPt.basePoint_map a v]; exact hOU _ h, hσ, fun v h => ?_⟩
  rw [Function.comp_apply, he _ h, CPt.basePoint_map]
def Pre (q : LocalHomeoOver T) : (SpecContinuousFunctions T).Etaleᵒᵖ ⥤ ModuleCat.{0} Λ where
  obj V := ModuleCat.of Λ (goodSub Λ q V.unop)
  map {V W} a := ModuleCat.ofHom
    { toFun := fun f => ⟨f.1 ∘ CPt.map a.unop, good_map Λ q a.unop (show Good Λ q f.1 from f.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id V := by
    ext f v
    show f.1 (CPt.map (𝟙 _) v) _ = _
    congr 2
  map_comp a b := by
    ext f v
    rfl
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
def CPt.over (φ : C(T', T)) {W : (SpecContinuousFunctions T').Etale} {V : (SpecContinuousFunctions T).Etale} (b : W.left ⟶ V.left)
    (hb : b ≫ eh V = eh W ≫ spc φ) (w : CPt W) : CPt V :=
  ⟨w.1 ≫ b, ⟨φ w.tp, by rw [Category.assoc, hb, ← Category.assoc, w.complexPoint_comp_eq_evalPoint, evc_comp_spc]⟩⟩
def LocalHomeoOver.push (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) : LocalHomeoOver T := ⟨q.E, φ ∘ q.q, h⟩
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace LocalHomeoSigma
variable {T : Type} [TopologicalSpace T]
theorem isLocalHomeomorph_sigma₂ {ι : Type} {E : ι → Type} [∀ i, TopologicalSpace (E i)] (q : ∀ i, E i → T)
    (h : ∀ i, IsLocalHomeomorph (q i)) : IsLocalHomeomorph fun x : Σ i, E i => q x.1 x.2 := by
  refine IsLocalHomeomorph.mk _ fun ⟨i, e⟩ => ?_
  obtain ⟨f, hf, hq⟩ := h i e
  have : Nonempty (E i) := ⟨e⟩
  let g := (Topology.IsOpenEmbedding.sigmaMk (σ := E) (i := i)).toOpenPartialHomeomorph _
  have hg : ∀ y, g.symm ⟨i, y⟩ = y := fun y => g.left_inv (x := y) trivial
  refine ⟨g.symm.trans f, ⟨⟨e, trivial, rfl⟩, ?_⟩, ?_⟩
  · show g.symm ⟨i, e⟩ ∈ f.source
    rw [hg]; exact hf
  · rintro - ⟨⟨y', -, rfl⟩, -⟩
    show q i y' = f (g.symm ⟨i, y'⟩)
    rw [hg, hq]

def basicOpenSet (G : C(T, ℂ)) : Set (SpecContinuousFunctions T) := (PrimeSpectrum.basicOpen G : Set (PrimeSpectrum C(T, ℂ)))
theorem isOpen_bset (G : C(T, ℂ)) : IsOpen (basicOpenSet G) := (PrimeSpectrum.basicOpen G).isOpen
theorem evalPoint_mem_basicOpenSet_iff (t : T) (G : C(T, ℂ)) : (evalPoint t) (IsLocalRing.closedPoint ℂ) ∈ basicOpenSet G ↔ G t ≠ 0 := by
  show G ∉ Ideal.comap _ (IsLocalRing.maximalIdeal ℂ) ↔ _
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  rfl
variable [CHaus T] in
theorem basePoint_continuous {V : (SpecContinuousFunctions T).Etale} : Continuous (CPt.tp (V := V)) := by
  refine continuous_iff_continuousAt.2 fun v₀ => tendsto_nhds.2 fun U hU ht => ?_
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := v₀.tp)) (Set.disjoint_singleton_right.2 (fun h => h ht))
  let G : C(T, ℂ) := (ContinuousMap.mk Complex.ofReal Complex.continuous_ofReal).comp g
  have key : ∀ v : CPt V, (eh V) (v.1 (IsLocalRing.closedPoint ℂ)) ∈ basicOpenSet G ↔ G v.tp ≠ 0 := by
    intro v
    rw [show (eh V) (v.1 (IsLocalRing.closedPoint ℂ)) = (evalPoint v.tp) (IsLocalRing.closedPoint ℂ) by
      rw [← v.complexPoint_comp_eq_evalPoint]; rfl, evalPoint_mem_basicOpenSet_iff]
  refine Filter.mem_of_superset ((isOpen_bset G).preimage
    ((eh V).continuous.comp continuous_induced_dom) |>.mem_nhds ((key v₀).2 ?_)) fun v hv => ?_
  · simp [G, hg1 rfl]
  · by_contra hn
    exact ((key v).1 hv) (by simp [G, hg0 hn])

variable {T' : Type} [TopologicalSpace T'] [CHaus T]
theorem basePoint_over [CHaus T'] (φ : C(T', T)) {W : (SpecContinuousFunctions T').Etale} {V : (SpecContinuousFunctions T).Etale} (b : W.left ⟶ V.left)
    (hb : b ≫ eh V = eh W ≫ spc φ) (w : CPt W) : (CPt.over φ b hb w).tp = φ w.tp := by
  apply evalPoint_inj
  rw [← CPt.complexPoint_comp_eq_evalPoint]
  show (w.1 ≫ b) ≫ eh V = _
  rw [Category.assoc, hb, ← Category.assoc, w.complexPoint_comp_eq_evalPoint, evc_comp_spc]
omit [CHaus T] in
theorem over_cont (φ : C(T', T)) {W : (SpecContinuousFunctions T').Etale} {V : (SpecContinuousFunctions T).Etale} (b : W.left ⟶ V.left)
    (hb : b ≫ eh V = eh W ≫ spc φ) : Continuous (CPt.over φ b hb) :=
  continuous_induced_rng.2 (b.continuous.comp continuous_induced_dom)
omit [CHaus T] in
theorem loc_filter [T2Space T'] (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) {U : Set T} (hU : IsOpen U)
    {σ : T → q.E} (hσ : ContinuousOn σ U) (hs : ∀ s ∈ U, φ (q.q (σ s)) = s) {t₀ : T'} (h₀ : φ t₀ ∈ U) :
    ∃ U' : Set T', IsOpen U' ∧ t₀ ∈ U' ∧ U' ⊆ φ ⁻¹' U ∧
      ∀ t ∈ U', (q.q (σ (φ t)) = t ↔ q.q (σ (φ t₀)) = t₀) := by
  have hσφ : ContinuousOn (fun t => σ (φ t)) (φ ⁻¹' U) := hσ.comp φ.continuous.continuousOn fun t ht => ht
  have hUo : IsOpen (φ ⁻¹' U) := hU.preimage φ.continuous
  by_cases hg : q.q (σ (φ t₀)) = t₀
  · obtain ⟨e, he, hqe⟩ := h (σ (φ t₀))
    refine ⟨(φ ⁻¹' U ∩ (fun t => σ (φ t)) ⁻¹' e.source) ∩ q.q '' e.source,
      (hσφ.isOpen_inter_preimage hUo e.open_source).inter (q.loc.isOpenMap _ e.open_source),
      ⟨⟨h₀, he⟩, _, he, hg⟩, fun t ht => ht.1.1, fun t ht => ?_⟩
    simp only [hg, iff_true]
    obtain ⟨⟨htU, hte⟩, x, hx, rfl⟩ := ht
    have hinj := e.injOn
    rw [← hqe] at hinj
    rw [show σ (φ (q.q x)) = x from hinj hte hx (by simp [hs _ htU])]
  · refine ⟨φ ⁻¹' U ∩ (fun t => (q.q (σ (φ t)), t)) ⁻¹' (Set.diagonal T')ᶜ,
      ((q.loc.continuous.comp_continuousOn hσφ).prodMk continuousOn_id).isOpen_inter_preimage hUo
        isClosed_diagonal.isOpen_compl, ⟨h₀, hg⟩, fun t ht => ht.1, fun t ht => ?_⟩
    simp only [hg, iff_false]
    exact ht.2
end LocalHomeoSigma

open scoped Classical in
theorem good_iota' {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (Λ : Type)
    [CommRing Λ] (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) {V : (SpecContinuousFunctions T).Etale}
    (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ (q.push φ h) f) :
    Good Λ q (fun w : CPt ((bcE (spc φ)).obj V) =>
      (f (CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w w)).filter fun e => q.q e = w.tp) := by
  intro w₀
  have hb := (etaleBaseChange_isPullback (spc φ) V).w
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf (CPt.over φ _ hb w₀)
  change Fin n → T → q.E at σ
  choose Ui hUo hUt hUsub hUiff using fun i => LocalHomeoSigma.loc_filter φ q h hU (hσ i).1 (hσ i).2 (t₀ := w₀.tp)
    (by rw [← LocalHomeoSigma.basePoint_over φ _ hb]; exact hOU _ hv)
  let K := {i : Fin n // q.q (σ i (φ w₀.tp)) = w₀.tp}
  let e := Fintype.equivFin K
  refine ⟨CPt.over φ _ hb ⁻¹' O ∩ CPt.tp ⁻¹' ⋂ i, Ui i, ⋂ i, Ui i, Fintype.card K, fun k t => σ (e.symm k).1 (φ t),
    fun k => c (e.symm k).1, (hO.preimage (LocalHomeoSigma.over_cont φ _ hb)).inter
      ((isOpen_iInter_of_finite hUo).preimage LocalHomeoSigma.basePoint_continuous), ⟨hv, Set.mem_iInter.2 hUt⟩,
    isOpen_iInter_of_finite hUo, fun w hw => hw.2, fun k => ⟨(hσ (e.symm k).1).1.comp φ.continuous.continuousOn
      fun t ht => hUsub (e.symm k).1 (Set.mem_iInter.1 ht _), fun t ht => (hUiff (e.symm k).1 t (Set.mem_iInter.1 ht _)).2 (e.symm k).2⟩,
    fun w hw => ?_⟩
  have hw' := Set.mem_iInter.1 hw.2
  refine (congrArg (Finsupp.filter _) (he _ hw.1)).trans ?_
  simp only [LocalHomeoSigma.basePoint_over]
  show Finsupp.filter (fun e : q.E => q.q e = w.tp) (∑ x, Finsupp.single (σ x (φ w.tp) : q.E) (c x)) = _
  rw [Finsupp.filter_sum]
  have key : ∀ x, Finsupp.filter (fun e => q.q e = w.tp) (Finsupp.single (σ x (φ w.tp)) (c x)) =
      if q.q (σ x (φ w₀.tp)) = w₀.tp then Finsupp.single (σ x (φ w.tp)) (c x) else 0 := by
    intro x
    split_ifs with hx
    · exact Finsupp.filter_single_of_pos _ ((hUiff x w.tp (hw' x)).2 hx)
    · exact Finsupp.filter_single_of_neg _ (fun hx' => hx ((hUiff x w.tp (hw' x)).1 hx'))
  simp only [key]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun a => q.q (σ a (φ w₀.tp)) = w₀.tp) (fun x => by simp)]
  exact Fintype.sum_equiv e _ _ fun k => by simp

theorem isLocalHomeomorph_sigma' {T : Type} [TopologicalSpace T] {ι : Type} {E : ι → Type}
    [∀ i, TopologicalSpace (E i)] (q : ∀ i, E i → T) (h : ∀ i, IsLocalHomeomorph (q i)) :
    IsLocalHomeomorph fun x : Σ i, E i => q x.1 x.2 := LocalHomeoSigma.isLocalHomeomorph_sigma₂ q h
end UniformisedCohomology

end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ComplexPointPullback
theorem comp_aux {Y W : SmallScheme₂} (f : Y ⟶ W) (y : Y) {K : CommRingCat} (B : Y.residueField y ⟶ K) :
    (Spec.map B ≫ Y.fromSpecResidueField y) ≫ f = Spec.map (f.residueFieldMap y ≫ B) ≫ W.fromSpecResidueField (f y) := by
  rw [Spec.map_comp, Category.assoc, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
theorem exists_complexPoint_lift_of_etale {Y W : SmallScheme₂} (f : Y ⟶ W) [Etale f] (v : Sp ℂ ⟶ W) (y : Y)
    (hy : f y = v (IsLocalRing.closedPoint ℂ)) :
    ∃ u : Sp ℂ ⟶ Y, u ≫ f = v ∧ u (IsLocalRing.closedPoint ℂ) = y := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField ℂ W).symm.surjective v
  have e : (Scheme.SpecToEquivOfField ℂ W).symm ⟨x, a⟩ = Spec.map a ≫ W.fromSpecResidueField x := rfl
  rw [e] at hy ⊢
  have e2 : (Spec.map a ≫ W.fromSpecResidueField x) (IsLocalRing.closedPoint ℂ) = x :=
    Scheme.fromSpecResidueField_apply x (Spec.map a (IsLocalRing.closedPoint ℂ))
  rw [e2] at hy
  subst hy
  algebraize [(f.residueFieldMap y).hom, a.hom]
  let b : Y.residueField y →ₐ[W.residueField (f y)] ℂ := IsSepClosed.lift
  have hfac : f.residueFieldMap y ≫ CommRingCat.ofHom b.toRingHom = a := by
    ext1; exact b.comp_algebraMap
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Y.fromSpecResidueField y, ?_,
    Scheme.fromSpecResidueField_apply y _⟩
  exact (comp_aux f y _).trans (congrArg (fun z => Spec.map z ≫ W.fromSpecResidueField (f y)) hfac)
variable {X : SmallScheme₂}

variable {T : Type} [TopologicalSpace T]
theorem lift_cpt {W Y : (SpecContinuousFunctions T).Etale} (g : Y ⟶ W) (v : CPt W) (y : Y.left)
    (hy : g.left y = v.1 (IsLocalRing.closedPoint ℂ)) :
    ∃ w : CPt Y, CPt.map g w = v ∧ w.1 (IsLocalRing.closedPoint ℂ) = y := by
  obtain ⟨u, hu, hu'⟩ := exists_complexPoint_lift_of_etale g.left v.1 y hy
  exact ⟨⟨u, v.tp, by rw [← e_w g, ← Category.assoc, hu, v.complexPoint_comp_eq_evalPoint]⟩, Subtype.ext hu, hu'⟩
theorem isPullback_etale_left {Y₁ Y₂ W : X.Etale} (g₁ : Y₁ ⟶ W) (g₂ : Y₂ ⟶ W) :
    IsPullback (pullback.fst g₁ g₂).left (pullback.snd g₁ g₂).left g₁.left g₂.left :=
  (IsPullback.of_hasPullback g₁ g₂).map (Scheme.Etale.forget X ⋙ Over.forget X)
theorem exists_complexPoint_pullback {Y₁ Y₂ W : (SpecContinuousFunctions T).Etale} (g₁ : Y₁ ⟶ W) (g₂ : Y₂ ⟶ W) (w₁ : CPt Y₁) (w₂ : CPt Y₂)
    (h : CPt.map g₁ w₁ = CPt.map g₂ w₂) :
    ∃ u : CPt (pullback g₁ g₂), CPt.map (pullback.fst g₁ g₂) u = w₁ ∧ CPt.map (pullback.snd g₁ g₂) u = w₂ :=
  ⟨⟨(isPullback_etale_left g₁ g₂).lift w₁.1 w₂.1 (congrArg Subtype.val h), w₁.tp, by
    rw [← e_w (pullback.fst g₁ g₂), ← Category.assoc]
    exact (congrArg (· ≫ eh Y₁) ((isPullback_etale_left g₁ g₂).lift_fst _ _ _)).trans w₁.complexPoint_comp_eq_evalPoint⟩,
    Subtype.ext ((isPullback_etale_left g₁ g₂).lift_fst _ _ _), Subtype.ext ((isPullback_etale_left g₁ g₂).lift_snd _ _ _)⟩
theorem map_open {W Y : (SpecContinuousFunctions T).Etale} (g : Y ⟶ W) : IsOpenMap (CPt.map g) := by
  intro O hO
  obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hO
  have e : CPt.map g '' ((fun w : CPt Y => w.1 (IsLocalRing.closedPoint ℂ)) ⁻¹' G) =
      (fun v : CPt W => v.1 (IsLocalRing.closedPoint ℂ)) ⁻¹' (g.left '' G) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, rfl⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨w, hw, hw'⟩ := lift_cpt g v y e
      exact ⟨w, show w.1 (IsLocalRing.closedPoint ℂ) ∈ G from hw'.symm ▸ hy, hw⟩
  rw [e]
  exact (g.left.isOpenMap _ hG).preimage continuous_induced_dom
end ComplexPointPullback
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ComplexPointCoverGluing
variable {T : Type} [TopologicalSpace T]
theorem cov_pts {W : (SpecContinuousFunctions T).Etale} {S : Sieve W} (hS : S ∈ (SpecContinuousFunctions T).smallEtaleTopology W) (x : W.left) :
    ∃ (Y : (SpecContinuousFunctions T).Etale) (f : Y ⟶ W) (y : Y.left), S f ∧ f.left y = x := by
  obtain ⟨ι, Z, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have h1 : x ∈ ⋃ i, Set.range (g i).left := by rw [hS]; trivial
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 h1
  exact ⟨Z i, g i, y, Sieve.ofArrows_mk _ _ i, hy⟩
theorem cov_cpt {W : (SpecContinuousFunctions T).Etale} {S : Sieve W} (hS : S ∈ (SpecContinuousFunctions T).smallEtaleTopology W) (v : CPt W) :
    ∃ (Y : (SpecContinuousFunctions T).Etale) (f : Y ⟶ W) (_ : S f) (w : CPt Y), CPt.map f w = v := by
  obtain ⟨Y, f, y, hf, hy⟩ := cov_pts hS (v.1 (IsLocalRing.closedPoint ℂ))
  obtain ⟨w, hw, -⟩ := ComplexPointPullback.lift_cpt f v y hy
  exact ⟨Y, f, hf, w, hw⟩

variable [CHaus T] {Λ : Type} [CommRing Λ]
omit [CHaus T] in
theorem sep_cpt {W : (SpecContinuousFunctions T).Etale} {S : Sieve W} (hS : S ∈ (SpecContinuousFunctions T).smallEtaleTopology W) {M : Type}
    (a b : CPt W → M) (h : ∀ (Y : (SpecContinuousFunctions T).Etale) (g : Y ⟶ W), S g → ∀ w, a (CPt.map g w) = b (CPt.map g w)) :
    a = b := funext fun v => by
  obtain ⟨Y, g, hg, w, rfl⟩ := cov_cpt hS v
  exact h Y g hg w
theorem glue_cpt (q : LocalHomeoOver T) {W : (SpecContinuousFunctions T).Etale} {S : Sieve W} (hS : S ∈ (SpecContinuousFunctions T).smallEtaleTopology W)
    (s : ∀ ⦃Y : (SpecContinuousFunctions T).Etale⦄ (g : Y ⟶ W), S g → CPt Y → (q.E →₀ Λ))
    (hs : ∀ ⦃Y : (SpecContinuousFunctions T).Etale⦄ (g : Y ⟶ W) (hg : S g), Good Λ q (s g hg))
    (hc : ∀ ⦃Y Y' : (SpecContinuousFunctions T).Etale⦄ (g : Y ⟶ W) (g' : Y' ⟶ W) (hg : S g) (hg' : S g') (w : CPt Y) (w' : CPt Y'),
      CPt.map g w = CPt.map g' w' → s g hg w = s g' hg' w') :
    ∃ t : CPt W → (q.E →₀ Λ), Good Λ q t ∧ ∀ (Y : (SpecContinuousFunctions T).Etale) (g : Y ⟶ W) (hg : S g) w,
      t (CPt.map g w) = s g hg w := by
  choose Y g hg w hw using cov_cpt hS
  refine ⟨fun v => s (g v) (hg v) (w v), ?_, fun Y' g' hg' w' => hc _ _ _ _ _ _ (hw _)⟩
  intro v₀
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hs (g v₀) (hg v₀) (w v₀)
  refine ⟨CPt.map (g v₀) '' O, U, n, σ, c, ComplexPointPullback.map_open _ _ hO, ⟨_, hv, hw v₀⟩, hU, ?_, hσ, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [CPt.basePoint_map]
    exact hOU x hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [CPt.basePoint_map, ← he x hx]
    exact hc _ _ _ _ _ _ (hw _)
end ComplexPointCoverGluing
theorem isSheaf_pre' {T : Type} [TopologicalSpace T] [CHaus T] (Λ : Type) [CommRing Λ] (q : LocalHomeoOver T) :
    Presheaf.IsSheaf (SpecContinuousFunctions T).smallEtaleTopology (Pre Λ q) := by
  intro E U S hS x hx
  have hc : ∀ e : E, ∀ ⦃Y Y' : (SpecContinuousFunctions T).Etale⦄ (g : Y ⟶ U) (g' : Y' ⟶ U) (hg : S g) (hg' : S g') (w : CPt Y)
      (w' : CPt Y'), CPt.map g w = CPt.map g' w' → ((x g hg).hom e).1 w = ((x g' hg').hom e).1 w' := by
    intro e Y Y' g g' hg hg' w w' h
    obtain ⟨u, hu, hu'⟩ := ComplexPointPullback.exists_complexPoint_pullback g g' w w' h
    have := congrArg (fun φ : E ⟶ (Pre Λ q).obj _ => (φ.hom e).1 u)
      (hx (pullback.fst g g') (pullback.snd g g') hg hg' pullback.condition)
    exact hu ▸ hu' ▸ this
  choose t ht ht' using fun e => ComplexPointCoverGluing.glue_cpt q hS (fun Y g hg => ((x g hg).hom e).1)
    (fun Y g hg => ((x g hg).hom e).2) (hc e)
  let T : E ⟶ (Pre Λ q).obj (op U) := ModuleCat.ofHom
    { toFun := fun e => ⟨t e, ht e⟩
      map_add' := fun a b => Subtype.ext (ComplexPointCoverGluing.sep_cpt hS _ _ fun Y g hg w => by
        show t (a + b) (CPt.map g w) = t a (CPt.map g w) + t b (CPt.map g w)
        rw [ht' (a + b) _ g hg, ht' a _ g hg, ht' b _ g hg, map_add]
        rfl)
      map_smul' := fun r a => Subtype.ext (ComplexPointCoverGluing.sep_cpt hS _ _ fun Y g hg w => by
        show t (r • a) (CPt.map g w) = r • t a (CPt.map g w)
        rw [ht' (r • a) _ g hg, ht' a _ g hg, map_smul]
        rfl) }
  refine ⟨T, fun Y g hg => ?_, fun T' hT' => ?_⟩
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro e; apply Subtype.ext; funext w
    exact ht' e _ g hg w
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro e; apply Subtype.ext
    refine ComplexPointCoverGluing.sep_cpt hS _ _ fun Y g hg w => ?_
    have := congrArg (fun φ : E ⟶ (Pre Λ q).obj _ => (φ.hom e).1 w) (hT' g hg)
    refine this.trans ?_
    exact (ht' e _ g hg w).symm
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (Λ : Type) [CommRing Λ]
omit [CHaus T] in
theorem isLocalHomeomorph_sigma {ι : Type} {E : ι → Type} [∀ i, TopologicalSpace (E i)] (q : ∀ i, E i → T)
    (h : ∀ i, IsLocalHomeomorph (q i)) : IsLocalHomeomorph fun x : Σ i, E i => q x.1 x.2 := by
  first | exact isLocalHomeomorph_sigma' q h | exact isLocalHomeomorph_sigma' (q := q) h
theorem isSheaf_pre (q : LocalHomeoOver T) : Presheaf.IsSheaf (SpecContinuousFunctions T).smallEtaleTopology (Pre Λ q) := by
  first | exact isSheaf_pre' Λ q | exact isSheaf_pre' q | exact isSheaf_pre' (Λ := Λ) q
open scoped Classical in
theorem good_iota (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) {V : (SpecContinuousFunctions T).Etale}
    (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ (q.push φ h) f) :
    Good Λ q (fun w : CPt ((bcE (spc φ)).obj V) =>
      (f (CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w w)).filter fun e => q.q e = w.tp) := by
  first | exact good_iota' Λ φ q h f hf | exact good_iota' φ q h f hf | exact good_iota' (Λ := Λ) φ q h f hf
end UniformisedCohomology
end
end
section
open Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCohomology
namespace CompactQuotientSpace
variable {T : Type} [TopologicalSpace T]
abbrev CollapseQuotient (A : Set T) : Type := OnePoint (Aᶜ : Set T)
theorem compactHausdorff_collapseQuotient [CHaus T] {A : Set T} (hA : IsClosed A) : CHaus (CollapseQuotient A) :=
  haveI : LocallyCompactSpace (Aᶜ : Set T) := hA.isOpen_compl.locallyCompactSpace
  { }
open Classical in
def qf (A : Set T) (t : T) : CollapseQuotient A := if h : t ∈ A then OnePoint.infty else ((⟨t, h⟩ : (Aᶜ : Set T)) : OnePoint _)
theorem collapseMap_of_mem {A : Set T} {t : T} (h : t ∈ A) : qf A t = OnePoint.infty := by simp [qf, h]
theorem qf_of_notMem {A : Set T} {t : T} (h : t ∉ A) : qf A t = ((⟨t, h⟩ : (Aᶜ : Set T)) : OnePoint _) := by simp [qf, h]
theorem qf_eq_infty_iff {A : Set T} (t : T) : qf A t = OnePoint.infty ↔ t ∈ A := by
  by_cases h : t ∈ A
  · simp [qf, h]
  · simp [qf, h]
theorem continuous_collapseMap [CHaus T] {A : Set T} (hA : IsClosed A) : Continuous (qf A) := by
  rw [continuous_def]
  intro O hO
  by_cases hi : OnePoint.infty ∈ O
  · rw [OnePoint.isOpen_iff_of_mem hi] at hO
    have hc : IsCompact (Subtype.val '' ((↑) ⁻¹' O : Set (Aᶜ : Set T))ᶜ : Set T) :=
      hO.2.image continuous_subtype_val
    have e : qf A ⁻¹' O = (Subtype.val '' ((↑) ⁻¹' O : Set (Aᶜ : Set T))ᶜ : Set T)ᶜ := by
      ext t
      by_cases ht : t ∈ A
      · simp [collapseMap_of_mem ht, hi, ht]
      · simp [qf_of_notMem ht, ht]
    rw [e]
    exact hc.isClosed.isOpen_compl
  · rw [OnePoint.isOpen_iff_of_notMem hi] at hO
    have e : qf A ⁻¹' O = Subtype.val '' ((↑) ⁻¹' O : Set (Aᶜ : Set T)) := by
      ext t
      by_cases ht : t ∈ A
      · simp [collapseMap_of_mem ht, hi, ht]
      · simp [qf_of_notMem ht, ht]
    rw [e]
    exact hA.isOpen_compl.isOpenMap_subtype_val _ hO
def qc [CHaus T] {A : Set T} (hA : IsClosed A) : C(T, CollapseQuotient A) := ⟨qf A, continuous_collapseMap hA⟩
end CompactQuotientSpace
end UniformisedCohomology
end
end
section
open Polynomial Topology
noncomputable section
namespace UniformisedCohomology
namespace ContinuousPolynomialRoots
variable {T : Type} [TopologicalSpace T]

abbrev evAt (s : T) : C(T, ℂ) →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ s).toRingHom

def polyAt (p : C(T, ℂ)[X]) (s : T) (x : ℂ) : ℂ := (p.map (evAt s)).eval x

theorem continuous_polyAt (p : C(T, ℂ)[X]) : Continuous fun y : T × ℂ => polyAt p y.1 y.2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun y : T × ℂ => polyAt (p + q) y.1 y.2) = fun y => polyAt p y.1 y.2 + polyAt q y.1 y.2 := by
      funext y; simp [polyAt]
    rw [this]; exact hp.add hq
  | monomial n a =>
    have : (fun y : T × ℂ => polyAt (monomial n a) y.1 y.2) = fun y => a y.1 * y.2 ^ n := by
      funext y; simp [polyAt, map_monomial]
    rw [this]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem eval_apply_eq_polyAt (p : C(T, ℂ)[X]) (f : C(T, ℂ)) (s : T) : (p.eval f) s = polyAt p s (f s) := by
  unfold polyAt
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (evAt s) f).symm

theorem fix_ball (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hL : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ‖g x - g y‖ ≤ (1 / 2) * ‖x - y‖)
    (h0 : ‖g c - c‖ ≤ r / 2) : ∃ x ∈ Metric.closedBall c r, g x = x := by
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hm : Set.MapsTo g (Metric.closedBall c r) (Metric.closedBall c r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have h1 := hL x (by rwa [Metric.mem_closedBall, dist_eq_norm]) c hc
    have h2 : g x - c = (g x - g c) + (g c - c) := by ring
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith)
  have hk : ContractingWith (1 / 2 : NNReal) (hm.restrict g _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hL x x.2 y y.2
    simpa [dist_eq_norm, Subtype.dist_eq] using this
  have : CompleteSpace (Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨y, hf, -⟩ := hk.exists_fixedPoint ⟨c, hc⟩ (edist_ne_top _ _)
  exact ⟨y.1, y.2, congrArg Subtype.val hf⟩

theorem exists_root (t : T) (hcl : ∀ U ∈ 𝓝 t, ∃ W : Set T, IsClopen W ∧ t ∈ W ∧ W ⊆ U) (p : C(T, ℂ)[X]) (c : ℂ)
    (h0 : polyAt p t c = 0) (h1 : polyAt (derivative p) t c ≠ 0) :
    ∃ f : C(T, ℂ), f t = c ∧ ∀ᶠ s in 𝓝 t, (p.eval f) s = 0 := by
  set d := polyAt (derivative p) t c with hd
  have hF : Continuous fun y : T × ℂ => 1 - polyAt (derivative p) y.1 y.2 / d :=
    continuous_const.sub ((continuous_polyAt _).div_const _)
  have hF0 : 1 - polyAt (derivative p) t c / d = 0 := by
    rw [← hd, div_self h1, sub_self]
  have hn : {y : T × ℂ | ‖1 - polyAt (derivative p) y.1 y.2 / d‖ < 1 / 2} ∈ 𝓝 (t, c) := by
    refine (hF.norm.isOpen_preimage _ isOpen_Iio |>.mem_nhds) ?_
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [hF0]; simp
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hn
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhds_iff.1 hv
  set r := r' / 2 with hrdef
  have hr : 0 < r := by positivity
  have hball : Metric.closedBall c r ⊆ v := (Metric.closedBall_subset_ball (by linarith)).trans hb
  have hG : Continuous fun s : T => polyAt p s c / d :=
    ((continuous_polyAt p).comp (continuous_id.prodMk continuous_const)).div_const _
  have hn2 : {s : T | ‖polyAt p s c / d‖ < r / 2} ∈ 𝓝 t := by
    refine (hG.norm.isOpen_preimage _ isOpen_Iio |>.mem_nhds) ?_
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [h0]; simpa using half_pos hr
  obtain ⟨W, hWc, htW, hWs⟩ := hcl _ (Filter.inter_mem hu hn2)
  let N : T → ℂ → ℂ := fun s x => x - polyAt p s x / d
  have hd0 : d ≠ 0 := h1
  have hLip : ∀ s ∈ W, ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      ‖N s x - N s y‖ ≤ (1 / 2) * ‖x - y‖ := by
    intro s hs x hx y hy
    have hdiff : ∀ z ∈ Metric.closedBall c r, DifferentiableAt ℂ (N s) z := fun z _ =>
      differentiableAt_id.sub (((p.map (evAt s)).differentiable z).div_const d)
    have hder : ∀ z ∈ Metric.closedBall c r, ‖deriv (N s) z‖ ≤ 1 / 2 := by
      intro z hz
      have e : deriv (N s) z = 1 - polyAt (derivative p) s z / d := by
        have h3 : HasDerivAt (N s) (1 - (p.map (evAt s)).derivative.eval z / d) z :=
          (hasDerivAt_id z).sub (((p.map (evAt s)).hasDerivAt z).div_const d)
        rw [h3.deriv, polyAt, Polynomial.derivative_map]
      rw [e]
      exact (huv (Set.mk_mem_prod (hWs hs).1 (hball hz))).le
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le hdiff hder hy hx
  have hfix : ∀ s ∈ W, ∃ x ∈ Metric.closedBall c r, N s x = x := fun s hs =>
    fix_ball (N s) c r hr (hLip s hs) (by
      have := (hWs hs).2
      have e : N s c - c = -(polyAt p s c / d) := by simp [N]
      rw [e, norm_neg]; exact le_of_lt this)
  choose! x hx hNx using hfix
  have hroot : ∀ s ∈ W, polyAt p s (x s) = 0 := fun s hs => by
    have := hNx s hs
    simp only [N, sub_eq_self, div_eq_zero_iff] at this
    exact this.resolve_right hd0
  have hxt : x t = c := by
    have h2 := hLip t htW (x t) (hx t htW) c (Metric.mem_closedBall_self hr.le)
    have e : N t c = c := by simp [N, h0]
    rw [hNx t htW, e] at h2
    have : ‖x t - c‖ ≤ 0 := by linarith [norm_nonneg (x t - c)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hxc : ContinuousOn x W := by
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    have hH : Continuous fun s : T => polyAt p s (x s₀) / d :=
      ((continuous_polyAt p).comp (continuous_id.prodMk continuous_const)).div_const _
    have hev : ∀ᶠ s in 𝓝 s₀, ‖polyAt p s (x s₀) / d‖ < ε / 2 := by
      refine (hH.norm.isOpen_preimage _ isOpen_Iio).mem_nhds ?_
      simp only [Set.mem_preimage, Set.mem_Iio]
      rw [hroot s₀ hs₀]; simpa using half_pos hε
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hsW
    have h2 := hLip s hsW (x s) (hx s hsW) (x s₀) (hx s₀ hs₀)
    rw [hNx s hsW] at h2
    have e : x s - x s₀ = (x s - N s (x s₀)) - polyAt p s (x s₀) / d := by simp only [N]; ring
    have h3 : ‖x s - x s₀‖ ≤ (1 / 2) * ‖x s - x s₀‖ + ‖polyAt p s (x s₀) / d‖ := by
      conv_lhs => rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    linarith
  classical
  have hfc : Continuous fun s => if s ∈ W then x s else 0 := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases hs : s ∈ W
    · refine (hxc.continuousAt (hWc.isOpen.mem_nhds hs)).congr ?_
      filter_upwards [hWc.isOpen.mem_nhds hs] with y hy
      simp [hy]
    · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [hWc.compl.isOpen.mem_nhds hs] with y hy
      have : y ∉ W := hy
      simp [this]
  refine ⟨⟨_, hfc⟩, ?_, ?_⟩
  · simp [htW, hxt]
  · filter_upwards [hWc.isOpen.mem_nhds htW] with s hs
    rw [eval_apply_eq_polyAt]
    simpa [hs] using hroot s hs
end ContinuousPolynomialRoots
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CocycleLiftOnBasicOpens
section ring
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
abbrev BasicOpenScheme (f : R) : SmallScheme₂ := Sp (Localization.Away f)
def mq (f : R) : BasicOpenScheme f ⟶ Sp R := specMapOfRingHom₂ (algebraMap R (Localization.Away f))
instance (f : R) : IsOpenImmersion (mq f) := IsOpenImmersion.of_isLocalization f
def lf (f : R) (γ : R →+* A) (hu : IsUnit (γ f)) : Sp A ⟶ BasicOpenScheme f := specMapOfRingHom₂ (IsLocalization.Away.lift f hu)
theorem lf_comp_mq (f : R) (γ : R →+* A) (hu : IsUnit (γ f)) : lf f γ hu ≫ mq f = specMapOfRingHom₂ γ := by
  unfold lf mq specMapOfRingHom₂
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
theorem specMap_comp_specMap₁₁ (γ : R →+* A) (δ : A →+* B) : specMapOfRingHom₂ δ ≫ specMapOfRingHom₂ γ = specMapOfRingHom₂ (δ.comp γ) := by
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem basicOpenScheme_hom_ext {Z : SmallScheme₂} (f : R) {a b : Z ⟶ BasicOpenScheme f} (h : a ≫ mq f = b ≫ mq f) : a = b :=
  (cancel_mono (mq f)).1 h
theorem unit_l (f g : R) : IsUnit (algebraMap R (Localization.Away (f * g)) f) := by
  have h : IsUnit (algebraMap R (Localization.Away (f * g)) (f * g)) := IsLocalization.Away.algebraMap_isUnit (f * g)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h
theorem unit_r (f g : R) : IsUnit (algebraMap R (Localization.Away (f * g)) g) := by
  have h : IsUnit (algebraMap R (Localization.Away (f * g)) (f * g)) := IsLocalization.Away.algebraMap_isUnit (f * g)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h
def il (f g : R) : BasicOpenScheme (f * g) ⟶ BasicOpenScheme f := lf f _ (unit_l f g)
def ir (f g : R) : BasicOpenScheme (f * g) ⟶ BasicOpenScheme g := lf g _ (unit_r f g)
theorem il_comp_mq (f g : R) : il f g ≫ mq f = mq (f * g) := lf_comp_mq _ _ _
theorem ir_comp_mq (f g : R) : ir f g ≫ mq g = mq (f * g) := lf_comp_mq _ _ _
theorem mem_range (f : R) (p : Sp R) : p ∈ Set.range (mq f) ↔ f ∉ (show PrimeSpectrum R from p).asIdeal := by
  have h := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  have e : Set.range (mq f) = Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := rfl
  rw [e, h]
  rfl
theorem exists_lift {Z : SmallScheme₂} (a : Z ⟶ Sp R) (f g : R) (p : Z ⟶ BasicOpenScheme f) (p' : Z ⟶ BasicOpenScheme g) (h : p ≫ mq f = a)
    (h' : p' ≫ mq g = a) : ∃ l : Z ⟶ BasicOpenScheme (f * g), l ≫ il f g = p ∧ l ≫ ir f g = p' := by
  have hr : Set.range a ⊆ Set.range (mq (f * g)) := by
    rintro _ ⟨z, rfl⟩
    rw [mem_range]
    intro hm
    rcases (show PrimeSpectrum R from a z).isPrime.mem_or_mem hm with hm | hm
    · refine (mem_range f (a z)).1 ⟨p z, ?_⟩ hm
      rw [← h]; rfl
    · refine (mem_range g (a z)).1 ⟨p' z, ?_⟩ hm
      rw [← h']; rfl
  have e := IsOpenImmersion.lift_fac (mq (f * g)) a hr
  refine ⟨IsOpenImmersion.lift (mq (f * g)) a hr, basicOpenScheme_hom_ext _ ?_, basicOpenScheme_hom_ext _ ?_⟩
  · rw [Category.assoc, il_comp_mq, e, h]
  · rw [Category.assoc, ir_comp_mq, e, h']
end ring
section pts
variable {T : Type} [TopologicalSpace T]
abbrev ev (t : T) : C(T, ℂ) →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom
theorem ev_unit (f : C(T, ℂ)) (t : T) (h : f t ≠ 0) : IsUnit (ev t f) := isUnit_iff_ne_zero.2 h
def ee (f : C(T, ℂ)) (t : T) (h : f t ≠ 0) : Sp ℂ ⟶ BasicOpenScheme f := lf f (ev t) (ev_unit f t h)
theorem ee_comp_mq (f : C(T, ℂ)) (t : T) (h : f t ≠ 0) : ee f t h ≫ mq f = evalPoint t := lf_comp_mq _ _ _
def pe (f : C(T, ℂ)) (t : T) (h : f t ≠ 0) : PrimeSpectrum (Localization.Away f) := ee f t h (IsLocalRing.closedPoint ℂ)
theorem mem_localizedEvalPrime_iff (f : C(T, ℂ)) (t : T) (h : f t ≠ 0) (a : Localization.Away f) :
    a ∈ (pe f t h).asIdeal ↔ IsLocalization.Away.lift (S := Localization.Away f) f (ev_unit f t h) a = 0 := by
  change IsLocalization.Away.lift (S := Localization.Away f) f (ev_unit f t h) a ∈ (IsLocalRing.closedPoint ℂ).asIdeal ↔ _
  simp [IsLocalRing.closedPoint, IsLocalRing.maximalIdeal_eq_bot]
abbrev al (f : C(T, ℂ)) : C(T, ℂ) →+* Localization.Away f := algebraMap C(T, ℂ) (Localization.Away f)
theorem lift_zero_iff (f : C(T, ℂ)) (a : Localization.Away f) (n : ℕ) (r : C(T, ℂ))
    (hz : a * al f f ^ n = al f r) (t : T) (h : f t ≠ 0) :
    IsLocalization.Away.lift (S := Localization.Away f) f (ev_unit f t h) a = 0 ↔ r t = 0 := by
  have e := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f (ev_unit f t h)) hz
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at e
  have e' : IsLocalization.Away.lift (S := Localization.Away f) f (ev_unit f t h) a * f t ^ n = r t := e
  rw [← e']
  simp [h]
theorem continuous_localizedEvalPrime (f : C(T, ℂ)) {U : Set T} (hU : ∀ t ∈ U, f t ≠ 0) :
    Continuous (fun t : U => pe f t.1 (hU _ t.2)) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨a, rfl⟩
  obtain ⟨n, r, hz⟩ := IsLocalization.Away.surj f a
  have : (fun t : U => pe f t.1 (hU _ t.2)) ⁻¹' (PrimeSpectrum.basicOpen a : Set _) = {t : U | r t.1 ≠ 0} := by
    ext t
    exact not_congr ((mem_localizedEvalPrime_iff f t.1 (hU _ t.2) a).trans (lift_zero_iff f a n r hz t.1 (hU _ t.2)))
  rw [this]
  exact isOpen_ne_fun (r.continuous.comp continuous_subtype_val) continuous_const
theorem lc_zero {M : Type} [Zero M] (f : C(T, ℂ)) (F : LocallyConstant (BasicOpenScheme f) M)
    (h : ∀ t (ht : f t ≠ 0), F (pe f t ht) = 0) : F = 0 := by
  by_contra hF
  obtain ⟨p, hp⟩ : ∃ p, F p ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hF (LocallyConstant.ext hn)
  have hZ : IsOpen (F ⁻¹' {0}ᶜ : Set (PrimeSpectrum (Localization.Away f))) := F.isLocallyConstant _
  obtain ⟨_, ⟨a, rfl⟩, hpa, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (show PrimeSpectrum (Localization.Away f) from p) ∈ (F ⁻¹' {0}ᶜ : Set (PrimeSpectrum (Localization.Away f))) from hp) hZ
  obtain ⟨n, r, hz⟩ := IsLocalization.Away.surj f a
  by_cases hex : ∃ t, f t ≠ 0 ∧ r t ≠ 0
  · obtain ⟨t, ht, hr⟩ := hex
    have hm : pe f t ht ∈ (PrimeSpectrum.basicOpen a : Set _) :=
      not_congr ((mem_localizedEvalPrime_iff f t ht a).trans (lift_zero_iff f a n r hz t ht)) |>.2 hr
    exact hsub hm (h t ht)
  · push Not at hex
    have hfr : f * r = 0 := ContinuousMap.ext fun t => by
      by_cases ht : f t = 0
      · simp [ht]
      · simp [hex t ht]
    have hu : IsUnit (al f f) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have h0 : al f r = 0 := by
      have := congrArg (al f) hfr
      rw [map_mul, map_zero] at this
      rw [← one_mul (al f r), ← hv, mul_assoc, this]
      exact mul_zero v
    rw [h0] at hz
    have hv' : al f f ^ n * v ^ n = 1 := by rw [← mul_pow, mul_comm, hv, one_pow]
    have ha : a = 0 := by
      rw [← mul_one a, ← hv', ← mul_assoc, hz]
      exact zero_mul (v ^ n)
    apply hpa
    rw [ha]
    exact Ideal.zero_mem _
end pts
end CocycleLiftOnBasicOpens
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace AnalytificationFibre
variable {T T' W : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace W]

theorem spc_comp_spc_of_const (φ : C(T', T)) (t : T) (ι : C(W, T')) (hc : ∀ w, φ (ι w) = t) :
    spc ι ≫ spc φ = specStructureMap W ≫ evalPoint t := by
  rw [spc_comp_spc]
  unfold spc specStructureMap evalPoint specMapOfRingHom₂
  rw [← Spec.map_comp]
  congr 1
  ext g w
  simp [hc]

theorem isAn_lift_fibre {X Y Z F : SmallScheme₂} {f : Y ⟶ Sp ℂ} {p : X ⟶ Y} {ε : SpecContinuousFunctions T ⟶ Y} {ε' : SpecContinuousFunctions T' ⟶ X}
    {φ : C(T', T)} {a : Z ⟶ X} {b : Z ⟶ SpecContinuousFunctions T} {r : SpecContinuousFunctions T' ⟶ Z} (hε : IsAnalyticModel f ε) (hε' : IsAnalyticModel (p ≫ f) ε')
    (sq : IsPullback a b p ε) (ha : r ≫ a = ε') (hb : r ≫ b = spc φ) (t : T) {g' : F ⟶ Z} {p' : F ⟶ Sp ℂ}
    (sq' : IsPullback g' p' b (evalPoint t)) (ι : C(W, T')) (hι : Function.Injective ι)
    (hr : Set.range ι = φ ⁻¹' {t}) (h : spc ι ≫ spc φ = specStructureMap W ≫ evalPoint t) :
    IsAnalyticModel p' (sq'.lift (spc ι ≫ r) (specStructureMap W) (by rw [Category.assoc, hb, h])) := by
  have key : ∀ s : W, evalPoint s ≫ spc ι ≫ r ≫ a = evalPoint (ι s) ≫ ε' := by
    intro s; rw [ha, ← Category.assoc, evc_comp_spc]
  refine ⟨sq'.lift_snd _ _ _, ?_, ?_⟩
  · intro s s' hs
    apply hι
    apply hε'.inj
    have := congrArg (· ≫ g' ≫ a) hs
    simp only [Category.assoc, sq'.lift_fst_assoc] at this
    rw [← key, ← key, this]
  · intro x
    have hx : x.1 ≫ p' = 𝟙 _ := x.2
    obtain ⟨t', ht'⟩ := hε'.surj ⟨x.1 ≫ g' ≫ a, by
      simp only [Category.assoc]
      rw [sq.w_assoc, sq'.w_assoc, hε.ovr, evalPoint_comp_structMap, Category.comp_id, hx]⟩
    change evalPoint t' ≫ ε' = x.1 ≫ g' ≫ a at ht'
    have hφt : φ t' = t := by
      apply hε.inj
      rw [← evc_comp_spc, Category.assoc, ← hb, Category.assoc, ← sq.w, ← Category.assoc r, ha,
        ← Category.assoc, ht']
      simp only [Category.assoc]
      rw [sq.w, ← Category.assoc g', sq'.w, Category.assoc, ← Category.assoc x.1, hx, Category.id_comp]
    obtain ⟨s, hs⟩ : t' ∈ Set.range ι := by rw [hr]; exact hφt
    refine ⟨s, ?_⟩
    apply sq'.hom_ext
    · rw [Category.assoc, sq'.lift_fst]
      apply sq.hom_ext
      · rw [Category.assoc, Category.assoc, key, hs, ht', Category.assoc]
      · rw [Category.assoc, Category.assoc, Category.assoc, hb, ← Category.assoc, evc_comp_spc, hs, evc_comp_spc, hφt,
          sq'.w, ← Category.assoc, hx, Category.id_comp]
    · rw [Category.assoc, sq'.lift_snd, evalPoint_comp_structMap, hx]

end AnalytificationFibre
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SpectrumConnectedness
variable {T : Type} [TopologicalSpace T]
theorem idem_triv [PreconnectedSpace T] (e : C(T, ℂ)) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h01 : ∀ x, e x = 0 ∨ e x = 1 := fun x => by
    have : e x * e x = e x := DFunLike.congr_fun he x
    by_cases h : e x = 0
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by rw [this, mul_one]))
  have c0 : IsClosed {x | e x = 0} := isClosed_eq e.continuous continuous_const
  have c1 : IsClosed {x | e x = 1} := isClosed_eq e.continuous continuous_const
  have e1 : {x | e x = 0} = {x | e x = 1}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases h01 x with h | h <;> simp [h]
  have hcl : IsClopen {x | e x = 0} := ⟨c0, by rw [e1]; exact c1.isOpen_compl⟩
  rcases isClopen_iff.1 hcl with h | h
  · right
    ext x
    have : x ∉ {x | e x = 0} := by rw [h]; exact Set.notMem_empty x
    exact (h01 x).resolve_left this
  · left
    ext x
    have : x ∈ {x | e x = 0} := by rw [h]; trivial
    exact this
theorem primeSpectrum_preconnected [PreconnectedSpace T] : PreconnectedSpace (PrimeSpectrum C(T, ℂ)) := by
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
  rcases idem_triv e he with rfl | rfl
  · left; simp
  · right; simp
end SpectrumConnectedness
open SpectrumConnectedness
variable (Λ : Type) [CommRing Λ]
theorem constantCoeffHZero_holds : ConstantCoeffHZero Λ := by
  intro T _ _ _ M
  have : PreconnectedSpace (SpecContinuousFunctions T) := primeSpectrum_preconnected (T := T)
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  have : Nontrivial C(T, ℂ) := ⟨0, 1, fun h => zero_ne_one (DFunLike.congr_fun h t₀)⟩
  obtain ⟨p₀⟩ : Nonempty (SpecContinuousFunctions T) := inferInstanceAs (Nonempty (PrimeSpectrum C(T, ℂ)))
  constructor
  · intro c c' h
    apply (lcEquiv (Sp ℂ) M).injective
    ext x
    have h1 := congrArg (fun d => lcEquiv (SpecContinuousFunctions T) M d p₀) h
    simp only [lcEquiv_act] at h1
    have e : x = (specStructureMap T) p₀ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [e]; exact h1
  · intro d
    set F := lcEquiv (SpecContinuousFunctions T) M d with hF
    refine ⟨(lcEquiv (Sp ℂ) M).symm (LocallyConstant.const _ (F p₀)), ?_⟩
    apply (lcEquiv (SpecContinuousFunctions T) M).injective
    ext x
    rw [lcEquiv_act, LinearEquiv.apply_symm_apply, ← hF]
    exact F.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
end UniformisedCohomology
end
end
