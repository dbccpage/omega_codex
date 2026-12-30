import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
section
open CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing.ComplexFramePoints
section abs
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢]
def ConjugateIntersectionSubgroup (K : Subgroup 𝒢) (δ : 𝒢) : Subgroup 𝒢 where
  carrier := {k | k ∈ K ∧ δ⁻¹ * k * δ ∈ K}
  one_mem' := ⟨K.one_mem, by simp [K.one_mem]⟩
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by
    have := K.mul_mem ha.2 hb.2
    simpa [mul_assoc] using this⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
    have := K.inv_mem ha.2
    simpa [mul_assoc] using this⟩
theorem mem_conjugateIntersectionSubgroup {K : Subgroup 𝒢} {δ k : 𝒢} : k ∈ ConjugateIntersectionSubgroup K δ ↔ k ∈ K ∧ δ⁻¹ * k * δ ∈ K := Iff.rfl
def p₂ (K : Subgroup 𝒢) (δ : 𝒢) : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ → 𝒢 ⧸ K :=
  Quotient.map' id fun _ _ h => QuotientGroup.leftRel_apply.2 (QuotientGroup.leftRel_apply.1 h).1
def p₁ (K : Subgroup 𝒢) (δ : 𝒢) : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ → 𝒢 ⧸ K :=
  Quotient.map' (· * δ) fun _ _ h => QuotientGroup.leftRel_apply.2 (by
    have := (QuotientGroup.leftRel_apply.1 h).2
    simpa [mul_assoc] using this)
variable {D : Type} [TopologicalSpace D] [MulAction Γ D] {X C : EtaleCohomologyTheory.SmallScheme₂} {P : Type} [TopologicalSpace P]
theorem loc_of_inv {f : D → P} (hl : ∀ ζ₀, ∃ (N : Set P) (ρ : P → D), IsOpen N ∧ f ζ₀ ∈ N ∧ ρ (f ζ₀) = ζ₀ ∧
    ContinuousOn ρ N ∧ (∀ z ∈ N, f (ρ z) = z) ∧ ∀ W, IsOpen W → W ⊆ N → IsOpen (ρ '' W)) : IsLocalHomeomorph f := by
  refine IsLocalHomeomorph.mk _ fun ζ₀ => ?_
  obtain ⟨N, ρ, hN, h0, h1, hc, hr, ho⟩ := hl ζ₀
  refine ⟨{ toFun := f, invFun := ρ, source := ρ '' N, target := N
            map_source' := ?_, map_target' := fun z hz => ⟨z, hz, rfl⟩, left_inv' := ?_, right_inv' := hr
            open_source := ho N hN subset_rfl, open_target := hN, continuousOn_toFun := ?_
            continuousOn_invFun := hc }, ⟨_, h0, h1⟩, fun _ _ => rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    show f (ρ z) ∈ N
    rwa [hr z hz]
  · rintro _ ⟨z, hz, rfl⟩
    show ρ (f (ρ z)) = ρ z
    rw [hr z hz]
  · refine (continuousOn_open_iff (ho N hN subset_rfl)).2 fun W hW => ?_
    have : ρ '' N ∩ f ⁻¹' W = ρ '' (N ∩ W) := by
      ext ζ
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩
        have h' : f (ρ z) ∈ W := h
        rw [hr z hz] at h'
        exact ⟨z, ⟨hz, h'⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        show f (ρ z) ∈ W
        rwa [hr z hz]
    rw [this]
    exact ho _ (hN.inter hW) Set.inter_subset_left
theorem assemble {K : Subgroup 𝒢} [MulAction Γ (𝒢 ⧸ K)] (ι : Γ →* 𝒢) (δ : 𝒢)
    (hact : ∀ (γ : Γ) (x : 𝒢), γ • (x : 𝒢 ⧸ K) = ((ι γ * x : 𝒢) : 𝒢 ⧸ K)) (f : X ⟶ Sp ℂ) (c₁ c₂ : C ⟶ X)
    (h : c₂ ≫ f = c₁ ≫ f) (u : D → 𝒢 ⧸ K → UniformisedCohomology.Pts f) (U : UniformisedCohomology.Unif f Γ D (𝒢 ⧸ K) u)
    (Q : D → 𝒢 → UniformisedCohomology.Pts (c₁ ≫ f) → Prop) (hex : ∀ ζ x, ∃ z, Q ζ x z)
    (h₂ : ∀ ζ x z, Q ζ x z → z.map c₂ h = u ζ (x : 𝒢))
    (h₁ : ∀ ζ x z, Q ζ x z → z.map c₁ rfl = u ζ ((x * δ : 𝒢) : 𝒢 ⧸ K))
    (heq : ∀ (ζ : D) x z (ζ' : D) x' z', Q ζ x z → Q ζ' x' z' →
      (z = z' ↔ ∃ γ : Γ, γ • ζ = ζ' ∧ (ι γ * x)⁻¹ * x' ∈ K ∧ δ⁻¹ * ((ι γ * x)⁻¹ * x') * δ ∈ K))
    (hsrj : ∀ z, ∃ ζ x, Q ζ x z)
    (hl : ∀ ζ₀ x z₀, Q ζ₀ x z₀ → ∃ (N : Set (UniformisedCohomology.Pts (c₁ ≫ f))) (ρ : UniformisedCohomology.Pts (c₁ ≫ f) → D), IsOpen N ∧ z₀ ∈ N ∧
      ρ z₀ = ζ₀ ∧ ContinuousOn ρ N ∧ (∀ z ∈ N, Q (ρ z) x z) ∧ ∀ W, IsOpen W → W ⊆ N → IsOpen (ρ '' W)) :
    ∃ (S' : Type) (_ : MulAction Γ S') (m : 𝒢 → S') (π₁ π₂ : S' →[Γ] (𝒢 ⧸ K)) (u' : D → S' → UniformisedCohomology.Pts (c₁ ≫ f)),
      Function.Surjective m ∧ (∀ x x', m x = m x' ↔ x⁻¹ * x' ∈ K ∧ δ⁻¹ * (x⁻¹ * x') * δ ∈ K) ∧
      (∀ x, π₁ (m x) = (x * δ : 𝒢)) ∧ (∀ x, π₂ (m x) = (x : 𝒢)) ∧ UniformisedCohomology.Unif (c₁ ≫ f) Γ D S' u' ∧
      (∀ x s, (u' x s).map c₁ rfl = u x (π₁ s)) ∧ ∀ x s, (u' x s).map c₂ h = u x (π₂ s) := by
  classical
  letI act : MulAction Γ (𝒢 ⧸ ConjugateIntersectionSubgroup K δ) := MulAction.compHom _ ι
  have hs : ∀ (γ : Γ) (x : 𝒢), γ • (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ) = ((ι γ * x : 𝒢) : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ) := fun _ _ => rfl
  have hmk : ∀ x x' : 𝒢, (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ) = x' ↔ x⁻¹ * x' ∈ K ∧ δ⁻¹ * (x⁻¹ * x') * δ ∈ K := fun x x' =>
    QuotientGroup.eq
  let π₁ : (𝒢 ⧸ ConjugateIntersectionSubgroup K δ) →[Γ] (𝒢 ⧸ K) := ⟨p₁ K δ, fun γ s => by
    induction s using QuotientGroup.induction_on with
    | H x => 
      show p₁ K δ (γ • (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ)) = γ • p₁ K δ x
      rw [hs]
      show (((ι γ * x) * δ : 𝒢) : 𝒢 ⧸ K) = γ • ((x * δ : 𝒢) : 𝒢 ⧸ K)
      rw [hact, mul_assoc]⟩
  let π₂ : (𝒢 ⧸ ConjugateIntersectionSubgroup K δ) →[Γ] (𝒢 ⧸ K) := ⟨p₂ K δ, fun γ s => by
    induction s using QuotientGroup.induction_on with
    | H x => 
      show p₂ K δ (γ • (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ)) = γ • p₂ K δ x
      rw [hs]
      show ((ι γ * x : 𝒢) : 𝒢 ⧸ K) = γ • (x : 𝒢 ⧸ K)
      rw [hact]⟩
  let u' : D → (𝒢 ⧸ ConjugateIntersectionSubgroup K δ) → UniformisedCohomology.Pts (c₁ ≫ f) := fun ζ s => Classical.choose (hex ζ s.out)
  have huq : ∀ ζ x z z', Q ζ x z → Q ζ x z' → z = z' := fun ζ x z z' a b =>
    (heq ζ x z ζ x z' a b).2 ⟨1, one_smul _ _, by simp [K.one_mem]⟩
  have hQ : ∀ ζ x, Q ζ x (u' ζ (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ)) := fun ζ x => by
    obtain ⟨z, hz⟩ := hex ζ x
    have h0 := Classical.choose_spec (hex ζ (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ).out)
    have h1 : ((x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ).out : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ) = x := QuotientGroup.out_eq' _
    obtain ⟨a, b⟩ := (hmk _ _).1 h1
    have : u' ζ (x : 𝒢 ⧸ ConjugateIntersectionSubgroup K δ) = z := (heq ζ _ _ ζ x z h0 hz).2 ⟨1, one_smul _ _, by simpa using a, by simpa using b⟩
    rw [this]
    exact hz
  refine ⟨𝒢 ⧸ ConjugateIntersectionSubgroup K δ, act, fun x => x, π₁, π₂, u', QuotientGroup.mk_surjective, hmk, fun _ => rfl, fun _ => rfl,
    ⟨fun s => ?_, fun y => ?_, fun ζ s ζ' s' => ?_, fun g ζ s e1 e2 => ?_⟩, fun ζ s => ?_, fun ζ s => ?_⟩
  · induction s using QuotientGroup.induction_on with
    | H x =>
      refine loc_of_inv fun ζ₀ => ?_
      obtain ⟨N, ρ, a1, a2, a3, a4, a5, a6⟩ := hl ζ₀ x _ (hQ ζ₀ x)
      exact ⟨N, ρ, a1, a2, a3, a4, fun z hz => huq _ x _ _ (hQ _ x) (a5 z hz), a6⟩
  · obtain ⟨ζ, x, hz⟩ := hsrj y
    exact ⟨ζ, x, huq ζ x _ _ (hQ ζ x) hz⟩
  · induction s using QuotientGroup.induction_on with
    | H x =>
      induction s' using QuotientGroup.induction_on with
      | H x' =>
        rw [heq _ _ _ _ _ _ (hQ ζ x) (hQ ζ' x')]
        refine exists_congr fun γ => and_congr_right fun _ => ?_
        rw [hs, hmk]
  · have := U.fre g ζ (π₂ s) e1 (by rw [← map_smul, e2])
    exact this
  · induction s using QuotientGroup.induction_on with
    | H x => exact h₁ ζ x _ (hQ ζ x)
  · induction s using QuotientGroup.induction_on with
    | H x => exact h₂ ζ x _ (hQ ζ x)
end abs
end MiddleDegreeVanishing.ComplexFramePoints
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
def UniformisedHolomorphicIsogeny : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (σ₀ : T →ₐ[ℂ] ℂ) (u u' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T)
  (φ : _root_.UnitaryShimuraModels.AbS.Hom u.X u'.X) (m : ℕ) (δ : c.D.G) (Z₀ : UniformisedCompactification.Frame₃ F) (x₀ : GUa F) (p₀ p₀' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
  (v₀ v₀' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g₀ : v₀.X.A ⟶ u.X.A) (g₀' : v₀'.X.A ⟶ u'.X.A) (φ₀ : _root_.UnitaryShimuraModels.AbS.Hom v₀.X v₀'.X),
  UnitaryLift.Unr F → 0 < m → UniformisedCompactification.IsNeg Z₀ → IsUniformisedBy₄ c p₀ Z₀ x₀ → IsUniformisedBy₄ c p₀' Z₀ (x₀ * c.eG δ) → MiddleDegreeVanishing.HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀ →
  MiddleDegreeVanishing.HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u' v₀' g₀' → _root_.UnitaryShimuraModels.AbS.Hom.m φ₀ ≫ g₀' = g₀ ≫ _root_.UnitaryShimuraModels.AbS.Hom.m φ →
  MiddleDegreeVanishing.HeckeCorrespondence.IsAttachedIsogeny₂ m δ p₀ p₀' v₀ v₀' φ₀ →
  ∃ (ch : _root_.UnitaryShimuraModels.Chart T e σ₀) (w : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F), ContinuousOn w (Metric.ball 0 ch.r) ∧
    (∃ h, UniformisedCompactification.detProd h ≠ 0 ∧ w 0 = UniformisedCompactification.changeFrame₃ Z₀ h) ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ch.r, UniformisedCompactification.IsNeg (w z) ∧
      ∀ (v v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φ' : _root_.UnitaryShimuraModels.AbS.Hom v.X v'.X),
        MiddleDegreeVanishing.HeckeCorrespondence.IsBaseChangeUpToBundles (ch.σ z).toRingHom u v g → MiddleDegreeVanishing.HeckeCorrespondence.IsBaseChangeUpToBundles (ch.σ z).toRingHom u' v' g' →
        _root_.UnitaryShimuraModels.AbS.Hom.m φ' ≫ g' = g ≫ _root_.UnitaryShimuraModels.AbS.Hom.m φ →
        ∃ p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, IsUniformisedBy₄ c p (w z) x₀ ∧ IsUniformisedBy₄ c p' (w z) (x₀ * c.eG δ) ∧ MiddleDegreeVanishing.HeckeCorrespondence.IsAttachedIsogeny₂ m δ p p' v v' φ'
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open MiddleDegreeVanishing.HeckeCorrespondence
open MiddleDegreeVanishing.SG (Dat InfiniteLevelPoint₃ Rel IsImageAtLevel₃ Lev NaiveModuliObject₃ OvL Sh LevelStructureCalculus)
noncomputable section
namespace MiddleDegreeVanishing.ComplexFramePoints
section tr
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {σ σ' : 𝓞 k →+* ℂ}
def tc (h : σ = σ') (p : InfiniteLevelPoint₃ D σ) : InfiniteLevelPoint₃ D σ' := h ▸ p
theorem markingRel_cast_iff (h : σ = σ') (a : D.G) (p p' : InfiniteLevelPoint₃ D σ) : Rel a (tc h p) (tc h p') ↔ Rel a p p' := by subst h; rfl
theorem markingLevel_cast_iff (h : σ = σ') (i : Lev D) (p : InfiniteLevelPoint₃ D σ) (u : NaiveModuliObject₃ i ℂ) : IsImageAtLevel₃ i (tc h p) u ↔ IsImageAtLevel₃ i p u := by subst h; rfl
theorem markingAttached_cast_iff (h : σ = σ') {i : Lev D} (m : ℕ) (a : D.G) (p p' : InfiniteLevelPoint₃ D σ) (u u' : NaiveModuliObject₃ i ℂ)
    (φ : _root_.UnitaryShimuraModels.AbS.Hom u.X u'.X) : IsAttachedIsogeny₂ m a (tc h p) (tc h p') u u' φ ↔ IsAttachedIsogeny₂ m a p p' u u' φ := by subst h; rfl
theorem markingCast_cast_symm (h : σ = σ') (p : InfiniteLevelPoint₃ D σ') : tc h (tc h.symm p) = p := by subst h; rfl
end tr
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure ValuationRingModel : Type 1 where
  c : UnitarySimilitudeSetting F
  i : Lev c.D
  L : SplitPlaceIdempotents₂ c.D.O c.D.I
  O₀ : Type
  [cr : CommRing O₀]
  [dom : IsDomain O₀]
  [dvr : IsDiscreteValuationRing O₀]
  [cz : CharZero O₀]
  s₀ : 𝓞 c.k →+* O₀
  inj : Function.Injective s₀
  ok : i.Ok s₀
  ov : OvL L s₀
  hn : ¬ L.l ∣ i.n
  ht : ¬ L.l ∣ i.t
  hm : ¬ L.l ∣ i.m
  S : Sh i s₀
  [sm : SmoothOfRelativeDimension c.D.g S.f]
  Xb : EtaleCohomologyTheory.SmallScheme₂
  fb : Xb ⟶ Sp O₀
  proj : EtaleCohomologyTheory.IsProj fb
  jX : S.X ⟶ Xb
  [op : IsOpenImmersion jX]
  jf : jX ≫ fb = S.f
  s : O₀ →+* ℂ
  hs : s.comp s₀ = c.sC
  mapInjective : Function.Injective s
attribute [instance] ValuationRingModel.cr ValuationRingModel.dom ValuationRingModel.dvr ValuationRingModel.cz ValuationRingModel.sm ValuationRingModel.op
variable {F}
abbrev ValuationRingModel.cx (b : ValuationRingModel F) : Cx := ⟨b.c.k, b.c.D, b.i, b.L, b.O₀, b.s₀, b.inj, b.ok, b.ov, b.hn, b.ht, b.hm, b.S, b.Xb, b.fb,
  b.proj, b.jX, b.jf⟩
structure ComplexBaseChange (b : ValuationRingModel F) {w : b.c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ b.cx w j) : Type 1 where
  X : EtaleCohomologyTheory.SmallScheme₂
  C : EtaleCohomologyTheory.SmallScheme₂
  fe : X ⟶ Sp ℂ
  gX : X ⟶ b.S.X
  bC : C ⟶ J.C
  c₁ : C ⟶ X
  c₂ : C ⟶ X
  pb : IsPullback gX fe b.S.f (specMapOfRingHom₂ b.s)
  pbC : IsPullback bC c₂ J.c₂ gX
  q₁ : c₁ ≫ gX = bC ≫ J.c₁
  hov : c₂ ≫ fe = c₁ ≫ fe
variable {b : ValuationRingModel F} {w : b.c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme₂ b.cx w j} {Δ : b.c.D.G} {Θ : Set b.c.D.G}
abbrev ValuationRingModel.up (b : ValuationRingModel F) (p : InfiniteLevelPoint₃ b.c.D b.c.sC) : InfiniteLevelPoint₃ b.c.D (b.s.comp b.s₀) := tc b.hs.symm p
structure DoubleCosetPointProperties (J : HeckeCorrespondenceScheme₂ b.cx w j) (Δ : b.c.D.G) (Θ : Set b.c.D.G) : Prop where
  mem : Δ ∈ Θ
  p1 : ∀ p p', Rel Δ p p' → ∃ z, IsPt J b.s Δ z p p'
  p2 : ∀ z p p', IsPt J b.s Δ z p p' → b.cx.IsImageOfInfiniteLevelPoint b.s p (z ≫ J.c₂) ∧ b.cx.IsImageOfInfiniteLevelPoint b.s p' (z ≫ J.c₁)
  p3 : ∀ z : Sp ℂ ⟶ J.C, z ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ b.s → ∃ p p', IsPt J b.s Δ z p p'
  p4 : ∀ (z : Sp ℂ ⟶ J.C) p, b.cx.IsImageOfInfiniteLevelPoint b.s p (z ≫ J.c₂) → ∃ Δ' ∈ Θ, ∃ p', IsPt J b.s Δ' z p p'
  p5 : ∀ Δ' ∈ Θ, ∀ z z' p p' q q', IsPt J b.s Δ z p p' → IsPt J b.s Δ' z' q q' →
    (z = z' ↔ ∃ a ∈ b.i.K, Rel a p q ∧ Δ⁻¹ * a * Δ' ∈ b.i.K)
def PairRelation (c : UnitarySimilitudeSetting F) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (Z' : UniformisedCompactification.Frame₃ F) (x' : GUa F) (a : c.D.G) : Prop :=
  ∃ γ ∈ GUq F, (∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) ∧ x'.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG a).1
def IsPointOfPair (G : ComplexBaseChange b J) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (y : Sp ℂ ⟶ G.X) : Prop :=
  y ≫ G.fe = 𝟙 _ ∧ ∃ (p : InfiniteLevelPoint₃ b.c.D b.c.sC) (o : NaiveModuliObject₃ b.i ℂ), IsImageAtLevel₃ b.i p o ∧ IsUniformisedBy₄ b.c p Z x ∧ y ≫ G.gX ≫ b.S.c = b.S.pt b.s o
def IsCorrespondencePointOfPair₂ (G : ComplexBaseChange b J) (Δ : b.c.D.G) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (z : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)) : Prop :=
  ∃ p p' : InfiniteLevelPoint₃ b.c.D b.c.sC, IsUniformisedBy₄ b.c p Z x ∧ IsUniformisedBy₄ b.c p' Z (x * b.c.eG Δ) ∧ IsPt J b.s Δ (z.1 ≫ G.bC) (b.up p) (b.up p')
namespace ComplexBaseChange
variable (G : ComplexBaseChange b J)
theorem over₂ (z : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)) : z.1 ≫ G.c₂ ≫ G.fe = 𝟙 _ := by rw [G.hov]; exact z.2
theorem lift_ex (z₀ : Sp ℂ ⟶ J.C) (h : z₀ ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ b.s) : ∃ z : UniformisedCohomology.Pts (G.c₁ ≫ G.fe), z.1 ≫ G.bC = z₀ := by
  let y := G.pb.lift (z₀ ≫ J.c₂) (𝟙 _) (by rw [Category.assoc, h, Category.id_comp])
  have hy : y ≫ G.gX = z₀ ≫ J.c₂ := G.pb.lift_fst _ _ _
  have hf : y ≫ G.fe = 𝟙 _ := G.pb.lift_snd _ _ _
  let z := G.pbC.lift z₀ y hy.symm
  have h1 : z ≫ G.bC = z₀ := G.pbC.lift_fst _ _ _
  have h2 : z ≫ G.c₂ = y := G.pbC.lift_snd _ _ _
  exact ⟨⟨z, by rw [← G.hov, ← Category.assoc, h2, hf]⟩, h1⟩
theorem pt_inj {z z' : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)} (h : z.1 ≫ G.bC = z'.1 ≫ G.bC) : z = z' := by
  refine Subtype.ext (G.pbC.hom_ext h (G.pb.hom_ext ?_ ?_))
  · rw [Category.assoc, Category.assoc, ← G.pbC.w, ← Category.assoc, h, Category.assoc]
  · rw [Category.assoc, Category.assoc, G.over₂, G.over₂]
variable {G}
theorem rel_iff_pairRelation (ui : UnIff) {p p' : InfiniteLevelPoint₃ b.c.D b.c.sC} {Z Z' x x'} (a : b.c.D.G) (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z')
    (h : IsUniformisedBy₄ b.c p Z x) (h' : IsUniformisedBy₄ b.c p' Z' x') : Rel a p p' ↔ PairRelation b.c Z x Z' x' a :=
  ui F b.c p p' Z Z' x x' a hZ hZ' h h'
theorem pairRelation_self_one (x : GUa F) (Z : UniformisedCompactification.Frame₃ F) : PairRelation b.c Z x Z x 1 := by
  refine ⟨1, (GUq F).one_mem, ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], ?_⟩, ?_⟩
  · funext w
    simp [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF]
  · simp [rationalToAdelicGL₆]
theorem pairRelation_mul (x : GUa F) (Z : UniformisedCompactification.Frame₃ F) (a : b.c.D.G) : PairRelation b.c Z x Z (x * b.c.eG a) a := by
  refine ⟨1, (GUq F).one_mem, ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], ?_⟩, ?_⟩
  · funext w
    simp [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF]
  · simp [rationalToAdelicGL₆]
theorem ex_U (ui : UnIff) (us : UniformisationSurjective₄) (P : DoubleCosetPointProperties J Δ Θ) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (hZ : UniformisedCompactification.IsNeg Z) :
    ∃ z, IsCorrespondencePointOfPair₂ G Δ Z x z := by
  obtain ⟨p, hp⟩ := us F b.c Z x hZ
  obtain ⟨p', hp'⟩ := us F b.c Z (x * b.c.eG Δ) hZ
  have hr : Rel Δ p p' := (rel_iff_pairRelation ui Δ hZ hZ hp hp').2 (pairRelation_mul x Z Δ)
  obtain ⟨z₀, hz⟩ := P.p1 (b.up p) (b.up p') ((markingRel_cast_iff _ _ _ _).2 hr)
  obtain ⟨⟨u, -, hu⟩, -⟩ := P.p2 _ _ _ hz
  have := G.lift_ex z₀ (by
    have e : z₀ ≫ J.c₂ ≫ b.S.f = (z₀ ≫ J.c₂ ≫ b.S.c) ≫ b.S.π := by simp [Sh.f]
    have e2 : (z₀ ≫ J.c₂) ≫ b.S.c = b.S.pt b.s u := hu
    rw [e, show z₀ ≫ J.c₂ ≫ b.S.c = b.S.pt b.s u by rw [← Category.assoc]; exact e2, b.S.pt_over])
  obtain ⟨z, rfl⟩ := this
  exact ⟨z, p, p', hp, hp', hz⟩
theorem eq_U (ui : UnIff) (P : DoubleCosetPointProperties J Δ Θ) {Z Z' x x' z z'} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') (h : IsCorrespondencePointOfPair₂ G Δ Z x z)
    (h' : IsCorrespondencePointOfPair₂ G Δ Z' x' z') : z = z' ↔ ∃ a ∈ b.i.K, PairRelation b.c Z x Z' x' a ∧ Δ⁻¹ * a * Δ ∈ b.i.K := by
  obtain ⟨p, p', hp, -, hz⟩ := h
  obtain ⟨q, q', hq, -, hz'⟩ := h'
  have := P.p5 Δ P.mem _ _ _ _ _ _ hz hz'
  constructor
  · rintro rfl
    obtain ⟨a, ha, h1, h2⟩ := this.1 rfl
    exact ⟨a, ha, (rel_iff_pairRelation ui a hZ hZ' hp hq).1 ((markingRel_cast_iff _ _ _ _).1 h1), h2⟩
  · rintro ⟨a, ha, h1, h2⟩
    exact G.pt_inj (this.2 ⟨a, ha, (markingRel_cast_iff _ _ _ _).2 ((rel_iff_pairRelation ui a hZ hZ' hp hq).2 h1), h2⟩)
theorem U_of (ui : UnIff) (us : UniformisationSurjective₄) (P : DoubleCosetPointProperties J Δ Θ) {z q q' Zq xq Z x a} (hz : IsPt J b.s Δ (z.1 ≫ G.bC) (b.up q) q')
    (hq : IsUniformisedBy₄ b.c q Zq xq) (nq : UniformisedCompactification.IsNeg Zq) (nZ : UniformisedCompactification.IsNeg Z) (hr : PairRelation b.c Zq xq Z x a) (ha : a ∈ b.i.K)
    (ha' : Δ⁻¹ * a * Δ ∈ b.i.K) : IsCorrespondencePointOfPair₂ G Δ Z x z := by
  obtain ⟨z₂, hz₂⟩ := ex_U (G := G) ui us P Z x nZ
  obtain ⟨r, r', hr1, hr2, h3⟩ := id hz₂
  have : z = z₂ := G.pt_inj ((P.p5 Δ P.mem _ _ _ _ _ _ hz h3).2
    ⟨a, ha, (markingRel_cast_iff _ _ _ _).2 ((rel_iff_pairRelation ui a nq nZ hq hr1).2 hr), ha'⟩)
  rw [this]
  exact hz₂
theorem legs (P : DoubleCosetPointProperties J Δ Θ) {Z x z} (h : IsCorrespondencePointOfPair₂ G Δ Z x z) :
    IsPointOfPair G Z x (z.1 ≫ G.c₂) ∧ IsPointOfPair G Z (x * b.c.eG Δ) (z.1 ≫ G.c₁) := by
  obtain ⟨p, p', hp, hp', hz⟩ := h
  obtain ⟨⟨u, h1, h2⟩, ⟨u', h3, h4⟩⟩ := P.p2 _ _ _ hz
  have e : (z.1 ≫ G.c₂) ≫ G.gX = (z.1 ≫ G.bC) ≫ J.c₂ := by rw [Category.assoc, ← G.pbC.w, Category.assoc]
  have e' : (z.1 ≫ G.c₁) ≫ G.gX = (z.1 ≫ G.bC) ≫ J.c₁ := by rw [Category.assoc, G.q₁, Category.assoc]
  refine ⟨⟨G.over₂ z, p, u, (markingLevel_cast_iff _ _ _ _).1 h1, hp, ?_⟩, ⟨by rw [Category.assoc]; exact z.2, p', u', (markingLevel_cast_iff _ _ _ _).1 h3, hp', ?_⟩⟩
  · rw [← Category.assoc, e]
    exact h2
  · rw [← Category.assoc, e']
    exact h4
theorem eq_X (ui : UnIff) (lc : LevelStructureCalculus) {Z x y y'} (nZ : UniformisedCompactification.IsNeg Z) (h : IsPointOfPair G Z x y) (h' : IsPointOfPair G Z x y') : y = y' := by
  obtain ⟨f1, p, o, l, hp, e⟩ := h
  obtain ⟨f2, p', o', l', hp', e'⟩ := h'
  have hd : IsUnit (b.c.sC b.c.D.dis) := by
    rw [← b.hs]
    exact b.ok.2.2.map b.s
  have hi : o.Iso o' := ((lc b.c.k b.c.D ℂ b.c.sC b.i hd).2.2 p p' o o' l l').2
    ⟨1, b.i.K.one_mem, (rel_iff_pairRelation ui 1 nZ nZ hp hp').2 (pairRelation_self_one x Z)⟩
  have e3 := (b.S.pt_iff b.s o o').2 hi
  have := b.S.cl
  have e2 : y ≫ G.gX = y' ≫ G.gX := by
    rw [← cancel_mono b.S.c, Category.assoc, Category.assoc, e, e', e3]
  exact G.pb.hom_ext e2 (f1.trans f2.symm)
theorem of_leg (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (hU : UnitaryLift.Unr F) (P : DoubleCosetPointProperties J Δ Θ) {Z x z} (nZ : UniformisedCompactification.IsNeg Z)
    (h : IsPointOfPair G Z x (z.1 ≫ G.c₂)) : ∃ a ∈ b.i.K, IsCorrespondencePointOfPair₂ G Δ Z (x * b.c.eG a) z := by
  obtain ⟨-, p₁, o₁, l, hp, e⟩ := h
  have e1 : (z.1 ≫ G.c₂) ≫ G.gX = (z.1 ≫ G.bC) ≫ J.c₂ := by rw [Category.assoc, ← G.pbC.w, Category.assoc]
  have of₁ : b.cx.IsImageOfInfiniteLevelPoint b.s (b.up p₁) ((z.1 ≫ G.bC) ≫ J.c₂) := ⟨o₁, (markingLevel_cast_iff _ _ _ _).2 l, by
    show ((z.1 ≫ G.bC) ≫ J.c₂) ≫ b.S.c = _
    rw [← e1, Category.assoc]
    exact e⟩
  obtain ⟨Δ', hΔ', p', hz⟩ := P.p4 _ _ of₁
  have hov' : (z.1 ≫ G.bC) ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ b.s := by
    rw [← Category.assoc, ← e1, Category.assoc, Category.assoc, G.pb.w, ← Category.assoc, ← Category.assoc]
    rw [Category.assoc z.1, G.over₂, Category.id_comp]
  obtain ⟨q, q', hq⟩ := P.p3 _ hov'
  obtain ⟨a, ha, h1, -⟩ := (P.p5 Δ' hΔ' _ _ _ _ _ _ hq hz).1 rfl
  have hq0 : b.up (tc b.hs q) = q := markingCast_cast_symm b.hs.symm q
  rw [← hq0] at hq h1
  obtain ⟨Zq, xq, nq, hq₀⟩ := ue F b.c (tc b.hs q) hU
  obtain ⟨γ, hγ, hf, hx⟩ := (rel_iff_pairRelation ui a nq nZ hq₀ hp).1 ((markingRel_cast_iff _ _ _ _).1 h1)
  have e2 : (b.c.eG a).1 * (b.c.eG a⁻¹).1 = 1 := by
    rw [← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
    rfl
  refine ⟨a⁻¹, b.i.K.inv_mem ha, U_of ui us P hq hq₀ nq nZ (a := 1) ⟨γ, hγ, hf, ?_⟩ b.i.K.one_mem (by simp [b.i.K.one_mem])⟩
  rw [Subgroup.coe_mul, hx, map_one, mul_assoc (rationalToAdelicGL₆ γ * xq.1), e2]
  simp
end ComplexBaseChange
end MiddleDegreeVanishing.ComplexFramePoints
end
end
