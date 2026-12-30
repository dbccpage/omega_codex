import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.SimilitudeRelation
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def arithmeticComponentGroup (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (x : GUa F) : Subgroup (GL (UnitaryLift.EvenUnitaryIndex 2) F) where
  carrier := {γ | γ ∈ GUq F ∧ ∃ k ∈ Kof c i, rationalToAdelicGL₆ γ * x.1 = x.1 * k.1}
  one_mem' := ⟨(GUq F).one_mem, 1, (Kof c i).one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, k, hk, e⟩ ⟨hb, l, hl, f⟩
    refine ⟨(GUq F).mul_mem ha hb, k * l, (Kof c i).mul_mem hk hl, ?_⟩
    rw [show rationalToAdelicGL₆ (a * b) = rationalToAdelicGL₆ a * rationalToAdelicGL₆ b from map_mul _ a b, Subgroup.coe_mul, mul_assoc, f, ← mul_assoc, e, mul_assoc]
  inv_mem' := by
    rintro a ⟨ha, k, hk, e⟩
    refine ⟨(GUq F).inv_mem ha, k⁻¹, (Kof c i).inv_mem hk, ?_⟩
    rw [show rationalToAdelicGL₆ a⁻¹ = (rationalToAdelicGL₆ a)⁻¹ from map_inv _ a, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
def componentLattice (c : UnitarySimilitudeSetting F) (x : GUa F) : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → F) := Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x)
def ComponentGroupArithmetic : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (x : GUa F),
  UnitaryLift.Unr F → 10 ≤ i.n → i.r = 0 → UniformisedCompactification.Arith (arithmeticComponentGroup c i x) (componentLattice c x) i.n
def ComponentGroupArithmeticWithTorsion : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (x : GUa F),
  UnitaryLift.Unr F → 10 ≤ i.n → UniformisedCompactification.Arith (arithmeticComponentGroup c i x) (componentLattice c x) i.n
namespace UniformizedPointChoice
open Classical in
def pick {α : Sort*} (P : α → Prop) (d : α) : α := if h : ∃ a, P a then h.choose else d
theorem pick_spec {α : Sort*} {P : α → Prop} (d : α) (h : ∃ a, P a) : P (pick P d) := by
  unfold pick; rw [dif_pos h]; exact h.choose_spec
variable {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀}
  {ψ : R →+* ℂ}
theorem isUnit_discriminant_of_comp_eq (hψ : ψ.comp s₀ = c.sC) (ok : i.Ok s₀) : IsUnit (c.sC c.D.dis) := by
  rw [← hψ]; exact ok.2.2.map ψ
theorem pt_eq (ui : UnIff) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hd : IsUnit (c.sC c.D.dis)) {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F}
    {y y' : Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') (hy : IsUniformisedPointOver c S ψ Z x y) (hy' : IsUniformisedPointOver c S ψ Z' x' y')
    (h : ∃ γ ∈ GUq F, (∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) ∧
      ∃ k ∈ Kof c i, x'.1 = rationalToAdelicGL₆ γ * x.1 * k.1) : y = y' := by
  obtain ⟨-, p, o, hl, hu, hc⟩ := hy
  obtain ⟨-, p', o', hl', hu', hc'⟩ := hy'
  obtain ⟨γ, hγ, hZh, k, hk, hx⟩ := h
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hk
  have hr := (ui F c p p' Z Z' x x' a hZ hZ' hu hu').2 ⟨γ, hγ, hZh, hx⟩
  have hi := ((lc _ c.D ℂ c.sC i hd).2.2 p p' o o' hl hl').2 ⟨a, ha, hr⟩
  have := S.cl
  rw [← cancel_mono S.c, hc, hc']
  exact (S.pt_iff ψ o o').2 hi
theorem rel_of_pt (ui : UnIff) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hd : IsUnit (c.sC c.D.dis)) {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F}
    {y : Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') (hy : IsUniformisedPointOver c S ψ Z x y) (hy' : IsUniformisedPointOver c S ψ Z' x' y) :
    ∃ γ ∈ GUq F, (∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) ∧
      ∃ k ∈ Kof c i, x'.1 = rationalToAdelicGL₆ γ * x.1 * k.1 := by
  obtain ⟨-, p, o, hl, hu, hc⟩ := hy
  obtain ⟨-, p', o', hl', hu', hc'⟩ := hy'
  have hi : o.Iso o' := (S.pt_iff ψ o o').1 (hc.symm.trans hc')
  obtain ⟨a, ha, hr⟩ := ((lc _ c.D ℂ c.sC i hd).2.2 p p' o o' hl hl').1 hi
  obtain ⟨γ, hγ, hZh, hx⟩ := (ui F c p p' Z Z' x x' a hZ hZ' hu hu').1 hr
  exact ⟨γ, hγ, hZh, c.eG a, Subgroup.mem_map_of_mem _ ha, hx⟩
theorem pt_ex (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hψ : ψ.comp s₀ = c.sC)
    (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis)) {Z : UniformisedCompactification.Frame₃ F} (x : GUa F) (hZ : UniformisedCompactification.IsNeg Z) :
    ∃ y, IsUniformisedPointOver c S ψ Z x y := by
  obtain ⟨p, hu⟩ := us F c Z x hZ
  obtain ⟨o, hl⟩ := en _ c.D ℂ c.sC i p
  have ha : o.Adm (ψ.comp s₀) := by rw [hψ]; exact ((lc _ c.D ℂ c.sC i hd).1 o).2 ⟨p, hl⟩
  obtain ⟨y, hy⟩ := (S.adm ψ o hi).2 ha
  refine ⟨y, ?_, p, o, hl, hu, hy⟩
  show y ≫ S.c ≫ S.π = _
  rw [← Category.assoc, hy, S.pt_over]
end UniformizedPointChoice
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def complexPointOfFrame (c : UnitarySimilitudeSetting F) {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} (S : MiddleDegreeVanishing.SG.Sh i s₀) (ψ : R →+* ℂ)
    {XC : EtaleCohomologyTheory.SmallScheme₂} (gC : XC ⟶ Sp ℂ) (b' : XC ⟶ S.X) {J : Type} (x : J → GUa F) (d : Sp ℂ ⟶ XC) (j : J)
    (Z : UniformisedCompactification.Frame₃ F) : Sp ℂ ⟶ XC :=
  UniformizedPointChoice.pick (fun t => t ≫ gC = 𝟙 _ ∧ IsUniformisedPointOver c S ψ Z (x j) (t ≫ b')) d
namespace ComplexPointUniformization
open UniformizedPointChoice
variable {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀}
  {ψ : R →+* ℂ} {XC : EtaleCohomologyTheory.SmallScheme₂} {gC : XC ⟶ Sp ℂ} {b' : XC ⟶ S.X} {J : Type} {x : J → GUa F} (d : Sp ℂ ⟶ XC)
theorem lift_pt (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) {y : Sp ℂ ⟶ S.X} (hy : y ≫ S.f = specMapOfRingHom₂ ψ) :
    ∃ t : Sp ℂ ⟶ XC, t ≫ gC = 𝟙 _ ∧ t ≫ b' = y :=
  ⟨hP.lift y (𝟙 _) (by rw [hy, Category.id_comp]), hP.lift_snd _ _ _, hP.lift_fst _ _ _⟩
theorem complexPointOfFrame_spec₂ (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hψ : ψ.comp s₀ = c.sC)
    (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis)) (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) (j : J)
    {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) :
    complexPointOfFrame c S ψ gC b' x d j Z ≫ gC = 𝟙 _ ∧ IsUniformisedPointOver c S ψ Z (x j) (complexPointOfFrame c S ψ gC b' x d j Z ≫ b') := by
  refine pick_spec (P := fun t => t ≫ gC = 𝟙 _ ∧ IsUniformisedPointOver c S ψ Z (x j) (t ≫ b')) d ?_
  obtain ⟨y, hy⟩ := pt_ex (S := S) us en lc hψ hi hd (x j) hZ
  obtain ⟨t, ht, htb⟩ := lift_pt hP hy.1
  exact ⟨t, ht, by rw [htb]; exact hy⟩
theorem pt_ext (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) {t t' : Sp ℂ ⟶ XC} (h : t ≫ gC = 𝟙 _) (h' : t' ≫ gC = 𝟙 _)
    (e : t ≫ b' = t' ≫ b') : t = t' :=
  hP.hom_ext e (h.trans h'.symm)
theorem inv_rep {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} {a b k : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (h : a = rationalToAdelicGL₆ γ * b * k) :
    b = rationalToAdelicGL₆ γ⁻¹ * a * k⁻¹ := by
  rw [h, show rationalToAdelicGL₆ γ⁻¹ = (rationalToAdelicGL₆ γ)⁻¹ from map_inv _ γ]; group
theorem complexPointOfFrame_eq_iff₂ (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hψ : ψ.comp s₀ = c.sC)
    (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis)) (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ))
    (hx : IsReps c i x) (j j' : J) {Z Z' : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') :
    complexPointOfFrame c S ψ gC b' x d j Z = complexPointOfFrame c S ψ gC b' x d j' Z' ↔
      j = j' ∧ ∃ γ ∈ arithmeticComponentGroup c i (x j), ∃ h, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h := by
  have s := complexPointOfFrame_spec₂ d us en lc hψ hi hd hP (x := x) j hZ
  have s' := complexPointOfFrame_spec₂ d us en lc hψ hi hd hP (x := x) j' hZ'
  constructor
  · intro e
    rw [e] at s
    obtain ⟨γ, hγ, hZh, k, hk, h⟩ := rel_of_pt ui lc hd hZ hZ' s.2 s'.2
    obtain rfl := hx.2 j' j γ hγ k hk h
    refine ⟨rfl, γ, ⟨hγ, k⁻¹, (Kof c i).inv_mem hk, ?_⟩, hZh⟩
    rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq]; exact h.symm
  · rintro ⟨rfl, γ, ⟨hγ, k, hk, e⟩, hZh⟩
    refine pt_ext hP s.1 s'.1 (pt_eq ui lc hd hZ hZ' s.2 s'.2 ⟨γ, hγ, hZh, k⁻¹, (Kof c i).inv_mem hk, ?_⟩)
    rw [Subgroup.coe_inv, e, mul_inv_cancel_right]
theorem exists_complexPointOfFrame_eq (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (hU : UnitaryLift.Unr F)
    (hψ : ψ.comp s₀ = c.sC) (hi : Function.Injective ψ) (hd : IsUnit (c.sC c.D.dis))
    (hP : IsPullback b' gC S.f (specMapOfRingHom₂ ψ)) (hx : IsReps c i x) (t : Sp ℂ ⟶ XC) (ht : t ≫ gC = 𝟙 _) :
    ∃ j Z, UniformisedCompactification.IsNeg Z ∧ complexPointOfFrame c S ψ gC b' x d j Z = t := by
  have hf : t ≫ b' ≫ S.f = specMapOfRingHom₂ ψ := by rw [hP.w, ← Category.assoc, ht, Category.id_comp]
  obtain ⟨u, hu⟩ := S.pt_surj ψ (t ≫ b' ≫ S.c) (by simpa only [Category.assoc] using hf)
  have ha := (S.adm ψ u hi).1 ⟨t ≫ b', by rw [Category.assoc, hu]⟩
  rw [hψ] at ha
  obtain ⟨p, hl⟩ := ((lc _ c.D ℂ c.sC i hd).1 u).1 ha
  obtain ⟨Z, x₀, hZ, hun⟩ := ue F c p hU
  obtain ⟨j, γ, hγ, k, hk, h0⟩ := hx.1 x₀
  have hZ₁ : UniformisedCompactification.IsNeg (UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (γ⁻¹).val Z) fun _ => 1) := «un-hol».negAct hZ ((GUq F).inv_mem hγ) fun _ => by simp
  refine ⟨j, _, hZ₁, ?_⟩
  have s := complexPointOfFrame_spec₂ d us en lc hψ hi hd hP (x := x) j hZ₁
  exact (pt_ext hP ht s.1 (pt_eq ui lc hd hZ hZ₁ ⟨by rw [Category.assoc]; exact hf, p, u, hl, hun,
    by rw [Category.assoc, hu]⟩ s.2 ⟨γ⁻¹, (GUq F).inv_mem hγ, ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], rfl⟩, k⁻¹,
      (Kof c i).inv_mem hk, by rw [Subgroup.coe_inv]; exact inv_rep h0⟩)).symm
end ComplexPointUniformization
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace MiddleDegreeVanishing
def PhiIn : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i i' : MiddleDegreeVanishing.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : MiddleDegreeVanishing.SG.Sh i s₀) (S' : MiddleDegreeVanishing.SG.Sh i' s₀)
  (p : S'.X ⟶ S.X) (ω : UnitaryShimuraModels.Coc S.X) (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (XC : EtaleCohomologyTheory.SmallScheme₂) (gC : XC ⟶ Sp ℂ) (b' : XC ⟶ S'.X)
  (J : Type) [Fintype J] (x : J → GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) (π : J → UniformisedCompactification.Frame₃ F → (Sp ℂ ⟶ XC)),
  UnitaryLift.Unr F → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → i'.Ok s₀ → 10 ≤ i.n → 10 ≤ i'.n → i.r = 0 →
  i'.K ≤ i.K → MiddleDegreeVanishing.SG.HeckePointDescription S S' 1 p → IsPullback b' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ)) → IsReps c i' x →
  (∀ j Z, UniformisedCompactification.IsNeg Z → π j Z ≫ gC = 𝟙 _ ∧ IsUniformisedPointOver c S' (algebraMap R ℂ) Z (x j) (π j Z ≫ b')) →
  (∀ j j' Z Z', UniformisedCompactification.IsNeg Z → UniformisedCompactification.IsNeg Z' → (π j Z = π j' Z' ↔
    j = j' ∧ ∃ γ ∈ arithmeticComponentGroup c i' (x j), ∃ h, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h)) →
  ∃ φ : ω.I → J → UniformisedCompactification.Frame₃ F → ℂ,
    (∀ a j Z, UniformisedCompactification.IsNeg Z → PhiAt c ε o a (π j Z ≫ b' ≫ p) Z (x j) (φ a j Z)) ∧
    (∀ a j Z, UniformisedCompactification.IsNeg Z → ¬ (⊤ ≤ (π j Z ≫ b' ≫ p) ⁻¹ᵁ ω.U a) → φ a j Z = 0) ∧
    (∀ a j Z, UniformisedCompactification.IsNeg Z → ⊤ ≤ (π j Z ≫ b' ≫ p) ⁻¹ᵁ ω.U a → φ a j Z ≠ 0) ∧
    (∀ a j Z h, UniformisedCompactification.IsNeg Z → UniformisedCompactification.detProd h ≠ 0 → φ a j (UniformisedCompactification.changeFrame₃ Z h) = UniformisedCompactification.detProd h ^ 2 * φ a j Z) ∧
    (∀ a j Z, UniformisedCompactification.IsNeg Z → ∀ γ ∈ arithmeticComponentGroup c i' (x j), φ a j (UniformisedCompactification.actF γ.val Z) = φ a j Z) ∧
    (∀ a a' j Z (h : ⊤ ≤ (π j Z ≫ b' ≫ p) ⁻¹ᵁ (ω.U a ⊓ ω.U a')), UniformisedCompactification.IsNeg Z →
      φ a j Z = evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) * φ a' j Z) ∧
    (∀ (a : ω.I) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
      [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (y : Sp T ⟶ XC) (σ₀ : T →ₐ[ℂ] ℂ),
      y ≫ gC = specMapOfRingHom₂ (algebraMap ℂ T) → ⊤ ≤ (y ≫ b' ≫ p) ⁻¹ᵁ ω.U a →
      ∃ (ch : UnitaryShimuraModels.Chart T e σ₀) (j : J) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F), DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
        DifferentiableOn ℂ (fun z => φ a j (v z)) (Metric.ball 0 ch.r) ∧
        ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.IsNeg (v z) ∧ π j (v z) = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ y) ∧
    ∀ a, ∃ (c₀ : Γ(XC, (b' ≫ p) ⁻¹ᵁ ω.U a)) (T : Finset Γ(XC, (b' ≫ p) ⁻¹ᵁ ω.U a)) (N : ℕ) (C : ℝ),
      c₀ ∈ nonZeroDivisors Γ(XC, (b' ≫ p) ⁻¹ᵁ ω.U a) ∧ ∀ j Z (h : ⊤ ≤ π j Z ⁻¹ᵁ ((b' ≫ p) ⁻¹ᵁ ω.U a)), UniformisedCompactification.IsNeg Z →
        ‖φ a j Z‖ * ‖evalAt _ _ h c₀‖ ^ N ≤ C * (1 + ∑ s ∈ T, ‖evalAt _ _ h s‖) ^ N * UniformisedCompactification.petF Z
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace CoframeChangeOfFrame
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem rows₁_mul {m : Type} [Fintype m] (A : Matrix (UnitaryLift.EvenUnitaryIndex 2) m ℂ) (B : Matrix m (Fin 2) ℂ) :
    (A * B).toRows₁ = A.toRows₁ * B := by
  ext i j; simp [Matrix.toRows₁, Matrix.mul_apply]
theorem rows₂_mul {m : Type} [Fintype m] (A : Matrix (UnitaryLift.EvenUnitaryIndex 2) m ℂ) (B : Matrix m (Fin 2) ℂ) :
    (A * B).toRows₂ = A.toRows₂ * B := by
  ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
theorem coFr_inl {Z : UniformisedCompactification.Frame₃ F} {h : UniformisedCompactification.PlacewiseMatrixTwo F} {w : InfinitePlace F} (hh : IsUnit (h w).det)
    (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (r : Fin 2) : coFr (UniformisedCompactification.changeFrame₃ Z h) v (w, Sum.inl r) = coFr Z v (w, Sum.inl r) := by
  have key : (Z w * h w).toRows₁ * ((Z w * h w).toRows₂)⁻¹ = (Z w).toRows₁ * ((Z w).toRows₂)⁻¹ := by
    rw [rows₁_mul, rows₂_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (h w),
      mul_nonsing_inv _ hh, Matrix.one_mul]
  simp only [coFr, UniformisedCompactification.changeFrame₃, key]
theorem coFr_inr (Z : UniformisedCompactification.Frame₃ F) (h : UniformisedCompactification.PlacewiseMatrixTwo F) (w : InfinitePlace F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ)
    (r : Fin 2) : coFr (UniformisedCompactification.changeFrame₃ Z h) v (w, Sum.inr r) = ∑ s, coFr Z v (w, Sum.inr s) * h w s r := by
  simp only [coFr, UniformisedCompactification.changeFrame₃, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _
def placewiseBlockMatrix {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) (h : UniformisedCompactification.PlacewiseMatrixTwo F) : Matrix (Fin n) (Fin n) ℂ :=
  (blockDiagonal fun w => fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (h w)).submatrix
    (ε.trans (Equiv.prodComm _ _)) (ε.trans (Equiv.prodComm _ _))
theorem det_placewiseBlockMatrix {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) (h : UniformisedCompactification.PlacewiseMatrixTwo F) : (placewiseBlockMatrix ε h).det = UniformisedCompactification.detProd h := by
  rw [placewiseBlockMatrix, det_submatrix_equiv_self, det_blockDiagonal, UniformisedCompactification.detProd]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [det_fromBlocks_zero₂₁, det_one, one_mul]
theorem coFr_mat {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) {Z : UniformisedCompactification.Frame₃ F} {h : UniformisedCompactification.PlacewiseMatrixTwo F}
    (hh : ∀ w, IsUnit (h w).det) (V : Fin n → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    (Matrix.of fun r r' => coFr (UniformisedCompactification.changeFrame₃ Z h) (V r) (ε r')) = (Matrix.of fun r r' => coFr Z (V r) (ε r')) * placewiseBlockMatrix ε h := by
  ext r r'
  simp only [Matrix.of_apply, Matrix.mul_apply, placewiseBlockMatrix, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply]
  rw [Fintype.sum_equiv ε _ (fun q => coFr Z (V r) q * blockDiagonal (fun w => fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (h w))
    q.swap (ε r').swap) (fun _ => rfl)]
  generalize ε r' = q
  obtain ⟨w', b⟩ := q
  rw [Fintype.sum_prod_type_right]
  simp only [Prod.swap_prod_mk, blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rcases b with b | b
  · rw [coFr_inl (hh w')]
    simp [Fintype.sum_sum_type, Matrix.one_apply]
  · rw [coFr_inr]
    simp [Fintype.sum_sum_type]
theorem coframe_det_changeFrame {n : ℕ} (ε : Fin n ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) {Z : UniformisedCompactification.Frame₃ F} {h : UniformisedCompactification.PlacewiseMatrixTwo F}
    (hd : UniformisedCompactification.detProd h ≠ 0) (V : Fin n → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    (∏ w, ((UniformisedCompactification.changeFrame₃ Z h w).toRows₂).det) * (Matrix.of fun r r' => coFr (UniformisedCompactification.changeFrame₃ Z h) (V r) (ε r')).det =
      UniformisedCompactification.detProd h ^ 2 * ((∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (V r) (ε r')).det) := by
  have hh : ∀ w, IsUnit (h w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => hd (Finset.prod_eq_zero (Finset.mem_univ w) e)
  rw [coFr_mat ε hh, det_mul, det_placewiseBlockMatrix]
  simp only [UniformisedCompactification.changeFrame₃, rows₂_mul, det_mul, Finset.prod_mul_distrib, UniformisedCompactification.detProd]
  ring
end CoframeChangeOfFrame
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open Classical in
def phiAtValue (c : UnitarySimilitudeSetting F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
    {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (a : ω.I) (y : Sp ℂ ⟶ S.X)
    (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) : ℂ :=
  if PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1 then 0 else Classical.epsilon (PhiAt c ε o a y Z x)
namespace PhiValueChangeOfFrame
variable {c : UnitarySimilitudeSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
theorem phiAt_of_zero_and_one₂ (h : PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1) (φ : ℂ) : PhiAt c ε o a y Z x φ := by
  intro χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact absurd ((h.1 χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans
    (h.2 χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).symm) zero_ne_one
theorem phi_uniq (h : ¬ (PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1)) {φ φ' : ℂ} (h₁ : PhiAt c ε o a y Z x φ)
    (h₂ : PhiAt c ε o a y Z x φ') : φ = φ' := by
  by_contra hne
  have key : ∀ t, PhiAt c ε o a y Z x t := by
    intro t χ v e₁ g bs p t' Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact absurd ((h₁ χ v e₁ g bs p t' Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans
      (h₂ χ v e₁ g bs p t' Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).symm) hne
  exact h ⟨key 0, key 1⟩
theorem phiAtValue_spec (wd : ∃ φ, PhiAt c ε o a y Z x φ) : PhiAt c ε o a y Z x (phiAtValue c ε o a y Z x) := by
  unfold phiAtValue
  split_ifs with h
  · exact h.1
  · exact Classical.epsilon_spec wd
theorem top_of_fac {X : EtaleCohomologyTheory.SmallScheme₂} {U : X.Opens} (hU : IsAffineOpen U) {T : Type} [CommRing T] (χ : Γ(X, U) →+* T)
    {y : Sp T ⟶ X} (h : y = specMapOfRingHom₂ χ ≫ hU.fromSpec) : ⊤ ≤ y ⁻¹ᵁ U := by
  subst h
  intro z _
  have : hU.fromSpec ((specMapOfRingHom₂ χ) z) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
  rw [hU.range_fromSpec] at this
  exact this
theorem phiAtValue_eq_zero_of_not_le (hn : ¬ (⊤ ≤ y ⁻¹ᵁ ω.U a)) : phiAtValue c ε o a y Z x = 0 := by
  have v : ∀ t, PhiAt c ε o a y Z x t := fun t χ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 =>
    (hn (top_of_fac (ω.aff a) χ h1)).elim
  unfold phiAtValue
  rw [if_pos ⟨v 0, v 1⟩]
theorem phiAt_chg {h : UniformisedCompactification.PlacewiseMatrixTwo F} (hd : UniformisedCompactification.detProd h ≠ 0) (φ : ℂ) :
    PhiAt c ε o a y (UniformisedCompactification.changeFrame₃ Z h) x (UniformisedCompactification.detProd h ^ 2 * φ) ↔ PhiAt c ε o a y Z x φ := by
  have hh : ∀ w, IsUnit (h w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => hd (Finset.prod_eq_zero (Finset.mem_univ w) e)
  have hJ := fun w => «un-hol».frameComplexStructure_changeFrame₂ Z h w (hh w)
  have hm : ∀ u v : ℂ, UniformisedCompactification.detProd h ^ 2 * u = UniformisedCompactification.detProd h ^ 2 * v ↔ u = v :=
    fun u v => mul_right_inj' (pow_ne_zero 2 hd)
  unfold PhiAt
  simp only [hJ, CoframeChangeOfFrame.coframe_det_changeFrame ε hd, hm]
theorem phiAtValue_changeFrame {h : UniformisedCompactification.PlacewiseMatrixTwo F} (hd : UniformisedCompactification.detProd h ≠ 0) (wd : ∃ φ, PhiAt c ε o a y Z x φ) :
    phiAtValue c ε o a y (UniformisedCompactification.changeFrame₃ Z h) x = UniformisedCompactification.detProd h ^ 2 * phiAtValue c ε o a y Z x := by
  by_cases hv : PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1
  · have e0 : PhiAt c ε o a y (UniformisedCompactification.changeFrame₃ Z h) x 0 := by simpa using (phiAt_chg (o := o) (a := a) (y := y) (x := x) hd 0).2 hv.1
    have e1 : PhiAt c ε o a y (UniformisedCompactification.changeFrame₃ Z h) x 1 := by
      have := (phiAt_chg (o := o) (a := a) (y := y) (x := x) hd (UniformisedCompactification.detProd h ^ 2)⁻¹).2 (phiAt_of_zero_and_one₂ hv _)
      rwa [mul_inv_cancel₀ (pow_ne_zero 2 hd)] at this
    unfold phiAtValue
    rw [if_pos ⟨e0, e1⟩, if_pos hv, mul_zero]
  · have hv' : ¬ (PhiAt c ε o a y (UniformisedCompactification.changeFrame₃ Z h) x 0 ∧ PhiAt c ε o a y (UniformisedCompactification.changeFrame₃ Z h) x 1) := fun h' =>
      hv ⟨(phiAt_chg hd 0).1 (phiAt_of_zero_and_one₂ h' _), (phiAt_chg hd 1).1 (phiAt_of_zero_and_one₂ h' _)⟩
    obtain ⟨φ, hφ⟩ := wd
    exact phi_uniq hv' (phiAtValue_spec ⟨_, (phiAt_chg hd φ).2 hφ⟩) ((phiAt_chg hd _).2 (phiAtValue_spec ⟨φ, hφ⟩))
end PhiValueChangeOfFrame
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
structure UniformisationData₄ (F : Type) [Field F] [NumberField F] [IsCMField F] : Type 1 where
  c : UnitarySimilitudeSetting F
  i : MiddleDegreeVanishing.SG.Lev c.D
  i' : MiddleDegreeVanishing.SG.Lev c.D
  R : Type
  [cr : CommRing R]
  [dd : IsDedekindDomain R]
  [al : Algebra R ℂ]
  s₀ : 𝓞 c.k →+* R
  S : MiddleDegreeVanishing.SG.Sh i s₀
  S' : MiddleDegreeVanishing.SG.Sh i' s₀
  p : S'.X ⟶ S.X
  ω : UnitaryShimuraModels.Coc S.X
  o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω
  XC : EtaleCohomologyTheory.SmallScheme₂
  gC : XC ⟶ Sp ℂ
  b' : XC ⟶ S'.X
  J : Type
  [fj : Fintype J]
  x : J → GUa F
  ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2
  π : J → UniformisedCompactification.Frame₃ F → (Sp ℂ ⟶ XC)
  unr : UnitaryLift.Unr F
  inj₀ : Function.Injective s₀
  injC : Function.Injective (algebraMap R ℂ)
  comp : (algebraMap R ℂ).comp s₀ = c.sC
  ok : i.Ok s₀
  ok' : i'.Ok s₀
  ten : 10 ≤ i.n
  level_lower_bound : 10 ≤ i'.n
  r0 : i.r = 0
  le : i'.K ≤ i.K
  hk : MiddleDegreeVanishing.SG.HeckePointDescription S S' 1 p
  pb : IsPullback b' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ))
  reps : IsReps c i' x
  spec : ∀ j Z, UniformisedCompactification.IsNeg Z → π j Z ≫ gC = 𝟙 _ ∧ IsUniformisedPointOver c S' (algebraMap R ℂ) Z (x j) (π j Z ≫ b')
  eqi : ∀ j j' Z Z', UniformisedCompactification.IsNeg Z → UniformisedCompactification.IsNeg Z' → (π j Z = π j' Z' ↔
    j = j' ∧ ∃ γ ∈ arithmeticComponentGroup c i' (x j), ∃ h, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h)
attribute [instance] UniformisationData₄.cr UniformisationData₄.dd UniformisationData₄.al UniformisationData₄.fj
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev UniformisationData₄.pt (u : UniformisationData₄ F) (j : u.J) (Z : UniformisedCompactification.Frame₃ F) : Sp ℂ ⟶ u.S.X := u.π j Z ≫ u.b' ≫ u.p
abbrev UniformisationData₄.phi (u : UniformisationData₄ F) (a : u.ω.I) (j : u.J) (Z : UniformisedCompactification.Frame₃ F) : ℂ := phiAtValue u.c u.ε u.o a (u.pt j Z) Z (u.x j)
def PullbackValueWellDefined : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : UniformisationData₄ F) (a : u.ω.I) (j : u.J)
  (Z : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z → ∃ φ, PhiAt u.c u.ε u.o a (u.pt j Z) Z (u.x j) φ
def PhiNe : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : UniformisationData₄ F) (a : u.ω.I) (j : u.J)
  (Z : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z → ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a → u.phi a j Z ≠ 0
def PhiInv : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : UniformisationData₄ F) (a : u.ω.I) (j : u.J)
  (Z : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z → ∀ γ ∈ arithmeticComponentGroup u.c u.i' (u.x j), u.phi a j (UniformisedCompactification.actF γ.val Z) = u.phi a j Z
def PhiChg : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : UniformisationData₄ F) (a a' : u.ω.I) (j : u.J)
  (Z : UniformisedCompactification.Frame₃ F) (h : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ (u.ω.U a ⊓ u.ω.U a')), UniformisedCompactification.IsNeg Z →
  u.phi a j Z = evalAt _ _ h (u.ω.c a a' : Γ(u.S.X, u.ω.U a ⊓ u.ω.U a')) * u.phi a' j Z
def PhiHol : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : UniformisationData₄ F) (a : u.ω.I) (T : Type)
  [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T]
  (y : Sp T ⟶ u.XC) (σ₀ : T →ₐ[ℂ] ℂ), y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T) → ⊤ ≤ (y ≫ u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a →
  ∃ (ch : UnitaryShimuraModels.Chart T e σ₀) (j : u.J) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F), DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
    DifferentiableOn ℂ (fun z => u.phi a j (v z)) (Metric.ball 0 ch.r) ∧
    ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.IsNeg (v z) ∧ u.π j (v z) = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ y
def PhiHodgeBound : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : UniformisationData₄ F) (a : u.ω.I),
  ∃ (c₀ : Γ(u.XC, (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a)) (T : Finset Γ(u.XC, (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a)) (N : ℕ) (C : ℝ),
    c₀ ∈ nonZeroDivisors Γ(u.XC, (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a) ∧
    ∀ j Z (h : ⊤ ≤ u.π j Z ⁻¹ᵁ ((u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a)), UniformisedCompactification.IsNeg Z →
      ‖u.phi a j Z‖ * ‖evalAt _ _ h c₀‖ ^ N ≤ C * (1 + ∑ s ∈ T, ‖evalAt _ _ h s‖) ^ N * UniformisedCompactification.petF Z
theorem phiIn (wd : PullbackValueWellDefined) (ne : PhiNe) (iv : PhiInv) (cg : PhiChg) (hl : PhiHol) (hb : PhiHodgeBound) : PhiIn := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' p ω o XC gC b' J _ x ε π hU hs hi hψ ok ok' hn hn' hr hle hk hP hx hsp heq
  let u : UniformisationData₄ F :=
    { c := c
      i := i
      i' := i'
      R := R
      s₀ := s₀
      S := S
      S' := S'
      p := p
      ω := ω
      o := o
      XC := XC
      gC := gC
      b' := b'
      J := J
      x := x
      ε := ε
      π := π
      unr := hU
      inj₀ := hs
      injC := hi
      comp := hψ
      ok := ok
      ok' := ok'
      ten := hn
      level_lower_bound := hn'
      r0 := hr
      le := hle
      hk := hk
      pb := hP
      reps := hx
      spec := hsp
      eqi := heq }
  refine ⟨u.phi, fun a j Z hZ => PhiValueChangeOfFrame.phiAtValue_spec (wd F u a j Z hZ), fun a j Z _ hn => PhiValueChangeOfFrame.phiAtValue_eq_zero_of_not_le hn,
    ne F u, ?_, iv F u, cg F u, hl F u, hb F u⟩
  intro a j Z h hZ hd
  have hh : ∀ w, IsUnit (h w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => hd (Finset.prod_eq_zero (Finset.mem_univ w) e)
  have e1 : UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z = Z := by
    funext w; simp [UniformisedCompactification.actF]
  have hZ' : UniformisedCompactification.IsNeg (UniformisedCompactification.changeFrame₃ Z h) := by
    have := «un-hol».negAct hZ (GUq F).one_mem hh
    rwa [e1] at this
  have e2 : π j Z = π j (UniformisedCompactification.changeFrame₃ Z h) :=
    (heq j j Z _ hZ hZ').2 ⟨rfl, 1, (arithmeticComponentGroup c i' (x j)).one_mem, h, hd, by rw [e1]⟩
  show phiAtValue c ε o a (π j (UniformisedCompactification.changeFrame₃ Z h) ≫ b' ≫ p) (UniformisedCompactification.changeFrame₃ Z h) (x j) =
    UniformisedCompactification.detProd h ^ 2 * phiAtValue c ε o a (π j Z ≫ b' ≫ p) Z (x j)
  rw [← e2]
  exact PhiValueChangeOfFrame.phiAtValue_changeFrame hd (wd F u a j Z hZ)
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open NeronModelInfra (SchemeHomOver)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
structure PhiDat (c : UnitarySimilitudeSetting F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
    {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} (o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω) (a : ω.I) (y : Sp ℂ ⟶ S.X)
    (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) : Type 1 where
  χ : Γ(S.X, ω.U a) →+* ℂ
  v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ
  e₁ : v.X.Lie
  g : v.X.A ⟶ (o.u a).X.A
  bs : Fin c.D.g → e₁.V
  p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC
  t : UnitaryShimuraModels.AbS.Hom p.X v.X
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)
  d : p.X.Lie
  ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  Dt : d.V →ₗ[ℂ] e₁.V
  bs' : Fin c.D.g → d.V
  hy : y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec
  hbc : (o.u a).IsNaiveObjectBaseChange₃ χ v g
  htan : UnitaryShimuraModels.IsTangentBaseChange χ (o.d a) e₁ g (o.f a) bs
  hlv : MiddleDegreeVanishing.SG.IsLevelImageBy i p v t
  hun : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  hJ : ∀ z, jR (fun w => FrameComplexStructure₄ Z w *ᵥ z w) = -(I • jR z)
  hη : ∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z))).1 =
    (e.symm (jR (archimedeanEmbeddingVector₂ z) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1
  hℓ : UnitaryShimuraModels.IsLieDifferentialOfUniformization d Γ e ℓ
  hD : UnitaryShimuraModels.AbS.Lie.IsDifferentialOf d e₁ t Dt
  hb : ∀ r, Dt (bs' r) = bs r
variable {c : UnitarySimilitudeSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
def PhiDat.val (D : PhiDat c ε o a y Z x) : ℂ :=
  (∏ w, ((Z w).toRows₂).det) * (Matrix.of fun r r' => coFr Z (D.jR.symm (D.ℓ (D.bs' r))) (ε r')).det
theorem phiAt_iff {φ : ℂ} : PhiAt c ε o a y Z x φ ↔ ∀ D : PhiDat c ε o a y Z x, φ = D.val := by
  constructor
  · intro h D
    exact h D.χ D.v D.e₁ D.g D.bs D.p D.t D.Γ D.e D.jR D.d D.ℓ D.Dt D.bs' D.hy D.hbc D.htan D.hlv D.hun D.hJ D.hη D.hℓ
      D.hD D.hb
  · intro h χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact h ⟨χ, v, e₁, g, bs, p, t, Γ, e, jR, d, ℓ, Dt, bs', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace NegativeStandardFrame
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem neg_std : UniformisedCompactification.IsNeg (UniformisedCompactification.standardFrame₂ (fun _ => -1 : UniformisedCompactification.PlacewiseMatrixTwo F)) := by
  refine UniformisedCompactification.MajorantStandardSequence.std_neg fun _ => ?_
  have h : -((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ) = 1 + 1 := by
    rw [conjTranspose_neg, conjTranspose_one, ← neg_add, neg_neg]
  rw [h]; exact PosDef.one.add PosDef.one
end NegativeStandardFrame
theorem uniformisation_on_component_of_inputs (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (ar : ComponentGroupArithmeticWithTorsion)
    (ph : PhiIn) : CoverUniformisation₂ := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' p ω o XC gC b' J _ x ε hU hs hi hψ ok ok' hn hn' hr hle hk hP hx
  have hd := UniformizedPointChoice.isUnit_discriminant_of_comp_eq hψ ok'
  obtain ⟨j₀, -⟩ := hx.1 1
  obtain ⟨y₀, hy₀⟩ := UniformizedPointChoice.pt_ex (S := S') us en lc hψ hi hd (x j₀) NegativeStandardFrame.neg_std
  obtain ⟨d, -, -⟩ := ComplexPointUniformization.lift_pt hP hy₀.1
  have hsp := fun j Z (hZ : UniformisedCompactification.IsNeg Z) => ComplexPointUniformization.complexPointOfFrame_spec₂ d us en lc hψ hi hd hP (x := x) j hZ
  have heq := fun j j' Z Z' (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') =>
    ComplexPointUniformization.complexPointOfFrame_eq_iff₂ d ui us en lc hψ hi hd hP hx j j' hZ hZ'
  obtain ⟨φ, hAt, h0, hne, hhom, hinv, hchg, hhol, hhb⟩ :=
    ph F c i i' R s₀ S S' p ω o XC gC b' J x ε (complexPointOfFrame c S' (algebraMap R ℂ) gC b' x d) hU hs hi hψ ok ok' hn hn' hr
      hle hk hP hx hsp heq
  let u : UniformisedCompactification.Unif F gC ω (b' ≫ p) :=
    { J := J
      Γ := fun j => arithmeticComponentGroup c i' (x j)
      Λ := fun j => componentLattice c (x j)
      n := i'.n
      ari := fun j => ar F c i' (x j) hU hn'
      π := complexPointOfFrame c S' (algebraMap R ℂ) gC b' x d
      ovr := fun j Z hZ => (hsp j Z hZ).1
      surj := fun t ht => ComplexPointUniformization.exists_complexPointOfFrame_eq d ui us ue en lc hU hψ hi hd hP hx t ht
      eq_iff := heq
      φ := φ
      φ_ne := hne
      φ_hom := hhom
      φ_inv := hinv
      φ_chg := hchg
      hol := hhol
      hb := hhb }
  exact ⟨u, Equiv.refl J, fun j Z hZ => (hsp j Z hZ).2, fun _ _ => Iff.rfl, hAt, h0⟩
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace CoframeInjectivity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem coFr_eq (Z : UniformisedCompactification.Frame₃ F) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) :
    coFr Z v q = UniformisedCompactification.holomorphicCoframe₂ Z v q := by
  obtain ⟨w, i⟩ := q; cases i <;> rfl
theorem frameComplexStructure_mulVec (z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    (I • ((2 : ℂ) • (z * (zᴴ * UniformisedCompactification.Sfm ℂ * z)⁻¹ * zᴴ * UniformisedCompactification.Sfm ℂ) - 1)) *ᵥ u =
      I • ((2 : ℂ) • (z *ᵥ ((zᴴ * UniformisedCompactification.Sfm ℂ * z)⁻¹ *ᵥ ((zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u))) - u) := by
  simp only [smul_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
def CoframeFirstCoordinates (z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) : (UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inl - (Matrix.mulVecLin (z.toRows₁ * z.toRows₂⁻¹)) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr
theorem Lm_frame {z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ} (h : IsUnit z.toRows₂.det) (a : Fin 2 → ℂ) : CoframeFirstCoordinates z (z *ᵥ a) = 0 := by
  have h1 : (LinearMap.funLeft ℂ ℂ Sum.inl : (UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (z *ᵥ a) = z.toRows₁ *ᵥ a := by
    ext s; simp [LinearMap.funLeft_apply, mulVec, dotProduct, toRows₁]
  have h2 : (LinearMap.funLeft ℂ ℂ Sum.inr : (UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (z *ᵥ a) = z.toRows₂ *ᵥ a := by
    ext s; simp [LinearMap.funLeft_apply, mulVec, dotProduct, toRows₂]
  simp only [CoframeFirstCoordinates, LinearMap.sub_apply, LinearMap.comp_apply, h1, h2, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ h, Matrix.mul_one, sub_self]
theorem star_form (z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    zᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star u) = star ((zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u) := by
  have hS : (UniformisedCompactification.Sfm ℂ)ᴴ = UniformisedCompactification.Sfm ℂ := by simp [UniformisedCompactification.Sfm, fromBlocks_conjTranspose]
  have hT : (UniformisedCompactification.Sfm ℂ)ᵀ = UniformisedCompactification.Sfm ℂ := by simp [UniformisedCompactification.Sfm, fromBlocks_transpose]
  rw [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, hS, ← mulVec_transpose, transpose_mul, hT,
    mulVec_mulVec]
theorem form_J {z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ} (hM : IsUnit (zᴴ * UniformisedCompactification.Sfm ℂ * z).det) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    (zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ (I • ((2 : ℂ) • (z *ᵥ ((zᴴ * UniformisedCompactification.Sfm ℂ * z)⁻¹ *ᵥ ((zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u))) - u)) =
      I • ((zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u) := by
  have e : (zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ (z *ᵥ ((zᴴ * UniformisedCompactification.Sfm ℂ * z)⁻¹ *ᵥ ((zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u))) = (zᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  rw [mulVec_smul, mulVec_sub, mulVec_smul, e, two_smul, add_sub_cancel_right]
theorem coFr_J {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) :
    coFr Z (fun w => FrameComplexStructure₄ Z w *ᵥ v w) q = -I * coFr Z v q := by
  obtain ⟨w, r⟩ := q
  have h2 : IsUnit ((Z w).toRows₂).det := isUnit_iff_ne_zero.2 (UniformisedCompactification.BlockDeterminant₂.det_lowerRows_ne_zero_of_posDef _ (hZ w))
  have hM := «un-hol».isUnitForm hZ w
  cases r with
  | inl s =>
    show CoframeFirstCoordinates (Z w) (FrameComplexStructure₄ Z w *ᵥ v w) s = -I * CoframeFirstCoordinates (Z w) (v w) s
    rw [FrameComplexStructure₄, frameComplexStructure_mulVec, map_smul, map_sub, map_smul, Lm_frame h2]
    simp
  | inr s =>
    show ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (FrameComplexStructure₄ Z w *ᵥ v w))) s = -I * ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (v w))) s
    rw [star_form, star_form, FrameComplexStructure₄, frameComplexStructure_mulVec, form_J hM]
    simp
theorem coLin_inj {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : Function.Injective (UniformisedCompactification.BlockDeterminant₂.coLin Z) := by
  have hp := UniformisedCompactification.BlockDeterminant₂.norm_blk_mul Z hZ
  have h0 := UniformisedCompactification.BlockDeterminant₂.peterssonFactor_pos₅ Z hZ
  have h1 : ‖∏ w, (UniformisedCompactification.BlockDeterminant₂.blockAt (Z w)).det‖ ≠ 0 := fun e => by
    rw [e, zero_mul] at hp; exact h0.ne hp
  have hd : LinearMap.det (UniformisedCompactification.BlockDeterminant₂.coLin Z) ≠ 0 := fun e => by
    have := UniformisedCompactification.BlockDeterminant₂.abs_det_coLin Z
    rw [e, abs_zero] at this
    exact h1 (pow_eq_zero_iff (two_ne_zero) |>.1 this.symm)
  exact (LinearMap.equivOfDetNeZero _ hd).injective
variable {c : UnitarySimilitudeSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a : ω.I} {y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
theorem val_ne (hZ : UniformisedCompactification.IsNeg Z) (D : PhiDat c ε o a y Z x) (hli : LinearIndependent ℂ D.bs') : D.val ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => UniformisedCompactification.BlockDeterminant₂.det_lowerRows_ne_zero_of_posDef _ (hZ w)) ?_
  let TL : (Fin c.D.g → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :=
    UniformisedCompactification.BlockDeterminant₂.coLin Z ∘ₗ (D.jR.symm : (Fin c.D.g → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ))
  have hTL : ∀ u w r, TL u w r = coFr Z (D.jR.symm u) (w, r) := fun u w r => by
    rw [coFr_eq]; exact UniformisedCompactification.BlockDeterminant₂.coLin_apply Z _ w r
  have hI : ∀ u, TL (I • u) = I • TL u := fun u => by
    have e : D.jR.symm (I • u) = -(fun w => FrameComplexStructure₄ Z w *ᵥ D.jR.symm u w) := by
      rw [LinearEquiv.symm_apply_eq, map_neg, D.hJ, neg_neg, LinearEquiv.apply_symm_apply]
    funext w r
    have e2 : TL (I • u) = -UniformisedCompactification.BlockDeterminant₂.coLin Z (fun w => FrameComplexStructure₄ Z w *ᵥ D.jR.symm u w) := by
      show UniformisedCompactification.BlockDeterminant₂.coLin Z (D.jR.symm (I • u)) = _
      rw [e, map_neg]
    rw [e2, Pi.neg_apply, Pi.neg_apply, UniformisedCompactification.BlockDeterminant₂.coLin_apply, ← coFr_eq, coFr_J hZ, Pi.smul_apply, Pi.smul_apply, hTL]
    simp
  let TC : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ) :=
    { toFun := fun u r' => TL u (ε r').1 (ε r').2
      map_add' := fun u v => by funext r'; simp
      map_smul' := fun t u => by
        have e : t • u = t.re • u + t.im • (I • u) := by
          ext k
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
          nth_rw 1 [← Complex.re_add_im t]; ring
        funext r'
        rw [e, map_add, map_smul, map_smul, hI]
        simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
        nth_rw 3 [← Complex.re_add_im t]; ring }
  have hinj : Function.Injective TC := fun u v h => by
    have : TL u = TL v := by
      funext w r
      have := congrFun h (ε.symm (w, r))
      simpa [TC] using this
    exact D.jR.symm.injective (coLin_inj hZ this)
  have hrow : (Matrix.of fun r r' => coFr Z (D.jR.symm (D.ℓ (D.bs' r))) (ε r')) = Matrix.of fun r => TC (D.ℓ (D.bs' r)) := by
    ext r r'
    simp only [Matrix.of_apply, TC, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hTL]
  rw [hrow]
  have hind : LinearIndependent ℂ (Matrix.of fun r => TC (D.ℓ (D.bs' r))).row :=
    (hli.map' D.ℓ.toLinearMap (LinearEquiv.ker _)).map' TC (LinearMap.ker_eq_bot.2 hinj)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hind)).ne_zero
end CoframeInjectivity
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformizationRigidity
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D} {T : Type} [CommRing T]
  {s : 𝓞 k →+* ℂ}
theorem p_chase {C : Type*} [Category C] {W A A' P P' : C} (pj : W ⟶ A) (mB : A ⟶ A') (pj' : W ⟶ A') (t : P ⟶ A)
    (t' : P' ⟶ A') (θ : P ⟶ P') (e : W ⟶ P) (e' : W ⟶ P') [IsIso t'] [IsIso θ] (hPB : pj ≫ mB = pj')
    (h1 : e ≫ t = pj) (h2 : e' ≫ t' = pj') (h3 : e ≫ θ = e') : pj ≫ mB ≫ inv t' ≫ inv θ ≫ t = pj := by
  rw [← Category.assoc pj, hPB, ← h2, ← h1, ← h3]; simp
theorem rig_eq {U : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {χ : T →+* ℂ} {v v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {g : v.X.A ⟶ U.X.A} {g' : v'.X.A ⟶ U.X.A}
    (hbc : U.IsNaiveObjectBaseChange₃ χ v g) (hbc' : U.IsNaiveObjectBaseChange₃ χ v' g') {p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ D s} {t : Hom p.X v.X} {t' : Hom p'.X v'.X}
    {θ : Hom p.X p'.X} (ht : MiddleDegreeVanishing.SG.IsLevelImageBy i p v t) (ht' : MiddleDegreeVanishing.SG.IsLevelImageBy i p' v' t')
    (hθ : MiddleDegreeVanishing.SG.PObj.IsIsoBy p.toPObj p'.toPObj θ) (hη : ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y) :
    Hom.m θ ≫ Hom.m t' ≫ g' = Hom.m t ≫ g := by
  obtain ⟨b, hb⟩ := bcHom_holds T ℂ χ D.g D.g U.X v.X g U.X v'.X g' hbc.1 hbc'.1
  have hB : Hom.m (b (Hom.id U.X)) ≫ g' = g := by
    have := (hb (Hom.id U.X)).1
    rwa [show Hom.m (Hom.id U.X) = 𝟙 _ from rfl, Category.comp_id] at this
  set B := b (Hom.id U.X) with hBdef
  have pb := hbc.1.pb
  have pb' := hbc'.1.pb
  have hBi : IsIso (Hom.m B) := by
    have e : Hom.m B = (pb.isoIsPullback _ _ pb').hom := by
      refine pb'.hom_ext ?_ ?_
      · rw [hB, IsPullback.isoIsPullback_hom_fst]
      · rw [IsPullback.isoIsPullback_hom_snd]; exact Hom.over B
    rw [e]; infer_instance
  have hti := ht.1
  have hti' := ht'.1
  have hθi := hθ.1
  obtain ⟨ti, hti0⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t
  obtain ⟨ti', hti0'⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t'
  obtain ⟨θi, hθ0⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  let Θ : Hom v.X v.X := Hom.comp t (Hom.comp θi (Hom.comp ti' B))
  have hΘ : Hom.m Θ = Hom.m B ≫ inv (Hom.m t') ≫ inv (Hom.m θ) ≫ Hom.m t := by
    simp only [Θ, Hom.comp_m, hti0', hθ0, Category.assoc]
  have hΘi : IsIso (Hom.m Θ) := by rw [hΘ]; infer_instance
  have he : Hom.m Θ ≫ v.u.f = v.u.f := Hom.over Θ
  have key := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le i.hn
    (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit v.u (@asIso _ _ _ _ (Hom.m Θ) hΘi) he
    (fun {T} t x y => congrArg Subtype.val (Θ.2 t x y)) ?_ ?_
  · have k2 : Hom.m Θ = 𝟙 _ := key
    have hN : Hom.m B ≫ (inv (Hom.m t') ≫ inv (Hom.m θ) ≫ Hom.m t) = 𝟙 _ := by rw [← hΘ]; exact k2
    have e1 : Hom.m B = inv (Hom.m t) ≫ Hom.m θ ≫ Hom.m t' := by
      rw [← cancel_mono (inv (Hom.m t') ≫ inv (Hom.m θ) ≫ Hom.m t), hN]; simp
    calc Hom.m θ ≫ Hom.m t' ≫ g' = Hom.m t ≫ (inv (Hom.m t) ≫ Hom.m θ ≫ Hom.m t') ≫ g' := by simp
      _ = Hom.m t ≫ g := by rw [← e1, hB]
  · intro j
    rw [asIso_hom, hΘ]
    have key2 : ∀ q : Spec (CommRingCat.of ℂ) ⟶ v.X.A, q ≫ g = (v'.u.P j).1 ≫ g' →
        q ≫ v.X.f = (v'.u.P j).1 ≫ v'.X.f → q ≫ Hom.m B = (v'.u.P j).1 := fun q h1 h2 => pb'.hom_ext
      (by rw [Category.assoc, hB]; exact h1)
      (by rw [Category.assoc, show Hom.m B ≫ v'.X.f = v.X.f from Hom.over B]; exact h2)
    have hPB := key2 (v.u.P j).1 ((hbc.2.2.2.1 j).trans (hbc'.2.2.2.1 j).symm)
      ((v.u.P j).2.trans (v'.u.P j).2.symm)
    have h1 := (ht.2.2.2.1 j).trans (by rw [MiddleDegreeVanishing.SG.HeckeRelationCalculus.specMap_algebraMap_self₄, Category.id_comp])
    have h2 := (ht'.2.2.2.1 j).trans (by rw [MiddleDegreeVanishing.SG.HeckeRelationCalculus.specMap_algebraMap_self₄, Category.id_comp])
    have h3 : (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = (p'.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 := by
      have := congrArg Subtype.val (hη ((i.n : ℚ)⁻¹ • D.e j))
      rwa [Hom.app_val] at this
    exact p_chase _ _ _ _ _ _ _ _ hPB h1 h2 h3
  · intro q
    refine ⟨⊤, trivial, ?_⟩
    have hpv := v.u.pol_isInvertible
    have hpv' := v'.u.pol_isInvertible
    have hU := U.u.pol_isInvertible
    have c1 := (_root_.UnitaryShimuraModels.Lvc.locallyIso_iff_class_eq (invertible_pullback _ hpv) (invertible_tensorPower p.inv i.t)).1 ht.2.2.1
    have c1' := (_root_.UnitaryShimuraModels.Lvc.locallyIso_iff_class_eq (invertible_pullback _ hpv') (invertible_tensorPower p'.inv i.t)).1 ht'.2.2.1
    rw [cl_tensorPower p.inv] at c1
    rw [cl_tensorPower p'.inv] at c1'
    have c1a : pbc (Hom.m t) (cl v.u.pol hpv) = i.t • cl p.L p.inv := c1
    have c1b : pbc (Hom.m t') (cl v'.u.pol hpv') = i.t • cl p'.L p'.inv := c1'
    have c2 : pbc (Hom.m θ) (cl p'.L p'.inv) = cl p.L p.inv :=
      (_root_.UnitaryShimuraModels.Lvc.locallyIso_iff_class_eq (invertible_pullback _ p'.inv) p.inv).1 hθ.2.2
    have c3 : pbc g (cl U.u.pol hU) = cl v.u.pol hpv := (cl_eq (h := invertible_pullback g hU) (h' := hpv)).2 hbc.2.2.1
    have c3' : pbc g' (cl U.u.pol hU) = cl v'.u.pol hpv' := (cl_eq (h := invertible_pullback g' hU) (h' := hpv')).2 hbc'.2.2.1
    have cB : pbc (Hom.m B) (cl v'.u.pol hpv') = cl v.u.pol hpv := by
      have e : pbc (Hom.m B) (pbc g' (cl U.u.pol hU)) = cl v.u.pol hpv := by rw [picPullback_comp, hB, c3]
      exact (congrArg (pbc (Hom.m B)) c3').symm.trans e
    have cθ : pbc (inv (Hom.m θ)) (cl p.L p.inv) = cl p'.L p'.inv := by
      rw [← c2, picPullback_comp, IsIso.inv_hom_id, picPullback_id]
    have ct : pbc (inv (Hom.m t')) (i.t • cl p'.L p'.inv) = cl v'.u.pol hpv' := by
      rw [← c1b, picPullback_comp, IsIso.inv_hom_id, picPullback_id]; rfl
    obtain ⟨I⟩ := (cl_eq (h := invertible_pullback (Hom.m Θ) hpv) (h' := hpv)).1 (by
      show pbc (Hom.m Θ) (cl v.u.pol hpv) = cl v.u.pol hpv
      rw [hΘ, ← picPullback_comp, ← picPullback_comp, ← picPullback_comp, c1a, map_nsmul, cθ, ct]
      exact cB)
    exact ⟨(Scheme.Modules.pullback _).mapIso I⟩
end UniformizationRigidity
end MiddleDegreeVanishing
end
end
