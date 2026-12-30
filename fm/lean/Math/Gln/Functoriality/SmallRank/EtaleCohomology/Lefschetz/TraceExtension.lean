import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.AlgebraicallyClosedField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.GeometricFrobenius
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.HenselianSectionLift
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
theorem isPullback_baseChange_square {X S A B : SmallScheme₂} (f : X ⟶ S) (a : A ⟶ S) (b : B ⟶ S) (e : B ⟶ A) (h : e ≫ a = b)
    (g : pullback f b ⟶ pullback f a) (h1 : g ≫ pullback.fst f a = pullback.fst f b)
    (h2 : g ≫ pullback.snd f a = pullback.snd f b ≫ e) : IsPullback g (pullback.snd f b) (pullback.snd f a) e :=
  IsPullback.of_right (by rw [h1, h]; exact IsPullback.of_hasPullback f b) h2 (IsPullback.of_hasPullback f a)
theorem dom_frac (O K : Type) [CommRing O] [Field K] (φ : O →+* K) (h : Function.Injective φ) : IsDominant (specMapOfRingHom₂ φ) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by rw [(RingHom.injective_iff_ker_eq_bot φ).1 h]; exact bot_le)⟩
theorem ext_frac {O K : Type} [CommRing O] [IsDomain O] [Field K] (φ : O →+* K) (h : Function.Injective φ) {X Y : SmallScheme₂}
    (s : X ⟶ Y) [IsSeparated s] {a b : Sp O ⟶ X} (h₁ : a ≫ s = b ≫ s) (h₂ : specMapOfRingHom₂ φ ≫ a = specMapOfRingHom₂ φ ≫ b) : a = b :=
  have := dom_frac O K φ h
  ext_of_isDominant_of_isSeparated s h₁ (specMapOfRingHom₂ φ) h₂
theorem exists_ext {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    [IsIntegrallyClosed O] {C X : SmallScheme₂} (c : C ⟶ X) [IsIntegralHom c] (x : Sp O ⟶ X) (y : Sp K ⟶ C)
    (h : y ≫ c = specMapOfRingHom₂ (algebraMap O K) ≫ x) : ∃ z : Sp O ⟶ C, z ≫ c = x ∧ specMapOfRingHom₂ (algebraMap O K) ≫ z = y := by
  have inj := IsFractionRing.injective O K
  let p := pullback.snd c x
  have : IsAffine (pullback c x) := isAffine_of_isAffineHom p
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective ((pullback c x).isoSpec.inv ≫ p)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (pullback.lift y _ h ≫ (pullback c x).isoSpec.hom)
  have hi : ψ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.1 (by rw [hψ]; infer_instance)
  have e : ψ ≫ φ = CommRingCat.ofHom (algebraMap O K) := Spec.map_injective (by
    rw [Spec.map_comp, hψ, hφ, Category.assoc, Iso.hom_inv_id_assoc]; exact pullback.lift_snd _ _ _)
  have e' : ∀ r : O, φ.hom (ψ.hom r) = algebraMap O K r := fun r => congr($(e).hom r)
  have hr : ∀ a, ∃ r : O, algebraMap O K r = φ.hom a := fun a => by
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    obtain ⟨q, hq, h0⟩ := hi a
    refine ⟨q, hq, ?_⟩
    have := congrArg φ.hom h0
    rw [Polynomial.hom_eval₂, map_zero] at this
    rwa [show φ.hom.comp ψ.hom = algebraMap O K from RingHom.ext e'] at this
  choose s hs using hr
  let σ : Γ(pullback c x, ⊤) →+* O :=
    { toFun := s
      map_one' := inj (by rw [hs, map_one, map_one])
      map_mul' := fun a b => inj (by rw [map_mul, hs, hs, hs, map_mul])
      map_zero' := inj (by rw [hs, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [map_add, hs, hs, hs, map_add]) }
  have e1 : ψ ≫ CommRingCat.ofHom σ = 𝟙 _ := by
    ext r; exact inj ((hs _).trans (e' r))
  have e2 : CommRingCat.ofHom σ ≫ CommRingCat.ofHom (algebraMap O K) = φ := by
    ext r; exact hs r
  refine ⟨Spec.map (CommRingCat.ofHom σ) ≫ (pullback c x).isoSpec.inv ≫ pullback.fst c x, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (pullback c x).isoSpec.inv, ← hψ,
      ← Category.assoc, ← Spec.map_comp, e1, Spec.map_id, Category.id_comp]
  · rw [← Category.assoc, ← Spec.map_comp, e2, hφ, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]
theorem card_fib {A B Λ : Type*} [Finite A] [CommRing Λ] (r : A → B) (T : Set B) :
    (Nat.card {a // r a ∈ T} : Λ) = ∑ᶠ b ∈ T, (Nat.card {a // r a = b} : Λ) := by
  classical
  have := Fintype.ofFinite A
  rw [finsum_mem_eq_sum_of_inter_support_eq _ (t := (Finset.univ.filter (r · ∈ T)).image r)]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_image r, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
  · ext b
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.coe_image, Set.mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨⟨a, h, e⟩, h2⟩ => ⟨e ▸ h, h2⟩⟩
    obtain ⟨⟨a, rfl⟩⟩ := (Nat.card_ne_zero.1 fun h => h2 (by rw [h, Nat.cast_zero])).1
    exact ⟨a, h1, rfl⟩
theorem fin_pts {K : Type} [Field K] [IsAlgClosed K] {C X : SmallScheme₂} (c : C ⟶ X) [IsFinite c] (x : Sp K ⟶ X) :
    Finite {y : Sp K ⟶ C // y ≫ c = x} := by
  have := (HH_finite_scheme_bijective_points (Λ := ℤ) (pullback.snd c x) (done ℤ _) 0).1
  refine Finite.of_injective (β := {a : Sp K ⟶ pullback c x // a ≫ pullback.snd c x = 𝟙 _})
    (fun y => ⟨pullback.lift y.1 (𝟙 _) (by rw [y.2, Category.id_comp]), pullback.lift_snd _ _ _⟩) fun y y' h => ?_
  have := congrArg (fun a => a.1 ≫ pullback.fst c x) h
  exact Subtype.ext (by simpa only [pullback.lift_fst] using this)
variable {Λ : Type} [CommRing Λ] {X X' C C' : SmallScheme₂} {c : C ⟶ X} {c' : C' ⟶ X'} {g : X' ⟶ X} {g' : C' ⟶ C}
theorem wt_congr {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} {Ω : Type} [Field Ω]
    {x : Sp Ω ⟶ X} {m m' : (Sp Ω ⟶ C) → Λ} (h : IsWt φ τ x m) (e : ∀ z, z ≫ c = x → m z = m' z) : IsWt φ τ x m' := by
  intro Y b c₁ P' φ' χ hb τ' hτ n w
  rw [h φ' χ hb τ' hτ n w]
  refine finsum_congr fun a => ?_
  rw [e _ (by rw [Category.assoc, hb.sq.w, ← Category.assoc, a.2, Category.id_comp])]
theorem exists_down [IsIntegralHom c] (sq : IsPullback g' c' c g) {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) : ∃ (P' : D Λ X') (φ' : DerivedArrowOver c' 0 (done Λ C') P')
      (τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P') (χ : DerivedArrowOver g 0 P' P), φ'.IsPush ∧ IsBC φ' φ (DerivedArrowOver.u g') χ ∧
      τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0 := by
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree g P)
  obtain ⟨τ', hτ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g P).bij (𝟙 X') g (Category.id_comp _) 0 0 (add_zero _) (done Λ X')).2
    ((DerivedArrowOver.u g).comp τ g 0)
  exact ⟨_, φ', τ', _, baseChangeAlong_integral c g φ' φ _ _ hb (bounded_single₂ _) hφ, hb, hτ⟩
theorem exists_up [IsIntegralHom c] (sq : IsPullback g' c' c g) (hg : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ X') _).IsPush)
    {P' : D Λ X'} {φ' : DerivedArrowOver c' 0 (done Λ C') P'} (hφ' : φ'.IsPush) (τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P') :
    ∃ (P : D Λ X) (φ : DerivedArrowOver c 0 (done Λ C) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (χ : DerivedArrowOver g 0 P' P), φ.IsPush ∧
      IsBC φ' φ (DerivedArrowOver.u g') χ ∧ τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0 := by
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral c (done Λ C)
  obtain ⟨φ₁, hb⟩ := exists_isBC sq φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree g P)
  have h₁ := baseChangeAlong_integral c g φ₁ φ _ _ hb (bounded_single₂ _) hφ
  obtain ⟨α, hα⟩ := (hφ'.bij (𝟙 X') c' (Category.comp_id _) 0 0 (add_zero _) ((derivedEtalePullback Λ g).obj P)).2 φ₁
  have hα : φ'.comp α c' 0 = φ₁ := hα
  have h₂ : α.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree α).1 (DerivedArrowOver.IsPush.of_comp _ _ (hα ▸ h₁) hφ')
  obtain ⟨τ, hτ⟩ := (hg.bij (𝟙 X) g (Category.comp_id _) 0 0 (add_zero _) P).2
    (τ'.comp (α.comp (DerivedArrowOver.cartesianArrow g P) g 0) g 0)
  refine ⟨P, φ, τ, α.comp (DerivedArrowOver.cartesianArrow g P) g 0, hφ, ⟨sq, hb.c₁, h₂.comp hb.c₂ _ _, ?_⟩, hτ.symm⟩
  subst hα
  rw [← hb.w]
  exact (DerivedArrowOver.comp_assoc φ' α (DerivedArrowOver.cartesianArrow g P) (Category.comp_id _) (Category.id_comp _) sq.w.symm (add_zero _)
    (add_zero _) (add_zero _)).symm
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
open UnitarySimilitudeShimura
variable (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w)
  {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (LocalizedIntegers w)) (d : ℕ) (hf : SP d f) (hl : (l : Zb) ∉ v.P)
structure FiniteEtaleTraceDatum (Λ : Type) [CommRing Λ] {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (LocalizedIntegers w)}
    (c : IntegralCorrespondence f) where
  P : D Λ (bc f (LocalizedIntegers.toQ w))
  φ : DerivedArrowOver (bcMap (LocalizedIntegers.toQ w) c.c₂ c.h₂) 0 (done Λ _) P
  τ : DerivedArrowOver (𝟙 _) 0 (done Λ _) P
  push : φ.IsPush
  tr : IsTr φ τ
def FiniteEtaleTraceDatum.op {Λ : Type} [CommRing Λ] {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (LocalizedIntegers w)}
    {c : IntegralCorrespondence f} (T : FiniteEtaleTraceDatum Λ c) (i : ℤ) : Module.End Λ (EtaleHypercohomology (done Λ (bc f (LocalizedIntegers.toQ w))) i) :=
  trL T.push T.τ i ∘ₗ puL Λ (bcMap (LocalizedIntegers.toQ w) c.c₁ c.h₁) i
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
def TrEq {Λ : Type} [CommRing Λ] {X' X : SmallScheme₂} {g : X' ⟶ X} {P' : D Λ X'} {P : D Λ X} (τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P')
    (χ : DerivedArrowOver g 0 P' P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) : Prop := τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0
structure TraceExtensionData {Λ : Type} [CommRing Λ] {XO Xη Xs CO Cη Cs : SmallScheme₂} (cO : CO ⟶ XO) {cη : Cη ⟶ Xη} (cs : Cs ⟶ Xs)
    (gη : Xη ⟶ XO) (gη' : Cη ⟶ CO) (gs : Xs ⟶ XO) (gs' : Cs ⟶ CO) {P : D Λ Xη} (φ : DerivedArrowOver cη 0 (done Λ Cη) P)
    (τ : DerivedArrowOver (𝟙 Xη) 0 (done Λ Xη) P) where
  PO : D Λ XO
  φO : DerivedArrowOver cO 0 (done Λ CO) PO
  pO : φO.IsPush
  τO : DerivedArrowOver (𝟙 XO) 0 (done Λ XO) PO
  Ps : D Λ Xs
  φs : DerivedArrowOver cs 0 (done Λ Cs) Ps
  ps : φs.IsPush
  τs : DerivedArrowOver (𝟙 Xs) 0 (done Λ Xs) Ps
  χη : DerivedArrowOver gη 0 P PO
  bη : IsBC φ φO (DerivedArrowOver.u gη') χη
  wη : TrEq τ χη τO
  χs : DerivedArrowOver gs 0 Ps PO
  bs : IsBC φs φO (DerivedArrowOver.u gs') χs
  ws : TrEq τs χs τO
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
abbrev Pkg (Λ : Type) [CommRing Λ] (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (T : FiniteEtaleTraceDatum Λ c) :=
  TraceExtensionData (UnitarySimilitudeShimura.bcMap v.toO c.c₂ c.h₂) (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) (gη v f) (gη v c.g) (gs v f) (gs v c.g) T.φ T.τ
namespace Pkg
variable {v} {Λ : Type} [CommRing Λ] {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T)
def opO (i : ℤ) : Module.End Λ (EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f v.toO)) i) :=
  trL p.pO p.τO i ∘ₗ puL Λ (UnitarySimilitudeShimura.bcMap v.toO c.c₁ c.h₁) i
def ops (i : ℤ) : Module.End Λ (EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f v.toRes)) i) :=
  trL p.ps p.τs i ∘ₗ puL Λ (UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁) i
end Pkg
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
namespace Tr

theorem hens_equiv {R S : Type} [CommRing R] [CommRing S] [HenselianLocalRing R] (e : R ≃+* S) :
    HenselianLocalRing S := by
  have : Nontrivial S := e.symm.toEquiv.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hm : ∀ x : S, x ∈ IsLocalRing.maximalIdeal S ↔ e.symm x ∈ IsLocalRing.maximalIdeal R := fun x => by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  refine ⟨fun f hf a₀ h1 h2 => ?_⟩
  have hev : ∀ (g : Polynomial S) (b : S),
      Polynomial.eval (e.symm b) (g.map e.symm.toRingHom) = e.symm (Polynomial.eval b g) := fun g b => by
    rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (f := e.symm.toRingHom) b
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom) (hf.map _) (e.symm a₀)
    (by rw [hev]; exact (hm _).1 h1)
    (by rw [Polynomial.derivative_map, hev]; exact (isUnit_map_iff e.symm _).2 h2)
  refine ⟨e a, ?_, ?_⟩
  · rw [Polynomial.IsRoot, ← e.symm_apply_apply a, hev] at ha
    exact (map_eq_zero_iff e.symm e.symm.injective).1 ha
  · rw [hm, map_sub, e.symm_apply_apply]; exact ha'

variable (P : Ideal Zb) [P.IsMaximal]

theorem away (p : ℕ) (hp : p.Prime) (hpP : (p : Zb) ∈ P) : IsLocalization.Away ((p : ℕ) : UnitarySimilitudeShimura.ClosureValuationRing P) Qb := by
  have hp0 : (p : Qb) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, by rw [toQ_inj P h]⟩⟩
  · obtain ⟨n, hn⟩ := y.2
    refine Ne.isUnit ?_
    rw [← hn, alg_eq, map_pow, map_natCast]
    exact pow_ne_zero n hp0
  · rcases mem_or_inv P z with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨(y, 1), by simp [alg_eq, hy]⟩
    by_cases hz : z = 0
    · exact ⟨(0, 1), by simp [hz]⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [toQ_mk'] at hy
    have hs0 : algebraMap Zb Qb s ≠ 0 := algebraMap_Zb_ne_zero (fun h => s.2 (h ▸ P.zero_mem))
    have ha : a ≠ 0 := fun h => hz (by simp [h] at hy; exact hy.symm)
    have ha0 := algebraMap_Zb_ne_zero ha
    obtain ⟨n, hn, c, hc⟩ := exists_nat_dvd a ha
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hmP : (m : Zb) ∉ P := by
      intro hm'
      have cop : IsCoprime (p : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
      obtain ⟨u, v, huv⟩ := cop.map (Int.castRingHom Zb)
      simp only [eq_intCast, Int.cast_natCast] at huv
      exact (Ideal.IsMaximal.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2
        (huv ▸ P.add_mem (P.mul_mem_left u hpP) (P.mul_mem_left v hm')))
    have hm0 : ((m : ℕ) : Qb) ≠ 0 := Nat.cast_ne_zero.2 (fun h => hm (h ▸ dvd_zero p))
    refine ⟨(IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) ((s : Zb) * c) (⟨m, hmP⟩ : P.primeCompl), ⟨(p : UnitarySimilitudeShimura.ClosureValuationRing P) ^ k, k, rfl⟩), ?_⟩
    have hc' := congrArg (algebraMap Zb Qb) hc
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow] at hc'
    have hz' : z = algebraMap Zb Qb s / algebraMap Zb Qb a := by rw [← inv_div, hy, inv_inv]
    simp only [alg_eq, map_pow, map_natCast, toQ_mk', map_mul]
    rw [hz', div_mul_eq_mul_div, div_eq_div_iff ha0 (by simpa using hm0)]
    linear_combination (algebraMap Zb Qb s) * hc'

end Tr

theorem trait_OP' (P : Ideal Zb) [P.IsMaximal] : Trait (UnitarySimilitudeShimura.ClosureValuationRing P) Qb := by
  have hA : HenselianLocalRing (Tr.VS P) := ValuationSubring.henselianLocalRing_of_isAlgClosed _
  have hH : HenselianLocalRing (UnitarySimilitudeShimura.ClosureValuationRing P) := Tr.hens_equiv (Tr.eqv P).symm
  have : IsAlgClosed (IsLocalRing.ResidueField (Tr.VS P)) := ValuationSubring.isAlgClosed_residueField _
  have hcl : IsAlgClosed (IsLocalRing.ResidueField (UnitarySimilitudeShimura.ClosureValuationRing P)) :=
    IsAlgClosed.of_ringEquiv _ _ (IsLocalRing.ResidueField.mapEquiv (Tr.eqv P).symm)
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  have := Tr.away P p hp hpP
  exact {
    toHenselianLocalRing := hH
    sep := inferInstance
    dom := inferInstance
    fr := inferInstance
    icl := inferInstance
    cl := inferInstance
    cl' := hcl
    two := Tr.two P
    op := IsOpenImmersion.of_isLocalization ((p : ℕ) : UnitarySimilitudeShimura.ClosureValuationRing P) }

end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
namespace Frob
theorem maxIdeal_pow_eq_bot {K T : Type} [Field K] [CommRing T] [IsLocalRing T] [Algebra K T]
    [FiniteDimensional K T] (N : ℕ) (hN : Module.finrank K T ≤ N) :
    IsLocalRing.maximalIdeal T ^ N = ⊥ := by
  have hnoeth : IsNoetherianRing T := isNoetherian_of_tower K inferInstance
  set M := IsLocalRing.maximalIdeal T
  have key : ∀ j : ℕ, M ^ j = ⊥ ∨ Module.finrank K ((M ^ j).restrictScalars K) + j ≤ N := by
    intro j
    induction j with
    | zero =>
      right
      rw [pow_zero, Ideal.one_eq_top, Submodule.restrictScalars_top, finrank_top]
      simpa using hN
    | succ j ih =>
      by_cases h : M ^ (j + 1) = ⊥
      · exact Or.inl h
      right
      have hj : M ^ j ≠ ⊥ := fun h' => h (by rw [pow_succ, h', Submodule.bot_mul])
      have hlt : M ^ (j + 1) < M ^ j := by
        refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ j)) fun heq => hj ?_
        have hfg : (M ^ j).FG := IsNoetherian.noetherian _
        refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot M (M ^ j) hfg ?_
          (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
        rw [smul_eq_mul, ← pow_succ', heq]
      have hlt' : (M ^ (j + 1)).restrictScalars K < (M ^ j).restrictScalars K := hlt
      have := Submodule.finrank_lt_finrank_of_lt hlt'
      rcases ih with h0 | h0
      · exact absurd h0 hj
      omega
  rcases key N with h | h
  · exact h
  have h0 : Module.finrank K ((M ^ N).restrictScalars K) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h0
  exact (Submodule.restrictScalars_eq_bot_iff K T T).1 h0

set_option maxHeartbeats 1000000 in
theorem pow_le_map_of_span {A B S : Type} [CommRing A] [CommRing B] [CommRing S] [IsLocalRing S]
    [Algebra A B] [Algebra B S] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q] (N : ℕ)
    (g : Fin N → B) (hg : Submodule.span A (Set.range g) = ⊤) :
    IsLocalRing.maximalIdeal S ^ N ≤
      Ideal.map ((algebraMap B S).comp (algebraMap A B)) (q.comap (algebraMap A B)) := by
  set p := q.comap (algebraMap A B)
  set I := Ideal.map ((algebraMap B S).comp (algebraMap A B)) p
  by_cases hI : I = ⊤
  · rw [hI]; exact le_top
  let T := S ⧸ I
  haveI : Nontrivial T := Ideal.Quotient.nontrivial_iff.2 hI
  haveI : IsLocalRing T := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let π : S →+* T := Ideal.Quotient.mk I
  let β : B →+* T := π.comp (algebraMap B S)
  have hu : ∀ y : p.primeCompl, IsUnit (β (algebraMap A B y)) := fun y =>
    (IsLocalization.map_units S (⟨algebraMap A B y, y.2⟩ : q.primeCompl)).map π
  let ψ₀ : Localization.AtPrime p →+* T := IsLocalization.lift (M := p.primeCompl) (g := β.comp (algebraMap A B)) hu
  have hψ₀ : ∀ a, ψ₀ (algebraMap A _ a) = β (algebraMap A B a) := fun a => IsLocalization.lift_eq hu a
  have hker : ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p), ψ₀ x = 0 := by
    intro x hx
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
    have : Ideal.map (algebraMap A (Localization.AtPrime p)) p ≤ RingHom.ker ψ₀ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hψ₀]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
    exact this hx
  let K := Localization.AtPrime p ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime p)
  letI : Field K := Ideal.Quotient.field _
  let ψ : K →+* T := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ψ₀ hker
  letI : Algebra K T := ψ.toAlgebra
  have hψ : ∀ a, ψ (Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime p) a)) = β (algebraMap A B a) := fun a =>
    (Ideal.Quotient.lift_mk _ _ _).trans (hψ₀ a)
  let V := Submodule.span K (Set.range (β ∘ g))
  have hB : ∀ b, β b ∈ V := by
    intro b
    have hb : b ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← hψ]
      exact V.smul_mem _ hx
  have hmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        simpa [← map_mul] using hB (g i * g j)
      | zero => simp
      | add y y' _ _ h h' => rw [mul_add]; exact V.add_mem h h'
      | smul a y _ h => rw [mul_smul_comm]; exact V.smul_mem _ h
    | zero => simp
    | add x x' _ _ h h' => rw [add_mul]; exact V.add_mem h h'
    | smul a x _ h => rw [smul_mul_assoc]; exact V.smul_mem _ h
  haveI : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hinv : ∀ s : q.primeCompl, ∃ v ∈ V, β s * v = 1 := by
    intro s
    have hs : IsUnit (β s) := (IsLocalization.map_units S s).map π
    let L : V →ₗ[K] V := {
      toFun := fun v => ⟨β s * v, hmul _ (hB s) _ v.2⟩
      map_add' := fun a b => by ext; simp [mul_add]
      map_smul' := fun a b => by ext; simp }
    have hL : Function.Injective L := fun a b hab => by
      have := congrArg Subtype.val hab
      exact Subtype.ext (hs.mul_left_cancel this)
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hL (⟨1, by simpa using hB 1⟩ : V)
    exact ⟨v, v.2, congrArg Subtype.val hv⟩
  have htop : ∀ t : T, t ∈ V := by
    intro t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    obtain ⟨v, hv, hsv⟩ := hinv s
    have : π (IsLocalization.mk' S b s) = β b * v := by
      have h1 : π (IsLocalization.mk' S b s) * β s = β b := by
        simp only [β, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
      calc π (IsLocalization.mk' S b s) = π (IsLocalization.mk' S b s) * (β s * v) := by rw [hsv, mul_one]
        _ = β b * v := by rw [← mul_assoc, h1]
    exact this ▸ hmul _ (hB b) _ hv
  have hVtop : V = ⊤ := eq_top_iff.2 fun t _ => htop t
  haveI : FiniteDimensional K T :=
    Module.finite_def.2 (hVtop ▸ Submodule.fg_span (Set.finite_range _))
  have hfin : Module.finrank K T ≤ N := by
    rw [← finrank_top K T, ← hVtop]
    have h := finrank_range_le_card (R := K) (b := β ∘ g)
    rw [Fintype.card_fin] at h
    exact h
  have hT := maxIdeal_pow_eq_bot (K := K) (T := T) N hfin
  have hmap : Ideal.map π (IsLocalRing.maximalIdeal S) ≤ IsLocalRing.maximalIdeal T := by
    rw [Ideal.map_le_iff_le_comap]
    haveI := Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective (K := IsLocalRing.maximalIdeal T)
    exact (IsLocalRing.eq_maximalIdeal this).ge
  intro x hx
  have h1 : π x ∈ Ideal.map π (IsLocalRing.maximalIdeal S ^ N) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hmap N h1
  rw [hT] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2
end Frob
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
namespace Frob
theorem local_bound {C X : SmallScheme₂} (c : C ⟶ X) [IsFinite c] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ N : ℕ, ∀ (z : C) (_ : c z ∈ U), IsLocalRing.maximalIdeal (C.presheaf.stalk z) ^ N ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk (c z))).map (c.stalkMap z).hom := by
  letI : Algebra Γ(X, U) Γ(C, c ⁻¹ᵁ U) := (c.app U).hom.toAlgebra
  haveI : Module.Finite Γ(X, U) Γ(C, c ⁻¹ᵁ U) := c.finite_app U hU
  obtain ⟨N, g, hg⟩ := Module.Finite.exists_fin (R := Γ(X, U)) (M := Γ(C, c ⁻¹ᵁ U))
  refine ⟨N, fun z hz => ?_⟩
  have hV : IsAffineOpen (c ⁻¹ᵁ U) := hU.preimage c
  letI : Algebra Γ(C, c ⁻¹ᵁ U) (C.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk C.presheaf ⟨z, hz⟩
  haveI := hV.isLocalization_stalk ⟨z, hz⟩
  refine (pow_le_map_of_span (hV.primeIdealOf ⟨z, hz⟩).asIdeal N g hg).trans ?_
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have e1 : ((algebraMap Γ(C, c ⁻¹ᵁ U) (C.presheaf.stalk z)).comp (algebraMap Γ(X, U) Γ(C, c ⁻¹ᵁ U))) a =
      (c.stalkMap z).hom (X.presheaf.germ U (c z) hz a) :=
    (Scheme.Hom.germ_stalkMap_apply c U z hz a).symm
  rw [e1]
  apply Ideal.mem_map_of_mem
  have h1 := ha
  rw [Ideal.mem_comap, ← IsLocalization.AtPrime.under_maximalIdeal (C.presheaf.stalk z)
    (hV.primeIdealOf ⟨z, hz⟩).asIdeal, Ideal.mem_comap] at h1
  rw [← RingHom.comp_apply, e1, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => h1 (hu.map _)
theorem exists_pow_le_map {C X : SmallScheme₂} (c : C ⟶ X) [IsFinite c] [CompactSpace X] :
    ∃ N : ℕ, ∀ z : C, IsLocalRing.maximalIdeal (C.presheaf.stalk z) ^ N ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk (c z))).map (c.stalkMap z).hom := by
  choose Nf hNf using fun U : X.affineOpens => local_bound c U.1 U.2
  have hcov : ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) := fun x => by
    have hx0 : x ∈ (⊤ : X.Opens) := trivial
    obtain ⟨U', hU', hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hx0
    exact ⟨⟨U', hU'⟩, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => ((U : X.Opens) : Set X))
    (fun U => U.1.isOpen) (fun x _ => by
      obtain ⟨U, hU⟩ := hcov x
      exact Set.mem_iUnion.2 ⟨U, hU⟩)
  refine ⟨t.sup Nf, fun z => ?_⟩
  obtain ⟨U, hUt, hzU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (c z)))
  exact (Ideal.pow_le_pow_right (Finset.le_sup hUt)).trans (hNf U z hzU)
end Frob
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
section bc
variable {R A : Type} [CommRing R] [CommRing A] {X Y : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp R} {f' : Y ⟶ UnitarySimilitudeShimura.Sp R} (φ : R →+* A)
  (c : X ⟶ Y) (h : c ≫ f' = f)
theorem bcMap_fst : UnitarySimilitudeShimura.bcMap φ c h ≫ pullback.fst f' (UnitarySimilitudeShimura.spectrumMap₂ φ) = pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ φ) ≫ c :=
  pullback.lift_fst _ _ _
theorem bcMap_snd : UnitarySimilitudeShimura.bcMap φ c h ≫ pullback.snd f' (UnitarySimilitudeShimura.spectrumMap₂ φ) = pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ φ) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
theorem bcMap_sq : IsPullback (pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ φ)) (UnitarySimilitudeShimura.bcMap φ c h) c (pullback.fst f' (UnitarySimilitudeShimura.spectrumMap₂ φ)) :=
  IsPullback.of_bot (by rw [bcMap_snd, h]; exact IsPullback.of_hasPullback _ _) (bcMap_fst φ c h).symm
    (IsPullback.of_hasPullback f' (UnitarySimilitudeShimura.spectrumMap₂ φ))
theorem bcMap_fin [hc : IsFinite c] : IsFinite (UnitarySimilitudeShimura.bcMap φ c h) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (bcMap_sq φ c h) hc
theorem bcMap_open [hc : IsOpenImmersion c] : IsOpenImmersion (UnitarySimilitudeShimura.bcMap φ c h) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (bcMap_sq φ c h) hc
theorem good_baseChange {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) {Λ : Type} [CommRing Λ] {l n : ℕ} [Coef Λ l n] (hl : IsUnit (l : A)) :
    Good Λ d (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ φ)) := by
  have hp : IsProj (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ φ)) := IsProj.bc (f := f) hf.2 φ (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ φ))
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := d)
  exact ⟨this.of_isPullback (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ φ)) hf.1, hp.isProper,
    properBaseChange_of_isProj (n := l ^ n) (by rw [Nat.cast_pow]; exact hl.pow n) hp⟩
end bc
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w))
theorem gη_fst : gη v f ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)
theorem gη_snd : gη v f ≫ pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) =
    pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) ≫ UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) := pullback.lift_snd _ _ _
theorem gs_comp_pullback_fst : gs v f ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ v.toRes) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)
theorem gs_comp_pullback_snd : gs v f ≫ pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) =
    pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toRes) ≫ UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) := pullback.lift_snd _ _ _
theorem sqη' : IsPullback (gη v f) (fg f) (integralModelStructureMap v f) (specMapOfRingHom₂ (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb)) :=
  isPullback_baseChange_square f _ _ (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P)) (spm_toQ_eq_comp v).symm _ (gη_fst v f) (gη_snd v f)
theorem isPullback_specialFibre₂ : IsPullback (gs v f) (fs v f) (integralModelStructureMap v f) (specMapOfRingHom₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))) :=
  isPullback_baseChange_square f _ _ (UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))) (spm_toRes_eq_residue_comp_toO v).symm _ (gs_comp_pullback_fst v f) (gs_comp_pullback_snd v f)
variable {f} {C : SmallScheme₂} {g : C ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : C ⟶ X) (h : c ≫ f = g)
theorem gη_sq : IsPullback (gη v g) (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c h) (UnitarySimilitudeShimura.bcMap v.toO c h) (gη v f) :=
  IsPullback.of_right (by rw [gη_fst, gη_fst]; exact bcMap_sq _ c h) (pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, bcMap_fst, gη_fst, bcMap_fst, ← Category.assoc, gη_fst])
    (by rw [Category.assoc, Category.assoc, bcMap_snd, gη_snd, gη_snd, ← Category.assoc, bcMap_snd]))
    (bcMap_sq v.toO c h)
theorem isPullback_gs_bcMap : IsPullback (gs v g) (UnitarySimilitudeShimura.bcMap v.toRes c h) (UnitarySimilitudeShimura.bcMap v.toO c h) (gs v f) :=
  IsPullback.of_right (by rw [gs_comp_pullback_fst, gs_comp_pullback_fst]; exact bcMap_sq _ c h) (pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, bcMap_fst, gs_comp_pullback_fst, bcMap_fst, ← Category.assoc, gs_comp_pullback_fst])
    (by rw [Category.assoc, Category.assoc, bcMap_snd, gs_comp_pullback_snd, gs_comp_pullback_snd, ← Category.assoc, bcMap_snd]))
    (bcMap_sq v.toO c h)
theorem unit_O {l : ℕ} (hl : (l : Zb) ∉ v.P) : IsUnit (l : UnitarySimilitudeShimura.ClosureValuationRing v.P) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff (UnitarySimilitudeShimura.ClosureValuationRing v.P) v.P (l : Zb)).2 hl
  rwa [map_natCast] at this
theorem unit_s {l : ℕ} (hl : (l : Zb) ∉ v.P) : IsUnit (l : UnitarySimilitudeShimura.primeResidueField v.P) := by
  have := (unit_O v hl).map (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))
  rwa [map_natCast] at this
variable {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) {l : ℕ} (hl : (l : Zb) ∉ v.P) {Λ : Type} [CommRing Λ] {n : ℕ} [hΛ : Coef Λ l n]
include hf hl hΛ
theorem good_O' : Good Λ d (integralModelStructureMap v f) := good_baseChange v.toO hf (unit_O v hl)
theorem good_s' : Good Λ d (fs v f) := good_baseChange v.toRes hf (unit_s v hl)
theorem good_g' : Good Λ d (fg f) := good_baseChange (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) hf (by
  have := (unit_O v hl).map (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P)
  rwa [map_natCast] at this)
variable [hT : Trait (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb]
include hT
theorem push_η : (DerivedArrowOver.u (gη v f) : DerivedArrowOver (gη v f) 0 (done Λ _) _).IsPush :=
  sp_gen (K := Qb) (unit_O v hl) (good_O' v hf hl) (sqη' v f)
theorem bij_η' (i : ℤ) : Function.Bijective (puL Λ (gη v f) i) := (push_η v hf hl).acyc i i (zero_add i)
theorem bij_s' (i : ℤ) : Function.Bijective (puL Λ (gs v f) i) :=
  (sp_sp (K := Qb) (unit_O v hl) (good_O' v hf hl) (isPullback_specialFibre₂ v f)).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _) i i (zero_add i)
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
theorem ptS_fst (z : UnitarySimilitudeShimura.Pts f v.toRes) : ptS v f z ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ v.toRes) = z.1 := pullback.lift_fst _ _ _
theorem ptS_snd (z : UnitarySimilitudeShimura.Pts f v.toRes) : ptS v f z ≫ pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toRes) = 𝟙 _ := pullback.lift_snd _ _ _
def ptO (x : UnitarySimilitudeShimura.Pts f v.toO) : UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.ClosureValuationRing v.P) ⟶ UnitarySimilitudeShimura.bc f v.toO := pullback.lift x.1 (𝟙 _) (by simpa using x.2)
theorem ptO_fst (z : UnitarySimilitudeShimura.Pts f v.toO) : ptO v z ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = z.1 := pullback.lift_fst _ _ _
theorem ptO_snd (z : UnitarySimilitudeShimura.Pts f v.toO) : ptO v z ≫ pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = 𝟙 _ := pullback.lift_snd _ _ _
def reductionPoint (x : UnitarySimilitudeShimura.Pts f v.toO) : UnitarySimilitudeShimura.Pts f v.toRes :=
  ⟨UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ x.1, by rw [Category.assoc, x.2, spm_toRes_eq_residue_comp_toO]⟩
def genericFibrePoint (x : UnitarySimilitudeShimura.Pts f v.toO) : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) :=
  ⟨UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) ≫ x.1, by rw [Category.assoc, x.2, spm_toQ_eq_comp]⟩
theorem ptS_reductionPoint_comp_gs (x : UnitarySimilitudeShimura.Pts f v.toO) :
    ptS v f (reductionPoint v x) ≫ gs v f = UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ ptO v x := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, gs_comp_pullback_fst, ptS_fst, ptO_fst]; rfl
  · rw [Category.assoc, Category.assoc, gs_comp_pullback_snd, ← Category.assoc, ptS_snd, ptO_snd, Category.id_comp, Category.comp_id]
theorem ptS_map {C : SmallScheme₂} {g : C ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : C ⟶ X) (h : c ≫ f = g) (y : UnitarySimilitudeShimura.Pts g v.toRes) :
    ptS v g y ≫ UnitarySimilitudeShimura.bcMap v.toRes c h = ptS v f (y.map c h) := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, ← Category.assoc, ptS_fst, ptS_fst]; rfl
  · rw [Category.assoc, bcMap_snd, ptS_snd, ptS_snd]
theorem ptO_map {C : SmallScheme₂} {g : C ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : C ⟶ X) (h : c ≫ f = g) (y : UnitarySimilitudeShimura.Pts g v.toO) :
    ptO v y ≫ UnitarySimilitudeShimura.bcMap v.toO c h = ptO v (y.map c h) := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, ← Category.assoc, ptO_fst, ptO_fst]; rfl
  · rw [Category.assoc, bcMap_snd, ptO_snd, ptO_snd]
theorem exists_ptO_eq_of_section (a : UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.ClosureValuationRing v.P) ⟶ UnitarySimilitudeShimura.bc f v.toO) (h : a ≫ pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = 𝟙 _) :
    ∃ x, ptO v x = a :=
  ⟨⟨a ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp]⟩,
    pullback.hom_ext (ptO_fst v _) ((ptO_snd v _).trans h.symm)⟩
theorem exists_ptS_eq_of_section (a : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc f v.toRes) (h : a ≫ pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ v.toRes) = 𝟙 _) :
    ∃ x, ptS v f x = a :=
  ⟨⟨a ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp]⟩,
    pullback.hom_ext (ptS_fst v _) ((ptS_snd v _).trans h.symm)⟩
theorem ptO_inj {x y : UnitarySimilitudeShimura.Pts f v.toO} (h : ptO v x = ptO v y) : x = y :=
  Subtype.ext (by rw [← ptO_fst, h, ptO_fst])
theorem ptS_inj {x y : UnitarySimilitudeShimura.Pts f v.toRes} (h : ptS v f x = ptS v f y) : x = y :=
  Subtype.ext (by rw [← ptS_fst, h, ptS_fst])
theorem red_map {C : SmallScheme₂} {g : C ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : C ⟶ X) (h : c ≫ f = g) (y : UnitarySimilitudeShimura.Pts g v.toO) :
    (reductionPoint v y).map c h = reductionPoint v (y.map c h) := Subtype.ext (Category.assoc _ _ _)
theorem gen_map {C : SmallScheme₂} {g : C ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)} (c : C ⟶ X) (h : c ≫ f = g) (y : UnitarySimilitudeShimura.Pts g v.toO) :
    (genericFibrePoint v y).map c h = genericFibrePoint v (y.map c h) := Subtype.ext (Category.assoc _ _ _)
theorem red_iff (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (z : UnitarySimilitudeShimura.Pts f v.toRes) : v.Red x z ↔ ∃ y, genericFibrePoint v y = x ∧ reductionPoint v y = z :=
  exists_congr fun _ => ⟨fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩,
    fun h => ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩
variable (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (x : UnitarySimilitudeShimura.Pts f v.toO)
theorem card_lift (y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes)
    (hy : y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f (reductionPoint v x)) :
    Nat.card {a : {a : UnitarySimilitudeShimura.Pts c.g v.toO // a.map c.c₂ c.h₂ = x} // ptS v c.g (reductionPoint v a.1) = y} =
      Nat.card {b : UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.ClosureValuationRing v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toO // b ≫ UnitarySimilitudeShimura.bcMap v.toO c.c₂ c.h₂ = ptO v x ∧
        UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)) ≫ b = y ≫ gs v c.g} := by
  obtain ⟨y, rfl⟩ := exists_ptS_eq_of_section v y (by rw [← bcMap_snd v.toRes c.c₂ c.h₂, ← Category.assoc, hy, ptS_snd])
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨ptO v a.1.1, by rw [ptO_map, a.1.2], by rw [← ptS_reductionPoint_comp_gs, a.2]⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (ptO_inj v (congrArg Subtype.val h))), fun ⟨b, h1, h2⟩ => ?_⟩)
  obtain ⟨b, rfl⟩ := exists_ptO_eq_of_section v b (by rw [← bcMap_snd v.toO c.c₂ c.h₂, ← Category.assoc, h1, ptO_snd])
  refine ⟨⟨⟨b, ptO_inj v (by rw [← ptO_map, h1])⟩, ?_⟩, rfl⟩
  have := congrArg (· ≫ pullback.fst c.g (UnitarySimilitudeShimura.spectrumMap₂ v.toO)) h2
  simp only [Category.assoc, gs_comp_pullback_fst, ptO_fst, ptS_fst] at this
  exact congrArg _ (Subtype.ext this)
variable [hT : Trait (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb]
include hT
theorem toQ_inj : Function.Injective (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P) :=
  have := hT.fr
  IsFractionRing.injective (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb
omit c x in
theorem gen_inj [IsSeparated f] {a b : UnitarySimilitudeShimura.Pts f v.toO} (h : genericFibrePoint v a = genericFibrePoint v b) : a = b :=
  Subtype.ext (ext_frac _ (toQ_inj v) f (a.2.trans b.2.symm) (congrArg Subtype.val h))
theorem gen_inj' {a b : {a : UnitarySimilitudeShimura.Pts c.g v.toO // a.map c.c₂ c.h₂ = x}} (h : genericFibrePoint v a.1 = genericFibrePoint v b.1) : a = b :=
  have := c.fin
  Subtype.ext (Subtype.ext (ext_frac _ (toQ_inj v) c.c₂ (congrArg Subtype.val (a.2.trans b.2.symm))
    (congrArg Subtype.val h)))
theorem fin_lift : Finite {a : UnitarySimilitudeShimura.Pts c.g v.toO // a.map c.c₂ c.h₂ = x} := by
  have := c.fin
  have := fin_pts c.c₂ (genericFibrePoint v x).1
  refine Finite.of_injective (β := {y : Sp Qb ⟶ c.C // y ≫ c.c₂ = (genericFibrePoint v x).1})
    (fun a => ⟨(genericFibrePoint v a.1).1, congrArg Subtype.val ((gen_map v c.c₂ c.h₂ a.1).trans (congrArg _ a.2))⟩)
    fun a b h => by
      have h' := congrArg Subtype.val h
      exact gen_inj' v c x (Subtype.ext h')
theorem cnt_eq [IsSeparated f] (Tp : UnitarySimilitudeShimura.Pts f v.toRes → Prop) : c.cnt v (genericFibrePoint v x) Tp =
    Nat.card {a : {a : UnitarySimilitudeShimura.Pts c.g v.toO // a.map c.c₂ c.h₂ = x} // ptS v c.g (reductionPoint v a.1) ∈
      {y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes | y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f (reductionPoint v x) ∧
        ∃ z' : UnitarySimilitudeShimura.Pts f v.toRes, z'.1 = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ ∧ Tp z'}} := by
  have key : ∀ a : UnitarySimilitudeShimura.Pts c.g v.toO, ptS v c.g (reductionPoint v a) ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ =
      (reductionPoint v (a.map c.c₁ c.h₁)).1 := fun a => by rw [← Category.assoc, ptS_map, ptS_fst, red_map]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨genericFibrePoint v a.1.1, by rw [gen_map, a.1.2], ?_⟩)
    ⟨fun a b h => Subtype.ext (gen_inj' v c x (congrArg Subtype.val h)), fun ⟨y, h1, z', h2, h3⟩ => ?_⟩)
  · obtain ⟨-, z', h1, h2⟩ := a.2
    exact ⟨z', (red_iff v _ _).2 ⟨a.1.1.map c.c₁ c.h₁, (gen_map v _ _ _).symm, Subtype.ext (h1.trans (key _)).symm⟩, h2⟩
  · have := c.fin
    have := hT.fr
    have := hT.icl
    obtain ⟨a, a1, a2⟩ := exists_ext (O := UnitarySimilitudeShimura.ClosureValuationRing v.P) (K := Qb) c.c₂ x.1 y.1 (congrArg Subtype.val h1)
    let a' : UnitarySimilitudeShimura.Pts c.g v.toO := ⟨a, by rw [← c.h₂, ← Category.assoc, a1]; exact x.2⟩
    have e1 : a'.map c.c₂ c.h₂ = x := Subtype.ext a1
    have e2 : genericFibrePoint v a' = y := Subtype.ext a2
    obtain ⟨u, u1, u2⟩ := (red_iff v _ _).1 h2
    have e3 : u = a'.map c.c₁ c.h₁ := gen_inj v (by rw [u1, ← gen_map, e2])
    exact ⟨⟨⟨a', e1⟩, by rw [ptS_map, red_map, e1], z', by rw [key, ← e3, u2], h3⟩, Subtype.ext e2⟩
end Van
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Frob
open Van
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
theorem ptS_fst (z : UnitarySimilitudeShimura.Pts f v.toRes) : ptS v f z ≫ pullback.fst _ _ = z.1 := pullback.lift_fst _ _ _
theorem ptS_snd (z : UnitarySimilitudeShimura.Pts f v.toRes) : ptS v f z ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
theorem ptS_inj : Function.Injective (ptS v f) := fun z z' h =>
  Subtype.ext (by rw [← ptS_fst v z, h, ptS_fst])
theorem exists_ptS (x : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc f v.toRes) (hx : x ≫ pullback.snd _ _ = 𝟙 _) :
    ∃ z, x = ptS v f z := by
  refine ⟨⟨x ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.id_comp]⟩,
    pullback.hom_ext ?_ ?_⟩
  · exact (pullback.lift_fst _ _ _).symm
  · exact hx.trans (ptS_snd v _).symm
theorem fix_iff (c : UnitarySimilitudeShimura.IntegralCorrespondence f) {σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P} {p : ℕ} [hP : Fact p.Prime] (hp : (p : UnitarySimilitudeShimura.primeResidueField v.P) = 0)
    {e r : ℕ} (hq : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ e) (h : σ.comp v.toRes = v.toRes) (h' : ∀ a, σ a ^ p ^ e = a)
    (z : UnitarySimilitudeShimura.Pts f v.toRes) (y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes) :
    (y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f z ∧
      ∃ z' : UnitarySimilitudeShimura.Pts f v.toRes, z'.1 = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ ∧ v.Fr r z' z) ↔
    ((y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ ≫ fs v f = 𝟙 _ ∧
      y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ geometricFrobenius f v.toRes σ p hp e = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) ∧
      y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f z) := by
  rw [and_comm (b := y ≫ _ = ptS v f z)]
  refine and_congr_right fun hz => ?_
  have h2 : y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ ≫ pullback.snd _ _ = 𝟙 _ := by rw [← Category.assoc, hz, ptS_snd]
  have h1 : (y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁) ≫ pullback.snd _ _ = 𝟙 _ := by
    rw [bcMap_snd] at h2
    rw [Category.assoc, bcMap_snd, h2]
  have h3 := gFr_fst f v.toRes p hp e h (y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁)
  have h4 := gFr_snd f v.toRes p hp e h h'
  constructor
  · rintro ⟨z', hz', τ, hτ, hF⟩
    obtain rfl : τ = powCharRingHom _ p e hP.out hp := RingHom.ext fun a => by rw [hτ, hq]; rfl
    refine ⟨h2, pullback.hom_ext ?_ ?_⟩
    · rw [hz, ptS_fst, hF, hz', ← Category.assoc y, Category.assoc, h3, Category.assoc]
    · rw [hz, ptS_snd, ← Category.assoc y, Category.assoc, h4, h1]
  · rintro ⟨-, hF⟩
    obtain ⟨z', hz'⟩ := exists_ptS v _ h1
    refine ⟨z', by rw [← ptS_fst v z', ← hz', Category.assoc], powCharRingHom _ p e hP.out hp,
      fun a => by rw [hq]; rfl, ?_⟩
    rw [← ptS_fst v z', ← hz', ← h3, ← ptS_fst v z, ← hz, ← hF]
    simp only [Category.assoc]
theorem l_ne {l : ℕ} (hl : (l : Zb) ∉ v.P) : (l : UnitarySimilitudeShimura.primeResidueField v.P) ≠ 0 := fun h => hl (by
  rw [← map_natCast (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P)), IsLocalRing.residue_eq_zero_iff,
    ← map_natCast (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P))] at h
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.ClosureValuationRing v.P) v.P _).1 h)
end Frob
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
section abs
variable {Λ : Type} [CommRing Λ] {XO Xη Xs CO Cη Cs : SmallScheme₂} {cO : CO ⟶ XO} {cη : Cη ⟶ Xη} {cs : Cs ⟶ Xs}
  {gη : Xη ⟶ XO} {gη' : Cη ⟶ CO} {gs : Xs ⟶ XO} {gs' : Cs ⟶ CO} {P : D Λ Xη} {φ : DerivedArrowOver cη 0 (done Λ Cη) P}
  {τ : DerivedArrowOver (𝟙 Xη) 0 (done Λ Xη) P} [IsFinite cO]
theorem nonempty_specializationTraceData (s₁ : IsPullback gη' cη cO gη) (s₂ : IsPullback gs' cs cO gs)
    (hg : (DerivedArrowOver.u gη : DerivedArrowOver gη 0 (done Λ Xη) _).IsPush) (hφ : φ.IsPush) : Nonempty (TraceExtensionData cO cs gη gη' gs gs' φ τ) := by
  obtain ⟨PO, φO, τO, χη, pO, bη, wη⟩ := exists_up s₁ hg hφ τ
  obtain ⟨Ps, φs, τs, χs, ps, bs, ws⟩ := exists_down s₂ pO τO
  exact ⟨⟨PO, φO, pO, τO, Ps, φs, ps, τs, χη, bη, wη, χs, bs, ws⟩⟩
theorem puL_trL_comp_puL_baseChange {X X' C C' : SmallScheme₂} {c γ : C ⟶ X} [IsFinite c] {c' γ' : C' ⟶ X'} {g : X' ⟶ X} {g' : C' ⟶ C} {P : D Λ X}
    {P' : D Λ X'} {φ : DerivedArrowOver c 0 (done Λ C) P} {φ' : DerivedArrowOver c' 0 (done Λ C') P'} (hφ : φ.IsPush) (hφ' : φ'.IsPush)
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'} {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ (DerivedArrowOver.u g') χ)
    (hτ : TrEq τ' χ τ) (h : g' ≫ γ = γ' ≫ g) (i : ℤ) (y : EtaleHypercohomology (done Λ X) i) :
    puL Λ g i ((trL hφ τ i ∘ₗ puL Λ γ i) y) = (trL hφ' τ' i ∘ₗ puL Λ γ' i) (puL Λ g i y) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trL_baseChange hφ hφ' hb hτ, ← puL_comp, ← puL_comp, h]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {fO : XO ⟶ Sp O} [Smooth fO]
  {fη : Xη ⟶ Sp K} {fs : Xs ⟶ Sp (IsLocalRing.ResidueField O)}
omit [IsFinite cO] in
include hO in
theorem lift_pt (sqs : IsPullback gs fs fO (specMapOfRingHom₂ (IsLocalRing.residue O))) (x : Sp (IsLocalRing.ResidueField O) ⟶ Xs)
    (hx : x ≫ fs = 𝟙 _) : ∃ xO : Sp O ⟶ XO, xO ≫ fO = 𝟙 _ ∧ x ≫ gs = specMapOfRingHom₂ (IsLocalRing.residue O) ≫ xO := by
  obtain ⟨s, h1, h2⟩ := Smooth.exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing fO (x ≫ gs)
    (by rw [Category.assoc, sqs.w, ← Category.assoc, hx]; exact Category.id_comp _)
  exact ⟨s, h1, h2.symm⟩
theorem wt_abs [IsFinite cs] [Etale cη] (sqη : IsPullback gη fη fO (specMapOfRingHom₂ (algebraMap O K)))
    (sqs : IsPullback gs fs fO (specMapOfRingHom₂ (IsLocalRing.residue O))) (p : TraceExtensionData cO cs gη gη' gs gs' φ τ) (htr : IsTr φ τ) :
    ∃ m : (Sp (IsLocalRing.ResidueField O) ⟶ Cs) → Λ, (∀ x, x ≫ fs = 𝟙 _ → IsWt p.φs p.τs x m) ∧
      ∀ (xO : Sp O ⟶ XO) (x : Sp (IsLocalRing.ResidueField O) ⟶ Xs), xO ≫ fO = 𝟙 _ → x ≫ fs = 𝟙 _ →
        x ≫ gs = specMapOfRingHom₂ (IsLocalRing.residue O) ≫ xO → ∀ y, y ≫ cs = x →
        m y = Nat.card {b : Sp O ⟶ CO // b ≫ cO = xO ∧ specMapOfRingHom₂ (IsLocalRing.residue O) ≫ b = y ≫ gs'} := by
  classical
  have := hO.cl'
  have key : ∀ (xO : Sp O ⟶ XO) (x : Sp (IsLocalRing.ResidueField O) ⟶ Xs), xO ≫ fO = 𝟙 _ →
      x ≫ gs = specMapOfRingHom₂ (IsLocalRing.residue O) ≫ xO → IsWt p.φs p.τs x fun y =>
        (Nat.card {b : Sp O ⟶ CO // b ≫ cO = xO ∧ specMapOfRingHom₂ (IsLocalRing.residue O) ≫ b = y ≫ gs'} : Λ) := by
    intro xO x h1 h2
    have := wt_lift sqη p.pO p.bη p.wη htr xO h1
    rw [← h2] at this
    have h3 := (IsWt.bc p.bs p.ws x _).1 this
    exact h3
  choose L L1 L2 using lift_pt (K := K) sqs
  have hm : ∀ x, x ≫ fs = 𝟙 _ → IsWt p.φs p.τs x fun y => if h : (y ≫ cs) ≫ fs = 𝟙 _ then
      (Nat.card {b : Sp O ⟶ CO // b ≫ cO = L (y ≫ cs) h ∧ specMapOfRingHom₂ (IsLocalRing.residue O) ≫ b = y ≫ gs'} : Λ) else 0 := by
    intro x hx
    refine wt_congr (key _ x (L1 x hx) (L2 x hx)) fun z hz => ?_
    subst hz
    simp only [dif_pos hx]
  exact ⟨_, hm, fun xO x h1 hx h2 y hy => IsWt.unique p.ps (hm x hx) (key xO x h1 h2) y hy⟩
end abs
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
theorem fin_O' (c : UnitarySimilitudeShimura.IntegralCorrespondence f) : IsFinite (UnitarySimilitudeShimura.bcMap v.toO c.c₂ c.h₂) := have := c.fin; bcMap_fin _ _ _
theorem fin_s' (c : UnitarySimilitudeShimura.IntegralCorrespondence f) : IsFinite (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) := have := c.fin; bcMap_fin _ _ _
variable {Λ : Type} [CommRing Λ]
theorem op_η' {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T) (i : ℤ) (y : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f v.toO)) i) :
    puL Λ (gη v f) i (p.opO i y) = T.op i (puL Λ (gη v f) i y) :=
  have := fin_O' v c
  puL_trL_comp_puL_baseChange p.pO T.push p.bη p.wη (gη_sq v c.c₁ c.h₁).w i y
theorem op_s' {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T) (i : ℤ) (y : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f v.toO)) i) :
    puL Λ (gs v f) i (p.opO i y) = p.ops i (puL Λ (gs v f) i y) :=
  have := fin_O' v c
  puL_trL_comp_puL_baseChange p.pO p.ps p.bs p.ws (isPullback_gs_bcMap v c.c₁ c.h₁).w i y
variable {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) [hT : Trait (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb]
include hf hT
theorem exists_pkg' {l : ℕ} (hl : (l : Zb) ∉ v.P) {n : ℕ} [Coef Λ l n] (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (T : FiniteEtaleTraceDatum Λ c) :
    Nonempty (Pkg v Λ c T) :=
  have := fin_O' v c
  nonempty_specializationTraceData (gη_sq v c.c₂ c.h₂) (isPullback_gs_bcMap v c.c₂ c.h₂) (push_η v hf hl) T.push
omit hT in
theorem smooth_O : Smooth (integralModelStructureMap v f) :=
  have : SmoothOfRelativeDimension d (integralModelStructureMap v f) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := d)).of_isPullback
      (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ v.toO)) hf.1
  SmoothOfRelativeDimension.smooth d _
theorem exists_red (z : UnitarySimilitudeShimura.Pts f v.toRes) : ∃ x, v.Red x z := by
  have := smooth_O v hf
  obtain ⟨a, h1, h2⟩ := lift_pt (K := Qb) (isPullback_specialFibre₂ v f) (ptS v f z) (ptS_snd v z)
  obtain ⟨a, rfl⟩ := exists_ptO_eq_of_section v a h1
  refine ⟨genericFibrePoint v a, (red_iff v _ _).2 ⟨a, rfl, ?_⟩⟩
  have h3 := congrArg (· ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ v.toO)) (h2.trans (ptS_reductionPoint_comp_gs v a).symm)
  simp only [Category.assoc, gs_comp_pullback_fst, ptS_fst] at h3
  exact Subtype.ext h3.symm
theorem cnt_pos' (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (z : UnitarySimilitudeShimura.Pts f v.toRes) (hx : v.Red x z)
    (Tp : UnitarySimilitudeShimura.Pts f v.toRes → Prop) (h : c.cnt v x Tp ≠ 0) : ∃ y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes,
    y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f z ∧
      ∃ z' : UnitarySimilitudeShimura.Pts f v.toRes, z'.1 = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ ∧ Tp z' := by
  have := IsProj.isProper (f := f) hf.2
  obtain ⟨a, rfl, rfl⟩ := (red_iff v _ _).1 hx
  rw [cnt_eq] at h
  obtain ⟨⟨b, hb⟩⟩ := (Nat.card_ne_zero.1 h).1
  exact ⟨_, hb⟩
theorem wt' {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T) : ∃ m : (Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes) → Λ,
    (∀ x : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc f v.toRes, x ≫ fs v f = 𝟙 _ → IsWt p.φs p.τs x m) ∧
    ∀ (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (z : UnitarySimilitudeShimura.Pts f v.toRes), v.Red x z → ∀ Tp : UnitarySimilitudeShimura.Pts f v.toRes → Prop,
      ((c.cnt v x Tp : ℕ) : Λ) = ∑ᶠ y ∈ {y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes |
        y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f z ∧
        ∃ z' : UnitarySimilitudeShimura.Pts f v.toRes, z'.1 = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ ∧ Tp z'}, m y := by
  have := IsProj.isProper (f := f) hf.2
  have := smooth_O v hf
  have := fin_O' v c
  have := fin_s' v c
  have := c.fe.2
  obtain ⟨m, h1, h2⟩ := wt_abs (sqη' v f) (isPullback_specialFibre₂ v f) p T.tr
  refine ⟨m, h1, fun x z hx Tp => ?_⟩
  obtain ⟨a, rfl, rfl⟩ := (red_iff v _ _).1 hx
  have := fin_lift v c a
  rw [cnt_eq, card_fib]
  refine finsum_mem_congr rfl fun y hy => ?_
  rw [card_lift v c a y hy.1]
  exact (h2 (ptO v a) _ (ptO_snd v a) (ptS_snd v _) (ptS_reductionPoint_comp_gs v a) y hy.1).symm
end Van
end EtaleCohomologyTheory
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
noncomputable section
namespace EtaleCohomologyTheory
namespace Van
theorem trait_OP (P : Ideal Zb) [P.IsMaximal] : Trait (UnitarySimilitudeShimura.ClosureValuationRing P) Qb :=
  trait_OP' P
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w))
theorem sqη : IsPullback (gη v f) (fg f) (integralModelStructureMap v f) (specMapOfRingHom₂ (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing v.P) Qb)) :=
  sqη' v f
theorem sqs : IsPullback (gs v f) (fs v f) (integralModelStructureMap v f) (specMapOfRingHom₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing v.P))) :=
  isPullback_specialFibre₂ v f
variable {f}
theorem sqηC (c : UnitarySimilitudeShimura.IntegralCorrespondence f) :
    IsPullback (gη v c.g) (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (UnitarySimilitudeShimura.bcMap v.toO c.c₂ c.h₂) (gη v f) :=
  gη_sq v c.c₂ c.h₂
theorem isPullback_specialFibre_corr (c : UnitarySimilitudeShimura.IntegralCorrespondence f) :
    IsPullback (gs v c.g) (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) (UnitarySimilitudeShimura.bcMap v.toO c.c₂ c.h₂) (gs v f) :=
  isPullback_gs_bcMap v c.c₂ c.h₂
theorem gη_c₁ (c : UnitarySimilitudeShimura.IntegralCorrespondence f) :
    gη v c.g ≫ UnitarySimilitudeShimura.bcMap v.toO c.c₁ c.h₁ = UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₁ c.h₁ ≫ gη v f :=
  (gη_sq v c.c₁ c.h₁).w
theorem gs_comp_bcMap_c1 (c : UnitarySimilitudeShimura.IntegralCorrespondence f) :
    gs v c.g ≫ UnitarySimilitudeShimura.bcMap v.toO c.c₁ c.h₁ = UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ gs v f :=
  (isPullback_gs_bcMap v c.c₁ c.h₁).w
instance fin_O (c : UnitarySimilitudeShimura.IntegralCorrespondence f) : IsFinite (UnitarySimilitudeShimura.bcMap v.toO c.c₂ c.h₂) :=
  fin_O' v c
instance fin_s (c : UnitarySimilitudeShimura.IntegralCorrespondence f) : IsFinite (UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂) :=
  fin_s' v c
variable {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) {l : ℕ} [Fact l.Prime] (hl : (l : Zb) ∉ v.P) {Λ : Type} [CommRing Λ] {n : ℕ}
  [hΛ : Coef Λ l n]
include hf hl hΛ
theorem good_O : Good Λ d (integralModelStructureMap v f) :=
  good_O' v hf hl
theorem good_s : Good Λ d (fs v f) :=
  good_s' v hf hl
theorem good_g : Good Λ d (fg f) :=
  good_g' v hf hl
theorem bij_η (i : ℤ) : Function.Bijective (puL Λ (gη v f) i) :=
  have := trait_OP' v.P; bij_η' v hf hl i
theorem bij_s (i : ℤ) : Function.Bijective (puL Λ (gs v f) i) :=
  have := trait_OP' v.P; bij_s' v hf hl i
theorem exists_pkg (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (T : FiniteEtaleTraceDatum Λ c) : Nonempty (Pkg v Λ c T) :=
  have := trait_OP' v.P; exists_pkg' v hf hl c T
omit hf hl hΛ in
theorem Pkg.op_η {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T) (i : ℤ) (y : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f v.toO)) i) :
    puL Λ (gη v f) i (p.opO i y) = T.op i (puL Λ (gη v f) i y) :=
  op_η' v p i y
omit hf hl hΛ in
theorem Pkg.op_s {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T) (i : ℤ) (y : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f v.toO)) i) :
    puL Λ (gs v f) i (p.opO i y) = p.ops i (puL Λ (gs v f) i y) :=
  op_s' v p i y
theorem Pkg.wt {c : UnitarySimilitudeShimura.IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (p : Pkg v Λ c T) : ∃ m : (Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes) → Λ,
    (∀ x : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc f v.toRes, x ≫ fs v f = 𝟙 _ → IsWt p.φs p.τs x m) ∧
    ∀ (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (z : UnitarySimilitudeShimura.Pts f v.toRes), v.Red x z → ∀ Tp : UnitarySimilitudeShimura.Pts f v.toRes → Prop,
      ((c.cnt v x Tp : ℕ) : Λ) = ∑ᶠ y ∈ {y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes | y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f z ∧
        ∃ z' : UnitarySimilitudeShimura.Pts f v.toRes, z'.1 = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ ∧ Tp z'}, m y :=
  have := trait_OP' v.P; wt' v hf p
omit hf hl hΛ in
theorem gal_sq (g : G) (hg : g ∈ Dec v.P ⊓ Gal k) : ∃ (σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P) (ĝ : UnitarySimilitudeShimura.bc f v.toO ⟶ UnitarySimilitudeShimura.bc f v.toO),
    σ.comp v.toRes = v.toRes ∧ (∀ x : Zb, σ (IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) x)) =
      IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) (g • x))) ∧
    UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb) ≫ gη v f = gη v f ≫ ĝ ∧
    UnitarySimilitudeShimura.galMap f v.toRes σ ≫ gs v f = gs v f ≫ ĝ :=
  gal_sq' v g hg
omit hl hΛ in
theorem cnt_pos (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (x : UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (z : UnitarySimilitudeShimura.Pts f v.toRes) (hx : v.Red x z)
    (Tp : UnitarySimilitudeShimura.Pts f v.toRes → Prop) (h : c.cnt v x Tp ≠ 0) : ∃ y : Sp (UnitarySimilitudeShimura.primeResidueField v.P) ⟶ UnitarySimilitudeShimura.bc c.g v.toRes,
    y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₂ c.h₂ = ptS v f z ∧
      ∃ z' : UnitarySimilitudeShimura.Pts f v.toRes, z'.1 = y ≫ UnitarySimilitudeShimura.bcMap v.toRes c.c₁ c.h₁ ≫ pullback.fst _ _ ∧ Tp z' :=
  have := trait_OP' v.P; cnt_pos' v hf c x z hx Tp h
end Van
theorem Van.res_surj (P : Ideal Zb) [P.IsMaximal] :
    Function.Surjective fun x : Zb => IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) x) :=
  Van.res_surj' P
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
open UnitarySimilitudeShimura Frob
theorem Frob.op_gal {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {v : UnitarySimilitudeShimura.Over k w} {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (LocalizedIntegers w)}
    {Λ : Type} [CommRing Λ] {c : IntegralCorrespondence f} {T : FiniteEtaleTraceDatum Λ c} (P : Van.Pkg v Λ c T)
    {a : bc f (LocalizedIntegers.toQ w) ⟶ bc f (LocalizedIntegers.toQ w)} {b : bc f v.toO ⟶ bc f v.toO} {a' F : bc f v.toRes ⟶ bc f v.toRes}
    (h₁ : a ≫ Van.gη v f = Van.gη v f ≫ b) (h₂ : a' ≫ Van.gs v f = Van.gs v f ≫ b)
    (hF : ∀ i x, puL Λ F i x = puL Λ a' i x) (i : ℤ) (y : EtaleHypercohomology (done Λ (bc f v.toO)) i) :
    ∃ y', T.op i (puL Λ a i (puL Λ (Van.gη v f) i y)) = puL Λ (Van.gη v f) i y' ∧
      trL P.ps P.τs i (puL Λ (bcMap v.toRes c.c₁ c.h₁ ≫ F) i (puL Λ (Van.gs v f) i y)) = puL Λ (Van.gs v f) i y' := by
  refine ⟨Van.Pkg.opO P i (puL Λ b i y), ?_, ?_⟩
  · rw [Van.Pkg.op_η, ← puL_comp, h₁, puL_comp]
  · rw [Van.Pkg.op_s, puL_comp, hF, ← puL_comp a', h₂, puL_comp]
    rfl
variable (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w)
  {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (LocalizedIntegers w)) (d : ℕ) (hf : SP d f) (hl : (l : Zb) ∉ v.P)
include hf hl
theorem finiteLevel_lefschetz_aux (c : IntegralCorrespondence f) (s : Pts f v.toRes → Pts f (LocalizedIntegers.toQ w)) (φ : G) (hφ : IsFrob k v.P φ)
    (hs : ∀ z, v.Red (s z) z) : ∀ᶠ r in Filter.atTop,
    {z | c.cnt v (s z) (fun z' => v.Fr r z' z) ≠ 0}.Finite ∧
    ∀ (Λ : Type) [CommRing Λ] (n : ℕ) [Coef Λ l n] (T : FiniteEtaleTraceDatum Λ c)
      (t : EtaleHypercohomology (done Λ (bc f (LocalizedIntegers.toQ w))) (2 * d) →ₗ[Λ] Λ) (_ : Perfect t) (ι : ℕ → Type) [∀ i, Fintype (ι i)]
      (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ (bc f (LocalizedIntegers.toQ w))) i)
      (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ (bc f (LocalizedIntegers.toQ w))) (2 * d - i)) (σ : Λ),
      (∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done Λ (bc f (LocalizedIntegers.toQ w))) i, σ • x ∈ Submodule.span Λ (Set.range (a i))) →
      (∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 _) _) = if j = j' then σ else 0) →
      σ ^ (4 * d + 4) * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ∑ j, t ((b i j).comp
          (T.op i (puL Λ (galMap f (LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)) i (a i j))) (𝟙 _) _) =
        σ ^ (4 * d + 4) * (σ * ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : Λ)) := by
  obtain ⟨p, e, hP, hp, hq, he⟩ := frob_data' v
  have : Fact p.Prime := ⟨hP⟩
  have : IsAlgClosed (primeResidueField v.P) := (Van.trait_OP v.P).cl'
  have : IsProper f := EtaleCohomologyTheory.IsProj.isProper hf.2
  have : IsProper (Van.fs v f) := inferInstanceAs (IsProper (pullback.snd _ _))
  have : CompactSpace (bc f v.toRes) := QuasiCompact.compactSpace_of_compactSpace (Van.fs v f)
  obtain ⟨N, hN⟩ := exists_pow_le_map (bcMap v.toRes c.c₂ c.h₂)
  refine Filter.eventually_atTop.2 ⟨N, fun r hr => ?_⟩
  have hlt : N < p ^ (e * r) :=
    (Nat.lt_pow_self hP.one_lt).trans_le (Nat.pow_le_pow_right hP.pos (hr.trans (Nat.le_mul_of_pos_left r he)))
  have hqr : Nat.card (𝓞 k ⧸ w.asIdeal) ^ r = p ^ (e * r) := by rw [hq, pow_mul]
  obtain ⟨σ, g, h0, h1, h2, h3⟩ := Van.gal_sq v (f := f) _ (frob_dec' v φ hφ r)
  have h4 : ∀ a, σ a ^ p ^ (e * r) = a := fun a => hqr ▸ frob_inv' v φ hφ r σ h1 a
  have hc : ∀ z, Contr (bcMap v.toRes c.c₁ c.h₁ ≫ geometricFrobenius f v.toRes σ p hp (e * r)) (bcMap v.toRes c.c₂ c.h₂) z :=
    contr_of _ _ _ p _ _ N hN hlt
  have hγ : (bcMap v.toRes c.c₁ c.h₁ ≫ geometricFrobenius f v.toRes σ p hp (e * r)) ≫ Van.fs v f =
      bcMap v.toRes c.c₂ c.h₂ ≫ Van.fs v f := by
    rw [Van.fs, Category.assoc, gFr_snd f _ p hp _ h0 h4, bcMap_snd, bcMap_snd]
  have hfin := fix_finite hγ fun z _ _ => hc _
  have key := fix_iff v c hp hqr h0 h4
  refine ⟨((hfin.image (· ≫ bcMap v.toRes c.c₂ c.h₂)).preimage (ptS_inj v).injOn).subset fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Van.cnt_pos v hf c _ z (hs z) _ hz
    exact ⟨y, ((key z y).1 hy).1, hy.1⟩
  intro Λ _ n _ T t ht ι _ a b u gen dual
  obtain ⟨P⟩ := Van.exists_pkg v hf hl c T
  obtain ⟨m, hm, hm'⟩ := Van.Pkg.wt v hf hl P
  refine (lefschetz_trace_of_dual_families (Van.bij_η v hf hl) (Van.bij_s v hf hl) (l_ne v hl) (Van.good_s v hf hl) ht hγ P.ps P.τs m hm hc
    (fun i x => T.op i (puL Λ (galMap f (LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)) i x))
    (op_gal P h2 h3 (puL_geometricFrobenius f _ p hp _)) ι a b u gen dual).trans ?_
  rw [finsum_fib hfin (· ≫ bcMap v.toRes c.c₂ c.h₂) (ptS_inj v)
    fun y hy => exists_ptS v _ ((Category.assoc _ _ _).trans hy.1)]
  refine congrArg (fun x => u ^ (4 * d + 4) * (u * x)) (finsum_congr fun z => ?_)
  rw [hm' _ z (hs z)]
  exact congrArg (fun S : Set _ => ∑ᶠ y ∈ S, m y) (Set.ext fun y => (key z y).symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EtaleCohomologyTheory
open UnitarySimilitudeShimura
theorem Van.galMap_id {R A : Type} [CommRing R] [CommRing A] {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp R) (φ : R →+* A) :
    galMap f φ (RingHom.id A) = 𝟙 _ := by
  rw [galMap, dif_pos (RingHom.id_comp φ)]
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (pullback.lift_snd _ _ _).trans ?_
    have e : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id A) = 𝟙 _ := Spec.map_id _
    rw [Category.id_comp, e, Category.comp_id]
theorem Van.sum_zero {Λ A B C I : Type*} [CommRing Λ] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module Λ A]
    [Module Λ B] [Module Λ C] [Fintype I] (u : A →ₗ[Λ] B) (s : A →ₗ[Λ] C) (hu : Function.Surjective u)
    (hs : Function.Injective s) (a : I → Module.End Λ A) (b : I → Module.End Λ B) (c : I → Module.End Λ C)
    (h₁ : ∀ i y, u (a i y) = b i (u y)) (h₂ : ∀ i y, s (a i y) = c i (s y)) (r : I → ℤ)
    (h : ∀ y, ∑ i, (r i : Λ) • c i y = 0) : ∑ i, r i • b i = 0 := by
  ext y
  obtain ⟨y, rfl⟩ := hu y
  have : ∑ i, (r i : Λ) • a i y = 0 := hs (by rw [map_sum, map_zero, ← h (s y)]; simp only [map_smul, h₂])
  have := congrArg u this
  rw [map_sum, map_zero] at this
  simpa only [map_smul, h₁, Int.cast_smul_eq_zsmul, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply] using this
variable (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w)
  {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ UnitarySimilitudeShimura.Sp (LocalizedIntegers w)) (d : ℕ) (hf : SP d f) (hl : (l : Zb) ∉ v.P)
include hf hl
theorem levUnr' (Λ : Type) [CommRing Λ] (n : ℕ) [Coef Λ l n] (g : G) (hg : g ∈ Ine v.P ⊓ Gal k) (i : ℤ)
    (y : EtaleHypercohomology (done Λ (bc f (LocalizedIntegers.toQ w))) i) : puL Λ (galMap f (LocalizedIntegers.toQ w) (g : Qb →+* Qb)) i y = y := by
  have := Van.trait_OP' v.P
  obtain ⟨σ, a, -, h1, h2, h3⟩ := Van.gal_sq' v (f := f) g ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩
  have e : σ = RingHom.id _ := RingHom.ext fun t => by
    obtain ⟨x, rfl⟩ := Van.res_surj' v.P t
    refine (h1 x).trans ?_
    rw [RingHom.id_apply, ← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.P _).2 (hg.1 x)
  rw [e, Van.galMap_id, Category.id_comp] at h3
  obtain ⟨y, rfl⟩ := (Van.bij_η' v hf hl (Λ := Λ) i).2 y
  have : puL Λ a i y = y := (Van.bij_s' v hf hl i).1 (by rw [← puL_comp, ← h3])
  rw [← puL_comp, h2, puL_comp, this]
theorem finiteLevel_concentration_aux (Λ : Type) [CommRing Λ] (n : ℕ) [Coef Λ l n] (U : X.Opens) (I : Type) [Fintype I] (c : I → IntegralCorrespondence f)
    (r : I → ℤ) (hU : IsAffine (bc (U.ι ≫ f) v.toRes))
    (h : ∀ x z z', v.Red x z → ¬ (⊤ ≤ z.1 ⁻¹ᵁ U) → ∑ a, r a * ((c a).cnt v x (· = z') : ℤ) = 0)
    (T : ∀ a, FiniteEtaleTraceDatum Λ (c a)) (i : ℤ) (hi : i < d) : ∑ a, r a • (T a).op i = 0 := by
  have hT := Van.trait_OP' v.P
  have := hT.cl'
  have p := fun a => (Van.exists_pkg' v hf hl (c a) (T a)).some
  choose m m1 m2 using fun a => Van.wt' v hf (p a)
  have := fun a => Van.fin_s' v (c a)
  have := Van.bcMap_open (f' := f) v.toRes U.ι rfl
  have hγ : ∀ a, bcMap v.toRes (c a).c₁ (c a).h₁ ≫ Van.fs v f = bcMap v.toRes (c a).c₂ (c a).h₂ ≫ Van.fs v f :=
    fun a => (Van.bcMap_snd _ _ _).trans (Van.bcMap_snd _ _ _).symm
  refine Van.sum_zero _ _ (Van.bij_η' v hf hl (Λ := Λ) i).2 (Van.bij_s' v hf hl i).1 (fun a => (p a).opO i) _
    (fun a => (p a).ops i) (fun a => Van.op_η' v (p a) i) (fun a => Van.op_s' v (p a) i) r fun y => ?_
  refine van' (Van.unit_s v hl).ne_zero (Van.good_s' v hf hl) (bcMap (f' := f) v.toRes U.ι rfl) I
    (fun a => bc (c a).g v.toRes) (fun a => bcMap v.toRes (c a).c₂ (c a).h₂) (fun a => bcMap v.toRes (c a).c₁ (c a).h₁)
    hγ (fun a => (p a).Ps) (fun a => (p a).φs) (fun a => (p a).ps) (fun a => (p a).τs) m m1 (fun a => (r a : Λ))
    (fun x x' hx hj => ?_) i hi y
  by_cases hx' : x' ≫ Van.fs v f = 𝟙 _
  · obtain ⟨z, rfl⟩ := Van.exists_ptS_eq_of_section v x hx
    obtain ⟨z', rfl⟩ := Van.exists_ptS_eq_of_section v x' hx'
    obtain ⟨x, hxz⟩ := Van.exists_red v hf z
    have h0 := congrArg (Int.cast : ℤ → Λ) (h x z z' hxz fun hz => hj (by
      obtain ⟨u, hu⟩ : z.1 (IsLocalRing.closedPoint _) ∈ Set.range U.ι := by
        rw [Scheme.Opens.range_ι]; exact hz trivial
      obtain ⟨q, -, hq⟩ := Scheme.exists_preimage_of_isPullback (Van.bcMap_sq (f' := f) v.toRes U.ι rfl) u
        (Van.ptS v f z (IsLocalRing.closedPoint _)) (hu.trans ((congrArg (fun a : UnitarySimilitudeShimura.Sp (primeResidueField v.P) ⟶ X => a (IsLocalRing.closedPoint _))
          (Van.ptS_fst v z)).symm.trans (Scheme.Hom.comp_apply _ _ _)))
      exact ⟨q, hq⟩))
    rw [Int.cast_sum, Int.cast_zero] at h0
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h0
    rw [Int.cast_mul, Int.cast_natCast, m2 a x z hxz]
    congr 1
    refine finsum_mem_congr (Set.ext fun y => and_congr_right fun hy => ⟨fun e => ⟨z', ?_, rfl⟩, ?_⟩) fun _ _ => rfl
    · rw [← Category.assoc, e, Van.ptS_fst]
    · rintro ⟨_, e, rfl⟩
      refine pullback.hom_ext (by rw [Van.ptS_fst, e, Category.assoc]) ?_
      rw [Van.ptS_snd, Category.assoc, Van.bcMap_snd, ← Van.bcMap_snd v.toRes (c a).c₂ (c a).h₂, ← Category.assoc, hy,
        Van.ptS_snd]
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
    rintro z ⟨h1, h2⟩
    exact absurd (by rw [← h2, Category.assoc, hγ, ← Category.assoc, h1, hx]) hx'
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias levUnr := levUnr'
alias finiteLevel_concentration := finiteLevel_concentration_aux
alias finiteLevel_lefschetz := finiteLevel_lefschetz_aux
end EtaleCohomologyTheory
end
