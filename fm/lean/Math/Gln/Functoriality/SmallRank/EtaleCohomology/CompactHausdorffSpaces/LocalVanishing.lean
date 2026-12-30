import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermsStrictlyHenselian
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AffineLimit
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace LocalVanishing
variable {Λ : Type} [CommRing Λ] {A : Type} [CommRing A]

theorem subsingleton_hypercohomology_of_isZero {X : SmallScheme₂} {K : D Λ X} (h : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) :=
  ⟨fun a b => ((shiftFunctor (D Λ X) n).map_isZero h).eq_of_tgt a b⟩

theorem res_cart_act₂ {X T T' : SmallScheme₂} (K : D Λ X) (g : T ⟶ X) (b : T' ⟶ T) (g' : T' ⟶ X) (h : b ≫ g = g')
    (n : ℤ) (c : EtaleHypercohomology K n) : PullbackHypercohomologyAlong.res (K := K) (a := g) ((DerivedArrowOver.cartesianArrow g K).act c n) b g' h = (DerivedArrowOver.cartesianArrow g' K).act c n := by
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act (DerivedArrowOver.tr K b g g' h) (DerivedArrowOver.cartesianArrow g K) c h (zero_add n) (zero_add n) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart]

instance qsAwaySpecDiagram (M : Submonoid A) (a : SubmonoidDvdIndex M) : IsQuasiCompactSeparated ((Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M)).obj a).left :=
  inferInstanceAs (IsQuasiCompactSeparated (Sp (AwayLocalization a)))

instance affLoc (M : Submonoid A) {a b : SubmonoidDvdIndex M} (h : a ⟶ b) :
    IsAffineHom ((Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M)).map h).left :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (awayTransition (leOfHom h)))))


theorem van_loc {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] (M : Submonoid A) (K : D Λ (Sp A)) (hK : Bdd K)
    (n : ℤ) (c : EtaleHypercohomology K n) (h : Subsingleton (PullbackHypercohomologyAlong K (specMapOfRingHom₂ (algebraMap A (Localization M))) n)) :
    ∃ a ∈ M, (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap A (Localization.Away a))) K).act c n = 0 := by
  let F := Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M)
  let cn := Over.liftCone (AwaySpecDiagram M) (AwaySpecStructureMap M) (AwaySpecCone M) (specMapOfRingHom₂ (algebraMap A (Localization M))) (awaySpecCone_comp_structureMap M)
  have hc : IsLimit cn := Over.isLimitLiftCone _ _ _ _ (awaySpecCone_comp_structureMap M) (AwaySpecConeIsLimit M)
  let i₀ : SubmonoidDvdIndex M := SubmonoidDvdIndex.one
  let y₁ : PullbackHypercohomologyAlong K (F.obj i₀).hom n := (DerivedArrowOver.cartesianArrow (F.obj i₀).hom K).act c n
  have h0 : y₁.res (cn.π.app i₀).left cn.pt.hom (Over.w _) = 0 := h.elim _ _
  obtain ⟨j, a, hj⟩ := lim_inj F cn hc K hK n i₀ y₁ h0
  refine ⟨j.v, j.mem, ?_⟩
  rw [res_cart_act₂] at hj
  exact hj

theorem van_germ {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] (e : A →+* ℂ) (he : Function.Surjective e)
    [(RingHom.ker e).IsPrime] [EtaleCohomologyTheory.SH (Localization.AtPrime (RingHom.ker e))] (K : D Λ (Sp A)) (hK : Bdd K)
    (h0 : IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ e)).obj K)) (n : ℤ) :
    Subsingleton (PullbackHypercohomologyAlong K (specMapOfRingHom₂ (algebraMap A (Localization.AtPrime (RingHom.ker e)))) n) := by
  set S := Localization.AtPrime (RingHom.ker e)
  let φ : S →+* ℂ := IsLocalization.lift (M := (RingHom.ker e).primeCompl) (g := e)
    fun y => isUnit_iff_ne_zero.2 y.2
  have hφ : φ.comp (algebraMap A S) = e := IsLocalization.lift_comp _
  have hφs : Function.Surjective φ := fun z => by
    obtain ⟨a, rfl⟩ := he z; exact ⟨algebraMap A S a, by rw [← RingHom.comp_apply, hφ]⟩
  have hk : RingHom.ker φ = IsLocalRing.maximalIdeal S := IsLocalRing.ker_eq_maximalIdeal φ hφs
  let r : IsLocalRing.ResidueField S →+* ℂ := Ideal.Quotient.lift (IsLocalRing.maximalIdeal S) φ
    (fun a ha => by rw [← hk] at ha; exact ha)
  have hr : r.comp (IsLocalRing.residue S) = φ := by
    exact RingHom.ext fun x => rfl
  have hAc := acycMap_sh (Λ := Λ) S r
  rw [hr] at hAc
  obtain ⟨b, hb⟩ := hK
  have hK' : Bdd ((derivedEtalePullback Λ (specMapOfRingHom₂ (algebraMap A S))).obj K) := ⟨b, inferInstance⟩
  have bij := hAc _ hK' n n (zero_add n)
  have hcomp : specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap A S) = specMapOfRingHom₂ e := by
    have : specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap A S) = specMapOfRingHom₂ (φ.comp (algebraMap A S)) := by
      unfold specMapOfRingHom₂; rw [← Spec.map_comp]; rfl
    exact this.trans (congrArg specMapOfRingHom₂ hφ)
  have z : IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ φ)).obj ((derivedEtalePullback Λ (specMapOfRingHom₂ (algebraMap A S))).obj K)) :=
    IsZero.of_iso (hcomp ▸ h0) ((derivedPullbackCompIso Λ (specMapOfRingHom₂ φ) (specMapOfRingHom₂ (algebraMap A S)) _ hcomp).app K)
  have := subsingleton_hypercohomology_of_isZero z n
  exact ⟨fun x y => bij.1 (Subsingleton.elim _ _)⟩
end LocalVanishing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PushforwardVanishing
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}

theorem act_zero {f : X ⟶ Y} {m : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (n k : ℤ) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k h = 0 :=
  map_zero (φ.actLinearMap n k h)

theorem isZero_of_isCartesian_of_isZero_pullback {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {ψ : DerivedArrowOver f 0 K L} (h : ψ.IsCartesianOfDegree)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso (ψ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  have z : IsZero (K⟦(0 : ℤ)⟧) := IsZero.of_iso hL (asIso ψ.hom).symm
  exact IsZero.of_iso z ((shiftFunctorZero (D Λ X) ℤ).app K).symm

theorem isZero_dpb_of_isCartesianOfDegree₂ {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {ψ : DerivedArrowOver f 0 K L} (h : ψ.IsCartesianOfDegree)
    (hK : IsZero K) : IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso (ψ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  exact IsZero.of_iso ((shiftFunctor (D Λ X) (0 : ℤ)).map_isZero hK) (asIso ψ.hom)

theorem isCartesianOfDegree_of_comp_left {f : X ⟶ Y} {K L : D Λ X} {M : D Λ Y} {δ : DerivedArrowOver (𝟙 X) 0 K L} (hδ : δ.IsCartesianOfDegree)
    {ζ : DerivedArrowOver f 0 L M} (h : (δ.comp ζ f 0).IsCartesianOfDegree) : ζ.IsCartesianOfDegree := by
  obtain ⟨d, hd, -, hdδ⟩ := hδ.exists_inv 0 (add_zero 0)
  have e : ζ = d.comp (δ.comp ζ f 0) f 0 := by
    rw [← DerivedArrowOver.comp_assoc d δ ζ (ef := 𝟙 X) (fg := f) (efg := f) (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), hdδ, DerivedArrowOver.id_comp]
  rw [e]; exact DerivedArrowOver.IsCartesianOfDegree.comp hd h _ _

theorem tri_zero {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (x : Y ⟶ X)
    (h₂ : IsZero ((derivedEtalePullback Λ x).obj K₂)) (h₃ : IsZero ((derivedEtalePullback Λ x).obj K₃)) : IsZero ((derivedEtalePullback Λ x).obj K₁) := by
  obtain ⟨T', -⟩ := Tri.exists_pull T x (DerivedArrowOver.cartesianArrow x K₁) (DerivedArrowOver.cartesianArrow x K₂) (DerivedArrowOver.cartesianArrow x K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact T'.isCartesianOfDegree_b_iff.1 (DerivedArrowOver.isCartesianOfDegree_of_isZero3e _ h₃ (IsZero.of_iso h₂ ((derivedPullbackIdIso Λ _).app _)))

theorem hypercohomology_eq_zero_of_isGE (K : D Λ X) (a : ℤ) [K.IsGE a] (m : ℤ) (hm : m < a) (c : EtaleHypercohomology K m) : c = 0 := by
  have : K.IsGE (a - 1 + 1) := by rw [sub_add_cancel]; infer_instance
  exact DerivedArrowOver.HH_eq_zero_of_isGE K (a - 1) m (by omega) c

theorem tri_ge {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (a : ℤ) [K₂.IsGE a] [K₃.IsGE a] : K₁.IsGE a := by
  apply isGE_of_small
  intro x _
  obtain ⟨T', -⟩ := Tri.exists_pull T x.x (DerivedArrowOver.cartesianArrow x.x K₁) (DerivedArrowOver.cartesianArrow x.x K₂) (DerivedArrowOver.cartesianArrow x.x K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [isGE_iff_hypercohomology]
  intro m hm
  refine ⟨fun c d => ?_⟩
  suffices H : ∀ c : EtaleHypercohomology ((derivedEtalePullback Λ x.x).obj K₁) m, c = 0 by rw [H c, H d]
  intro c
  have h0 : T'.a.comp c (𝟙 _) m = 0 := hypercohomology_eq_zero_of_isGE _ a m hm _
  obtain ⟨y, hy⟩ := T'.ex₁ (m - 1) m (by omega) _ c h0
  rw [← hy, hypercohomology_eq_zero_of_isGE _ a (m - 1) (by omega) y, DerivedArrowOver.comp_zero]

theorem zero_push {i : Z ⟶ X} [IsClosedImmersion i] {N : D Λ Z} {P : D Λ X} {φ : DerivedArrowOver i 0 N P}
    (hφ : φ.IsPush) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X)
    (h : ∀ y : Sp Ω ⟶ Z, y ≫ i = x → IsZero ((derivedEtalePullback Λ y).obj N)) : IsZero ((derivedEtalePullback Λ x).obj P) := by
  by_cases hx : x (IsLocalRing.closedPoint Ω) ∈ Set.range i
  · obtain ⟨y, hy⟩ := lift_closed4j x hx
    have hc : ((DerivedArrowOver.cartesianArrow y N).comp φ x 0 hy).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ.isCartesianOfDegree_closed _ _
    exact isZero_dpb_of_isCartesianOfDegree₂ hc (h y hy)
  · exact hφ.vanOn_closed ⟨Ω, x⟩ hx
end PushforwardVanishing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
variable {T : Type} [TopologicalSpace T] {A : Type} [CommRing A] (α : A →+* C(T, ℂ))

def evalComp₂ (t : T) : A →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom.comp α
theorem evalComp_apply (t : T) (a : A) : evalComp₂ α t a = α a t := rfl
instance ker_evalComp_isPrime (t : T) : (RingHom.ker (evalComp₂ α t)).IsPrime := RingHom.ker_isPrime _

namespace ClosedLocusLocalVanishing

def yClosed (B : Set T) : Sp (Localization (nzS α B)) ⟶ Sp A := specMapOfRingHom₂ (algebraMap A (Localization (nzS α B)))

theorem yClosed_closed (B : Set T) (h : Function.Surjective (algebraMap A (Localization (nzS α B)))) :
    IsClosedImmersion (yClosed α B) :=
  IsClosedImmersion.spec_of_surjective _ h

theorem mem_range_yClosed (B : Set T) (x : Sp A) (t : T) (ht : t ∈ B) (hx : ∀ a ∈ (show PrimeSpectrum A from x).asIdeal, α a t = 0) :
    x ∈ Set.range (yClosed α B) := by
  have e := PrimeSpectrum.localization_comap_range (Localization (nzS α B)) (nzS α B)
  have : (show PrimeSpectrum A from x) ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization (nzS α B)))) := by
    rw [e]
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro a ha hxa
    exact ha t ht (hx a hxa)
  exact this

theorem yClosed_factor (B : Set T) (a : A) (ha : a ∈ nzS α B) :
    ∃ g : Sp (Localization (nzS α B)) ⟶ Sp (Localization.Away a),
      g ≫ specMapOfRingHom₂ (algebraMap A (Localization.Away a)) = yClosed α B :=
  ⟨specMapOfRingHom₂ (IsLocalization.Away.lift a (IsLocalization.map_units (Localization (nzS α B)) ⟨a, ha⟩)), by
    unfold yClosed specMapOfRingHom₂; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]⟩

theorem loc_van [CHaus T] {Λ : Type} [CommRing Λ] (t : T) (sur : Function.Surjective (evalComp₂ α t))
    [EtaleCohomologyTheory.SH (Localization.AtPrime (RingHom.ker (evalComp₂ α t)))] (K : D Λ (Sp A)) (hK : Bdd K)
    (h0 : IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ (evalComp₂ α t))).obj K)) (n : ℤ) (c : EtaleHypercohomology K n) :
    ∃ B : Set T, IsClosed B ∧ B ∈ 𝓝 t ∧ (DerivedArrowOver.cartesianArrow (yClosed α B) K).act c n = 0 := by
  obtain ⟨a, ha, hc⟩ := LocalVanishing.van_loc (RingHom.ker (evalComp₂ α t)).primeCompl K hK n c
    (LocalVanishing.van_germ (evalComp₂ α t) sur K hK h0 n)
  have hat : α a t ≠ 0 := fun h => ha h
  obtain ⟨B, hBn, hBc, hBU⟩ := exists_mem_nhds_isClosed_subset
    ((isOpen_ne_fun (α a).continuous continuous_const).mem_nhds hat)
  refine ⟨B, hBc, hBn, ?_⟩
  obtain ⟨g, hg⟩ := yClosed_factor α B a (fun s hs => hBU hs)
  rw [← LocalVanishing.res_cart_act₂ K _ g (yClosed α B) hg, hc]
  exact PushforwardVanishing.act_zero _ _ _ _
end ClosedLocusLocalVanishing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] {A : Type} [CommRing A] (α : A →+* C(T, ℂ))

def ZeroAtAllPoints (K : D Λ (Sp A)) : Prop := ∀ t : T, IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ (evalComp₂ α t))).obj K)

namespace PointwiseZeroPushforward
open ClosedLocusLocalVanishing
variable {X Z W : SmallScheme₂}

theorem isZero_pullback_pullback_of_isZero_comp (y : W ⟶ Z) (i : Z ⟶ X) (M : D Λ X) (h : IsZero ((derivedEtalePullback Λ (y ≫ i)).obj M)) :
    IsZero ((derivedEtalePullback Λ y).obj ((derivedEtalePullback Λ i).obj M)) :=
  PushforwardVanishing.isZero_of_isCartesian_of_isZero_pullback (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree y _) (DerivedArrowOver.cart_isCartesianOfDegree i M) (fg := y ≫ i) (k := 0) rfl (add_zero 0)) h

theorem pointwiseZero_push {Zs : SmallScheme₂} (i : Zs ⟶ Sp A) [IsClosedImmersion i] {M : D Λ (Sp A)} (hM : ZeroAtAllPoints α M)
    {P : D Λ (Sp A)} {φ : DerivedArrowOver i 0 ((derivedEtalePullback Λ i).obj M) P} (hφ : φ.IsPush) : ZeroAtAllPoints α P := fun t =>
  PushforwardVanishing.zero_push hφ (specMapOfRingHom₂ (evalComp₂ α t)) fun y hy => isZero_pullback_pullback_of_isZero_comp y i M (hy ▸ hM t)

theorem unit_isCartesianOfDegree {i : Z ⟶ X} [IsClosedImmersion i] {M P : D Λ X} {φ : DerivedArrowOver i 0 ((derivedEtalePullback Λ i).obj M) P}
    (hφ : φ.IsPush) {u : DerivedArrowOver (𝟙 X) 0 P M} (hu : φ.comp u i 0 = DerivedArrowOver.cartesianArrow i M) (y : W ⟶ Z) (x : W ⟶ X)
    (hy : y ≫ i = x) : ((DerivedArrowOver.cartesianArrow x P).comp u x 0).IsCartesianOfDegree := by
  obtain ⟨δ, hδ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree i P).bij (𝟙 Z) i (by simp) 0 0 (by simp) ((derivedEtalePullback Λ i).obj M) |>.2 φ
  beta_reduce at hδ
  have hδc : δ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hδ ▸ hφ.isCartesianOfDegree_closed) (DerivedArrowOver.cart_isCartesianOfDegree i P)
  have h1 : (δ.comp ((DerivedArrowOver.cartesianArrow i P).comp u i 0) i 0).IsCartesianOfDegree := by
    rw [← DerivedArrowOver.comp_assoc δ (DerivedArrowOver.cartesianArrow i P) u (ef := i) (fg := i) (efg := i) (by simp) (by simp) (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), hδ, hu]
    exact DerivedArrowOver.cart_isCartesianOfDegree i M
  have h2 := PushforwardVanishing.isCartesianOfDegree_of_comp_left hδc h1
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart P y i x hy, DerivedArrowOver.comp_assoc (DerivedArrowOver.tr P y i x hy) (DerivedArrowOver.cartesianArrow i P) u (ef := x) (fg := i)
    (efg := x) hy (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) h2 _ _
theorem inner_van (cl : ∀ B : Set T, IsClosed B → Function.Surjective (algebraMap A (Localization (nzS α B))))
    (a n : ℤ) (IH : ∀ N : D Λ (Sp A), N.IsGE a → ZeroAtAllPoints α N → Subsingleton (EtaleHypercohomology N (n - 1)))
    (L : List (Set T)) (hL : ∀ B ∈ L, IsClosed B) (M : D Λ (Sp A)) [M.IsGE a] (hM : ZeroAtAllPoints α M)
    (hS : VanOn M (⋃ B ∈ L, Set.range (yClosed α B))ᶜ) (c : EtaleHypercohomology M n)
    (hc : ∀ B ∈ L, (DerivedArrowOver.cartesianArrow (yClosed α B) M).act c n = 0) : c = 0 := by
  induction L generalizing M with
  | nil =>
    have z : IsZero M := isZero_of_small M fun x _ => hS x (by simp)
    exact (LocalVanishing.subsingleton_hypercohomology_of_isZero z n).elim _ _
  | cons B L ih =>
    have hB := hL B List.mem_cons_self
    have := yClosed_closed α B (cl B hB)
    obtain ⟨P, φ, hφ, hge, -⟩ := exists_push_integral (yClosed α B) ((derivedEtalePullback Λ (yClosed α B)).obj M)
    haveI : P.IsGE a := hge a inferInstance
    obtain ⟨u, hu⟩ := (hφ.bij (𝟙 _) (yClosed α B) (by simp) 0 0 (by simp) M).2 (DerivedArrowOver.cartesianArrow (yClosed α B) M)
    beta_reduce at hu
    obtain ⟨E, Tr, hTr⟩ := Tri.exists_fiber u
    have hP : ZeroAtAllPoints α P := pointwiseZero_push α (yClosed α B) hM hφ
    have hb0 : Tr.b.comp c (𝟙 _) n = 0 := by
      apply (hφ.acyc n n (zero_add n)).1
      show φ.act (Tr.b.comp c (𝟙 _) n) n _ = φ.act 0 n _
      rw [PushforwardVanishing.act_zero, hTr, ← DerivedArrowOver.act_id_map u c (zero_add n),
        DerivedArrowOver.act_act φ u c (ef := yClosed α B) (Category.comp_id _) (zero_add n) (zero_add n) (add_zero 0), hu]
      exact hc B List.mem_cons_self
    obtain ⟨e, he⟩ := Tr.ex₂ n _ c hb0
    haveI : E.IsGE a := PushforwardVanishing.tri_ge Tr a
    suffices h : e = 0 by rw [← he, h, DerivedArrowOver.comp_zero]
    refine ih (fun B' hB' => hL B' (List.mem_cons_of_mem _ hB')) E ?_ ?_ e ?_
    · exact fun t => PushforwardVanishing.tri_zero Tr _ (hM t) (hP t)
    · intro x hx
      by_cases hxi : x.pt ∈ Set.range (yClosed α B)
      · obtain ⟨y, hy⟩ := lift_closed4j x.x hxi
        obtain ⟨T', A'⟩ := Tri.exists_pull Tr x.x (DerivedArrowOver.cartesianArrow x.x E) (DerivedArrowOver.cartesianArrow x.x M) (DerivedArrowOver.cartesianArrow x.x P)
          (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
        apply T'.isCartesianOfDegree_b_iff.1
        refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x.x) (k := 0) (by simp) (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree x.x M)
        rw [A'.b, hTr]
        exact unit_isCartesianOfDegree hφ hu y x.x hy
      · have h1 : x.pt ∉ ⋃ B' ∈ B :: L, Set.range (yClosed α B') := by
          intro hmem
          obtain ⟨B', hB'm, hB'x⟩ := Set.mem_iUnion₂.1 hmem
          rcases List.mem_cons.1 hB'm with rfl | hB'
          · exact hxi hB'x
          · exact hx (Set.mem_iUnion₂.2 ⟨B', hB', hB'x⟩)
        exact PushforwardVanishing.tri_zero Tr _ (hS x h1) (hφ.vanOn_closed x hxi)
    · intro B' hB'
      have hB'c := hL B' (List.mem_cons_of_mem _ hB')
      have := yClosed_closed α B' (cl B' hB'c)
      obtain ⟨Tj, Aj⟩ := Tri.exists_pull Tr (yClosed α B') (DerivedArrowOver.cartesianArrow (yClosed α B') E) (DerivedArrowOver.cartesianArrow (yClosed α B') M)
        (DerivedArrowOver.cartesianArrow (yClosed α B') P) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      have h0 : Tj.a.comp ((DerivedArrowOver.cartesianArrow (yClosed α B') E).act e n) (𝟙 _) n = 0 := by
        rw [← DerivedArrowOver.act_id_map, DerivedArrowOver.act_act Tj.a (DerivedArrowOver.cartesianArrow (yClosed α B') E) e (ef := yClosed α B') (Category.id_comp _) (zero_add n) (zero_add n)
          (add_zero 0), Aj.a, ← DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (yClosed α B') M) Tr.a e (ef := yClosed α B') (Category.comp_id _) (zero_add n) (zero_add n)
          (add_zero 0), DerivedArrowOver.act_id_map, he]
        exact hc B' (List.mem_cons_of_mem _ hB')
      obtain ⟨y, hy⟩ := Tj.ex₁ (n - 1) n (by omega) _ _ h0
      obtain ⟨N, ψ, hψ, hNge, -⟩ := exists_push_integral (yClosed α B') ((derivedEtalePullback Λ (yClosed α B')).obj P)
      haveI : N.IsGE a := hNge a inferInstance
      haveI := IH N inferInstance (pointwiseZero_push α (yClosed α B') hP hψ)
      obtain ⟨w, hw⟩ := (hψ.acyc (n - 1) (n - 1) (zero_add _)).2 y
      beta_reduce at hw
      rw [← hy, ← hw, Subsingleton.elim w 0, PushforwardVanishing.act_zero, DerivedArrowOver.comp_zero]
end PointwiseZeroPushforward
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
open ClosedLocusLocalVanishing PointwiseZeroPushforward
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {A : Type} [CommRing A]
  (α : A →+* C(T, ℂ))

theorem van_abs (pr : ∀ P : PrimeSpectrum A, ∃ t, ∀ a ∈ P.asIdeal, α a t = 0)
    (sur : ∀ t, Function.Surjective (evalComp₂ α t)) (sh : ∀ t, EtaleCohomologyTheory.SH (Localization.AtPrime (RingHom.ker (evalComp₂ α t))))
    (cl : ∀ B : Set T, IsClosed B → Function.Surjective (algebraMap A (Localization (nzS α B))))
    (K : D Λ (Sp A)) (hK : Bdd K) (hN : ZeroAtAllPoints α K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  obtain ⟨a, ha⟩ := hK
  let Q : ℤ → Prop := fun m => ∀ M : D Λ (Sp A), M.IsGE a → ZeroAtAllPoints α M → Subsingleton (EtaleHypercohomology M m)
  have base : ∀ m, m < a → Q m := fun m hm M hM _ =>
    ⟨fun x y => by rw [PushforwardVanishing.hypercohomology_eq_zero_of_isGE M a m hm x, PushforwardVanishing.hypercohomology_eq_zero_of_isGE M a m hm y]⟩
  have step : ∀ m, Q (m - 1) → Q m := by
    intro m IH M hM hNM
    refine ⟨fun x y => ?_⟩
    suffices H : ∀ c : EtaleHypercohomology M m, c = 0 by rw [H x, H y]
    intro c
    have lv : ∀ t, ∃ B : Set T, IsClosed B ∧ B ∈ 𝓝 t ∧ (DerivedArrowOver.cartesianArrow (yClosed α B) M).act c m = 0 := fun t => by
      have := sh t; exact loc_van α t (sur t) M ⟨a, hM⟩ (hNM t) m c
    choose B hBc hBn hBv using lv
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun t => interior (B t)) (fun t => isOpen_interior)
      (fun t _ => Set.mem_iUnion.2 ⟨t, mem_interior_iff_mem_nhds.2 (hBn t)⟩)
    have memL : ∀ B' ∈ F.toList.map B, ∃ t, B t = B' := fun B' h => by
      obtain ⟨t, -, ht⟩ := List.mem_map.1 h; exact ⟨t, ht⟩
    refine inner_van α cl a m IH (F.toList.map B) (fun B' h => by obtain ⟨t, rfl⟩ := memL B' h; exact hBc t)
      M hNM ?_ c (fun B' h => by obtain ⟨t, rfl⟩ := memL B' h; exact hBv t)
    intro x hx
    exfalso; apply hx
    obtain ⟨t, ht⟩ := pr (show PrimeSpectrum A from x.pt)
    obtain ⟨t', ht'F, ht'⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ t))
    exact Set.mem_iUnion₂.2 ⟨B t', List.mem_map.2 ⟨t', Finset.mem_toList.2 ht'F, rfl⟩,
      mem_range_yClosed α (B t') x.pt t (interior_subset ht') ht⟩
  have all : ∀ m, Q m := by
    intro m
    rcases lt_or_ge m a with h | h
    · exact base m h
    · have hk : ∀ k : ℕ, Q (a - 1 + k) := by
        intro k
        induction k with
        | zero => simpa using base (a - 1) (by omega)
        | succ k ih =>
          apply step
          have e : a - 1 + ((k + 1 : ℕ) : ℤ) - 1 = a - 1 + (k : ℤ) := by push_cast; ring
          rw [e]; exact ih
      have e : m = a - 1 + ((m - a + 1).toNat : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [e]; exact hk _
  exact all n K ha hN
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CartesianArrowCancel
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
open DerivedArrowOver

theorem isCartesianOfDegree_of_comp_left_any_degree {f : X ⟶ Y} {n : ℤ} {K L : D Λ X} {M : D Λ Y} {δ : DerivedArrowOver (𝟙 X) n K L} (hδ : δ.IsCartesianOfDegree)
    {ζ : DerivedArrowOver f 0 L M} (h : (δ.comp ζ f n).IsCartesianOfDegree) : ζ.IsCartesianOfDegree := by
  obtain ⟨d, hd, -, hdδ⟩ := hδ.exists_inv (-n) (by omega)
  have e : ζ = d.comp (δ.comp ζ f n) f 0 := by
    rw [← DerivedArrowOver.comp_assoc d δ ζ (ef := 𝟙 X) (fg := f) (efg := f) (a := 0) (b := n) (c := 0) (by simp) (by simp)
      (by simp) (by omega) (add_zero n) (add_zero 0), hdδ, DerivedArrowOver.id_comp]
  rw [e]; exact DerivedArrowOver.IsCartesianOfDegree.comp hd h _ _
end CartesianArrowCancel
open CartesianArrowCancel

theorem acyc_of_pts {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {ι : Type} {Y : ι → SmallScheme₂} (x : ∀ i, Y i ⟶ X)
    (V : ∀ C : D Λ X, Bdd C → (∀ i, IsZero ((derivedEtalePullback Λ (x i)).obj C)) → ∀ m, Subsingleton (EtaleHypercohomology C m))
    {n : ℤ} {K L : D Λ X} (a : DerivedArrowOver (𝟙 X) n K L) (hK : Bdd K) (hL : Bdd L)
    (hc : ∀ i, ((DerivedArrowOver.cartesianArrow (x i) K).comp a (x i ≫ 𝟙 X) n).IsCartesianOfDegree) : a.Acyc := by
  set K' := (shiftFunctor (D Λ X) n).obj K
  let σ : DerivedArrowOver (𝟙 X) n K K' := DerivedArrowOver.ofD (𝟙 K' : ShiftedHom K' K n)
  have hσ : σ.IsCartesianOfDegree := ofD_isCartesianOfDegree _ (by show IsIso (𝟙 K'); infer_instance)
  have hσp : σ.IsPush := hσ.isPush
  obtain ⟨a', ha'⟩ := (hσp.bij (𝟙 X) (𝟙 X) (by simp) 0 n (add_zero n) L).2 a
  beta_reduce at ha'
  obtain ⟨C, Tr, hTr⟩ := Tri.exists_cone a'
  have hK' : Bdd K' := hσp.bdd hK
  have hC : Bdd C := Tr.bdd₃ hL hK'
  have hz : ∀ i, IsZero ((derivedEtalePullback Λ (x i)).obj C) := by
    intro i
    obtain ⟨Ti, Ai⟩ := Tri.exists_pull Tr (x i) (DerivedArrowOver.cartesianArrow (x i) L) (DerivedArrowOver.cartesianArrow (x i) K') (DerivedArrowOver.cartesianArrow (x i) C)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    apply Ti.isCartesianOfDegree_a_iff.1
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x i) (k := 0) (by simp) (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ L)
    rw [Ai.a, hTr]
    obtain ⟨σi, hσi⟩ := DerivedArrowOver.exists_sq σ (DerivedArrowOver.cartesianArrow (x i) K) (DerivedArrowOver.cartesianArrow (x i) K') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hσic : σi.IsCartesianOfDegree := by
      refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x i) (k := n) (by simp) (add_zero n) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ K')
      rw [hσi]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hσ _ _
    refine isCartesianOfDegree_of_comp_left_any_degree hσic ?_
    rw [← DerivedArrowOver.comp_assoc σi (DerivedArrowOver.cartesianArrow (x i) K') a' (ef := x i) (fg := x i) (efg := x i) (by simp) (by simp)
      (by simp) (add_zero n) (add_zero 0) (add_zero n), hσi,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (x i) K) σ a' (ef := x i) (fg := 𝟙 X) (efg := x i) (a := n) (b := n) (c := n)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), ha']
    convert hc i using 2
    simp
  have V' := V C hC hz
  intro m k hk
  have e : ∀ c : EtaleHypercohomology L m, a.act c k hk = σ.act (a'.act c m (zero_add m)) k hk := fun c => by
    rw [DerivedArrowOver.act_act σ a' c (ef := 𝟙 X) (by simp) (zero_add m) hk (add_zero n), ha']
  simp only [e]
  refine (hσp.acyc m k hk).comp ⟨fun c₁ c₂ h12 => ?_, fun z => ?_⟩
  · have h0 : Tr.a.comp (c₁ - c₂) (𝟙 X) m = 0 := by
      rw [← DerivedArrowOver.act_id_map, hTr]
      show a'.actLinearMap m m (zero_add m) (c₁ - c₂) = 0
      rw [map_sub]; exact sub_eq_zero.2 h12
    obtain ⟨y, hy⟩ := Tr.ex₁ (m - 1) m (by omega) _ _ h0
    haveI := V' (m - 1)
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero] at hy
    exact sub_eq_zero.1 hy.symm
  · haveI := V' m
    obtain ⟨y, hy⟩ := Tr.ex₂ m _ z (Subsingleton.elim _ _)
    refine ⟨y, ?_⟩
    beta_reduce
    rw [DerivedArrowOver.act_id_map, ← hTr]; exact hy
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology

theorem acyc_abs {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T] {A : Type} [CommRing A]
    (α : A →+* C(T, ℂ)) (pr : ∀ P : PrimeSpectrum A, ∃ t, ∀ a ∈ P.asIdeal, α a t = 0)
    (sur : ∀ t, Function.Surjective (evalComp₂ α t)) (sh : ∀ t, EtaleCohomologyTheory.SH (Localization.AtPrime (RingHom.ker (evalComp₂ α t))))
    (cl : ∀ B : Set T, IsClosed B → Function.Surjective (algebraMap A (Localization (nzS α B))))
    {n : ℤ} {K L : D Λ (Sp A)} (a : DerivedArrowOver (𝟙 _) n K L) (hK : Bdd K) (hL : Bdd L)
    (hc : ∀ t, ((DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (evalComp₂ α t)) K).comp a (specMapOfRingHom₂ (evalComp₂ α t) ≫ 𝟙 _) n).IsCartesianOfDegree) : a.Acyc :=
  acyc_of_pts (fun t => specMapOfRingHom₂ (evalComp₂ α t)) (fun C hC hz m => van_abs α pr sur sh cl C hC hz m) a hK hL hc

theorem PointEvaluationEquality.evalPoint_eq {T : Type} [TopologicalSpace T] (t : T) : specMapOfRingHom₂ (evalComp₂ (RingHom.id C(T, ℂ)) t) = evalPoint t := rfl

theorem stCP (Λ : Type) [CommRing Λ] : VanishingOfZeroAtClosedPoints Λ := by
  intro T _ _ K hK hN n
  refine van_abs (RingHom.id C(T, ℂ)) under_point (fun t z => ⟨ContinuousMap.const T z, rfl⟩) (fun t => ?_)
    (fun B hB => algebraMap_localization_nonvanishing_surjective B hB) K hK (fun t => by rw [PointEvaluationEquality.evalPoint_eq]; exact hN t) n
  haveI : IsLocalization.AtPrime (Localization.AtPrime (RingHom.ker (evalComp₂ (RingHom.id C(T, ℂ)) t))) (evalKernel t) :=
    Localization.isLocalization
  exact strictlyHenselian_continuous_germs t _

theorem closedPointIsoCriterion_holds (Λ : Type) [CommRing Λ] : ClosedPointIsoCriterion Λ := by
  intro T _ _ n K L a hK hL hc
  exact acyc_of_pts (fun t => evalPoint t) (fun C hC hz m => stCP Λ T C hC hz m) a hK hL hc
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace InverseLimitContinuityLocalization
open InverseSystemSeparation PointLocalRingStrictlyHenselian LimitLocalizationHenselian SpecLimitCohomologyClasses GermRingAcyclicity AcyclicityFromPointCartesian GermRingSpectrum
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]
section
variable {T : Type} [TopologicalSpace T] [CHaus T] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Type} [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] {π : ∀ i, C(T, R i)}
  {ρ : ∀ i j, i ≤ j → C(R j, R i)} (S : Sys T I R π ρ)
theorem cl_surj (Y : Set T) (hY : IsClosed Y) :
    Function.Surjective (algebraMap (FiniteLevelFunctions π S) (Localization (nzS (al S) Y))) := by
  intro y
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nzS (al S) Y) y
  obtain ⟨i, g', s', hg, hs⟩ := common S g s.1
  have hD : IsClosed (π i '' Y) := (hY.isCompact.image (π i).continuous).isClosed
  have hs' : ∀ r ∈ π i '' Y, s' r ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have := s.2 t ht
    rw [show al S s.1 t = s.1.1 t from rfl, ← hs] at this
    exact this
  obtain ⟨h, u, hu, e⟩ := exists_inv_near _ hD s' g' hs'
  refine ⟨upB S i h, ?_⟩
  have hzero : upB S i u * (upB S i h * s.1 - g) = 0 := by
    have e1 : g = upB S i g' := Subtype.ext hg.symm
    have e2 : s.1 = upB S i s' := Subtype.ext hs.symm
    rw [e1, e2, ← map_mul, ← map_sub, ← map_mul, e, map_zero]
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub,
    IsLocalization.map_eq_zero_iff (nzS (al S) Y)]
  exact ⟨⟨upB S i u, fun t ht => hu _ ⟨t, ht, rfl⟩⟩, hzero⟩
end
variable (Λ) in
theorem inverseLimitContinuity_aux : InverseLimitContinuity Λ := by
  intro T _ _ I _ _ _ R _ _ π ρ hs hc hsep M n c
  let S : Sys T I R π ρ := ⟨hs, hc, hsep⟩
  have hvan : ∀ K : D Λ (Sp (FiniteLevelFunctions π S)), Bdd K → (∀ t : T, IsZero ((derivedEtalePullback Λ (limitClosedPoint S t)).obj K)) →
      ∀ n, Subsingleton (EtaleHypercohomology K n) := fun K hK hN n =>
    van_abs (al S) (prime_under S) (eB_surjective S) (strictlyHenselian_localization_eB S) (cl_surj S) K hK hN n
  obtain ⟨a, ha⟩ := bounded_single₂ (Λ := Λ) ((cst Λ (SpecContinuousFunctions T)).obj M)
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push (Λ := Λ) (gS S) (ConstantSheafComplex (SpecContinuousFunctions T) M) a
  have hL : Bdd L := hφ.bdd (bounded_single₂ _)
  obtain ⟨ψ, hψ⟩ := (hφ.bij (𝟙 _) (gS S) (by simp) 0 0 (by simp) (ConstantSheafComplex _ M)).2 (DerivedArrowOver.cst (gS S) M)
  change φ.comp ψ (gS S) 0 = _ at hψ
  have hψa : ψ.Acyc := acyc_of_core (fun t : T => limitClosedPoint S t) hvan ψ hL (bounded_single₂ _)
    (fun t => isCartesianOfDegree_closedPoint S t M φ hφ ψ hψ)
  have hA : (DerivedArrowOver.cst (gS S) M).Acyc := hψ ▸ hφ.acyc.comp hψa _ _
  obtain ⟨cB, rfl⟩ := (hA n n (by simp)).2 c
  obtain ⟨i, y, rfl⟩ := lim_cls S M n cB
  refine ⟨i, y, ?_⟩
  have hg : gS S ≫ pI S i = spc (π i) := by
    show Spec.map (CommRingCat.ofHom (al S)) ≫ Spec.map (CommRingCat.ofHom (upB S i)) =
      Spec.map (CommRingCat.ofHom (ContinuousMap.compRightAlgHom ℂ ℂ (π i)).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  show _ = (DerivedArrowOver.cst (gS S) M).act ((DerivedArrowOver.cst (pI S i) M).act y n) n
  rw [DerivedArrowOver.act_act _ _ y hg (by simp) (by simp) (by simp : (0 : ℤ) + 0 = 0), DerivedArrowOver.cst_comp]
end InverseLimitContinuityLocalization
theorem inverseLimitContinuity_holds (Λ : Type) [CommRing Λ] : InverseLimitContinuity Λ := InverseLimitContinuityLocalization.inverseLimitContinuity_aux Λ
end UniformisedCohomology
end
end
