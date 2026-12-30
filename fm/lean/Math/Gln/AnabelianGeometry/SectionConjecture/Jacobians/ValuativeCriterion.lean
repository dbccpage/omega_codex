import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Polynomial MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative

namespace Val

theorem spec_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    spec g ≫ spec f = spec (g.comp f) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem spec_inj {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S} (h : spec f = spec g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem spec_surj {R S : Type} [CommRing R] [CommRing S] (z : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, spec f = z :=
  let ⟨φ, h⟩ := Spec.map_surjective z
  ⟨φ.hom, h⟩

section place
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

def cst (V : Pl κ F) : κ →+* V.1 := (algebraMap κ F).codRestrict V.1 V.2.1

theorem val_const (V : Pl κ F) {c : κ} (hc : c ≠ 0) : V.1.valuation (algebraMap κ F c) = 1 :=
  (V.1.valuation_eq_one_iff (cst V c)).1 (hc.isUnit.map (cst V))

theorem residue_const [IsAlgClosed κ] (h : Algebra.trdeg κ F = 1) (V : Pl κ F) {a : F} (ha : a ∈ V.1) :
    ∃ c : κ, V.1.valuation (a - algebraMap κ F c) < 1 := by
  by_contra hn
  have h1 : ∀ c : κ, V.1.valuation (a - algebraMap κ F c) = 1 := fun c =>
    le_antisymm ((V.1.valuation_le_one_iff _).2 (sub_mem ha (V.2.1 c))) (not_lt.1 fun hc => hn ⟨c, hc⟩)
  have h2 : ∀ p : κ[X], p ≠ 0 → V.1.valuation (aeval a p) = 1 := by
    intro p hp
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_mul, aeval_C, val_const V (leadingCoeff_ne_zero.2 hp), _root_.one_mul,
      map_multiset_prod, map_multiset_prod]
    refine Multiset.prod_eq_one fun u hu => ?_
    simp only [Multiset.map_map, Multiset.mem_map] at hu
    obtain ⟨c, -, rfl⟩ := hu
    simpa using h1 c
  have ht : Transcendental κ a := by
    rintro ⟨p, hp, h0⟩
    have := h2 p hp
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hb : IsTranscendenceBasis κ (fun _ : Unit => a) :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])
  have hal := hb.isAlgebraic_field
  rw [Set.range_const] at hal
  have hs : ∀ z : IntermediateField.adjoin κ {a}, (z : F) ∈ V.1 := by
    rintro ⟨z, hz⟩
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff κ z).1 hz
    by_cases hr : r = 0
    · simp [hr]
    by_cases hs : s = 0
    · simp [hs]
    rw [← V.1.valuation_le_one_iff, map_div₀, h2 r hr, h2 s hs, div_one]
  refine V.2.2 (top_le_iff.1 fun z _ => ?_)
  let : Algebra (IntermediateField.adjoin κ {a}) V.1 :=
    ((algebraMap (IntermediateField.adjoin κ {a}) F).codRestrict V.1 hs).toAlgebra
  have : IsScalarTower (IntermediateField.adjoin κ {a}) V.1 F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := V.1) ((hal.isAlgebraic z).isIntegral.tower_top)
  exact y.2

theorem ev_iff (V : Pl κ F) {ev : V.1 →+* κ} (h : ∀ c, ev ⟨_, V.2.1 c⟩ = c) (a : V.1) (c : κ) :
    ev a = c ↔ V.1.valuation (a - algebraMap κ F c) < 1 := by
  have key : ∀ c, ev a = c → a - cst V c ∈ IsLocalRing.maximalIdeal V.1 := fun c hc hu => by
    have := hu.map ev
    rw [map_sub, hc, show ev (cst V c) = c from h c, sub_self] at this
    exact not_isUnit_zero this
  refine ⟨fun hc => (V.1.valuation_lt_one_iff _).1 (key c hc), fun hc => ?_⟩
  have h1 : a - cst V c ∈ IsLocalRing.maximalIdeal V.1 := (V.1.valuation_lt_one_iff _).2 hc
  have h2 := sub_mem h1 (key _ rfl)
  rw [sub_sub_sub_cancel_left, ← map_sub] at h2
  by_contra hne
  exact h2 ((sub_ne_zero.2 hne).isUnit.map (cst V))

theorem ev_unique (V : Pl κ F) {ev ev' : V.1 →+* κ} (h : ∀ c, ev ⟨_, V.2.1 c⟩ = c) (h' : ∀ c, ev' ⟨_, V.2.1 c⟩ = c) : ev = ev' :=
  RingHom.ext fun a => (ev_iff V h a _).2 ((ev_iff V h' a _).1 rfl)

theorem ev_exists [IsAlgClosed κ] (h : Algebra.trdeg κ F = 1) (V : Pl κ F) : ∃ ev : V.1 →+* κ, ∀ c, ev ⟨_, V.2.1 c⟩ = c := by
  have hb : Function.Bijective ((IsLocalRing.residue V.1).comp (cst V)) := by
    refine ⟨RingHom.injective _, fun u => ?_⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective u
    obtain ⟨c, hc⟩ := residue_const h V a.2
    refine ⟨c, ?_⟩
    rw [RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact (V.1.valuation_lt_one_iff _).2 hc
  exact ⟨(RingEquiv.ofBijective _ hb).symm.toRingHom.comp (IsLocalRing.residue V.1),
    fun c => (RingEquiv.ofBijective _ hb).symm_apply_apply c⟩

theorem value_const [IsAlgClosed κ] (h : Algebra.trdeg κ F = 1) (X : Scheme.{0}) (c : Spec (.of κ) ⟶ X) (V : Pl κ F) :
    Value (spec (algebraMap κ F) ≫ c) V c := by
  obtain ⟨ev, hev⟩ := ev_exists h V
  refine ⟨spec (cst V) ≫ c, ev, hev, ?_, ?_⟩
  · rw [← Category.assoc, spec_comp]; rfl
  · rw [← Category.assoc, spec_comp, show ev.comp (cst V) = RingHom.id κ from RingHom.ext hev,
      show spec (RingHom.id κ) = 𝟙 _ from Spec.map_id _, Category.id_comp]

theorem value_comap {κ' F' : Type} [Field κ'] [Field F'] [Algebra κ' F'] [IsAlgClosed κ'] (h : Algebra.trdeg κ' F' = 1)
    (g : κ →+* κ') (e : F →+* F') (X : Scheme.{0}) (x : Spec (.of F) ⟶ X) (y : Spec (.of κ) ⟶ X) (V : Pl κ F) (W : Pl κ' F')
    (hg : ∀ c, e (algebraMap κ F c) = algebraMap κ' F' (g c)) (hV : V.1 = W.1.comap e) (hx : Value x V y) :
    Value (spec e ≫ x) W (spec g ≫ y) := by
  obtain ⟨z, ev, hev, rfl, rfl⟩ := hx
  obtain ⟨ev', hev'⟩ := ev_exists h W
  have hm : ∀ a, a ∈ V.1 ↔ e a ∈ W.1 := fun a => by rw [hV]; rfl
  let f : V.1 →+* W.1 := (e.comp V.1.subtype).codRestrict W.1 fun a => (hm _).1 a.2
  refine ⟨spec f ≫ z, ev', hev', ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, spec_comp, spec_comp]; rfl
  · rw [← Category.assoc, ← Category.assoc, spec_comp, spec_comp]
    congr 2
    ext a
    refine (ev_iff W hev' _ _).2 ?_
    have := (ev_iff V hev a _).1 rfl
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    change e a - algebraMap κ' F' (g (ev a)) = 0 ∨ (e a - algebraMap κ' F' (g (ev a)))⁻¹ ∉ W.1
    rwa [← hg, ← map_sub, ← map_inv₀, ← hm, map_eq_zero]

variable {K : Type} [Field K] [Algebra K κ] [Algebra K F] [IsScalarTower K κ F] {X : Over (Spec (.of K))}

variable (K) in
abbrev ring (V : Pl κ F) : Over (Spec (.of K)) := specAlong ((cst V).comp (algebraMap K κ))

theorem sub_cst (V : Pl κ F) : V.1.subtype.comp ((cst V).comp (algebraMap K κ)) = algebraMap K F :=
  RingHom.ext fun c => (IsScalarTower.algebraMap_apply K κ F c).symm

variable (K) in
def gen (V : Pl κ F) : specOver K F ⟶ ring K V :=
  Over.homMk (spec V.1.subtype) ((spec_comp _ _).trans (congrArg spec (sub_cst V)))

variable (K) in
def clo (V : Pl κ F) (ev : V.1 →+* κ) (h : ∀ c, ev ⟨_, V.2.1 c⟩ = c) : specOver K κ ⟶ ring K V :=
  Over.homMk (spec ev) ((spec_comp _ _).trans (congrArg spec (RingHom.ext fun _ => h _)))

theorem ext_over (x : specOver K F ⟶ X) (V : Pl κ F) (z : Spec (.of V.1) ⟶ X.left) (hz : spec V.1.subtype ≫ z = x.left) :
    z ≫ X.hom = (ring K V).hom := by
  obtain ⟨f, hf⟩ := spec_surj (R := K) (z ≫ X.hom)
  have h : spec (V.1.subtype.comp f) = spec (algebraMap K F) := by
    rw [← spec_comp, hf, ← Category.assoc, hz]; exact Over.w x
  rw [← hf]
  refine congrArg spec (RingHom.ext fun c => Subtype.ext ?_)
  exact (RingHom.congr_fun (spec_inj h) c).trans (IsScalarTower.algebraMap_apply K κ F c)

theorem value_iff (x : specOver K F ⟶ X) (V : Pl κ F) (y : specOver K κ ⟶ X) (ev : V.1 →+* κ) (h : ∀ c, ev ⟨_, V.2.1 c⟩ = c) :
    Value x.left V y.left ↔ ∃ z : ring K V ⟶ X, gen K V ≫ z = x ∧ clo K V ev h ≫ z = y := by
  constructor
  · rintro ⟨z, ev', h', h1, h2⟩
    obtain rfl := ev_unique V h h'
    exact ⟨Over.homMk z (ext_over x V z h1), Over.OverMorphism.ext h1, Over.OverMorphism.ext h2⟩
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨z.left, ev, h, rfl, rfl⟩

theorem value_unique [IsAlgClosed κ] (h : Algebra.trdeg κ F = 1) [IsProper X.hom] (x : specOver K F ⟶ X) (V : Pl κ F) :
    ∃ y : specOver K κ ⟶ X, ∀ y', Value x.left V y' ↔ y' = y.left := by
  have hc : ValuativeCriterion X.hom := by
    have : IsProper X.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at this
    exact this.1.1.1
  obtain ⟨ev, hev⟩ := ev_exists h V
  have sq : CommSq x.left (Spec.map (CommRingCat.ofHom (algebraMap V.1 F))) X.hom (ring K V).hom :=
    ⟨(Over.w x).trans (Over.w (gen K V)).symm⟩
  obtain ⟨⟨⟨l⟩, hl⟩⟩ := hc { R := V.1, K := F, i₁ := x.left, i₂ := (ring K V).hom, commSq := sq }
  refine ⟨clo K V ev hev ≫ Over.homMk l.l l.fac_right, fun y' => ⟨?_, ?_⟩⟩
  · rintro ⟨z, ev', h', h1, rfl⟩
    obtain rfl := ev_unique V hev h'
    have : z = l.l := congrArg CommSq.LiftStruct.l (hl ⟨z, h1, ext_over x V z h1⟩)
    rw [this]; rfl
  · rintro rfl
    exact ⟨l.l, ev, hev, l.fac_left, rfl⟩

theorem value_mul [GrpObj X] (x x' : specOver K F ⟶ X) (V : Pl κ F) (y y' : specOver K κ ⟶ X) (h : Value x.left V y.left)
    (h' : Value x'.left V y'.left) : Value (x * x').left V (y * y').left ∧ Value (x⁻¹).left V (y⁻¹).left := by
  have ⟨_, ev, hev, _⟩ := h
  obtain ⟨z, rfl, rfl⟩ := (value_iff x V y ev hev).1 h
  obtain ⟨z', rfl, rfl⟩ := (value_iff x' V y' ev hev).1 h'
  exact ⟨(value_iff _ V _ ev hev).2 ⟨z * z', MonObj.comp_mul _ _ _, MonObj.comp_mul _ _ _⟩,
    (value_iff _ V _ ev hev).2 ⟨z⁻¹, GrpObj.comp_inv _ _, GrpObj.comp_inv _ _⟩⟩
end place

theorem free_ext {α G : Type} [Group G] {s t : Multiplicative (α →₀ ℤ) →* G}
    (h : ∀ a, s (ofAdd (Finsupp.single a 1)) = t (ofAdd (Finsupp.single a 1))) : s = t :=
  Finsupp.mulHom_ext fun a n => by
    rw [show Finsupp.single a n = n • Finsupp.single a (1 : ℤ) by simp, ofAdd_zsmul, map_zpow, map_zpow, h]

theorem free_lift {α G : Type} [CommGroup G] (y : α → G) :
    ∃ s : Multiplicative (α →₀ ℤ) →* G, ∀ a, s (ofAdd (Finsupp.single a 1)) = y a :=
  ⟨AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun a => zmultiplesHom (Additive G) (Additive.ofMul (y a))), fun a => by simp⟩

theorem value_smooth (K F : Type) [Field K] [Field F] [Algebra K F] (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (x : specOver K F ⟶ X) :
    ∃ T : Finset F, (∀ (Ω : Type) [Field Ω] (e e' : F →+* Ω), (∀ c, e (algebraMap K F c) = e' (algebraMap K F c)) → (∀ z ∈ T, e z = e' z) →
      spec e ≫ x.left = spec e' ≫ x.left) ∧ ∀ L : IntermediateField K F, ↑T ⊆ (L : Set F) → ∃ x₀ : specOver K L ⟶ X, const F x₀ = x := by
  classical
  obtain ⟨x', hx'⟩ : ∃ x' : Spec (.of F) ⟶ X.left, x' = x.left := ⟨_, rfl⟩
  obtain ⟨R, i, hi, p, hp⟩ := X.left.exists_Spec_apply_eq (x' default)
  have hr : Set.range x' ⊆ Set.range i := by
    rintro _ ⟨q, rfl⟩
    exact ⟨p, by rw [hp, Subsingleton.elim q default]⟩
  obtain ⟨φ, hφ⟩ := spec_surj (R := R) (S := F) (IsOpenImmersion.lift i x' hr)
  have hx : spec φ ≫ i = x.left := by rw [hφ, IsOpenImmersion.lift_fac, hx']
  obtain ⟨ψ, hψ⟩ := spec_surj (R := K) (S := R) (i ≫ X.hom)
  have hft : ψ.FiniteType := by
    have : LocallyOfFiniteType (spec ψ) := by rw [hψ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have hc : φ.comp ψ = algebraMap K F := spec_inj (by rw [← spec_comp, hψ, ← Category.assoc, hx]; exact Over.w x)
  let : Algebra K R := ψ.toAlgebra
  obtain ⟨s, hs⟩ := hft
  have key : ∀ S : Subring F, (∀ c, algebraMap K F c ∈ S) → (∀ z ∈ s.image φ, z ∈ S) → ∀ a, φ a ∈ S := by
    intro S h1 h2 a
    have ha : a ∈ Algebra.adjoin K (s : Set R) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact h2 _ (Finset.mem_image_of_mem _ ha)
    | algebraMap c => exact RingHom.congr_fun hc c ▸ h1 c
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  refine ⟨s.image φ, fun Ω _ e e' h1 h2 => ?_, fun L hL => ?_⟩
  · rw [← hx, ← Category.assoc, ← Category.assoc, spec_comp, spec_comp,
      show e.comp φ = e'.comp φ from RingHom.ext (key (e.eqLocus e') h1 h2)]
  · have hm : ∀ a, φ a ∈ L := key L.toSubring L.algebraMap_mem fun z hz => hL hz
    refine ⟨Over.homMk (spec (φ.codRestrict L hm) ≫ i) ?_, Over.OverMorphism.ext ?_⟩
    · change (spec (φ.codRestrict L hm) ≫ i) ≫ X.hom = spec (algebraMap K L)
      rw [Category.assoc, ← hψ, spec_comp]
      exact congrArg spec (RingHom.ext fun c => Subtype.ext (RingHom.congr_fun hc c))
    · change spec (algebraMap L F) ≫ spec (φ.codRestrict L hm) ≫ i = x.left
      rw [← hx, ← Category.assoc, spec_comp]; rfl

theorem coefficients {κ F : Type} [Field κ] [Field F] [Algebra κ F] (J : Set F) {z : F} (hz : z ∈ IntermediateField.adjoin κ J) :
    ∃ T : Finset κ, ∀ t : RingAut F, (∀ c ∈ T, t (algebraMap κ F c) = algebraMap κ F c) → (∀ w ∈ J, t w = w) → t z = z := by
  classical
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha => exact ⟨∅, fun t _ h => h a ha⟩
  | algebraMap c => exact ⟨{c}, fun t h _ => h c (Finset.mem_singleton_self c)⟩
  | add a b _ _ ha hb =>
    obtain ⟨S, hS⟩ := ha
    obtain ⟨T, hT⟩ := hb
    exact ⟨S ∪ T, fun t h h' => by
      rw [map_add, hS t (fun c hc => h c (Finset.mem_union_left _ hc)) h', hT t (fun c hc => h c (Finset.mem_union_right _ hc)) h']⟩
  | inv a _ ha =>
    obtain ⟨S, hS⟩ := ha
    exact ⟨S, fun t h h' => by rw [map_inv₀, hS t h h']⟩
  | mul a b _ _ ha hb =>
    obtain ⟨S, hS⟩ := ha
    obtain ⟨T, hT⟩ := hb
    exact ⟨S ∪ T, fun t h h' => by
      rw [map_mul, hS t (fun c hc => h c (Finset.mem_union_left _ hc)) h', hT t (fun c hc => h c (Finset.mem_union_right _ hc)) h']⟩

section
variable {K κ F : Type} [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F] [Algebra K F] [IsScalarTower K κ F] [IsAlgClosed κ]

theorem value_sum (h : Algebra.trdeg κ F = 1) (A : AbelianVariety K) (x : specOver K F ⟶ A.X) : ∃! s : DivHom κ F A, IsSum x s := by
  choose y hy using value_unique (κ := κ) h x
  have : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  obtain ⟨s, hs⟩ := @free_lift _ _ Hom.commGroup y
  refine ⟨s, fun V => (hy V _).2 (congrArg _ (hs V)), fun t ht => free_ext fun V => ?_⟩
  exact (Over.OverMorphism.ext ((hy V _).1 (ht V))).trans (hs V).symm

theorem sum_commutes (h : Algebra.trdeg κ F = 1) (A : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A) (hs : IsSum x s)
    (σ : Gal(κ/K)) (t : RingAut F) (r : Pl κ F → Pl κ F) (ht : ∀ c, t (algebraMap κ F c) = algebraMap κ F (σ c))
    (hr : ∀ W, (r W).1 = W.1.comap t.symm.toRingHom) (hx : spec t.toRingHom ≫ x.left = x.left) (D : Div κ F) :
    s (ofAdd (D.mapDomain r)) = specAut σ ≫ s (ofAdd D) := by
  have key : s.comp (AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom r)) =
      (MonoidHom.mk' (fun y => specAut σ ≫ y) (MonObj.comp_mul _)).comp s := by
    refine free_ext fun V => ?_
    change s (ofAdd ((Finsupp.single V (1 : ℤ)).mapDomain r)) = specAut σ ≫ s (ofAdd (Finsupp.single V 1))
    rw [Finsupp.mapDomain_single]
    obtain ⟨y, hy⟩ := value_unique (κ := κ) h x (r V)
    have h1 := value_comap h (σ : κ →+* κ) t.toRingHom _ _ _ V (r V) ht (by rw [hr]; ext a; simp) (hs V)
    rw [hx] at h1
    exact Over.OverMorphism.ext (((hy _).1 (hs (r V))).trans ((hy _).1 h1).symm)
  exact DFunLike.congr_fun key (ofAdd D)

theorem value_near (h : Algebra.trdeg κ F = 1) (A : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A) (J : Finset F)
    (hs : IsSum x s) (hJ : IntermediateField.adjoin κ (J : Set F) = ⊤) :
    ∃ T : Finset κ, ∀ σ : Gal(κ/K), (∀ c ∈ T, σ c = c) → Commutes J s σ := by
  classical
  obtain ⟨T, hT, -⟩ := value_smooth K F A.X x
  choose S hS using fun z : F => coefficients (κ := κ) (J : Set F) (z := z) (hJ ▸ IntermediateField.mem_top)
  refine ⟨T.biUnion S, fun σ hσ t r ht hr D _ => sum_commutes h A x s hs σ t r ht.1 hr ?_ D⟩
  have := hT F t.toRingHom (RingHom.id F) (fun c => by
    rw [IsScalarTower.algebraMap_apply K κ F]
    exact (ht.1 _).trans (congrArg _ (σ.commutes c))) fun z hz =>
      hS z t (fun c hc => (ht.1 c).trans (congrArg _ (hσ c (Finset.mem_biUnion.2 ⟨z, hz, hc⟩)))) ht.2
  rw [this, show spec (RingHom.id F) = 𝟙 _ from Spec.map_id _]
  exact Category.id_comp _
end

end Val

open Val in
theorem value : StValue where
  unique := fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ x V => value_unique h.2 x V
  sum := fun _ _ _ _ _ _ _ h _ _ _ _ _ A x => value_sum h.2 A x
  mul := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ x x' V y y' => value_mul x x' V y y'
  const := fun _ _ _ _ _ _ _ h => value_const h.2
  comap := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => value_comap h.2
  smooth := value_smooth
  near := fun _ _ _ _ _ _ _ h _ _ _ _ _ A x s J => value_near h.2 A x s J

end SectionsAndComplements.Jac
