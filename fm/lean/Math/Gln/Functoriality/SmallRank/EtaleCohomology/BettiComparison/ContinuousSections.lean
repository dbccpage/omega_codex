import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ContinuousSectionScheme
set_option linter.unusedSectionVars false
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T']

theorem ex_f {U : Set T} (hU : IsOpen U) {t₀ : T} (ht : t₀ ∈ U) :
    ∃ (f : C(T, ℂ)) (U₁ : Set T), f t₀ ≠ 0 ∧ closure U₁ ⊆ U ∧ ∀ t, f t ≠ 0 → t ∈ U₁ := by
  obtain ⟨U₁, h1, h2, h3⟩ := normal_exists_closure_subset (isClosed_singleton (x := t₀)) hU
    (Set.singleton_subset_iff.2 ht)
  obtain ⟨f, hf, hf2⟩ := LocalSectionBumps.exists_bump h1 (h2 rfl)
  exact ⟨f, U₁, hf, h3, hf2⟩

section
open scoped Classical
variable {U U₁ : Set T} (hU : IsOpen U) (f : C(T, ℂ)) (hc : closure U₁ ⊆ U) (hf : ∀ t, f t ≠ 0 → t ∈ U₁)
  {τ : T → T'} (hτ : ContinuousOn τ U)

def ExtendByZeroProduct (h : C(T', ℂ)) : C(T, ℂ) where
  toFun t := if t ∈ U then f t * h (τ t) else 0
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ U
    · have h1 : ContinuousOn (fun t => f t * h (τ t)) U :=
        f.continuous.continuousOn.mul (h.continuous.comp_continuousOn hτ)
      have h2 := (h1.continuousAt (hU.mem_nhds ht))
      refine h2.congr ?_
      filter_upwards [hU.mem_nhds ht] with s hs
      simp [hs]
    · have hn : t ∉ closure U₁ := fun h => ht (hc h)
      have h2 : (closure U₁)ᶜ ∈ nhds t := isClosed_closure.isOpen_compl.mem_nhds hn
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [h2] with s hs
      by_cases hsU : s ∈ U
      · have : f s = 0 := by
          by_contra h0
          exact hs (subset_closure (hf s h0))
        simp [this]
      · simp [hsU]

variable {f hc hf hτ hU}
theorem extendByZeroProduct_apply (h : C(T', ℂ)) (t : T) : ExtendByZeroProduct hU f hc hf hτ h t = if t ∈ U then f t * h (τ t) else 0 := rfl
theorem fm_mul_mul_eq (a b : C(T', ℂ)) : ExtendByZeroProduct hU f hc hf hτ (a * b) * f = ExtendByZeroProduct hU f hc hf hτ a * ExtendByZeroProduct hU f hc hf hτ b := by
  ext t
  simp only [ContinuousMap.mul_apply, extendByZeroProduct_apply]
  by_cases h : t ∈ U <;> simp [h]
  ring
include hf hc in
theorem f_mem {t : T} (h : f t ≠ 0) : t ∈ U := hc (subset_closure (hf t h))
theorem extendByZeroProduct_one : ExtendByZeroProduct hU f hc hf hτ 1 = f := by
  ext t
  simp only [extendByZeroProduct_apply]
  by_cases h : t ∈ U
  · simp [h]
  · have : f t = 0 := by
      by_contra h0
      exact h (f_mem (hc := hc) (hf := hf) h0)
    simp [h, this]
theorem fm_map_add (a b : C(T', ℂ)) : ExtendByZeroProduct hU f hc hf hτ (a + b) = ExtendByZeroProduct hU f hc hf hτ a + ExtendByZeroProduct hU f hc hf hτ b := by
  ext t
  simp only [ContinuousMap.add_apply, extendByZeroProduct_apply]
  by_cases h : t ∈ U <;> simp [h]
  ring
theorem fm_map_zero : ExtendByZeroProduct hU f hc hf hτ 0 = 0 := by
  ext t
  simp only [extendByZeroProduct_apply]
  by_cases h : t ∈ U <;> simp [h]
variable (hU f hc hf hτ)
def xi : C(T', ℂ) →+* Localization.Away f where
  toFun h := algebraMap _ _ (ExtendByZeroProduct hU f hc hf hτ h) * IsLocalization.Away.invSelf f
  map_one' := by rw [extendByZeroProduct_one, IsLocalization.Away.mul_invSelf]
  map_zero' := by rw [fm_map_zero, map_zero, zero_mul]
  map_add' a b := by rw [fm_map_add, map_add, add_mul]
  map_mul' a b := by
    have h1 := congrArg (algebraMap C(T, ℂ) (Localization.Away f)) (fm_mul_mul_eq (hU := hU) (hc := hc) (hf := hf) (hτ := hτ) a b)
    rw [map_mul, map_mul] at h1
    have h2 := IsLocalization.Away.mul_invSelf (S := Localization.Away f) f
    calc algebraMap _ (Localization.Away f) (ExtendByZeroProduct hU f hc hf hτ (a * b)) * IsLocalization.Away.invSelf f
        = (algebraMap _ (Localization.Away f) (ExtendByZeroProduct hU f hc hf hτ (a * b)) * algebraMap _ _ f) *
          (IsLocalization.Away.invSelf f * IsLocalization.Away.invSelf f) := by
          rw [show ∀ x y z : Localization.Away f, x * y * (z * z) = x * (y * z) * z from fun _ _ _ => by ring, h2, mul_one]
      _ = _ := by rw [h1]; ring
variable {hU f hc hf hτ}
theorem xi_comp (φ : C(T', T)) (hφ : ∀ t ∈ U, φ (τ t) = t) (a : C(T, ℂ)) :
    xi hU f hc hf hτ (a.comp φ) = algebraMap _ _ a := by
  have h1 : ExtendByZeroProduct hU f hc hf hτ (a.comp φ) = a * f := by
    ext t
    simp only [extendByZeroProduct_apply, ContinuousMap.mul_apply, ContinuousMap.comp_apply]
    by_cases h : t ∈ U
    · simp [h, hφ t h, mul_comm]
    · have : f t = 0 := by
        by_contra h0
        exact h (f_mem (hc := hc) (hf := hf) h0)
      simp [h, this]
  change algebraMap C(T, ℂ) (Localization.Away f) (ExtendByZeroProduct hU f hc hf hτ (a.comp φ)) * IsLocalization.Away.invSelf f = _
  rw [h1, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
theorem xi_pt (ρ : Localization.Away f →+* ℂ) (t : T) (hρ : ∀ a : C(T, ℂ), ρ (algebraMap _ _ a) = a t) :
    t ∈ U ∧ ∀ h, ρ (xi hU f hc hf hτ h) = h (τ t) := by
  have h1 : f t * ρ (IsLocalization.Away.invSelf f) = 1 := by
    rw [← hρ, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : f t ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h3 := f_mem (hc := hc) (hf := hf) h2
  refine ⟨h3, fun h => ?_⟩
  change ρ (algebraMap C(T, ℂ) (Localization.Away f) (ExtendByZeroProduct hU f hc hf hτ h) * IsLocalization.Away.invSelf f) = _
  rw [map_mul, hρ, extendByZeroProduct_apply, if_pos h3]
  calc f t * h (τ t) * ρ (IsLocalization.Away.invSelf f) = h (τ t) * (f t * ρ (IsLocalization.Away.invSelf f)) := by ring
    _ = _ := by rw [h1, mul_one]
end
theorem exists_local_section_spec_continuousMap (φ : C(T', T)) {U : Set T} (hU : IsOpen U) {τ : T → T'} (hτ : ContinuousOn τ U)
    (hφ : ∀ t ∈ U, φ (τ t) = t) {t₀ : T} (ht : t₀ ∈ U) :
    ∃ (S : SmallScheme₂) (i : S ⟶ SpecContinuousFunctions T) (_ : IsOpenImmersion i) (s : S ⟶ SpecContinuousFunctions T'), s ≫ spc φ = i ∧
      (∃ u : Sp ℂ ⟶ S, u ≫ i = evalPoint t₀) ∧ ∀ (u : Sp ℂ ⟶ S) (t : T), u ≫ i = evalPoint t → t ∈ U ∧ u ≫ s = evalPoint (τ t) := by
  obtain ⟨f, U₁, h0, hc, hf⟩ := ex_f hU ht
  refine ⟨Sp (Localization.Away f), specMapOfRingHom₂ (algebraMap _ _), by unfold specMapOfRingHom₂; infer_instance,
    specMapOfRingHom₂ (xi hU f hc hf hτ), ?_, ?_, ?_⟩
  · unfold spc specMapOfRingHom₂
    rw [← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun a => xi_comp (hU := hU) (hc := hc) (hf := hf) (hτ := hτ) φ hφ a)
  · have hu : IsUnit ((ContinuousMap.evalAlgHom ℂ ℂ t₀).toRingHom f) := isUnit_iff_ne_zero.2 h0
    refine ⟨specMapOfRingHom₂ (IsLocalization.Away.lift f hu), ?_⟩
    unfold evalPoint specMapOfRingHom₂
    rw [← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (IsLocalization.Away.lift_comp f hu)
  · intro u t hut
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Localization.Away f →+* ℂ, specMapOfRingHom₂ ρ = u :=
      ⟨(Spec.preimage u).hom, by unfold specMapOfRingHom₂; simp⟩
    have e : (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom = ρ.comp (algebraMap _ _) := by
      have := hut
      unfold evalPoint specMapOfRingHom₂ at this
      rw [← Spec.map_comp] at this
      have := Spec.map_injective this
      exact (congrArg CommRingCat.Hom.hom this).symm
    have hρ : ∀ a : C(T, ℂ), ρ (algebraMap _ _ a) = a t := fun a => (congrArg (fun g => g a) e).symm
    obtain ⟨h1, h2⟩ := xi_pt (hU := hU) (hc := hc) (hf := hf) (hτ := hτ) ρ t hρ
    refine ⟨h1, ?_⟩
    unfold evalPoint specMapOfRingHom₂
    rw [← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext h2)
end ContinuousSectionScheme
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace EtaleSectionMultiplication
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

def finsuppMulCoeff {E : Type} (b : E → Λ) : (E →₀ Λ) →ₗ[Λ] (E →₀ Λ) :=
  Finsupp.linearCombination Λ fun e => Finsupp.single e (b e)

theorem finsuppMulCoeff_single {E : Type} (b : E → Λ) (e : E) (c : Λ) :
    finsuppMulCoeff b (Finsupp.single e c) = Finsupp.single e (c * b e) := by
  simp [finsuppMulCoeff]

theorem good_mul (q : LocalHomeoOver T) (b : q.E → Λ) (hb : IsLocallyConstant b) (V : (SpecContinuousFunctions T).Etale)
    (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ q f) : Good Λ q (finsuppMulCoeff b ∘ f) := by
  intro v₀
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf v₀
  have ht : v₀.tp ∈ U := hOU _ hv
  have hW : ∀ i, {t | b (σ i t) = b (σ i v₀.tp)} ∈ nhds v₀.tp := fun i => by
    have h1 : ContinuousAt (σ i) v₀.tp := (hσ i).1.continuousAt (hU.mem_nhds ht)
    exact h1.preimage_mem_nhds ((hb.isOpen_fiber (b (σ i v₀.tp))).mem_nhds rfl)
  have hI : (⋂ i, {t | b (σ i t) = b (σ i v₀.tp)}) ∩ U ∈ nhds v₀.tp :=
    Filter.inter_mem (Filter.iInter_mem.2 hW) (hU.mem_nhds ht)
  obtain ⟨U', hU's, hU'o, ht'⟩ := mem_nhds_iff.1 hI
  refine ⟨O ∩ (fun v : CPt V => v.tp) ⁻¹' U', U', n, σ, fun i => c i * b (σ i v₀.tp),
    hO.inter (hU'o.preimage LocalHomeoSigma.basePoint_continuous), ⟨hv, ht'⟩, hU'o, fun v h => h.2,
    fun i => ⟨(hσ i).1.mono fun t ht => (hU's ht).2, fun t ht => (hσ i).2 t (hU's ht).2⟩, fun v h => ?_⟩
  have h2 := (hU's h.2).1
  rw [Function.comp_apply, he v h.1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsuppMulCoeff_single, Set.mem_iInter.1 h2 i |>.out]

def locallyConstantMul (q : LocalHomeoOver T) (b : q.E → Λ) (hb : IsLocallyConstant b) : P Λ q ⟶ P Λ q :=
  pHom (finsuppMulCoeff b) (good_mul q b hb)

theorem pushforward_comp_locallyConstantMul {q q' : LocalHomeoOver T} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x)
    (b : q.E → Λ) (hb : IsLocallyConstant b) (b' : q'.E → Λ) (hb' : IsLocallyConstant b')
    (h : ∀ x, b (c x) = b' x) :
    freeSheafPushforward c hc hq ≫ locallyConstantMul q b hb = locallyConstantMul q' b' hb' ≫ freeSheafPushforward c hc hq := by
  have e : finsuppMulCoeff b ∘ₗ Finsupp.lmapDomain Λ Λ c = Finsupp.lmapDomain Λ Λ c ∘ₗ finsuppMulCoeff b' := by
    ext x
    simp [finsuppMulCoeff_single, h]
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  exact congr($e (f.1 v))

theorem etSec_nat {X : SmallScheme₂} {F G : Sh Λ X} (a : F ⟶ G) (U : X.Etale)
    (φ : DerivedArrowOver (𝟙 U.left) 0 ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj G)) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj F)))
    (hφ : φ.comp (DerivedArrowOver.cartesianArrow (eh U) _) (eh U) 0 =
      (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)) (eh U) 0) (c) :
    etSec G U (φ.act c 0) = a.hom.app (op U) (etSec F U c) := by
  have hh : 𝟙 U.left ≫ eh U = eh U ≫ 𝟙 X := by simp
  have hφ' : φ.comp (DerivedArrowOver.cartesianArrow (eh U) _) (eh U ≫ 𝟙 X) 0 hh =
      (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom.app F ≫ a)) (eh U ≫ 𝟙 X) 0 := by
    rw [← DerivedArrowOver.ofD_degreeZero_single_map]
    have : ∀ (w : U.left ⟶ X) (hw : eh U = w) (h1 : 𝟙 U.left ≫ eh U = w) (h2 : eh U ≫ 𝟙 X = w),
        φ.comp (DerivedArrowOver.cartesianArrow (eh U) _) w 0 h1 =
          (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)) w 0 h2 := by
      intro w hw h1 h2
      subst hw
      exact hφ
    exact this _ (Category.comp_id _).symm _ _
  have key := etSec_arrow ((etalePullbackIdIso Λ X).hom.app F ≫ a) U U (𝟙 _) hh φ hφ' c
  have e0 := unit_conjugateEquiv Adjunction.id (etalePullbackPushAdj Λ (𝟙 X)) (etalePullbackIdIso Λ X).hom F
  rw [conjugateEquiv_pbId_eq_pushId_inv] at e0
  have e : (etalePullbackPushAdj Λ (𝟙 X)).homEquiv _ _ ((etalePullbackIdIso Λ X).hom.app F) = (pushId Λ X).inv.app F := by
    rw [Adjunction.homEquiv_unit]
    simpa using e0.symm
  rw [Adjunction.homEquiv_naturality_right, e] at key
  refine key.trans ?_
  have hL : etaleHomMk (V := (bcE (𝟙 X)).obj U) ((etaleBaseChange_isPullback (𝟙 X) U).lift (𝟙 _) (eh U) hh)
      ((etaleBaseChange_isPullback (𝟙 X) U).lift_snd _ _ _) ≫ (etaleBaseChangeIdIso X).hom.app U = 𝟙 U :=
    e_ext (by rw [e_comp_left, etaleBaseChangeIdIso_hom_left]; exact (etaleBaseChange_isPullback (𝟙 X) U).lift_fst _ _ _)
  generalize etaleHomMk (V := (bcE (𝟙 X)).obj U) ((etaleBaseChange_isPullback (𝟙 X) U).lift (𝟙 _) (eh U) hh)
      ((etaleBaseChange_isPullback (𝟙 X) U).lift_snd _ _ _) = ρ at hL
  generalize etSec F U c = s
  show G.obj.map ρ.op (a.hom.app (op ((bcE (𝟙 X)).obj U)) (((pushId Λ X).inv.app F).hom.app (op U) s)) = _
  rw [pushId_inv_app]
  have h1 := congr(($(a.hom.naturality ρ.op)).hom (F.obj.map ((etaleBaseChangeIdIso X).hom.app U).op s))
  have h2 : (F.obj.map ρ.op).hom (F.obj.map ((etaleBaseChangeIdIso X).hom.app U).op s) = s := by
    have e2 : F.obj.map ((etaleBaseChangeIdIso X).hom.app U).op ≫ F.obj.map ρ.op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, hL]
      exact CategoryTheory.Functor.map_id _ _
    exact congr(($e2).hom s)
  exact h1.symm.trans (congrArg (a.hom.app (op U)).hom h2)

end EtaleSectionMultiplication
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace EtaleSectionRestriction
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

theorem res_comp {X W W' : SmallScheme₂} {K : EtaleCohomologyTheory.D Λ X} (a : W ⟶ X) (ι : W' ⟶ W) (a' : W' ⟶ X) (h : ι ≫ a = a')
    (c : PullbackHypercohomologyAlong K a 0) (x : EtaleHypercohomology (done Λ W) 0) :
    PullbackHypercohomologyAlong.res (K := K) (c.comp x (𝟙 _) 0) ι a' h = (PullbackHypercohomologyAlong.res c ι a' h).comp ((DerivedArrowOver.u ι).act x 0) (𝟙 _) 0 := by
  apply DerivedArrowOver.act_inj ι
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_comp_u _ _ (add_zero 0),
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := 𝟙 W') (fg := ι) (efg := ι) _ _ (DerivedArrowOver.u ι) (by simp) (by simp) (by simp)
      (by omega) (by omega) (by omega),
    DerivedArrowOver.act_comp_u _ _ (add_zero 0),
    ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := ι) (fg := ι) (efg := ι) _ (DerivedArrowOver.u ι) x (by simp) (by simp) (by simp)
      (by omega) (by omega) (by omega),
    DerivedArrowOver.act_comp_u _ _ (add_zero 0),
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := ι) (fg := 𝟙 W) (efg := ι) _ c x (by simp) (by simp) (by simp)
      (by omega) (by omega) (by omega)]

theorem u_act_const {W W' : SmallScheme₂} (ι : W' ⟶ W) (x : EtaleHypercohomology (done Λ W) 0) (r : Λ)
    (h : ∀ w, lcEquiv W (ModuleCat.of Λ Λ) x (ι w) = r) :
    (DerivedArrowOver.u ι).act x 0 = r • DerivedArrowOver.id (done Λ W') := by
  apply (lcEquiv W' (ModuleCat.of Λ Λ)).injective
  ext w
  have e1 : lcEquiv W' (ModuleCat.of Λ Λ) ((DerivedArrowOver.cst ι (ModuleCat.of Λ Λ)).act x 0) w = _ := lcEquiv_act ι _ x w
  refine e1.trans ?_
  rw [h, map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id]
  simp

theorem etSec_comp (q : LocalHomeoOver T) (V : (SpecContinuousFunctions T).Etale) (c : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ q) (eh V) 0) (x : EtaleHypercohomology (done Λ V.left) 0)
    (v : CPt V) :
    (show goodSub Λ q V from etSec (P Λ q) V (c.comp x (𝟙 _) 0)).1 v =
      lcEquiv V.left (ModuleCat.of Λ Λ) x (v.1 (IsLocalRing.closedPoint ℂ)) •
        (show goodSub Λ q V from etSec (P Λ q) V c).1 v := by
  set L := lcEquiv V.left (ModuleCat.of Λ Λ) x with hL
  set r := L (v.1 (IsLocalRing.closedPoint ℂ)) with hr
  let W : V.left.Opens := ⟨{y | L y = r}, L.isLocallyConstant.isOpen_fiber r⟩
  let Wk : (SpecContinuousFunctions T).Etale := Scheme.Etale.mk (W.ι ≫ eh V)
  have hWe : (W.ι ≫ eh V : (W : SmallScheme₂) ⟶ SpecContinuousFunctions T) = eh Wk := (eh_etale_mk _).symm
  let a : Wk ⟶ V := etaleHomMk (U := Wk) (V := V) W.ι hWe
  have hal : a.left = W.ι := eMk_left _ _
  have hmem : ∀ w : Wk.left, L (a.left w) = r := fun w => by
    rw [hal]
    exact (w : (W : SmallScheme₂)).2
  have hrng : Set.range v.1 ⊆ Set.range W.ι := by
    rintro _ ⟨p, rfl⟩
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [hp, Scheme.Opens.range_ι]
    exact hr.symm
  let v₁ : Sp ℂ ⟶ (W : SmallScheme₂) := IsOpenImmersion.lift W.ι v.1 hrng
  have hv₁ : v₁ ≫ W.ι = v.1 := IsOpenImmersion.lift_fac _ _ _
  let v' : CPt Wk := ⟨v₁, v.tp, by
    have : v₁ ≫ eh Wk = evalPoint v.tp := by rw [← hWe, ← Category.assoc, hv₁, v.complexPoint_comp_eq_evalPoint]
    exact this⟩
  have hv' : CPt.map a v' = v := Subtype.ext (by
    show v₁ ≫ a.left = v.1
    rw [hal, hv₁])
  have h1 := etSec_res (P Λ q) a (c.comp x (𝟙 _) 0)
  have h2 := etSec_res (P Λ q) a c
  rw [res_comp (eh V) a.left (eh Wk) (e_w a) c x, u_act_const a.left x r hmem, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id, map_smul, h2] at h1
  have h3 := congrArg (fun z : goodSub Λ q Wk => z.1 v') h1
  have h4 : ∀ s : goodSub Λ q V, (show goodSub Λ q Wk from (P Λ q).obj.map a.op s).1 v' = s.1 v := fun s => by
    show s.1 (CPt.map a v') = _
    rw [hv']
  exact ((h4 _).symm.trans h3.symm).trans (congrArg (r • ·) (h4 _))

end EtaleSectionRestriction
end UniformisedCohomology
end
end
