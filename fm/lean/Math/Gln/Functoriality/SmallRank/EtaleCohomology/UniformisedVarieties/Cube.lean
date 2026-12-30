import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.AugmentedComplex
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.CartesianArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace FibrewiseLongExactSequence
open SheafMapCohomologyBijective AugmentedSheafComplex
variable {Λ : Type} [CommRing Λ]

theorem subsingleton_cohomology_of_isZero₅ {X : SmallScheme₂} {K : D Λ X} (h : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  rw [sub_iff_3a]
  intro g
  exact ((shiftFunctor _ n).map_isZero h).eq_of_tgt _ _

theorem isZero_derivedEtalePullback_single₂ {X Y : SmallScheme₂} (f : X ⟶ Y) (F : Sh Λ Y) (h : IsZero ((pb Λ f).obj F)) :
    IsZero ((derivedEtalePullback Λ f).obj ((singleTerm₂ Λ _).obj F)) :=
  ((singleTerm₂ Λ _).map_isZero h).of_iso (((pb Λ f).mapDerivedCategorySingleFunctor 0).app _)

theorem b_bij {X : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) (m k : ℤ) (hk : 1 + m = k)
    (h₁ : Subsingleton (EtaleHypercohomology K₁ m)) (h₂ : Subsingleton (EtaleHypercohomology K₁ k)) : Function.Bijective (R.b.actLinearMap m m) := by
  refine ⟨?_, b_surj R m k hk h₂⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨y, hy⟩ := exB R m x hx
  rw [← hy, Subsingleton.elim y 0]
  exact (R.a.actLinearMap m m).map_zero

theorem shortExact_kernel_image₂ {X : SmallScheme₂} {A B : Sh Λ X} (e : A ⟶ B) :
    (ShortComplex.mk (kernel.ι e) (factorThruImage e) (by
      rw [← cancel_mono (image.ι e)]; simp)).ShortExact := by
  refine { exact := ?_ }
  let φ : ShortComplex.mk (kernel.ι e) (factorThruImage e) (by rw [← cancel_mono (image.ι e)]; simp) ⟶
      ShortComplex.mk (kernel.ι e) e (by simp) := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι _ }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel _)

variable {T : Type} [TopologicalSpace T] [CHaus T]

theorem mono_pullback_of_mono_stalk {F G : Sh Λ (SpecContinuousFunctions T)} (a : F ⟶ G) (t : T) (h : Mono ((stalk Λ (evalPoint t)).map a)) :
    Mono ((pb Λ (evalPoint t)).map a) := by
  let S := ShortComplex.mk (0 : (0 : Sh Λ (SpecContinuousFunctions T)) ⟶ F) a zero_comp
  have h1 : (S.map (stalk Λ (evalPoint t))).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hinj := (ModuleCat.mono_iff_injective _).1 h
    exact ⟨0, (map_zero _).trans (hinj (hx.trans (map_zero _).symm)).symm⟩
  exact (ShortComplex.exact_iff_mono _ (Functor.map_zero _ _ _)).1 (StalkwiseIsomorphism.exact_pullback_of_exact_stalk S t h1)

theorem epi_pullback_of_epi_stalk {F G : Sh Λ (SpecContinuousFunctions T)} (a : F ⟶ G) (t : T) (h : Epi ((stalk Λ (evalPoint t)).map a)) :
    Epi ((pb Λ (evalPoint t)).map a) := by
  let S := ShortComplex.mk a (0 : G ⟶ (0 : Sh Λ (SpecContinuousFunctions T))) comp_zero
  have h1 : (S.map (stalk Λ (evalPoint t))).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x _
    exact (ModuleCat.epi_iff_surjective _).1 h x
  exact (ShortComplex.exact_iff_epi _ (Functor.map_zero _ _ _)).1 (StalkwiseIsomorphism.exact_pullback_of_exact_stalk S t h1)

theorem stalk_inj {q q' : LocalHomeoOver T} (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) (hF) (t : T)
    (h : ∀ x ∈ Fib (Λ := Λ) q t, F x = 0 → x = 0) : Mono ((stalk Λ (evalPoint t)).map (pHom F hF)) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro z hz
  have h1 := FreeSheafStalks.stalkEquiv_pHom (Λ := Λ) F hF t z
  rw [hz, map_zero] at h1
  have h2 := h _ (FreeSheafStalks.stalkEquiv Λ q t z).2 (by simpa using h1.symm)
  exact (FreeSheafStalks.stalkEquiv Λ q t).map_eq_zero_iff.1 (Subtype.ext h2)

theorem stalk_surj {q q' : LocalHomeoOver T} (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) (hF) (t : T)
    (h : ∀ y ∈ Fib (Λ := Λ) q' t, ∃ x ∈ Fib (Λ := Λ) q t, F x = y) : Epi ((stalk Λ (evalPoint t)).map (pHom F hF)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro y
  obtain ⟨x, hx, hxy⟩ := h _ (FreeSheafStalks.stalkEquiv Λ q' t y).2
  refine ⟨(FreeSheafStalks.stalkEquiv Λ q t).symm ⟨x, hx⟩, (FreeSheafStalks.stalkEquiv Λ q' t).injective (Subtype.ext ?_)⟩
  rw [FreeSheafStalks.stalkEquiv_pHom, LinearEquiv.apply_symm_apply]
  exact hxy

theorem ker_van (hCP : VanishingOfZeroAtClosedPoints Λ) {A B : Sh Λ (SpecContinuousFunctions T)} (f : A ⟶ B) (hm : ∀ t : T, Mono ((pb Λ (evalPoint t)).map f)) (n : ℤ) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj (kernel f)) n) := by
  refine hCP T _ (bounded_single₂ _) (fun t => isZero_derivedEtalePullback_single₂ _ _ ?_) n
  have hS' := (shortExact_kernel_image₂ f).map_of_exact (pb Λ (evalPoint t))
  have := hS'.mono_f
  have := hm t
  have h1 : Mono ((pb Λ (evalPoint t)).map (factorThruImage f)) :=
    mono_of_mono_fac (show (pb Λ (evalPoint t)).map (factorThruImage f) ≫ (pb Λ (evalPoint t)).map (image.ι f) = (pb Λ (evalPoint t)).map f by
      rw [← Functor.map_comp, image.fac])
  have h2 : (pb Λ (evalPoint t)).map (kernel.ι f) = 0 := by
    rw [← cancel_mono ((pb Λ (evalPoint t)).map (factorThruImage f)), ← Functor.map_comp, zero_comp]
    have : kernel.ι f ≫ factorThruImage f = 0 := by rw [← cancel_mono (image.ι f)]; simp
    rw [this, Functor.map_zero]
  exact IsZero.of_mono_eq_zero _ h2

theorem bijective_actL_of_mono_at_closedPoints (hCP : VanishingOfZeroAtClosedPoints Λ) {A B : Sh Λ (SpecContinuousFunctions T)} (f : A ⟶ B) (hm : ∀ t : T, Mono ((pb Λ (evalPoint t)).map f)) (k : ℤ) :
    Function.Bijective ((Tri.ofSES (shortExact_kernel_image₂ f)).b.actLinearMap k k) :=
  b_bij _ k (1 + k) rfl (ker_van hCP f hm _) (ker_van hCP f hm _)

theorem connecting_equiv_of_shortExact_at_closedPoints (hCP : VanishingOfZeroAtClosedPoints Λ) {A₁ A₂ A₃ : Sh Λ (SpecContinuousFunctions T)} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (w : f ≫ g = 0)
    (hm : ∀ t : T, Mono ((pb Λ (evalPoint t)).map f))
    (hx : ∀ t : T, ((ShortComplex.mk f g w).map (pb Λ (evalPoint t))).Exact)
    (he : ∀ t : T, Epi ((pb Λ (evalPoint t)).map g))
    (h₂ : ∀ m, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj A₂) m)) (m k : ℤ) (hk : 1 + m = k) :
    Nonempty (EtaleHypercohomology ((singleTerm₂ Λ _).obj A₃) m ≃ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ _).obj A₁) k) := by
  have b1 : Function.Bijective (shAct (image.ι g) m) := by
    refine shAct_bij hCP _ (fun t => ?_) m
    have := he t
    exact epi_of_epi_fac (f := (pb Λ (evalPoint t)).map (factorThruImage g)) (by rw [← Functor.map_comp, image.fac])
  let R1 := Tri.ofSES (shortExact_kernel_image₂ g)
  have b2 : Function.Bijective (R1.c.actLinearMap m k hk) := ⟨c_inj R1 m k hk (h₂ _), c_surj R1 m k hk (h₂ _)⟩
  have hz : image.ι f ≫ g = 0 := by rw [← cancel_epi (factorThruImage f), image.fac_assoc, comp_zero, w]
  let j : image f ⟶ kernel g := kernel.lift _ (image.ι f) hz
  have : Mono j := mono_of_mono_fac (kernel.lift_ι _ _ _)
  have b3 : Function.Bijective (shAct j k) :=
    shAct_bij hCP _ (fun t => epi_map_lift _ _ _ _ _ (kernel.lift_ι _ _ _) (hx t)) k
  let R2 := Tri.ofSES (shortExact_kernel_image₂ f)
  have b4 : Function.Bijective (R2.b.actLinearMap k k) := bijective_actL_of_mono_at_closedPoints hCP f hm k
  exact ⟨(LinearEquiv.ofBijective _ b1).symm ≪≫ₗ LinearEquiv.ofBijective _ b2 ≪≫ₗ
    (LinearEquiv.ofBijective _ b3).symm ≪≫ₗ (LinearEquiv.ofBijective _ b4).symm⟩

end FibrewiseLongExactSequence
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace IntervalFibreMaps
open FibrewiseLongExactSequence
variable {Λ : Type} [CommRing Λ] {T T' T'' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  [TopologicalSpace T''] [CHaus T'']

theorem rho_fac (hR : StRes Λ) (hA : ClosedPointIsoCriterion Λ) (φ : C(T', T)) (q : LocalHomeoOver T) :
    ∃ α : DerivedArrowOver (𝟙 (SpecContinuousFunctions T')) 0 (LocalHomeoSheafComplex Λ (q.pull φ)) ((derivedEtalePullback Λ (spc φ)).obj (LocalHomeoSheafComplex Λ q)), α.Acyc ∧
      α.comp (DerivedArrowOver.cartesianArrow (spc φ) (LocalHomeoSheafComplex Λ q)) (spc φ) 0 = rhoArrow φ q := by
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (spc φ) (LocalHomeoSheafComplex Λ q)).bij (𝟙 _) (spc φ) (Category.id_comp _) 0 0 rfl
    (LocalHomeoSheafComplex Λ (q.pull φ))).2 (rhoArrow φ q)
  simp only at hα
  refine ⟨α, hA T' 0 _ _ α (bounded_single₂ _) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_single₂ _)) fun t => ?_, hα⟩
  have h1 := hR T T' φ q t
  rw [← hα, ← DerivedArrowOver.comp_assoc _ α _ (rfl : evalPoint t ≫ 𝟙 _ = _) (Category.id_comp _) (by simp) (zero_add 0) (zero_add 0)
    (zero_add 0)] at h1
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)

def HasIntervalFibres (p : C(T', T)) : Prop :=
  ∀ t, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CHaus Y) (_ : ConnectedSpace Y) (ι : C(Y, T')) (φ : C(Y, ℝ)),
    Function.Injective ι ∧ Set.range ι = p ⁻¹' {t} ∧ Function.Injective φ

theorem rho_acyc (hP : StProj Λ) (hR : StRes Λ) (hA : ClosedPointIsoCriterion Λ) (p : C(T', T)) (hp : HasIntervalFibres p) (q : LocalHomeoOver T) :
    (rhoArrow (Λ := Λ) p q).Acyc := by
  obtain ⟨α, ha, hα⟩ := rho_fac hR hA p q
  rw [← hα]
  exact DerivedArrowOver.Acyc.comp ha (hP T T' p hp _ (bounded_single₂ _)) _ _

theorem cartesianAtClosedPoints_comp {φ : C(T'', T')} {ψ : C(T', T)} {K : D Λ (SpecContinuousFunctions T'')} {L : D Λ (SpecContinuousFunctions T')} {M : D Λ (SpecContinuousFunctions T)}
    {a : DerivedArrowOver (spc φ) 0 K L} {b : DerivedArrowOver (spc ψ) 0 L M} (ha : CartesianAtClosedPoints a) (hb : CartesianAtClosedPoints b) {fg : SpecContinuousFunctions T'' ⟶ SpecContinuousFunctions T}
    (h : spc φ ≫ spc ψ = fg) : CartesianAtClosedPoints (a.comp b fg 0 h) := by
  intro t
  have h0 : 𝟙 (Sp ℂ) ≫ evalPoint (φ t) = evalPoint t ≫ spc φ := by rw [Category.id_comp, evc_comp_spc]
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint (φ t)) L).bij (𝟙 _) (evalPoint t ≫ spc φ) h0 0 0 rfl
    ((derivedEtalePullback Λ (evalPoint t)).obj K)).2 ((DerivedArrowOver.cartesianArrow (evalPoint t) K).comp a (evalPoint t ≫ spc φ) 0)
  simp only at hβ
  have hc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ ha t) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have e1 : (DerivedArrowOver.cartesianArrow (evalPoint t) K).comp (a.comp b fg 0 h) (evalPoint t ≫ fg) 0 =
      ((DerivedArrowOver.cartesianArrow (evalPoint t) K).comp a (evalPoint t ≫ spc φ) 0).comp b (evalPoint t ≫ fg) 0 (by rw [Category.assoc, h]) :=
    (DerivedArrowOver.comp_assoc _ _ _ rfl h (by rw [Category.assoc, h]) (zero_add 0) (zero_add 0) (zero_add 0)).symm
  have e2 : (β.comp (DerivedArrowOver.cartesianArrow (evalPoint (φ t)) L) (evalPoint t ≫ spc φ) 0 h0).comp b (evalPoint t ≫ fg) 0 (by rw [Category.assoc, h]) =
      β.comp ((DerivedArrowOver.cartesianArrow (evalPoint (φ t)) L).comp b (evalPoint (φ t) ≫ spc ψ) 0) (evalPoint t ≫ fg) 0
        (by rw [Category.id_comp, ← evc_comp_spc, Category.assoc, h]) :=
    DerivedArrowOver.comp_assoc _ _ _ h0 rfl (by rw [Category.assoc, h]) (zero_add 0) (zero_add 0) (zero_add 0)
  rw [e1, ← hβ, e2]
  exact hc.comp (hb (φ t)) _ _

theorem van_empty (hCP : VanishingOfZeroAtClosedPoints Λ) (q : LocalHomeoOver T) (h : ∀ t, q.q ⁻¹' {t} = ∅) (m : ℤ) : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ q) m) :=
  hCP T _ (bounded_single₂ _) (fun t => isZero_derivedEtalePullback_single₂ _ _ ((isZero_pb_iff_isZero_stalk (evalPoint t) (P Λ q)).2
    (FreeSheafStalks.stalk_isZero (Λ := Λ) _ (h t)))) m

end IntervalFibreMaps
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace PointCohomology
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

theorem pt_van (hD : CohDimTotallyDisconnected Λ) [Subsingleton T] (q : LocalHomeoOver T) (m : ℤ) (hm : m ≠ 0) : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ q) m) := by
  rcases lt_or_gt_of_ne hm with h | h
  · exact subsingleton_hypercohomology_neg _ h
  · have : TotallyDisconnectedSpace T := inferInstance
    exact hD T (P Λ q) m (by exact_mod_cast h)

def topPt (t : T) : CPt (top (SpecContinuousFunctions T)) := ⟨evalPoint t, t, Category.comp_id _⟩

theorem pt_equiv [Subsingleton T] (t₀ : T) (q : LocalHomeoOver T) (e₀ : q.E) [Subsingleton q.E] :
    Nonempty (EtaleHypercohomology (LocalHomeoSheafComplex Λ q) 0 ≃ₗ[Λ] Λ) := by
  let L : goodSub Λ q (top (SpecContinuousFunctions T)) →ₗ[Λ] Λ :=
    { toFun := fun f => f.1 (topPt t₀) e₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : ∀ v : CPt (top (SpecContinuousFunctions T)), v = topPt t₀ := fun v => by
    apply Subtype.ext
    have := v.complexPoint_comp_eq_evalPoint
    have e : v.tp = t₀ := Subsingleton.elim _ _
    rw [e] at this
    exact (Category.comp_id _).symm.trans this
  have hb : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro f hf
      apply Subtype.ext
      funext v
      rw [hv v]
      ext e
      rw [Subsingleton.elim e e₀]
      exact hf
    · intro r
      refine ⟨⟨fun _ => Finsupp.single e₀ r, fun v₀ => ⟨Set.univ, Set.univ, 1, fun _ _ => e₀, fun _ => r, isOpen_univ,
        trivial, isOpen_univ, fun _ _ => trivial, fun _ => ⟨continuousOn_const, fun t _ => Subsingleton.elim _ _⟩,
        fun v _ => by simp⟩⟩, ?_⟩
      show (Finsupp.single e₀ r) e₀ = r
      simp
  exact ⟨(h0Equiv (P Λ q)) ≪≫ₗ LinearEquiv.ofBijective L hb⟩

end PointCohomology
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace UnitPointArrow
instance : CHaus Unit := {}
instance : CHaus Empty := {}
open FibrewiseLongExactSequence IntervalFibreMaps SheafMapCohomologyBijective
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

abbrev unitLocalHomeo : LocalHomeoOver Unit := ⟨Unit, id, (Homeomorph.refl Unit).isLocalHomeomorph⟩
abbrev toU (T : Type) [TopologicalSpace T] : C(T, Unit) := ContinuousMap.const _ ()
abbrev ptI (t₀ : T) : C(Unit, T) := ContinuousMap.const _ t₀
abbrev IdentityLocalHomeo (T : Type) [TopologicalSpace T] : LocalHomeoOver T := unitLocalHomeo.pull (toU T)

theorem spc_ptI_comp_spc_toU (t₀ : T) : spc (ptI t₀) ≫ spc (toU T) = 𝟙 _ := by
  rw [spc_comp_spc, show (toU T).comp (ptI t₀) = ContinuousMap.id Unit from ContinuousMap.ext fun _ => rfl, spc_id_eq_id]

theorem rho_pt_acyc (hP : StProj Λ) (hR : StRes Λ) (hA : ClosedPointIsoCriterion Λ) (hp : HasIntervalFibres (toU T)) (t₀ : T) :
    (rhoArrow (Λ := Λ) (ptI t₀) (IdentityLocalHomeo T)).Acyc := by
  have hc := hA Unit 0 _ _ ((rhoArrow (Λ := Λ) (ptI t₀) (IdentityLocalHomeo T)).comp (rhoArrow (toU T) unitLocalHomeo) (𝟙 _) 0 (spc_ptI_comp_spc_toU t₀))
    (bounded_single₂ _) (bounded_single₂ _) (cartesianAtClosedPoints_comp (hR T Unit (ptI t₀) (IdentityLocalHomeo T)) (hR Unit T (toU T) unitLocalHomeo) (spc_ptI_comp_spc_toU t₀))
  exact DerivedArrowOver.Acyc.of_comp_right _ _ hc (rho_acyc hP hR hA _ hp _)

instance instIsIsoStcUnit : IsIso (specStructureMap Unit) := by
  refine ⟨evalPoint (), ?_, evalPoint_comp_structMap ()⟩
  unfold evalPoint specStructureMap specMapOfRingHom₂
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

theorem isCartesianOfDegree_of_cIso {Y : SmallScheme₂} {f : SpecContinuousFunctions Unit ⟶ Y} {n : ℤ} {K : D Λ (SpecContinuousFunctions Unit)} {L : D Λ Y} (a : DerivedArrowOver f n K L)
    (h : CartesianAtClosedPoints a) : a.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_closed (specStructureMap Unit) a fun x hx => ?_
  have e : x = evalPoint () := by rw [← cancel_mono (specStructureMap Unit), hx, evalPoint_comp_structMap]
  subst e
  exact h ()

variable (q : LocalHomeoOver T)

def cW (x : q.E) : (IdentityLocalHomeo T).E := ⟨(q.q x, ()), rfl⟩
theorem continuous_cW : Continuous (cW q) := Continuous.subtype_mk (q.loc.continuous.prodMk continuous_const) _
def gW : P Λ q ⟶ P Λ (IdentityLocalHomeo T) := freeSheafPushforward (cW q) (continuous_cW q) fun _ => rfl
abbrev mI : image (gW (Λ := Λ) q) ⟶ P Λ (IdentityLocalHomeo T) := image.ι (gW q)
abbrev CokernelSheaf : Sh Λ (SpecContinuousFunctions T) := cokernel (mI (Λ := Λ) q)
theorem hSq : (ShortComplex.mk (mI (Λ := Λ) q) (cokernel.π _) (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

variable {q} {t₀ : T} (hne : ∀ x, q.q x ≠ t₀)
include hne

theorem fibreRestrict_comp_lmapDomain_eq_zero (u : Unit) : fibreRestrict Λ (ptI t₀) (IdentityLocalHomeo T) u ∘ₗ Finsupp.lmapDomain Λ Λ (cW q) = 0 := by
  refine Finsupp.lhom_ext fun x r => ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LocalHomeoPullback.fibreRestrict_single,
    LinearMap.zero_apply]
  rw [dif_neg fun h => hne x h.symm]
  rfl

theorem cylinderMap_rho : gW (Λ := Λ) q ≫ rho (ptI t₀) (IdentityLocalHomeo T) = 0 := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext w
  exact LinearMap.congr_fun (fibreRestrict_comp_lmapDomain_eq_zero hne w.tp) _

theorem cubeIntermediateMap_rho : mI (Λ := Λ) q ≫ rho (ptI t₀) (IdentityLocalHomeo T) = 0 := by
  rw [← cancel_epi (factorThruImage (gW (Λ := Λ) q)), image.fac_assoc, comp_zero, cylinderMap_rho hne]

def cokernelRestrictToPoint : CokernelSheaf (Λ := Λ) q ⟶ (push Λ (spc (ptI t₀))).obj (P Λ ((IdentityLocalHomeo T).pull (ptI t₀))) :=
  cokernel.desc _ (rho (ptI t₀) (IdentityLocalHomeo T)) (cubeIntermediateMap_rho hne)
def aQ : DerivedArrowOver (spc (ptI t₀)) 0 (LocalHomeoSheafComplex Λ ((IdentityLocalHomeo T).pull (ptI t₀))) ((singleTerm₂ Λ _).obj (CokernelSheaf (Λ := Λ) q)) :=
  DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc (ptI t₀))).homEquiv _ _).symm (cokernelRestrictToPoint hne))

theorem cubeAuxMap_b : (aQ (Λ := Λ) hne).comp (Tri.ofSES (hSq (Λ := Λ) q)).b (spc (ptI t₀)) 0 = rhoArrow (ptI t₀) (IdentityLocalHomeo T) := by
  show (DerivedArrowOver.ofSh _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (cokernel.π _))) _ 0 = DerivedArrowOver.ofSh _
  rw [ofSh_comp_ofD_single_map, ← Adjunction.homEquiv_naturality_left_symm, cokernelRestrictToPoint, cokernel.π_desc]

theorem aQ_cartesian (hR : StRes Λ) : (aQ (Λ := Λ) hne).IsCartesianOfDegree := by
  have h0 : (rhoArrow (Λ := Λ) (ptI t₀) (IdentityLocalHomeo T)).IsCartesianOfDegree := isCartesianOfDegree_of_cIso _ (hR _ _ _ _)
  have hi := (DerivedArrowOver.ofSh_isCartesianOfDegree _).1 h0
  rw [show rho (Λ := Λ) (ptI t₀) (IdentityLocalHomeo T) = cokernel.π (mI (Λ := Λ) q) ≫ cokernelRestrictToPoint hne by rw [cokernelRestrictToPoint, cokernel.π_desc],
    Adjunction.homEquiv_naturality_left_symm] at hi
  have : Epi ((pb Λ (spc (ptI t₀))).map (cokernel.π (mI (Λ := Λ) q))) :=
    ((hSq (Λ := Λ) q).map_of_exact (pb Λ (spc (ptI t₀)))).epi_g
  have : Mono ((pb Λ (spc (ptI t₀))).map (cokernel.π (mI (Λ := Λ) q))) :=
    @mono_of_mono _ _ _ _ _ _ (((etalePullbackPushAdj Λ _).homEquiv _ _).symm (cokernelRestrictToPoint hne)) (@IsIso.mono_of_iso _ _ _ _ _ hi)
  have : IsIso ((pb Λ (spc (ptI t₀))).map (cokernel.π (mI (Λ := Λ) q))) := isIso_of_mono_of_epi _
  exact (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (IsIso.of_isIso_comp_left ((pb Λ _).map (cokernel.π (mI (Λ := Λ) q))) _)

end UnitPointArrow
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace ComplementVanishing
open FibrewiseLongExactSequence IntervalFibreMaps UnitPointArrow SheafMapCohomologyBijective
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

theorem bij_sub {A B : Type*} [Zero A] (f : A → B) [Subsingleton A] [Subsingleton B] : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem empty_zero (K : D Λ (SpecContinuousFunctions Empty)) : IsZero K := by
  refine isZero_of_small K fun x _ => False.elim ?_
  have p : PrimeSpectrum C(Empty, ℂ) := x.x (IsLocalRing.closedPoint x.Ω)
  have : Subsingleton C(Empty, ℂ) := ⟨fun a b => ContinuousMap.ext fun e => e.elim⟩
  exact p.2.ne_top (Subsingleton.elim _ _)

variable {q : LocalHomeoOver T} {t₀ : T} (hinj : Function.Injective q.q) (hr : ∀ y, y ∈ Set.range q.q ↔ y ≠ t₀)
include hinj

theorem cW_injective : Function.Injective (cW q) := fun x y h =>
  hinj (congrArg (fun w : (IdentityLocalHomeo T).E => w.1.1) h)

theorem mono_pullback_gW (t : T) : Mono ((pb Λ (evalPoint t)).map (gW (Λ := Λ) q)) := by
  refine mono_pullback_of_mono_stalk _ t (stalk_inj (Finsupp.lmapDomain Λ Λ (cW q)) (good_mapDomain (cW q) (continuous_cW q) fun _ => rfl) t
    fun x _ hx => ?_)
  exact Finsupp.mapDomain_injective (cW_injective hinj) (hx.trans Finsupp.mapDomain_zero.symm)

include hr

theorem epi_pullback_gW_of_ne (t : T) (ht : t ≠ t₀) : Epi ((pb Λ (evalPoint t)).map (gW (Λ := Λ) q)) := by
  refine epi_pullback_of_epi_stalk _ t (stalk_surj (Finsupp.lmapDomain Λ Λ (cW q)) (good_mapDomain (cW q) (continuous_cW q) fun _ => rfl) t
    fun y hy => ?_)
  obtain ⟨x, rfl⟩ := (hr t).2 ht
  refine ⟨Finsupp.single x (y (cW q x)), ?_, ?_⟩
  · exact Finsupp.single_mem_supported _ _ rfl
  · have hs : y.support ⊆ {cW q x} := fun w hw => by
      have h1 : (IdentityLocalHomeo T).q w = q.q x := hy hw
      exact Finset.mem_singleton.2 (Subtype.ext (Prod.ext h1 rfl))
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact (Finsupp.support_subset_singleton.1 hs).symm

theorem Q_zero (t : T) (ht : t ≠ t₀) : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj (CokernelSheaf (Λ := Λ) q))) := by
  refine isZero_derivedEtalePullback_single₂ _ _ ?_
  have := epi_pullback_gW_of_ne (Λ := Λ) hinj hr t ht
  have h1 : Epi ((pb Λ (evalPoint t)).map (mI (Λ := Λ) q)) :=
    epi_of_epi_fac (f := (pb Λ (evalPoint t)).map (factorThruImage (gW (Λ := Λ) q))) (by rw [← Functor.map_comp, image.fac])
  have hS' := (hSq (Λ := Λ) q).map_of_exact (pb Λ (evalPoint t))
  have : Epi ((pb Λ (evalPoint t)).map (cokernel.π (mI (Λ := Λ) q))) := hS'.epi_g
  have hz : (pb Λ (evalPoint t)).map (cokernel.π (mI (Λ := Λ) q)) = 0 := by
    rw [← cancel_epi ((pb Λ (evalPoint t)).map (mI (Λ := Λ) q)), ← Functor.map_comp, cokernel.condition, Functor.map_zero,
      comp_zero]
  exact IsZero.of_epi_eq_zero _ hz

theorem aQ_acyclic (hR : StRes Λ) (hAC : TopologicalProperBaseChange Λ) : (aQ (Λ := Λ) (fun x => (hr _).1 ⟨x, rfl⟩ : ∀ x, q.q x ≠ t₀)).Acyc := by
  have hne : ∀ x, q.q x ≠ t₀ := fun x => (hr _).1 ⟨x, rfl⟩
  refine hAC T Unit (ptI t₀) 0 _ _ _ (bounded_single₂ _) (bounded_single₂ _) fun t => ?_
  by_cases ht : t = t₀
  · subst ht
    refine ⟨Unit, inferInstance, inferInstance, ContinuousMap.id _, fun _ _ _ => rfl, ?_, fun h b hb => ?_⟩
    · ext u; simp
    · have h1 : (b.comp (DerivedArrowOver.cartesianArrow (evalPoint t) _) (specStructureMap Unit ≫ evalPoint t) 0).IsCartesianOfDegree := by
        rw [hb]
        exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (aQ_cartesian hne hR) _ _
      have h2 : b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree b).2 h2).acyc
  · refine ⟨Empty, inferInstance, inferInstance, ⟨Empty.elim, continuous_of_discreteTopology⟩,
      fun e => e.elim, ?_, fun h b hb => ?_⟩
    · ext u
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, IsEmpty.exists_iff, false_iff]
      exact fun hu => ht hu.symm
    · intro n k hk
      have := subsingleton_cohomology_of_isZero₅ (Q_zero (Λ := Λ) hinj hr t ht) n
      have := subsingleton_cohomology_of_isZero₅ (empty_zero ((derivedEtalePullback Λ (spc ⟨Empty.elim, continuous_of_discreteTopology⟩)).obj (LocalHomeoSheafComplex Λ ((IdentityLocalHomeo T).pull (ptI t₀))))) k
      exact bij_sub _

theorem compl_van (hCP : VanishingOfZeroAtClosedPoints Λ) (hP : StProj Λ) (hR : StRes Λ) (hA : ClosedPointIsoCriterion Λ) (hAC : TopologicalProperBaseChange Λ) (hp : HasIntervalFibres (toU T))
    (m : ℤ) : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ q) m) := by
  have hne : ∀ x, q.q x ≠ t₀ := fun x => (hr _).1 ⟨x, rfl⟩
  have hac : ((aQ (Λ := Λ) hne).comp (Tri.ofSES (hSq (Λ := Λ) q)).b (spc (ptI t₀)) 0).Acyc := by
    rw [cubeAuxMap_b hne]; exact rho_pt_acyc hP hR hA hp t₀
  have hb : (Tri.ofSES (hSq (Λ := Λ) q)).b.Acyc := DerivedArrowOver.Acyc.of_comp_left _ _ hac (aQ_acyclic hinj hr hR hAC)
  have key : ∀ (k : ℤ) (x : EtaleHypercohomology ((singleTerm₂ Λ _).obj (image (gW (Λ := Λ) q))) k), x = 0 := fun k x => by
    have h1 : (Tri.ofSES (hSq (Λ := Λ) q)).a.act x k = 0 := by
      apply (hb k k (zero_add k)).1
      show DerivedArrowOver.act _ (DerivedArrowOver.act _ x k) k = DerivedArrowOver.act _ 0 k
      rw [ba (Tri.ofSES (hSq (Λ := Λ) q)) k x]
      exact ((Tri.ofSES (hSq (Λ := Λ) q)).b.actLinearMap k k).map_zero.symm
    obtain ⟨y, hy⟩ := exA (Tri.ofSES (hSq (Λ := Λ) q)) (k - 1) k (by omega) x h1
    obtain ⟨z, hz⟩ := (hb (k - 1) (k - 1) (zero_add _)).2 y
    simp only at hz
    rw [← hy, ← hz, cb (Tri.ofSES (hSq (Λ := Λ) q)) (k - 1) k (by omega) z]
  have : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj (image (gW (Λ := Λ) q))) m) :=
    ⟨fun a b => (key m a).trans (key m b).symm⟩
  exact (bijective_actL_of_mono_at_closedPoints hCP (gW (Λ := Λ) q) (mono_pullback_gW hinj) m).1.subsingleton

end ComplementVanishing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace OpenPartProjection
open FibrewiseLongExactSequence IntervalFibreMaps
variable {Λ : Type} [CommRing Λ]

abbrev openPartLocalHomeo {T : Type} [TopologicalSpace T] (q : LocalHomeoOver T) (U : Set q.E) (hU : IsOpen U) : LocalHomeoOver T :=
  ⟨U, q.q ∘ Subtype.val, q.loc.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩

variable (n : ℕ)

def prj : C(Cube (n + 1), Cube n) := ⟨Fin.tail, continuous_pi fun _ => continuous_apply _⟩
abbrev OpenCubeCylinder : LocalHomeoOver (Cube (n + 1)) := (openCubeLocalHomeo n).pull (prj n)

variable {n}

def xc (w : (OpenCubeCylinder n).E) : ℝ := (w.1.1 0 : Set.Icc (-1 : ℝ) 1)

theorem continuous_cylinderCoord : Continuous (xc (n := n)) :=
  continuous_subtype_val.comp ((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val))

theorem cylinderCoord_mem_Icc (w : (OpenCubeCylinder n).E) : -1 ≤ xc w ∧ xc w ≤ 1 := (w.1.1 0).2

variable (n)

abbrev LowerHalfOpenCylinder : LocalHomeoOver (Cube (n + 1)) := openPartLocalHomeo (OpenCubeCylinder n) {w | xc w < 1} (isOpen_lt continuous_cylinderCoord continuous_const)
abbrev UpperHalfOpenCylinder : LocalHomeoOver (Cube (n + 1)) := openPartLocalHomeo (OpenCubeCylinder n) {w | -1 < xc w} (isOpen_lt continuous_const continuous_cylinderCoord)
abbrev HalfOpenCylinder (b : Bool) : LocalHomeoOver (Cube (n + 1)) := bif b then LowerHalfOpenCylinder n else UpperHalfOpenCylinder n
abbrev HalfCylinderDisjointUnion : LocalHomeoOver (Cube (n + 1)) := LocalHomeoOver.sigma (HalfOpenCylinder n)
abbrev OpenCubeOver : LocalHomeoOver (Cube (n + 1)) := openCubeLocalHomeo (n + 1)

variable {n}

theorem openCubeLocalHomeo_injective {k : ℕ} : Function.Injective (openCubeLocalHomeo k).q := fun a b h =>
  funext fun i => Subtype.ext (congrArg (fun z : Cube k => (z i).1) h)

theorem openCubeCylinder_injective : Function.Injective (OpenCubeCylinder n).q := fun a b h => by
  have h1 : (openCubeLocalHomeo n).q a.1.2 = (openCubeLocalHomeo n).q b.1.2 := by
    have ha := a.2; have hb := b.2
    rw [← ha, ← hb]
    exact congrArg _ h
  exact Subtype.ext (Prod.ext h (openCubeLocalHomeo_injective h1))

def cO (o : (OpenCubeOver n).E) : (OpenCubeCylinder n).E := ⟨((OpenCubeOver n).q o, fun i => o i.succ), rfl⟩

theorem continuous_openCubeInclusion : Continuous (cO (n := n)) :=
  Continuous.subtype_mk (((OpenCubeOver n).loc.continuous).prodMk (continuous_pi fun _ => continuous_apply _)) _

theorem openCubeInclusion_injective : Function.Injective (cO (n := n)) := fun a b h =>
  openCubeLocalHomeo_injective (congrArg (fun w : (OpenCubeCylinder n).E => w.1.1) h)

theorem xc_cO_eq_coord_zero (o : (OpenCubeOver n).E) : xc (cO o) = (o 0 : ℝ) := rfl

theorem exists_openCubeInclusion_eq (w : (OpenCubeCylinder n).E) (h₁ : -1 < xc w) (h₂ : xc w < 1) : ∃ o, cO o = w := by
  refine ⟨Fin.cons (α := fun _ => Set.Ioo (-1 : ℝ) 1) ⟨xc w, h₁, h₂⟩ w.1.2, ?_⟩
  apply openCubeCylinder_injective
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have := congrFun w.2 j
  exact this.symm

def iT (o : (OpenCubeOver n).E) : (HalfCylinderDisjointUnion n).E := ⟨true, (⟨cO o, (o 0).2.2⟩ : (LowerHalfOpenCylinder n).E)⟩
def iF (o : (OpenCubeOver n).E) : (HalfCylinderDisjointUnion n).E := ⟨false, (⟨cO o, (o 0).2.1⟩ : (UpperHalfOpenCylinder n).E)⟩
def dS : (HalfCylinderDisjointUnion n).E → (OpenCubeCylinder n).E
  | ⟨true, a⟩ => Subtype.val (show (LowerHalfOpenCylinder n).E from a)
  | ⟨false, b⟩ => Subtype.val (show (UpperHalfOpenCylinder n).E from b)

theorem continuous_iT : Continuous (iT (n := n)) :=
  (continuous_sigmaMk (σ := fun b => (HalfOpenCylinder n b).E) (i := true)).comp (Continuous.subtype_mk continuous_openCubeInclusion _)
theorem continuous_iF : Continuous (iF (n := n)) :=
  (continuous_sigmaMk (σ := fun b => (HalfOpenCylinder n b).E) (i := false)).comp (Continuous.subtype_mk continuous_openCubeInclusion _)
theorem continuous_dS : Continuous (dS (n := n)) := by
  refine continuous_sigma fun b => ?_
  cases b
  · exact continuous_subtype_val
  · exact continuous_subtype_val
theorem q_dS_eq (s : (HalfCylinderDisjointUnion n).E) : (OpenCubeCylinder n).q (dS s) = (HalfCylinderDisjointUnion n).q s := by
  obtain ⟨b, a⟩ := s
  cases b <;> rfl

theorem iT_injective₂ : Function.Injective (iT (n := n)) := fun a b h => by
  have h1 : (⟨cO a, (a 0).2.2⟩ : (LowerHalfOpenCylinder n).E) = ⟨cO b, (b 0).2.2⟩ := eq_of_heq (Sigma.mk.inj h).2
  exact openCubeInclusion_injective (congrArg Subtype.val h1)
theorem iF_injective : Function.Injective (iF (n := n)) := fun a b h => by
  have h1 : (⟨cO a, (a 0).2.1⟩ : (UpperHalfOpenCylinder n).E) = ⟨cO b, (b 0).2.1⟩ := eq_of_heq (Sigma.mk.inj h).2
  exact openCubeInclusion_injective (congrArg Subtype.val h1)

variable (Λ n)

def CubeCoefficientDifference : ((OpenCubeOver n).E →₀ Λ) →ₗ[Λ] ((HalfCylinderDisjointUnion n).E →₀ Λ) := Finsupp.lmapDomain Λ Λ iT - Finsupp.lmapDomain Λ Λ iF
def CylinderCoefficientMap : ((HalfCylinderDisjointUnion n).E →₀ Λ) →ₗ[Λ] ((OpenCubeCylinder n).E →₀ Λ) := Finsupp.lmapDomain Λ Λ dS

theorem good_Fc_comp (V : (SpecContinuousFunctions (Cube (n + 1))).Etale) (f : CPt V → ((OpenCubeOver n).E →₀ Λ)) (hf : Good Λ (OpenCubeOver n) f) :
    Good Λ (HalfCylinderDisjointUnion n) (CubeCoefficientDifference Λ n ∘ f) :=
  (goodSub Λ (HalfCylinderDisjointUnion n) V).sub_mem (good_mapDomain iT continuous_iT (fun _ => rfl) V f hf)
    (good_mapDomain iF continuous_iF (fun _ => rfl) V f hf)

theorem Gc_good (V : (SpecContinuousFunctions (Cube (n + 1))).Etale) (f : CPt V → ((HalfCylinderDisjointUnion n).E →₀ Λ)) (hf : Good Λ (HalfCylinderDisjointUnion n) f) :
    Good Λ (OpenCubeCylinder n) (CylinderCoefficientMap Λ n ∘ f) := good_mapDomain dS continuous_dS q_dS_eq V f hf

theorem cubeCoefficient_comp_eq_zero : CylinderCoefficientMap Λ n ∘ₗ CubeCoefficientDifference Λ n = 0 := by
  refine Finsupp.lhom_ext fun o r => ?_
  simp only [CubeCoefficientDifference, CylinderCoefficientMap, LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_sub, sub_eq_zero, LinearMap.zero_apply]
  rfl

end OpenPartProjection
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace CubeExactSequence
open FibrewiseLongExactSequence IntervalFibreMaps OpenPartProjection
variable {Λ : Type} [CommRing Λ] {n : ℕ}

theorem eq_zero_of_Fc_eq_zero (x : (OpenCubeOver n).E →₀ Λ) (h : CubeCoefficientDifference Λ n x = 0) : x = 0 := by
  ext o
  have h1 := DFunLike.congr_fun h (iT o)
  simp only [CubeCoefficientDifference, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero,
    Pi.zero_apply] at h1
  rw [Finsupp.mapDomain_apply_of_injective iT_injective₂, Finsupp.mapDomain_of_notMem_range _ _ ?_, sub_zero] at h1
  · exact h1
  · rintro ⟨o', h'⟩
    exact Bool.false_ne_true (congrArg Sigma.fst h')

open scoped Classical in
theorem G_ev (y : (HalfCylinderDisjointUnion n).E →₀ Λ) (w : (OpenCubeCylinder n).E) :
    Finsupp.mapDomain dS y w = (if h : xc w < 1 then y ⟨true, (⟨w, h⟩ : (LowerHalfOpenCylinder n).E)⟩ else 0) +
      (if h : -1 < xc w then y ⟨false, (⟨w, h⟩ : (UpperHalfOpenCylinder n).E)⟩ else 0) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp only [Finsupp.add_apply, add_zero] <;> abel
  | single s r =>
    obtain ⟨b, a⟩ := s
    rw [Finsupp.mapDomain_single]
    cases b
    · by_cases hw : (show (UpperHalfOpenCylinder n).E from a).1 = w
      · subst hw
        have e1 : dS (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) = (show (UpperHalfOpenCylinder n).E from a).1 := rfl
        rw [e1, Finsupp.single_eq_same, dif_pos (show (-1 : ℝ) < xc (show (UpperHalfOpenCylinder n).E from a).1 from (show (UpperHalfOpenCylinder n).E from a).2)]
        have e2 : ∀ h : xc (show (UpperHalfOpenCylinder n).E from a).1 < 1,
            (Finsupp.single (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) r) ⟨true, (⟨_, h⟩ : (LowerHalfOpenCylinder n).E)⟩ = 0 := fun h =>
          Finsupp.single_eq_of_ne (fun h' => Bool.false_ne_true (congrArg Sigma.fst h').symm)
        have e3 : (Finsupp.single (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) r)
            ⟨false, (⟨_, (show (UpperHalfOpenCylinder n).E from a).2⟩ : (UpperHalfOpenCylinder n).E)⟩ = r := Finsupp.single_eq_same
        rw [e3]
        split_ifs with h
        · rw [e2 h, zero_add]
        · rw [zero_add]
      · have e1 : (Finsupp.single (dS (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E)) r) w = 0 := Finsupp.single_eq_of_ne (Ne.symm hw)
        rw [e1]
        have e2 : ∀ h : xc w < 1, (Finsupp.single (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) r) ⟨true, (⟨w, h⟩ : (LowerHalfOpenCylinder n).E)⟩ = 0 := fun h =>
          Finsupp.single_eq_of_ne (fun h' => Bool.false_ne_true (congrArg Sigma.fst h').symm)
        have e3 : ∀ h : -1 < xc w, (Finsupp.single (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) r) ⟨false, (⟨w, h⟩ : (UpperHalfOpenCylinder n).E)⟩ = 0 := fun h =>
          Finsupp.single_eq_of_ne fun h' => hw (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h').2)).symm
        split_ifs with h1 h2 h2
        · rw [e2, e3, add_zero]
        · rw [e2, add_zero]
        · rw [e3, add_zero]
        · rw [add_zero]
    · by_cases hw : (show (LowerHalfOpenCylinder n).E from a).1 = w
      · subst hw
        have e1 : dS (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) = (show (LowerHalfOpenCylinder n).E from a).1 := rfl
        rw [e1, Finsupp.single_eq_same, dif_pos (show xc (show (LowerHalfOpenCylinder n).E from a).1 < 1 from (show (LowerHalfOpenCylinder n).E from a).2)]
        have e2 : ∀ h : -1 < xc (show (LowerHalfOpenCylinder n).E from a).1,
            (Finsupp.single (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) r) ⟨false, (⟨_, h⟩ : (UpperHalfOpenCylinder n).E)⟩ = 0 := fun h =>
          Finsupp.single_eq_of_ne (fun h' => Bool.false_ne_true (congrArg Sigma.fst h'))
        have e3 : (Finsupp.single (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) r)
            ⟨true, (⟨_, (show (LowerHalfOpenCylinder n).E from a).2⟩ : (LowerHalfOpenCylinder n).E)⟩ = r := Finsupp.single_eq_same
        rw [e3]
        split_ifs with h
        · rw [e2 h, add_zero]
        · rw [add_zero]
      · have e1 : (Finsupp.single (dS (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E)) r) w = 0 := Finsupp.single_eq_of_ne (Ne.symm hw)
        rw [e1]
        have e2 : ∀ h : xc w < 1, (Finsupp.single (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) r) ⟨true, (⟨w, h⟩ : (LowerHalfOpenCylinder n).E)⟩ = 0 := fun h =>
          Finsupp.single_eq_of_ne fun h' => hw (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h').2)).symm
        have e3 : ∀ h : -1 < xc w, (Finsupp.single (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) r) ⟨false, (⟨w, h⟩ : (UpperHalfOpenCylinder n).E)⟩ = 0 := fun h =>
          Finsupp.single_eq_of_ne (fun h' => Bool.false_ne_true (congrArg Sigma.fst h'))
        split_ifs with h1 h2 h2
        · rw [e2, e3, add_zero]
        · rw [e2, add_zero]
        · rw [e3, add_zero]
        · rw [add_zero]

theorem exact_mid (t : Cube (n + 1)) (y : (HalfCylinderDisjointUnion n).E →₀ Λ) (hy : y ∈ Fib (Λ := Λ) (HalfCylinderDisjointUnion n) t) (hG : CylinderCoefficientMap Λ n y = 0) :
    ∃ x ∈ Fib (Λ := Λ) (OpenCubeOver n) t, CubeCoefficientDifference Λ n x = y := by
  classical
  have hsum : ∀ w, (if h : xc w < 1 then y ⟨true, (⟨w, h⟩ : (LowerHalfOpenCylinder n).E)⟩ else 0) +
      (if h : -1 < xc w then y ⟨false, (⟨w, h⟩ : (UpperHalfOpenCylinder n).E)⟩ else 0) = 0 := fun w => by
    rw [← G_ev]
    exact DFunLike.congr_fun hG w
  have hT : ∀ w (h1 : xc w < 1), ¬ -1 < xc w → y ⟨true, (⟨w, h1⟩ : (LowerHalfOpenCylinder n).E)⟩ = 0 := fun w h1 h2 => by
    simpa [dif_pos h1, dif_neg h2] using hsum w
  have hF : ∀ w (h2 : -1 < xc w), ¬ xc w < 1 → y ⟨false, (⟨w, h2⟩ : (UpperHalfOpenCylinder n).E)⟩ = 0 := fun w h2 h1 => by
    simpa [dif_pos h2, dif_neg h1] using hsum w
  have hB : ∀ o : (OpenCubeOver n).E, y (iT o) + y (iF o) = 0 := fun o => by
    have h1 : xc (cO o) < 1 := (o 0).2.2
    have h2 : -1 < xc (cO o) := (o 0).2.1
    have := hsum (cO o)
    rwa [dif_pos h1, dif_pos h2] at this
  let x : (OpenCubeOver n).E →₀ Λ := Finsupp.comapDomain iT y iT_injective₂.injOn
  have hx : ∀ o, x o = y (iT o) := fun _ => rfl
  refine ⟨x, ?_, ?_⟩
  · refine (Finsupp.mem_supported _ _).2 fun o ho => ?_
    have h1 : iT o ∈ y.support := Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 ho (by rw [hx, h])
    exact hy h1
  · ext s
    obtain ⟨b, a⟩ := s
    have nT : ∀ a', (⟨false, a'⟩ : (HalfCylinderDisjointUnion n).E) ∉ Set.range (iT (n := n)) := fun a' ⟨o, h⟩ =>
      Bool.false_ne_true (congrArg Sigma.fst h).symm
    have nF : ∀ a', (⟨true, a'⟩ : (HalfCylinderDisjointUnion n).E) ∉ Set.range (iF (n := n)) := fun a' ⟨o, h⟩ =>
      Bool.false_ne_true (congrArg Sigma.fst h)
    simp only [CubeCoefficientDifference, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.coe_sub, Pi.sub_apply]
    cases b
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (nT a), zero_sub]
      by_cases h1 : xc (show (UpperHalfOpenCylinder n).E from a).1 < 1
      · obtain ⟨o, ho⟩ := exists_openCubeInclusion_eq _ (show (UpperHalfOpenCylinder n).E from a).2 h1
        have e : (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) = iF o := by
          refine congrArg (Sigma.mk false) (?_ : a = _)
          exact Subtype.ext ho.symm
        rw [e, Finsupp.mapDomain_apply_of_injective iF_injective, hx]
        linear_combination -hB o
      · have e : (⟨false, a⟩ : (HalfCylinderDisjointUnion n).E) ∉ Set.range (iF (n := n)) := by
          rintro ⟨o, ho⟩
          have : a = _ := (eq_of_heq (Sigma.mk.inj ho).2).symm
          subst this
          exact h1 (o 0).2.2
        rw [Finsupp.mapDomain_of_notMem_range _ _ e, neg_zero]
        exact (hF _ (show (UpperHalfOpenCylinder n).E from a).2 h1).symm
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (nF a), sub_zero]
      by_cases h1 : -1 < xc (show (LowerHalfOpenCylinder n).E from a).1
      · obtain ⟨o, ho⟩ := exists_openCubeInclusion_eq _ h1 (show (LowerHalfOpenCylinder n).E from a).2
        have e : (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) = iT o := by
          refine congrArg (Sigma.mk true) (?_ : a = _)
          exact Subtype.ext ho.symm
        rw [e, Finsupp.mapDomain_apply_of_injective iT_injective₂, hx]
      · have e : (⟨true, a⟩ : (HalfCylinderDisjointUnion n).E) ∉ Set.range (iT (n := n)) := by
          rintro ⟨o, ho⟩
          have : a = _ := (eq_of_heq (Sigma.mk.inj ho).2).symm
          subst this
          exact h1 (o 0).2.1
        rw [Finsupp.mapDomain_of_notMem_range _ _ e]
        exact (hT _ (show (LowerHalfOpenCylinder n).E from a).2 h1).symm

theorem surj_G (t : Cube (n + 1)) (y : (OpenCubeCylinder n).E →₀ Λ) (hy : y ∈ Fib (Λ := Λ) (OpenCubeCylinder n) t) :
    ∃ x ∈ Fib (Λ := Λ) (HalfCylinderDisjointUnion n) t, CylinderCoefficientMap Λ n x = y := by
  classical
  let σ : (OpenCubeCylinder n).E → (HalfCylinderDisjointUnion n).E := fun w => if h : xc w < 1 then ⟨true, (⟨w, h⟩ : (LowerHalfOpenCylinder n).E)⟩ else
    ⟨false, (⟨w, by have := not_lt.1 h; show (-1 : ℝ) < xc w; linarith⟩ : (UpperHalfOpenCylinder n).E)⟩
  have hσ : ∀ w, dS (σ w) = w := fun w => by
    by_cases h : xc w < 1
    · simp only [σ, dif_pos h]; rfl
    · simp only [σ, dif_neg h]; rfl
  refine ⟨Finsupp.mapDomain σ y, ?_, ?_⟩
  · refine (Finsupp.mem_supported _ _).2 fun s hs => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    show (HalfCylinderDisjointUnion n).q (σ w) = t
    rw [← q_dS_eq, hσ]
    exact hy hw
  · show Finsupp.mapDomain dS (Finsupp.mapDomain σ y) = y
    rw [← Finsupp.mapDomain_comp, show dS ∘ σ = id from funext hσ, Finsupp.mapDomain_id]

def fP : P Λ (OpenCubeOver n) ⟶ P Λ (HalfCylinderDisjointUnion n) := pHom (CubeCoefficientDifference Λ n) (good_Fc_comp Λ n)
def gP : P Λ (HalfCylinderDisjointUnion n) ⟶ P Λ (OpenCubeCylinder n) := pHom (CylinderCoefficientMap Λ n) (Gc_good Λ n)

theorem fg_zero : fP (Λ := Λ) (n := n) ≫ gP = 0 := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  exact LinearMap.congr_fun (cubeCoefficient_comp_eq_zero Λ n) _

theorem cube_connecting_equiv (hCP : VanishingOfZeroAtClosedPoints Λ) (hGx : StGermEx Λ) (hS : ∀ m, Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (HalfCylinderDisjointUnion n)) m)) (m k : ℤ)
    (hk : 1 + m = k) : Nonempty (EtaleHypercohomology (LocalHomeoSheafComplex Λ (OpenCubeCylinder n)) m ≃ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (OpenCubeOver n)) k) :=
  connecting_equiv_of_shortExact_at_closedPoints hCP (fP (Λ := Λ) (n := n)) gP fg_zero
    (fun t => mono_pullback_of_mono_stalk _ t (stalk_inj (CubeCoefficientDifference Λ n) (good_Fc_comp Λ n) t fun x _ hx => eq_zero_of_Fc_eq_zero x hx))
    (hGx (Cube (n + 1)) (OpenCubeOver n) (HalfCylinderDisjointUnion n) (OpenCubeCylinder n) (CubeCoefficientDifference Λ n) (CylinderCoefficientMap Λ n) (good_Fc_comp Λ n) (Gc_good Λ n) fg_zero
      fun t y hy h => exact_mid t y hy h)
    (fun t => epi_pullback_of_epi_stalk _ t (stalk_surj (CylinderCoefficientMap Λ n) (Gc_good Λ n) t fun y hy => surj_G t y hy)) hS m k hk

end CubeExactSequence
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace IntervalFibreVanishing
open FibrewiseLongExactSequence IntervalFibreMaps UnitPointArrow ComplementVanishing OpenPartProjection CubeExactSequence
variable {Λ : Type} [CommRing Λ] {n : ℕ}

abbrev Ivl : Type := Set.Icc (-1 : ℝ) 1
instance : CHaus Ivl := {}
instance : ConnectedSpace Ivl := Subtype.connectedSpace (isConnected_Icc (by norm_num))

def cubeFibreInclusion (t : Cube n) : C(Ivl, Cube (n + 1)) :=
  ⟨fun y => Fin.cons (α := fun _ => Ivl) y t, continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_id
    · exact continuous_const⟩

theorem cubeFibreInclusion_injective (t : Cube n) : Function.Injective (cubeFibreInclusion t) := fun a b h => by
  simpa [cubeFibreInclusion] using congrFun h 0

theorem proj_cubeFibreInclusion (t : Cube n) (y : Ivl) : prj n (cubeFibreInclusion t y) = t := Fin.tail_cons (α := fun _ => Ivl) y t

theorem cubeFibreInclusion_zero (t : Cube n) (y : Ivl) : cubeFibreInclusion t y 0 = y := rfl

theorem range_cubeFibreInclusion (t : Cube n) : Set.range (cubeFibreInclusion t) = prj n ⁻¹' {t} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact proj_cubeFibreInclusion t y
  · intro hx
    refine ⟨x 0, ?_⟩
    have hx' : Fin.tail x = t := hx
    rw [← hx']
    exact Fin.cons_self_tail (α := fun _ => Ivl) x

theorem hasIntervalFibres_cubeProjection : HasIntervalFibres (prj n) := fun t => ⟨Ivl, inferInstance, inferInstance, inferInstance, cubeFibreInclusion t,
  ⟨Subtype.val, continuous_subtype_val⟩, cubeFibreInclusion_injective t, range_cubeFibreInclusion t, Subtype.val_injective⟩

theorem hasIntervalFibres_interval_toUnit : HasIntervalFibres (toU Ivl) := fun t => ⟨Ivl, inferInstance, inferInstance, inferInstance, ContinuousMap.id _,
  ⟨Subtype.val, continuous_subtype_val⟩, fun _ _ h => h, by ext y; simp, Subtype.val_injective⟩

variable (hCP : VanishingOfZeroAtClosedPoints Λ) (hP : StProj Λ) (hR : StRes Λ) (hA : ClosedPointIsoCriterion Λ) (hAC : TopologicalProperBaseChange Λ)
include hCP hP hR hA hAC

theorem van_fib (t₀ : Ivl) (U : Set (OpenCubeCylinder n).E) (hU : IsOpen U) (exists_place_above₆ : ∀ w : (OpenCubeCylinder n).E, w ∈ U ↔ w.1.1 0 ≠ t₀)
    (t : Cube n) (k : ℤ) : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ ((openPartLocalHomeo (OpenCubeCylinder n) U hU).pull (cubeFibreInclusion t))) k) := by
  have hq : Function.Injective (openPartLocalHomeo (OpenCubeCylinder n) U hU).q := openCubeCylinder_injective.comp Subtype.val_injective
  by_cases ht : ∃ o, (openCubeLocalHomeo n).q o = t
  · obtain ⟨o, rfl⟩ := ht
    refine compl_van (t₀ := t₀) (fun a b h => ?_) (fun y => ⟨?_, fun hy => ?_⟩) hCP hP hR hA hAC hasIntervalFibres_interval_toUnit k
    · have h1 : (openPartLocalHomeo (OpenCubeCylinder n) U hU).q a.1.2 = (openPartLocalHomeo (OpenCubeCylinder n) U hU).q b.1.2 := by
        rw [← a.2, ← b.2]
        exact congrArg _ h
      exact Subtype.ext (Prod.ext h (hq h1))
    · rintro ⟨p, rfl⟩
      have h1 := (exists_place_above₆ _).1 p.1.2.2
      have h2 : (p.1.2.1).1.1 = cubeFibreInclusion _ p.1.1 := p.2.symm
      rw [h2] at h1
      exact h1
    · let w : (OpenCubeCylinder n).E := ⟨(cubeFibreInclusion ((openCubeLocalHomeo n).q o) y, o), proj_cubeFibreInclusion _ y⟩
      exact ⟨⟨(y, ⟨w, (exists_place_above₆ w).2 hy⟩), rfl⟩, rfl⟩
  · refine van_empty hCP _ (fun s => Set.eq_empty_iff_forall_notMem.2 fun p _ => ht ⟨(p.1.2.1).1.2, ?_⟩) k
    have h1 := (p.1.2.1).2
    have h2 : (p.1.2.1).1.1 = cubeFibreInclusion t p.1.1 := p.2.symm
    rw [← h1, h2]
    exact proj_cubeFibreInclusion t _

theorem van_sub (t₀ : Ivl) (U : Set (OpenCubeCylinder n).E) (hU : IsOpen U) (exists_place_above₆ : ∀ w : (OpenCubeCylinder n).E, w ∈ U ↔ w.1.1 0 ≠ t₀) (m : ℤ) :
    Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (openPartLocalHomeo (OpenCubeCylinder n) U hU)) m) := by
  have hZ : IsZero ((singleTerm₂ Λ (SpecContinuousFunctions (Cube n))).obj 0) := (singleTerm₂ Λ _).map_isZero (isZero_zero _)
  have hac := hAC (Cube n) (Cube (n + 1)) (prj n) 0 (LocalHomeoSheafComplex Λ (openPartLocalHomeo (OpenCubeCylinder n) U hU)) ((singleTerm₂ Λ _).obj 0) 0 (bounded_single₂ _) (bounded_single₂ _)
    fun t => ⟨Ivl, inferInstance, inferInstance, cubeFibreInclusion t, cubeFibreInclusion_injective t, range_cubeFibreInclusion t, fun h b _ k k' hk => by
      have := subsingleton_cohomology_of_isZero₅ ((derivedEtalePullback Λ (evalPoint t)).map_isZero hZ) k
      obtain ⟨α, hα, -⟩ := rho_fac hR hA (cubeFibreInclusion t) (openPartLocalHomeo (OpenCubeCylinder n) U hU)
      have := van_fib hCP hP hR hA hAC t₀ U hU exists_place_above₆ t k'
      have := (hα k' k' (zero_add _)).1.subsingleton
      exact bij_sub _⟩
  have := subsingleton_cohomology_of_isZero₅ hZ m
  exact (hac m m (zero_add m)).2.subsingleton

theorem subsingleton_cohomology_Sg (hS : StSum Λ) (m : ℤ) : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (HalfCylinderDisjointUnion n)) m) := by
  have hs : ∀ b, Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (HalfOpenCylinder n b)) m) := by
    intro b
    cases b
    · refine van_sub hCP hP hR hA hAC ⟨-1, by norm_num, by norm_num⟩ {w | -1 < xc w}
        (isOpen_lt continuous_const continuous_cylinderCoord) (fun w => ⟨fun h e => ?_, fun h => ?_⟩) m
      · have h1 : -1 < xc w := h
        rw [show xc w = -1 from congrArg Subtype.val e] at h1
        exact lt_irrefl _ h1
      · exact lt_of_le_of_ne (cylinderCoord_mem_Icc w).1 fun e => h (Subtype.ext e.symm)
    · refine van_sub hCP hP hR hA hAC ⟨1, by norm_num, by norm_num⟩ {w | xc w < 1}
        (isOpen_lt continuous_cylinderCoord continuous_const) (fun w => ⟨fun h e => ?_, fun h => ?_⟩) m
      · have h1 : xc w < 1 := h
        rw [show xc w = 1 from congrArg Subtype.val e] at h1
        exact lt_irrefl _ h1
      · exact lt_of_le_of_ne (cylinderCoord_mem_Icc w).2 fun e => h (Subtype.ext e)
  have : Subsingleton (DirectSum Bool fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (HalfOpenCylinder n i)) m) :=
    ⟨fun a b => DFinsupp.ext fun i => Subsingleton.elim _ _⟩
  exact (hS (Cube (n + 1)) Bool (HalfOpenCylinder n) m).2.subsingleton

end IntervalFibreVanishing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory ZeroObject
noncomputable section
namespace UniformisedCohomology
namespace CubeCohomologyInduction
open FibrewiseLongExactSequence IntervalFibreMaps PointCohomology OpenPartProjection CubeExactSequence IntervalFibreVanishing

theorem step {Λ : Type} [CommRing Λ] (hCP : VanishingOfZeroAtClosedPoints Λ) (hP : StProj Λ) (hR : StRes Λ) (hA : ClosedPointIsoCriterion Λ) (hAC : TopologicalProperBaseChange Λ)
    (hGx : StGermEx Λ) (hS : StSum Λ) (n : ℕ) (m k : ℤ) (hk : 1 + m = k) :
    Nonempty (EtaleHypercohomology (LocalHomeoSheafComplex Λ (openCubeLocalHomeo n)) m ≃ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (openCubeLocalHomeo (n + 1))) k) := by
  obtain ⟨e⟩ := cube_connecting_equiv (n := n) hCP hGx (subsingleton_cohomology_Sg hCP hP hR hA hAC hS) m k hk
  exact ⟨LinearEquiv.ofBijective ((rhoArrow (prj n) (openCubeLocalHomeo n)).actLinearMap m m)
    (rho_acyc hP hR hA (prj n) hasIntervalFibres_cubeProjection (openCubeLocalHomeo n) m m (zero_add m)) ≪≫ₗ e⟩

end CubeCohomologyInduction

theorem stCube (Λ : Type) [CommRing Λ] (hP : StProj Λ) (hR : StRes Λ) (hGx : StGermEx Λ) (hCP : VanishingOfZeroAtClosedPoints Λ)
    (hA : ClosedPointIsoCriterion Λ) (hAC : TopologicalProperBaseChange Λ) (hS : StSum Λ) (hD : CohDimTotallyDisconnected Λ) : StCube Λ := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun m hm => PointCohomology.pt_van hD _ m (by simpa using hm), ?_⟩
    obtain ⟨e⟩ := PointCohomology.pt_equiv (Λ := Λ) (default : Cube 0) (openCubeLocalHomeo 0) (fun i => i.elim0)
    refine ⟨e.symm 1, fun c => ⟨e c, ?_, fun r hr => ?_⟩⟩
    · show c = e c • e.symm 1
      rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    · have hr' : c = r • e.symm 1 := hr
      rw [hr', map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  | succ n ih =>
    obtain ⟨hv, ω, hω⟩ := ih
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨e⟩ := CubeCohomologyInduction.step hCP hP hR hA hAC hGx hS n (m - 1) m (by omega)
      have := hv (m - 1) (by push_cast at hm; omega)
      exact e.symm.injective.subsingleton
    · obtain ⟨e⟩ := CubeCohomologyInduction.step hCP hP hR hA hAC hGx hS n (n : ℤ) ((n + 1 : ℕ) : ℤ) (by push_cast; omega)
      refine ⟨e ω, fun c => ?_⟩
      obtain ⟨r, hr, hu⟩ := hω (e.symm c)
      have hr' : e.symm c = r • ω := hr
      refine ⟨r, ?_, fun r' hr2 => hu r' ?_⟩
      · show c = r • e ω
        rw [← map_smul, ← hr', e.apply_symm_apply]
      · have h3 : c = r' • e ω := hr2
        show e.symm c = r' • ω
        rw [h3, ← map_smul, e.symm_apply_apply]

end UniformisedCohomology
end
end
