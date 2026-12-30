import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.RestrictionOfClasses
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace IntervalFibreAcyclicity
open ConstantCartesianAcyclic ClassVanishingGluing FirstCohomologySweep
variable {Λ : Type} [CommRing Λ]
theorem acyc_cst (hH0 : ConstantCoeffHZero Λ) (hCD0 : CohDimTotallyDisconnected Λ) (hCD1 : CohDimEuclideanSubspace Λ) (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ)
    (Y : Type) [TopologicalSpace Y] [CHaus Y] [ConnectedSpace Y] (φ : C(Y, ℝ)) (hφ : Function.Injective φ)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst (specStructureMap Y) M).Acyc := by
  intro n k h
  obtain rfl : k = n := by omega
  constructor
  · intro a b hab
    beta_reduce at hab
    have y₀ : Y := Classical.arbitrary Y
    have hΘ := (DerivedArrowOver.cst_isCartesianOfDegree (f := evalPoint y₀) M).comp (DerivedArrowOver.cst_isCartesianOfDegree (f := specStructureMap Y) M) (evalPoint_comp_structMap y₀) (add_zero 0)
    apply (acyc_id hΘ k k (zero_add k)).1
    beta_reduce
    rw [← DerivedArrowOver.act_act _ _ a (evalPoint_comp_structMap y₀) (zero_add k) (zero_add k) (add_zero 0),
      ← DerivedArrowOver.act_act _ _ b (evalPoint_comp_structMap y₀) (zero_add k) (zero_add k) (add_zero 0), hab]
  · intro z
    by_cases hk : k = 0
    · subst hk
      exact (hH0 Y M).2 z
    have hz : z = 0 := by
      rcases lt_or_gt_of_ne hk with hk | hk
      · exact DerivedArrowOver.eq_zero_of_le z 0 0 (by omega)
      · by_cases h1 : k = 1
        · subst h1
          exact h1_zero hTA hMV hH0 hCD0 M φ hφ z
        · have := hCD1 Y 1 ⟨fun y _ => φ y, by fun_prop⟩ (fun a b e => hφ (congrFun e 0))
            ((cst Λ (SpecContinuousFunctions Y)).obj M) k (by push_cast; omega)
          exact Subsingleton.elim _ _
    exact ⟨0, by beta_reduce; rw [act_zero, hz]⟩
theorem acycMap_stc_of_injective_real (hH0 : ConstantCoeffHZero Λ) (hCD0 : CohDimTotallyDisconnected Λ) (hCD1 : CohDimEuclideanSubspace Λ) (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ)
    (Y : Type) [TopologicalSpace Y] [CHaus Y] [ConnectedSpace Y] (φ : C(Y, ℝ)) (hφ : Function.Injective φ) :
    AcycMap Λ (specStructureMap Y) :=
  acycMap_of_sheaf _ (cart_acyclic_of_constant_acyclic _ (acyc_cst hH0 hCD0 hCD1 hMV hTA Y φ hφ))
end IntervalFibreAcyclicity
theorem stProj (Λ : Type) [CommRing Λ] (hAC : TopologicalProperBaseChange Λ) (hH0 : ConstantCoeffHZero Λ) (hCD0 : CohDimTotallyDisconnected Λ) (hCD1 : CohDimEuclideanSubspace Λ)
    (hMV : ClosedMayerVietoris Λ) (hTA : CohomologyTautness Λ) : StProj Λ := by
  intro T T' _ _ _ _ p hp K hK
  refine hAC T T' p 0 _ K (DerivedArrowOver.cartesianArrow (spc p) K) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hK) hK fun t => ?_
  obtain ⟨Y, _, _, _, ι, φ, hι, hr, hφ⟩ := hp t
  refine ⟨Y, inferInstance, inferInstance, ι, hι, hr, fun h b hb => ?_⟩
  have hbc : b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0)
    (by rw [hb]; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact (IntervalFibreAcyclicity.acycMap_stc_of_injective_real hH0 hCD0 hCD1 hMV hTA Y φ hφ).acyc hbc ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hK)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {T T' T'' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  [TopologicalSpace T''] [CHaus T''] {Λ : Type} [CommRing Λ]
namespace IotaComposition
open scoped Classical in
theorem iota_comp_sh (ψ : C(T'', T')) (φ : C(T', T)) (q : LocalHomeoOver T'') (h₁ : IsLocalHomeomorph (ψ ∘ q.q))
    (h₂ : IsLocalHomeomorph (φ ∘ (q.push ψ h₁).q)) (h₃ : IsLocalHomeomorph (φ.comp ψ ∘ q.q)) :
    iota (Λ := Λ) φ (q.push ψ h₁) h₂ ≫ (push Λ (spc φ)).map (iota ψ q h₁) ≫
      (pushComp Λ (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).hom.app (P Λ q) = iota (φ.comp ψ) q h₃ := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext w
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, pushComp_hom_app]
  show Finsupp.filter (fun e => q.q e = (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w).tp)
    (Finsupp.filter (fun e => (ψ ∘ q.q) e = (CPt.over ψ (etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop))
        (etaleBaseChange_isPullback (spc ψ) ((bcE (spc φ)).obj V.unop)).w
        (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w)).tp)
      (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w
        (CPt.over ψ (etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop)) (etaleBaseChange_isPullback (spc ψ) ((bcE (spc φ)).obj V.unop)).w
          (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w))))) =
    Finsupp.filter (fun e => q.q e = w.tp)
      (f.1 (CPt.over (φ.comp ψ) (etaleBaseChangeFst (spc (φ.comp ψ)) V.unop) (etaleBaseChange_isPullback (spc (φ.comp ψ)) V.unop).w w))
  have hx : CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w
      (CPt.over ψ (etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop)) (etaleBaseChange_isPullback (spc ψ) ((bcE (spc φ)).obj V.unop)).w
        (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w)) =
      CPt.over (φ.comp ψ) (etaleBaseChangeFst (spc (φ.comp ψ)) V.unop) (etaleBaseChange_isPullback (spc (φ.comp ψ)) V.unop).w w := by
    apply Subtype.ext
    show ((w.1 ≫ ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop).left) ≫
      etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop)) ≫ etaleBaseChangeFst (spc φ) V.unop = w.1 ≫ etaleBaseChangeFst (spc (φ.comp ψ)) V.unop
    simp only [Category.assoc, etaleBaseChangeCompIso_inv_fst]
  rw [hx, LocalHomeoPullback.basePoint_over_eq, CPt.basePoint_map]
  ext e
  rw [Finsupp.filter_apply]
  erw [Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases hP : q.q e = w.tp <;> simp [hP]
end IotaComposition
theorem iotaArrow_comp (ψ : C(T'', T')) (φ : C(T', T)) (q : LocalHomeoOver T'') (h₁ : IsLocalHomeomorph (ψ ∘ q.q))
    (h₂ : IsLocalHomeomorph (φ ∘ (q.push ψ h₁).q)) (h₃ : IsLocalHomeomorph (φ.comp ψ ∘ q.q)) :
    (iotaArrow (Λ := Λ) ψ q h₁).comp (iotaArrow φ (q.push ψ h₁) h₂) (spc (φ.comp ψ)) 0 (spc_comp_spc ψ φ) =
      iotaArrow (φ.comp ψ) q h₃ := by
  unfold iotaArrow
  rw [DerivedArrowOver.ofSh_comp]
  congr 1
  apply ((etalePullbackPushAdj Λ (spc (φ.comp ψ))).homEquiv _ _).injective
  erw [Equiv.apply_symm_apply]
  rw [← IotaComposition.iota_comp_sh ψ φ q h₁ h₂ h₃]
  have := conj_homEquiv (etalePullbackPushAdj Λ (spc φ)) (etalePullbackPushAdj Λ (spc ψ)) (etalePullbackPushAdj Λ (spc (φ.comp ψ)))
    (pbComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ)) (pushComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ)).inv
    (conj_pbComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ))
    (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota φ (q.push ψ h₁) h₂))
    (((etalePullbackPushAdj Λ (spc ψ)).homEquiv _ _).symm (iota ψ q h₁))
  simp only [Equiv.apply_symm_apply] at this
  have h' := (Iso.comp_inv_eq ((pushComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ)).app (P Λ q))).mp this
  rw [h', Category.assoc]
  rfl
theorem iota_act_comp (ψ : C(T'', T')) (φ : C(T', T)) (q : LocalHomeoOver T'') (h₁ : IsLocalHomeomorph (ψ ∘ q.q))
    (h₂ : IsLocalHomeomorph (φ ∘ (q.push ψ h₁).q)) (h₃ : IsLocalHomeomorph (φ.comp ψ ∘ q.q)) (m : ℤ)
    (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ ((q.push ψ h₁).push φ h₂)) m) :
    (iotaArrow ψ q h₁).act ((iotaArrow φ (q.push ψ h₁) h₂).act c m) m = (iotaArrow (φ.comp ψ) q h₃).act c m := by
  rw [DerivedArrowOver.act_act _ _ c (spc_comp_spc ψ φ) (by omega) (by omega) (add_zero 0), iotaArrow_comp ψ φ q h₁ h₂ h₃]
  exact rfl
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
structure PullMap (φ : C(T', T)) (q : LocalHomeoOver T) (q' : LocalHomeoOver T') where
  c : (q.pull φ).E → q'.E
  cont : Continuous c
  ov : ∀ x, q'.q (c x) = x.1.1
def pullAlong (φ : C(T', T)) {q₀ q : LocalHomeoOver T} (v : q₀.E → q.E) (hv : ∀ x, q.q (v x) = q₀.q x) :
    (q₀.pull φ).E → (q.pull φ).E :=
  fun p => ⟨(p.1.1, v p.1.2), p.2.trans (hv _).symm⟩
variable (Λ : Type) [CommRing Λ]
def gamSh (φ : C(T', T)) (q : LocalHomeoOver T) (q' : LocalHomeoOver T') (c : PullMap φ q q') : P Λ q ⟶ (push Λ (spc φ)).obj (P Λ q') :=
  rho φ q ≫ (push Λ (spc φ)).map (freeSheafPushforward c.c c.cont c.ov)
def gammaArrow (φ : C(T', T)) (q : LocalHomeoOver T) (q' : LocalHomeoOver T') (c : PullMap φ q q') : DerivedArrowOver (spc φ) 0 (LocalHomeoSheafComplex Λ q') (LocalHomeoSheafComplex Λ q) :=
  DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (gamSh Λ φ q q' c))
variable {Λ}
namespace PushRestrictionIota
theorem freeSheafPushforward_comp_comp {q₁ q₂ q₃ : LocalHomeoOver T} (a : q₁.E → q₂.E) (ha : Continuous a) (ha' : ∀ x, q₂.q (a x) = q₁.q x)
    (b : q₂.E → q₃.E) (hb : Continuous b) (hb' : ∀ x, q₃.q (b x) = q₂.q x) :
    freeSheafPushforward (Λ := Λ) a ha ha' ≫ freeSheafPushforward b hb hb' = freeSheafPushforward (b ∘ a) (hb.comp ha) (fun x => (hb' _).trans (ha' x)) := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  show Finsupp.lmapDomain Λ Λ b (Finsupp.lmapDomain Λ Λ a (f.1 v)) = Finsupp.lmapDomain Λ Λ (b ∘ a) (f.1 v)
  exact (Finsupp.mapDomain_comp (M := Λ) (v := f.1 v) (f := a) (g := b)).symm
theorem freeSheafPushforward_id_eq (q : LocalHomeoOver T) : freeSheafPushforward (Λ := Λ) (q := q) (q' := q) id continuous_id (fun _ => rfl) = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  show Finsupp.lmapDomain Λ Λ id (f.1 v) = f.1 v
  simp
theorem gamSh_post (φ : C(T', T)) (q : LocalHomeoOver T) {q' q'' : LocalHomeoOver T'} (c : PullMap φ q q') (u : q'.E → q''.E)
    (hu : Continuous u) (hu' : ∀ x, q''.q (u x) = q'.q x) (c' : PullMap φ q q'') (hc' : ∀ x, c'.c x = u (c.c x)) :
    gamSh Λ φ q q' c ≫ (push Λ (spc φ)).map (freeSheafPushforward u hu hu') = gamSh Λ φ q q'' c' := by
  have e : c'.c = u ∘ c.c := funext hc'
  have e2 : freeSheafPushforward (Λ := Λ) c.c c.cont c.ov ≫ freeSheafPushforward u hu hu' = freeSheafPushforward c'.c c'.cont c'.ov := by
    refine (freeSheafPushforward_comp_comp _ _ _ _ _ _).trans ?_
    congr 1
    exact e.symm
  unfold gamSh
  rw [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun a => rho φ q ≫ (push Λ (spc φ)).map a) e2
theorem finsupp_lmapDomain_single {A B : Type} (c : A → B) (a : A) (b : Λ) :
    Finsupp.lmapDomain Λ Λ c (Finsupp.single a b) = Finsupp.single (c a) b := by simp
theorem fibreRestrict_lmapDomain (φ : C(T', T)) {q₀ q : LocalHomeoOver T} {q' : LocalHomeoOver T'} (v : q₀.E → q.E) (hv : ∀ x, q.q (v x) = q₀.q x)
    (c : (q.pull φ).E → q'.E) (t : T') (y : q₀.E →₀ Λ) :
    Finsupp.lmapDomain Λ Λ c (fibreRestrict Λ φ q t (Finsupp.lmapDomain Λ Λ v y)) =
      Finsupp.lmapDomain Λ Λ (c ∘ pullAlong φ v hv) (fibreRestrict Λ φ q₀ t y) := by
  have : (Finsupp.lmapDomain Λ Λ c).comp ((fibreRestrict Λ φ q t).comp (Finsupp.lmapDomain Λ Λ v)) =
      (Finsupp.lmapDomain Λ Λ (c ∘ pullAlong φ v hv)).comp (fibreRestrict Λ φ q₀ t) := by
    apply Finsupp.lhom_ext
    intro e b
    have e1 : Finsupp.lmapDomain Λ Λ v (Finsupp.single e b) = Finsupp.single (v e) b := by simp
    show Finsupp.lmapDomain Λ Λ c (fibreRestrict Λ φ q t (Finsupp.lmapDomain Λ Λ v (Finsupp.single e b))) =
      Finsupp.lmapDomain Λ Λ (c ∘ pullAlong φ v hv) (fibreRestrict Λ φ q₀ t (Finsupp.single e b))
    rw [e1, LocalHomeoPullback.fibreRestrict_single, LocalHomeoPullback.fibreRestrict_single]
    by_cases h : φ t = q₀.q e
    · have h' : φ t = q.q (v e) := h.trans (hv e).symm
      rw [dif_pos h, dif_pos h']
      exact (finsupp_lmapDomain_single c _ b).trans (finsupp_lmapDomain_single (c ∘ pullAlong φ v hv) ⟨(t, e), h⟩ b).symm
    · have h' : ¬ φ t = q.q (v e) := fun h' => h (h'.trans (hv e))
      rw [dif_neg h, dif_neg h']
      exact (map_zero (Finsupp.lmapDomain Λ Λ c)).trans (map_zero (Finsupp.lmapDomain Λ Λ (c ∘ pullAlong φ v hv))).symm
  exact LinearMap.congr_fun this y
theorem gamSh_pre (φ : C(T', T)) {q₀ q : LocalHomeoOver T} {q' : LocalHomeoOver T'} (v : q₀.E → q.E) (hvc : Continuous v)
    (hv : ∀ x, q.q (v x) = q₀.q x) (c : PullMap φ q q') (c' : PullMap φ q₀ q') (hc' : ∀ x, c'.c x = c.c (pullAlong φ v hv x)) :
    freeSheafPushforward (Λ := Λ) v hvc hv ≫ gamSh Λ φ q q' c = gamSh Λ φ q₀ q' c' := by
  have e : c'.c = c.c ∘ pullAlong φ v hv := funext hc'
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext w
  show Finsupp.lmapDomain Λ Λ c.c (fibreRestrict Λ φ q w.tp (Finsupp.lmapDomain Λ Λ v
      (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w w)))) =
    Finsupp.lmapDomain Λ Λ c'.c (fibreRestrict Λ φ q₀ w.tp (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w w)))
  rw [e, fibreRestrict_lmapDomain]
open scoped Classical in
theorem filter_eq_lmapDomain_fibreRestrict (φ : C(T', T)) (hφ : Function.Injective φ) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q))
    (c : ((q.push φ h).pull φ).E → (q.push φ h).E) (hc : ∀ x, c x = x.1.2) (t : T') (y : (q.push φ h).E →₀ Λ) :
    y.filter (fun e : (q.push φ h).E => q.q e = t) = Finsupp.lmapDomain Λ Λ c (fibreRestrict Λ φ (q.push φ h) t y) := by
  suffices H : ∀ y : (q.push φ h).E →₀ Λ, y.filter (fun e : (q.push φ h).E => q.q e = t) =
      ((Finsupp.lmapDomain Λ Λ c).comp (fibreRestrict Λ φ (q.push φ h) t)) y from H y
  intro y
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Finsupp.filter_zero _
  | add a b ha hb => rw [Finsupp.filter_add, ha, hb]; exact (map_add _ a b).symm
  | single e b =>
    show _ = Finsupp.lmapDomain Λ Λ c (fibreRestrict Λ φ (q.push φ h) t (Finsupp.single e b))
    rw [LocalHomeoPullback.fibreRestrict_single]
    by_cases hq : q.q e = t
    · have h' : φ t = (q.push φ h).q e := by rw [← hq]; rfl
      rw [Finsupp.filter_single_of_pos (fun e : (q.push φ h).E => q.q e = t) hq, dif_pos h']
      refine Eq.trans ?_ (finsupp_lmapDomain_single c _ b).symm
      exact congrArg (fun x => Finsupp.single x b) (hc ⟨(t, e), h'⟩).symm
    · have h' : ¬ φ t = (q.push φ h).q e := fun h' => hq (hφ h').symm
      rw [Finsupp.filter_single_of_neg (fun e : (q.push φ h).E => q.q e = t) hq, dif_neg h']
      exact (map_zero (Finsupp.lmapDomain Λ Λ c)).symm
open scoped Classical in
theorem iota_eq (φ : C(T', T)) (hφ : Function.Injective φ) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q))
    (c : PullMap φ (q.push φ h) q) (hc : ∀ x, c.c x = x.1.2) : iota (Λ := Λ) φ q h = gamSh Λ φ (q.push φ h) q c := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext w
  exact filter_eq_lmapDomain_fibreRestrict φ hφ q h c.c hc w.tp _
end PushRestrictionIota
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
namespace PullbackUnitCoherence
theorem pbComp_inv_comp_pbId_hom_left {X Y : SmallScheme₂} (f : X ⟶ Y) (G : Sh Λ Y) (h : 𝟙 X ≫ f = f) :
    (pbComp Λ (𝟙 X) f f h).inv.app G ≫ (etalePullbackIdIso Λ X).hom.app ((pb Λ f).obj G) = 𝟙 _ := by
  have e : (pbComp Λ (𝟙 X) f f h).hom.app G = (etalePullbackIdIso Λ X).hom.app ((pb Λ f).obj G) := by
    rw [pbComp_id_left]; simp
  rw [← e]; exact Iso.inv_hom_id_app _ _
theorem pbComp_inv_comp_pbId_hom_right {X Y : SmallScheme₂} (f : X ⟶ Y) (G : Sh Λ Y) (h : f ≫ 𝟙 Y = f) :
    (pbComp Λ f (𝟙 Y) f h).inv.app G ≫ (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app G) = 𝟙 _ := by
  have e : (pbComp Λ f (𝟙 Y) f h).hom.app G = (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app G) := by
    rw [pbComp_id_right]; simp
  rw [← e]; exact Iso.inv_hom_id_app _ _
end PullbackUnitCoherence
open PushRestrictionIota PullbackUnitCoherence
theorem gammaArrow_post (φ : C(T', T)) (q : LocalHomeoOver T) {q' q'' : LocalHomeoOver T'} (c : PullMap φ q q') (u : q'.E → q''.E)
    (hu : Continuous u) (hu' : ∀ x, q''.q (u x) = q'.q x) (c' : PullMap φ q q'') (hc' : ∀ x, c'.c x = u (c.c x)) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward u hu hu'))).comp (gammaArrow Λ φ q q' c) (spc φ) 0 (by simp) = gammaArrow Λ φ q q'' c' := by
  unfold gammaArrow
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp]
  congr 1
  rw [← gamSh_post φ q c u hu hu' c' hc', Adjunction.homEquiv_naturality_right_symm]
  have n := (etalePullbackIdIso Λ (SpecContinuousFunctions T')).hom.naturality (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (gamSh Λ φ q q' c))
  simp only [Functor.id_map] at n
  rw [reassoc_of% n, reassoc_of% (pbComp_inv_comp_pbId_hom_left (spc φ) (P Λ q) _)]
theorem gammaArrow_pre (φ : C(T', T)) {q₀ q : LocalHomeoOver T} {q' : LocalHomeoOver T'} (v : q₀.E → q.E) (hvc : Continuous v)
    (hv : ∀ x, q.q (v x) = q₀.q x) (c : PullMap φ q q') (c' : PullMap φ q₀ q')
    (hc' : ∀ x, c'.c x = c.c (pullAlong φ v hv x)) :
    (gammaArrow Λ φ q q' c).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward v hvc hv))) (spc φ) 0 (by simp) = gammaArrow Λ φ q₀ q' c' := by
  unfold gammaArrow
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp]
  congr 1
  rw [← gamSh_pre φ v hvc hv c c' hc', Adjunction.homEquiv_naturality_left_symm, Functor.map_comp,
    Category.assoc, reassoc_of% (pbComp_inv_comp_pbId_hom_right (spc φ) (P Λ q₀) _)]
theorem rhoArrow_eq (φ : C(T', T)) (q : LocalHomeoOver T) :
    rhoArrow (Λ := Λ) φ q = gammaArrow Λ φ q (q.pull φ) ⟨id, continuous_id, fun _ => rfl⟩ := by
  unfold gammaArrow rhoArrow gamSh
  have e := freeSheafPushforward_id_eq (Λ := Λ) (q.pull φ)
  congr 2
  exact (Category.comp_id _).symm.trans (congrArg (fun a => rho φ q ≫ a)
    (((push Λ (spc φ)).map_id _).symm.trans (congrArg (push Λ (spc φ)).map e.symm)))
theorem iotaArrow_eq (φ : C(T', T)) (hφ : Function.Injective φ) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q))
    (c : PullMap φ (q.push φ h) q) (hc : ∀ x, c.c x = x.1.2) :
    iotaArrow (Λ := Λ) φ q h = gammaArrow Λ φ (q.push φ h) q c := by
  unfold gammaArrow iotaArrow
  rw [iota_eq φ hφ q h c hc]
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
variable {T T' T'' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  [TopologicalSpace T''] [CHaus T''] {Λ : Type} [CommRing Λ]
namespace CoefficientMapComposition
open PushRestrictionIota
theorem fibreRestrict_comp (ψ : C(T'', T')) (φ : C(T', T)) {q : LocalHomeoOver T} {q' : LocalHomeoOver T'} {q'' : LocalHomeoOver T''} (c : PullMap φ q q')
    (c' : PullMap ψ q' q'') (c'' : PullMap (φ.comp ψ) q q'')
    (hc : ∀ (t : T'') (e : q.E) (h : (φ.comp ψ) t = q.q e) (h1 : φ (ψ t) = q.q e)
      (h2 : ψ t = q'.q (c.c ⟨(ψ t, e), h1⟩)), c''.c ⟨(t, e), h⟩ = c'.c ⟨(t, c.c ⟨(ψ t, e), h1⟩), h2⟩)
    (t : T'') (y : q.E →₀ Λ) :
    Finsupp.lmapDomain Λ Λ c'.c (fibreRestrict Λ ψ q' t (Finsupp.lmapDomain Λ Λ c.c (fibreRestrict Λ φ q (ψ t) y))) =
      Finsupp.lmapDomain Λ Λ c''.c (fibreRestrict Λ (φ.comp ψ) q t y) := by
  have : (Finsupp.lmapDomain Λ Λ c'.c).comp ((fibreRestrict Λ ψ q' t).comp ((Finsupp.lmapDomain Λ Λ c.c).comp (fibreRestrict Λ φ q (ψ t)))) =
      (Finsupp.lmapDomain Λ Λ c''.c).comp (fibreRestrict Λ (φ.comp ψ) q t) := by
    apply Finsupp.lhom_ext
    intro e b
    show Finsupp.lmapDomain Λ Λ c'.c (fibreRestrict Λ ψ q' t (Finsupp.lmapDomain Λ Λ c.c (fibreRestrict Λ φ q (ψ t) (Finsupp.single e b)))) =
      Finsupp.lmapDomain Λ Λ c''.c (fibreRestrict Λ (φ.comp ψ) q t (Finsupp.single e b))
    rw [LocalHomeoPullback.fibreRestrict_single, LocalHomeoPullback.fibreRestrict_single]
    by_cases h : φ (ψ t) = q.q e
    · have h' : (φ.comp ψ) t = q.q e := h
      rw [dif_pos h, dif_pos h']
      have e1 := finsupp_lmapDomain_single (Λ := Λ) c.c ⟨(ψ t, e), h⟩ b
      have h2 : ψ t = q'.q (c.c ⟨(ψ t, e), h⟩) := (c.ov ⟨(ψ t, e), h⟩).symm
      refine Eq.trans ?_ (finsupp_lmapDomain_single c''.c ⟨(t, e), h'⟩ b).symm
      rw [hc t e h' h h2]
      refine Eq.trans (congrArg (fun z => Finsupp.lmapDomain Λ Λ c'.c (fibreRestrict Λ ψ q' t z)) e1) ?_
      rw [LocalHomeoPullback.fibreRestrict_single, dif_pos h2]
      exact finsupp_lmapDomain_single c'.c _ b
    · have h' : ¬ (φ.comp ψ) t = q.q e := h
      rw [dif_neg h, dif_neg h']
      refine Eq.trans ?_ (map_zero (Finsupp.lmapDomain Λ Λ c''.c)).symm
      exact (congrArg (fun z => Finsupp.lmapDomain Λ Λ c'.c (fibreRestrict Λ ψ q' t z)) (map_zero (Finsupp.lmapDomain Λ Λ c.c))).trans
        ((congrArg (Finsupp.lmapDomain Λ Λ c'.c) (map_zero (fibreRestrict Λ ψ q' t))).trans (map_zero _))
  exact LinearMap.congr_fun this y
theorem gamSh_comp (ψ : C(T'', T')) (φ : C(T', T)) {q : LocalHomeoOver T} {q' : LocalHomeoOver T'} {q'' : LocalHomeoOver T''} (c : PullMap φ q q')
    (c' : PullMap ψ q' q'') (c'' : PullMap (φ.comp ψ) q q'')
    (hc : ∀ (t : T'') (e : q.E) (h : (φ.comp ψ) t = q.q e) (h1 : φ (ψ t) = q.q e)
      (h2 : ψ t = q'.q (c.c ⟨(ψ t, e), h1⟩)), c''.c ⟨(t, e), h⟩ = c'.c ⟨(t, c.c ⟨(ψ t, e), h1⟩), h2⟩) :
    gamSh Λ φ q q' c ≫ (push Λ (spc φ)).map (gamSh Λ ψ q' q'' c') ≫
      (pushComp Λ (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).hom.app (P Λ q'') = gamSh Λ (φ.comp ψ) q q'' c'' := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext w
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, pushComp_hom_app]
  show Finsupp.lmapDomain Λ Λ c'.c (fibreRestrict Λ ψ q' (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w).tp
      (Finsupp.lmapDomain Λ Λ c.c (fibreRestrict Λ φ q (CPt.over ψ (etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop))
        (etaleBaseChange_isPullback (spc ψ) ((bcE (spc φ)).obj V.unop)).w
        (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w)).tp
      (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w
        (CPt.over ψ (etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop)) (etaleBaseChange_isPullback (spc ψ) ((bcE (spc φ)).obj V.unop)).w
          (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w)))))))=
    Finsupp.lmapDomain Λ Λ c''.c (fibreRestrict Λ (φ.comp ψ) q w.tp
      (f.1 (CPt.over (φ.comp ψ) (etaleBaseChangeFst (spc (φ.comp ψ)) V.unop) (etaleBaseChange_isPullback (spc (φ.comp ψ)) V.unop).w w)))
  have hx : CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w
      (CPt.over ψ (etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop)) (etaleBaseChange_isPullback (spc ψ) ((bcE (spc φ)).obj V.unop)).w
        (CPt.map ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop) w)) =
      CPt.over (φ.comp ψ) (etaleBaseChangeFst (spc (φ.comp ψ)) V.unop) (etaleBaseChange_isPullback (spc (φ.comp ψ)) V.unop).w w := by
    apply Subtype.ext
    show ((w.1 ≫ ((etaleBaseChangeCompIso (spc ψ) (spc φ) (spc (φ.comp ψ)) (spc_comp_spc ψ φ)).inv.app V.unop).left) ≫
      etaleBaseChangeFst (spc ψ) ((bcE (spc φ)).obj V.unop)) ≫ etaleBaseChangeFst (spc φ) V.unop = w.1 ≫ etaleBaseChangeFst (spc (φ.comp ψ)) V.unop
    simp only [Category.assoc, etaleBaseChangeCompIso_inv_fst]
  rw [hx, LocalHomeoPullback.basePoint_over_eq, CPt.basePoint_map]
  exact fibreRestrict_comp ψ φ c c' c'' hc w.tp _
end CoefficientMapComposition
theorem gammaArrow_comp (ψ : C(T'', T')) (φ : C(T', T)) (χ : C(T'', T)) (hχ : φ.comp ψ = χ) {q : LocalHomeoOver T} {q' : LocalHomeoOver T'}
    {q'' : LocalHomeoOver T''} (c : PullMap φ q q') (c' : PullMap ψ q' q'') (c'' : PullMap χ q q'')
    (hc : ∀ (t : T'') (e : q.E) (h : χ t = q.q e) (h1 : φ (ψ t) = q.q e)
      (h2 : ψ t = q'.q (c.c ⟨(ψ t, e), h1⟩)), c''.c ⟨(t, e), h⟩ = c'.c ⟨(t, c.c ⟨(ψ t, e), h1⟩), h2⟩) :
    (gammaArrow Λ ψ q' q'' c').comp (gammaArrow Λ φ q q' c) (spc χ) 0 (by rw [spc_comp_spc, hχ]) = gammaArrow Λ χ q q'' c'' := by
  subst hχ
  unfold gammaArrow
  rw [DerivedArrowOver.ofSh_comp]
  congr 1
  apply ((etalePullbackPushAdj Λ (spc (φ.comp ψ))).homEquiv _ _).injective
  erw [Equiv.apply_symm_apply]
  rw [← CoefficientMapComposition.gamSh_comp ψ φ c c' c'' hc]
  have := conj_homEquiv (etalePullbackPushAdj Λ (spc φ)) (etalePullbackPushAdj Λ (spc ψ)) (etalePullbackPushAdj Λ (spc (φ.comp ψ)))
    (pbComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ)) (pushComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ)).inv
    (conj_pbComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ))
    (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (gamSh Λ φ q q' c))
    (((etalePullbackPushAdj Λ (spc ψ)).homEquiv _ _).symm (gamSh Λ ψ q' q'' c'))
  simp only [Equiv.apply_symm_apply] at this
  have h' := (Iso.comp_inv_eq ((pushComp Λ (spc ψ) (spc φ) _ (spc_comp_spc ψ φ)).app (P Λ q''))).mp this
  rw [h', Category.assoc]
  rfl
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
namespace RhoArrowAcyclicity
theorem fib_bijOn {q₁ q₂ : LocalHomeoOver T} (c : q₁.E → q₂.E) (hb : Function.Bijective c) (hq : ∀ x, q₂.q (c x) = q₁.q x)
    (t : T) : Set.BijOn (Finsupp.lmapDomain Λ Λ c) ((Fib q₁ t : Submodule Λ _) : Set (q₁.E →₀ Λ))
      ((Fib q₂ t : Submodule Λ _) : Set (q₂.E →₀ Λ)) := by
  have him : c '' (q₁.q ⁻¹' {t}) = q₂.q ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [hq] using hy
    · intro hx
      obtain ⟨y, rfl⟩ := hb.2 x
      exact ⟨y, by simpa [hq] using hx, rfl⟩
  have hinj : Set.InjOn (Finsupp.lmapDomain Λ Λ c) ((Fib q₁ t : Submodule Λ _) : Set (q₁.E →₀ Λ)) :=
    (Finsupp.mapDomain_injective hb.1).injOn
  have h := hinj.bijOn_image
  unfold Fib at *
  rwa [← Submodule.map_coe, Finsupp.lmapDomain_supported, him] at h
theorem rhoArrow_acyc (hRes : StRes Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (φ : C(T', T)) (q : LocalHomeoOver T) (hA : AcycMap Λ (spc φ)) :
    (rhoArrow (Λ := Λ) φ q).Acyc := by
  have hc := DerivedArrowOver.cart_isCartesianOfDegree (Λ := Λ) (spc φ) (LocalHomeoSheafComplex Λ q)
  obtain ⟨u, hu⟩ := (hc.bij (𝟙 _) (spc φ) (Category.id_comp _) 0 0 (add_zero 0) (LocalHomeoSheafComplex Λ (q.pull φ))).2 (rhoArrow φ q)
  have hu2 : u.comp (DerivedArrowOver.cartesianArrow (spc φ) (LocalHomeoSheafComplex Λ q)) (spc φ) 0 (Category.id_comp _) (add_zero 0) = rhoArrow φ q := hu
  have hu' : CartesianAtClosedPoints u := fun t => by
    have h1 := hRes T T' φ q t
    have e := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (evalPoint t) (LocalHomeoSheafComplex Λ (q.pull φ))) u (DerivedArrowOver.cartesianArrow (spc φ) (LocalHomeoSheafComplex Λ q))
      (ef := evalPoint t ≫ 𝟙 _) (fg := spc φ) (efg := evalPoint t ≫ spc φ) (a := 0) (b := 0) (c := 0) rfl
      (Category.id_comp _) (by simp) (add_zero 0) (add_zero 0) (add_zero 0)
    rw [hu2] at e
    rw [← e] at h1
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 hc
  have h1 : u.Acyc := closedPointIsoCriterion₂ T' 0 _ _ u (bounded_single₂ _) (hc.bdd (bounded_single₂ _)) hu'
  rw [← hu2]
  exact DerivedArrowOver.Acyc.comp h1 (hA _ (bounded_single₂ _)) _ _
theorem acycMap_id (hCharacterProjectionTrace : StProj Λ) : AcycMap Λ (spc (ContinuousMap.id T)) :=
  hCharacterProjectionTrace T T (ContinuousMap.id T) fun t => ⟨Unit, inferInstance, {}, inferInstance, ⟨fun _ => t, continuous_const⟩,
    ⟨fun _ => 0, continuous_const⟩, fun _ _ _ => rfl, by ext x; simp [eq_comm], fun _ _ _ => rfl⟩
end RhoArrowAcyclicity
open RhoArrowAcyclicity
theorem gammaArrow_acyc (hRes : StRes Λ) (hGerm : StGerm Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (φ : C(T', T)) (q : LocalHomeoOver T) (q' : LocalHomeoOver T')
    (c : PullMap φ q q') (hb : Function.Bijective c.c) (hA : AcycMap Λ (spc φ)) : (gammaArrow Λ φ q q' c).Acyc := by
  have h1 : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (Λ := Λ) c.c c.cont c.ov))).Acyc :=
    closedPointIsoCriterion₂ T' 0 _ _ _ (bounded_single₂ _) (bounded_single₂ _) (hGerm T' (q.pull φ) q' (Finsupp.lmapDomain Λ Λ c.c)
      (good_mapDomain c.c c.cont c.ov) fun t => fib_bijOn c.c hb c.ov t)
  have h2 := rhoArrow_acyc hRes closedPointIsoCriterion₂ φ q hA
  rw [rhoArrow_eq] at h2
  rw [← gammaArrow_post φ q ⟨id, continuous_id, fun _ => rfl⟩ c.c c.cont c.ov c (fun _ => rfl)]
  exact DerivedArrowOver.Acyc.comp h1 h2 _ _
theorem gammaArrow_act_id (hRes : StRes Λ) (hGerm : StGerm Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (hCharacterProjectionTrace : StProj Λ) (q : LocalHomeoOver T)
    (φ : C(T, T)) (hφ : φ = ContinuousMap.id T) (c : PullMap φ q q) (hc : ∀ p, c.c p = p.1.2) (m : ℤ)
    (x : EtaleHypercohomology (LocalHomeoSheafComplex Λ q) m) : (gammaArrow Λ φ q q c).act x m = x := by
  subst hφ
  have hb : Function.Bijective c.c := by
    refine ⟨fun a b h => ?_, fun e => ⟨⟨(q.q e, e), rfl⟩, hc _⟩⟩
    rw [hc, hc] at h
    have h1 : a.1.1 = b.1.1 := by
      have ea : a.1.1 = q.q a.1.2 := a.2
      have eb : b.1.1 = q.q b.1.2 := b.2
      rw [ea, eb, h]
    exact Subtype.ext (Prod.ext h1 h)
  have hA := gammaArrow_acyc hRes hGerm closedPointIsoCriterion₂ _ q q c hb (acycMap_id hCharacterProjectionTrace)
  have hE := gammaArrow_comp (Λ := Λ) (ContinuousMap.id T) (ContinuousMap.id T) (ContinuousMap.id T) rfl c c c
    (fun t e h h1 h2 => (hc _).trans ((hc _).trans (hc _)).symm)
  have h2 := DerivedArrowOver.act_act (gammaArrow Λ _ q q c) (gammaArrow Λ _ q q c) x (ef := spc (ContinuousMap.id T)) (a := m) (b := m) (d := 0)
    (by rw [spc_comp_spc]; rfl) (by omega) (by omega) (by omega)
  rw [hE] at h2
  exact (hA m m (by omega)).1 h2
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
open scoped unitInterval
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
namespace CylinderHomotopyInvariance
open OnePointHomotopy
variable {D H : Type} [TopologicalSpace D] [CHaus (OnePoint D)] [T2Space D] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [MulAction H D] [ContinuousSMul H D] {Λ : Type} [CommRing Λ]
instance compHaus_interval_prod_onePoint : CHaus (I × OnePoint D) := {}
def cylinderProjection : C(I × OnePoint D, OnePoint D) := ⟨Prod.snd, continuous_snd⟩
def cylinderSlice (s : I) : C(OnePoint D, I × OnePoint D) := ⟨fun y => (s, y), continuous_const.prodMk continuous_id⟩
def onePointHomotopy₂ (f : C(I, H)) : C(I × OnePoint D, OnePoint D) := ⟨onePointHomotopyFun f, onePointHomotopyFun_cont f⟩
variable (D) in
abbrev cylinderLocalHomeo : LocalHomeoOver (I × OnePoint D) := (onePointLocalHomeo D).pull cylinderProjection
def cylinderProjPullMap : PullMap cylinderProjection (onePointLocalHomeo D) (cylinderLocalHomeo D) := ⟨id, continuous_id, fun _ => rfl⟩
def homotopyPullMap (f : C(I, H)) : PullMap (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) where
  c p := ⟨(p.1.1, (f p.1.1.1)⁻¹ • p.1.2), plusAct_eq _ _ _ p.2⟩
  cont := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_inv.comp (f.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).smul
      (continuous_snd.comp continuous_subtype_val))) _
  ov _ := rfl
def cylinderSlicePullMap (s : I) : PullMap (cylinderSlice s) (cylinderLocalHomeo D) (onePointLocalHomeo D) where
  c p := p.1.2.1.2
  cont := continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  ov p := ((congrArg Prod.snd p.2).trans p.1.2.2).symm
def identityPullMap : PullMap (ContinuousMap.id (OnePoint D)) (onePointLocalHomeo D) (onePointLocalHomeo D) where
  c p := p.1.2
  cont := continuous_snd.comp continuous_subtype_val
  ov p := p.2.symm
def onePointActionPullMap (h : H) : PullMap (plusAct h) (onePointLocalHomeo D) (onePointLocalHomeo D) where
  c p := h⁻¹ • p.1.2
  cont := (continuous_const_smul _).comp (continuous_snd.comp continuous_subtype_val)
  ov p := (plusAct_eq h _ _ p.2).symm
theorem acyc_prj (hCharacterProjectionTrace : StProj Λ) : AcycMap Λ (spc (cylinderProjection (D := D))) :=
  hCharacterProjectionTrace _ _ cylinderProjection fun t => ⟨I, inferInstance, {}, inferInstance, ⟨fun s => (s, t), continuous_id.prodMk continuous_const⟩,
    ⟨Subtype.val, continuous_subtype_val⟩, fun _ _ h => congrArg Prod.fst h,
    by
      ext ⟨s, y⟩
      constructor
      · rintro ⟨s', h⟩
        exact (congrArg Prod.snd h).symm
      · intro h
        exact ⟨s, Prod.ext rfl (Eq.symm h)⟩, Subtype.val_injective⟩
theorem gammaArrow_slice_comp_projection (s : I) : (gammaArrow Λ (cylinderSlice s) (cylinderLocalHomeo D) (onePointLocalHomeo D) (cylinderSlicePullMap s)).comp (gammaArrow Λ cylinderProjection (onePointLocalHomeo D) (cylinderLocalHomeo D) cylinderProjPullMap)
    (spc (ContinuousMap.id _)) 0 (by rw [spc_comp_spc]; rfl) = gammaArrow Λ (ContinuousMap.id _) _ _ identityPullMap :=
  gammaArrow_comp _ _ _ rfl _ _ _ fun _ _ _ _ _ => rfl
theorem spec_cylinderSlice_comp_homotopy (f : C(I, H)) (s : I) (h : H) (hh : f s = h) :
    spc (cylinderSlice (D := D) s) ≫ spc (onePointHomotopy₂ f) = spc (plusAct h) := by
  subst hh
  rw [spc_comp_spc]
  rfl
theorem r_b (f : C(I, H)) (s : I) (h : H) (hh : f s = h) :
    (gammaArrow Λ (cylinderSlice s) (cylinderLocalHomeo D) (onePointLocalHomeo D) (cylinderSlicePullMap s)).comp (gammaArrow Λ (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) (homotopyPullMap f))
      (spc (plusAct h)) 0 (spec_cylinderSlice_comp_homotopy f s h hh) = gammaArrow Λ (plusAct h) _ _ (onePointActionPullMap h) := by
  subst hh
  exact gammaArrow_comp _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _ fun _ _ _ _ _ => rfl
theorem gammaArrow_act_eq_self_of_path (hCharacterProjectionTrace : StProj Λ) (hRes : StRes Λ) (hGerm : StGerm Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (f : C(I, H)) (g : H)
    (h0 : f 0 = 1) (h1 : f 1 = g) (m : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) m) :
    (gammaArrow Λ (plusAct g) _ _ (onePointActionPullMap g)).act c m = c := by
  have hA : (gammaArrow Λ cylinderProjection (onePointLocalHomeo D) (cylinderLocalHomeo D) cylinderProjPullMap).Acyc :=
    gammaArrow_acyc hRes hGerm closedPointIsoCriterion₂ _ _ _ cylinderProjPullMap Function.bijective_id (acyc_prj hCharacterProjectionTrace)
  obtain ⟨c', hc⟩ := (hA m m (by omega)).2 ((gammaArrow Λ (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) (homotopyPullMap f)).act c m)
  have hc' : (gammaArrow Λ cylinderProjection (onePointLocalHomeo D) (cylinderLocalHomeo D) cylinderProjPullMap).act c' m = (gammaArrow Λ (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) (homotopyPullMap f)).act c m := hc
  have key : ∀ s, (gammaArrow Λ (cylinderSlice s) (cylinderLocalHomeo D) (onePointLocalHomeo D) (cylinderSlicePullMap s)).act
      ((gammaArrow Λ (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) (homotopyPullMap f)).act c m) m = c' := fun s => by
    rw [← hc', DerivedArrowOver.act_act _ _ _ (ef := spc (ContinuousMap.id _)) (a := m) (b := m) (d := 0) (by rw [spc_comp_spc]; rfl)
      (by omega) (by omega) (by omega), gammaArrow_slice_comp_projection]
    exact gammaArrow_act_id hRes hGerm closedPointIsoCriterion₂ hCharacterProjectionTrace _ _ rfl identityPullMap (fun _ => rfl) m c'
  have e0 : (gammaArrow Λ (cylinderSlice 0) (cylinderLocalHomeo D) (onePointLocalHomeo D) (cylinderSlicePullMap 0)).act
      ((gammaArrow Λ (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) (homotopyPullMap f)).act c m) m = c := by
    rw [DerivedArrowOver.act_act _ _ _ (ef := spc (plusAct (1 : H))) (a := m) (b := m) (d := 0) (spec_cylinderSlice_comp_homotopy f 0 1 h0)
      (by omega) (by omega) (by omega), r_b f 0 1 h0]
    exact gammaArrow_act_id hRes hGerm closedPointIsoCriterion₂ hCharacterProjectionTrace _ _ plusAct_one (onePointActionPullMap 1) (fun p => by
      show (1 : H)⁻¹ • p.1.2 = p.1.2
      simp) m c
  have e1 : (gammaArrow Λ (cylinderSlice 1) (cylinderLocalHomeo D) (onePointLocalHomeo D) (cylinderSlicePullMap 1)).act
      ((gammaArrow Λ (onePointHomotopy₂ f) (onePointLocalHomeo D) (cylinderLocalHomeo D) (homotopyPullMap f)).act c m) m = (gammaArrow Λ (plusAct g) _ _ (onePointActionPullMap g)).act c m := by
    rw [DerivedArrowOver.act_act _ _ _ (ef := spc (plusAct g)) (a := m) (b := m) (d := 0) (spec_cylinderSlice_comp_homotopy f 1 g h1)
      (by omega) (by omega) (by omega), r_b f 1 g h1]
  rw [← e1, key 1, ← key 0, e0]
theorem act_eq_gam (g : H) (m : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) m) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := onePointLocalHomeo D) (q' := twistLocalHomeo g) (fun x : D => (g⁻¹ • x : D)) (continuous_const_smul _)
      fun _ => rfl))).act
    ((iotaArrow (plusAct g) (twistLocalHomeo g) (OnePointTwistAction.twist_loc g)).act
      ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := (twistLocalHomeo g).push (plusAct g) (OnePointTwistAction.twist_loc g)) (q' := onePointLocalHomeo D) (id : D → D)
        continuous_id fun x => OnePointTwistAction.twist_q g x))).act c m) m) m =
      (gammaArrow Λ (plusAct g) (onePointLocalHomeo D) (onePointLocalHomeo D) (onePointActionPullMap g)).act c m := by
  let cI : PullMap (plusAct g) ((twistLocalHomeo g).push (plusAct g) (OnePointTwistAction.twist_loc g)) (twistLocalHomeo g) :=
    ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val, fun p => (plusAct_inj (D := D) g p.2).symm⟩
  let cJ : PullMap (plusAct g) (onePointLocalHomeo D) (twistLocalHomeo g) :=
    ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val, fun p => (plusAct_eq g _ _ p.2).symm⟩
  rw [iotaArrow_eq _ (plusAct_inj (D := D) g) _ (OnePointTwistAction.twist_loc g) cI (fun _ => rfl),
    DerivedArrowOver.act_act _ _ _ (ef := spc (plusAct g)) (a := m) (b := m) (d := 0) (Category.comp_id _) (by omega) (by omega) (by omega),
    gammaArrow_pre (q₀ := onePointLocalHomeo D) (q := (twistLocalHomeo g).push (plusAct g) (OnePointTwistAction.twist_loc g)) (plusAct g) (id : D → D)
      continuous_id (fun x => OnePointTwistAction.twist_q g x) cI cJ (fun _ => rfl),
    DerivedArrowOver.act_act _ _ _ (ef := spc (plusAct g)) (a := m) (b := m) (d := 0) (Category.id_comp _) (by omega) (by omega) (by omega),
    gammaArrow_post (q' := twistLocalHomeo g) (q'' := onePointLocalHomeo D) (plusAct g) _ cJ (fun x : D => (g⁻¹ • x : D)) (continuous_const_smul _)
      (fun _ => rfl) (onePointActionPullMap g) (fun _ => rfl)]
end CylinderHomotopyInvariance
open CylinderHomotopyInvariance in
theorem stHtp {Λ : Type} [CommRing Λ] (hCharacterProjectionTrace : StProj Λ) (hRes : StRes Λ) (hGerm : StGerm Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) :
    HomotopyInvariance Λ := by
  intro n D _ _ e H _ _ _ _ _ g hg m c
  have : T2Space D := e.isEmbedding.t2Space
  have γ := hg.somePath
  rw [act_eq_gam]
  exact gammaArrow_act_eq_self_of_path hCharacterProjectionTrace hRes hGerm closedPointIsoCriterion₂ ⟨γ, γ.continuous⟩ g γ.source γ.target m c
end UniformisedCohomology
end
end
