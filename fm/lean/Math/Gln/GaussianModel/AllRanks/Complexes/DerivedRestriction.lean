import Gln.GaussianModel.AllRanks.Complexes.ProjectiveCone
import Gln.GaussianModel.AllRanks.Complexes.SheafInvariance
import Mathlib.CategoryTheory.Adjunction.Additive

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Function CochainComplex HomologicalComplex

variable {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : ℤ → S} [GradedRing 𝒜] {r : ℕ} {R : Type} [Ring R] (c : Coords 𝒜 r)
  {M M' : GrMod (coneDeg 𝒜) (ModuleCat.{0} R)}

theorem Coords.isIso_of [BigLength R] {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (i : ∀ a, Injective (f.app a)) (s : ∀ a ≥ 0, Surjective (f.app a)) :
    IsIso ((c.axes.of R).map f) := by
  have : Mono f := (GrMod.mono_iff f).2 fun a => (ModuleCat.mono_iff_injective _).2 (i a)
  refine (isIso_of_iff f).2 (ObjectProperty.isoModSerre_of_mono _ _ (negligible_of_torsion fun i a m => ⟨a.natAbs, fun b => ?_⟩))
  obtain l | l := le_or_gt 0 b
  · obtain ⟨x, e⟩ := ((ModuleCat.epi_iff_surjective _).1 ((GrMod.epi_iff (cokernel.π f)).1 inferInstance b)).comp (s b l) ((cokernel f).act a b (c.x i ^ a.natAbs) m)
    exact e.symm.trans congr(($(cokernel.condition f)).app b x)
  · rw [GrMod.act_of_ne _ (SetLike.pow_mem_graded _ (c.mem i)) (by rw [nsmul_one]; omega)]; rfl

variable (M) in
def mulHyperplaneAtInfinity : M.twist (-1) ⟶ M := GrMod.homMk (fun a => M.act _ a (horizon 𝒜)) fun a b x h =>
  (M.act_comp (by simpa) _ _).trans (.trans (by rw [Rees.central (horizon_mem (a := 0) rfl) (by simp)]) (M.act_comp' h _ _).symm)

@[reassoc] theorem mulHyperplaneAtInfinity_comp (f : M ⟶ M') : mulHyperplaneAtInfinity M ≫ f = (GrMod.twistF _ _ (-1)).map f ≫ mulHyperplaneAtInfinity M' := GrMod.hom_ext fun _ => f.comm ..

instance (f : M ⟶ M') [h : Mono f] : Mono ((GrMod.twistF _ _ (-1)).map f) := (GrMod.mono_iff _).2 fun _ => (GrMod.mono_iff f).1 h _

instance (f : M ⟶ M') [h : Epi f] : Epi ((GrMod.twistF _ _ (-1)).map f) := (GrMod.epi_iff _).2 fun _ => (GrMod.epi_iff f).1 h _

variable (R) in
theorem exists_quot : ∃ (F : _) (a : F ⊣ c.top.res R), ∀ M, Epi (a.unit.app M) ∧ ∃ w, (ShortComplex.mk (mulHyperplaneAtInfinity M) (a.unit.app M) w).Exact := by
  have ex M : ∃ (N : _) (η : M ⟶ (c.top.res R).obj N), Epi η ∧ ∃ w, (ShortComplex.mk (mulHyperplaneAtInfinity M) η w).Exact := by
    have z : mulHyperplaneAtInfinity (cokernel (mulHyperplaneAtInfinity M)) = 0 := zero_of_epi_comp ((GrMod.twistF _ _ (-1)).map (cokernel.π (mulHyperplaneAtInfinity M)))
      ((mulHyperplaneAtInfinity_comp _).symm.trans (cokernel.condition _))
    have e : cokernel (mulHyperplaneAtInfinity M) ≅ (c.top.res R).obj ((cokernel (mulHyperplaneAtInfinity M)).restrict (.id ℤ) _ inCone_mem) := by
      generalize cokernel (mulHyperplaneAtInfinity M) = Q at z
      refine Hom.isoMk' (fun _ => .refl _) fun a b x h => ?_
      refine .trans (b := Q.act a b (inCone 𝒜 (leading 𝒜 x))) (show Q.act a b x = _ from ?_)
        ((GrMod.restrict_act _ _ c.top.mem _ h).trans (Q.restrict_act (.id ℤ) _ inCone_mem (c.top.mem _ _ h))).symm
      refine cone_induction h (fun j k _ y _ => ?_) (by simp +contextual)
      obtain _ | j := j
      · simp
      · rw [pow_succ', mul_assoc, ← Q.act_comp' (horizon_mem (neg_add_cancel_right b 1)), show Q.act (b + -1) b _ = 0 from congr(($z).app b)]; simp
    exact ⟨_, cokernel.π _ ≫ e.hom, inferInstance, by simp,
      ShortComplex.exact_of_iso (S₁ := .mk _ _ (cokernel.condition (mulHyperplaneAtInfinity M))) (by exact ShortComplex.isoMk (.refl _) (.refl _) e)
        (ShortComplex.exact_cokernel _)⟩
  choose N η epi w ex using ex
  have bij M P : Bijective fun g : N M ⟶ P => η M ≫ (c.top.res R).map g := by
    refine ⟨fun f g e => GrMod.hom_ext fun a => (GrMod.congr_app ((cancel_epi (η M)).1 e) a :), fun f => ?_⟩
    obtain ⟨g, e⟩ := (ex M).desc' f <| (mulHyperplaneAtInfinity_comp f).trans <| (congrArg _ (GrMod.hom_ext fun b =>
      (P.restrict_act _ _ c.top.mem (horizon_mem (neg_add_cancel_right b 1))).trans (by simp))).trans comp_zero
    have k (P : GrMod 𝒜 (ModuleCat.{0} R)) {a b x} (h : x ∈ 𝒜 (b - a)) : ((c.top.res R).obj P).act a b (inCone 𝒜 x) = P.act a b x :=
      (P.restrict_act _ _ c.top.mem (inCone_mem _ _ h)).trans (congrArg _ (leading_inCone x))
    exact ⟨GrMod.homMk g.app fun a b x h => (k _ h =≫ _).symm.trans ((g.comm ..).trans (_ ≫= k _ h)), e⟩
  refine ⟨_, Adjunction.adjunctionOfEquivLeft (G := c.top.res R) (F_obj := N) (fun M P => .ofBijective _ (bij M P)) fun _ _ _ _ _ => rfl, fun M => ⟨epi M, w M, ex M⟩⟩

variable (R) in
theorem exists_reduce [BigLength R] : ∃ Ψ, Nonempty (Ψ ⊣ c.top.push R) ∧ (∀ X, IsExt ((c.cone.axes.twist R (-1)).obj X) X ((c.top.push R).obj (Ψ.obj X))) ∧
    ∀ M N (p : M ⟶ (c.top.res R).obj N), IsTop (horizon 𝒜) p → Nonempty (Ψ.obj ((c.cone.axes.of R).obj M) ≅ (c.axes.of R).obj N) := by
  obtain ⟨F, adj, h⟩ := exists_quot R c
  choose epi w ex using h
  have := adj.left_adjoint_additive
  let flat (K : GradedComplex (coneDeg 𝒜) R) := ∀ j, Mono (mulHyperplaneAtInfinity (K.X j))
  have mono {M : GrMod (coneDeg 𝒜) (ModuleCat.{0} R)} (h : ∀ {a b : ℤ}, a + 1 = b → Injective (M.act a b (horizon 𝒜))) : Mono (mulHyperplaneAtInfinity M) :=
    (GrMod.mono_iff _).2 fun a => (ModuleCat.mono_iff_injective _).2 (h (neg_add_cancel_right a 1))
  have cone {K L} (f : K ⟶ L) (k : flat K) (l : flat L) : flat (mappingCone f) := fun j => Preadditive.mono_of_cancel_zero _ fun u z => by
    have e {M} (_ : Mono (mulHyperplaneAtInfinity M)) (v : _ ⟶ M) : u ≫ (GrMod.twistF _ _ (-1)).map v = 0 :=
      zero_of_comp_mono (mulHyperplaneAtInfinity M) (by rw [Category.assoc, ← mulHyperplaneAtInfinity_comp, reassoc_of% z, zero_comp])
    have := u ≫= (GrMod.twistF _ _ (-1)).congr_map (mappingCone.id_X f j (j + 1) rfl)
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Preadditive.comp_add, reassoc_of% e (k _), reassoc_of% e (l _), zero_comp, zero_comp, add_zero] at this
    exact this.symm
  have tri {K} (k : flat K) : IsExt ((c.cone.axes.twist R (-1)).obj ((c.cone.axes.Q R).obj K)) ((c.cone.axes.Q R).obj K)
      ((c.top.push R).obj ((c.axes.Q R).obj ((F.mapHomologicalComplex _).obj K))) :=
    (c.cone.axes.isTri_Q (S := .mk (X₁ := (twistComplex _ R (-1)).obj K) (X₂ := K) ⟨fun _ => mulHyperplaneAtInfinity _, fun _ _ _ => mulHyperplaneAtInfinity_comp _⟩
      ((adj.unit.mapHomologicalComplex _).app K) (hom_ext _ _ fun _ => w _))
      (shortExact_of_degreewise_shortExact _ fun j => .mk' (ex _) (k j) (epi _))).isExt.of_iso
      ((c.cone.axes.twistQ R (-1)).app K).symm (.refl _) ((c.top.localisationCompPushIso R).app ((F.mapHomologicalComplex _).obj K)).symm
  have res (K : GradedHomotopyCategory (coneDeg 𝒜) R) : ∃ (P : GradedHomotopyCategory _ R) (s : P ⟶ K), flat P.as ∧ IsIso ((c.cone.axes.LargeLocalisation R).map s) := by
    obtain ⟨L, g, l, _⟩ : ∃ (L : GradedComplex _ R) (g : L ⟶ K.as), flat L ∧ Epi g := by
      obtain ⟨ε, e⟩ := exists_windowCounit (𝒜 := 𝒜) (R := R)
      refine ⟨_, (ε.mapHomologicalComplex _).app K.as, fun j => mono fun e x y k => Subtype.ext ?_, epi_of_epi_f _ fun _ => e _⟩
      simpa using (windowF_act stable_univ (horizon_mem e) x).symm.trans ((congrArg Subtype.val k).trans (windowF_act stable_univ (horizon_mem e) y))
    have := mappingCone.quasiIso_descShortComplex (S := .mk _ _ (kernel.condition g)) ⟨ShortComplex.exact_kernel g⟩
    exact ⟨_, (HomotopyCategory.quotient _ _).map (mappingCone.descShortComplex (.mk _ _ (kernel.condition g))),
      cone _ (fun j => have := l j; mono_of_mono_fac (mulHyperplaneAtInfinity_comp ((kernel.ι g).f j))) l,
      inferInstanceAs (IsIso ((c.cone.axes.Q R).map (mappingCone.descShortComplex (.mk _ _ (kernel.condition g)))))⟩
  obtain ⟨_, k⟩ := Free.exists_derived (Free.homotopyAdj adj (.up ℤ)) (L := c.cone.axes.LargeLocalisation R) (L' := c.axes.LargeLocalisation R) (U' := c.top.push R)
    (c.cone.axes.null R).trW (c.axes.null R).trW (Functor.isoWhiskerLeft _ (c.top.pushIso R) ≪≫ descendIso ..) (fun P => flat P.as) res <| by
    rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩ k l i
    have z := (c.cone.axes.isTri_cone f).isIso_left.1 i
    have := esize_eq_zero.2 ((tri (cone f k l)).rot.isZero z (Functor.map_isZero _ (Functor.map_isZero _ z)))
    exact (c.axes.isTri_cone ((F.mapHomologicalComplex _).map f)).isIso_left.2 ((esize_eq_zero.1 ((Hom.esize_push R _ _).symm.trans this)).of_iso
      ((c.axes.Q R).mapIso (mappingCone.mapHomologicalComplexIso f _).symm))
  replace k := k _ (.ofIsRightAdjoint _)
  refine ⟨_, ⟨.ofIsRightAdjoint _⟩, fun X => ?_, fun M N p t => ?_⟩
  · obtain ⟨K, rfl⟩ := X.exists_Q
    obtain ⟨P, s, p, _⟩ := res ⟨K⟩
    have e := asIso ((c.cone.axes.LargeLocalisation R).map s)
    exact (tri p).of_iso (Functor.mapIso _ e) e (Functor.mapIso _ ((k P p).some.symm ≪≫ Functor.mapIso _ e))
  obtain ⟨i⟩ := k ⟨(single _ _ 0).obj M⟩ fun j => by
    obtain rfl | n := eq_or_ne j 0
    exacts [mono t.inj, ((GrMod.twistF _ _ (-1)).map_isZero (isZero_single_obj_X (.up ℤ) 0 M j n)).mono _]
  obtain ⟨g, e⟩ := (adj.homEquiv M N).surjective p
  replace e a m : ((c.top.res R).map g).app a ((adj.unit.app M).app a m) = p.app a m := congr(($e).app a m)
  have := c.isIso_of g (fun a => (injective_iff_map_eq_zero _).2 fun x z => by
    obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 ((GrMod.epi_iff _).1 (epi M) a) x
    obtain ⟨m, rfl⟩ := (t.exact (neg_add_cancel_right a 1) m).1 ((e a m).symm.trans z)
    exact congr(($(w M)).app a m)) fun a l y => let ⟨m, k⟩ := t.onto l y; ⟨_, (e a m).trans k⟩
  exact ⟨i ≪≫ (c.axes.Q R).mapIso ((singleMapHomologicalComplex F _ 0).app M) ≪≫ asIso ((c.axes.of R).map g)⟩

end Grand.GradedComplexes
