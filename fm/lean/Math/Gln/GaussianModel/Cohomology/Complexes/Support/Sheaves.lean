import Gln.GaussianModel.Cohomology.Complexes.Support.Devissage

noncomputable section
namespace GaussianCohomology
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cut
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R]

namespace Cut.Support

abbrev sat : X.Rep R ⥤ X.Rep R where
  obj M := M.H 0
  map u := Variety.Rep.mapH u 0
  map_id _ := Variety.Rep.mod_injective ((Mod.functorH X 0).map_id _)
  map_comp _ _ := Variety.Rep.mod_injective ((Mod.functorH X 0).map_comp ..)

instance : (sat (X := X) (R := R)).Additive := ⟨Variety.Rep.mod_injective (Mod.functorH X 0).map_add⟩

def toSat (K : CochainComplex (X.Rep R) ℤ) : K ⟶ (sat.mapHomologicalComplex _).obj K := ⟨fun n => (K.X n).toH, fun _ _ _ => rfl⟩

theorem isoMod_toSat (K : CochainComplex (X.Rep R) ℤ) (P : ObjectProperty (X.Rep R)) [P.IsSerreClass] (h : ∀ M : X.Rep R, X.Null M → P M) :
    Serre.IsoMod P (toSat K) := Serre.isoMod_of_terms fun n =>
  ⟨P.prop_of_iso (kernelIso (K.X n).toH).symm (h _ fun m => (map_mem_torsion_iff (Submodule.injective_subtype _)).1 (toH_eq_zero.1 m.2)),
    P.prop_of_iso (cokernelIso (K.X n).toH).symm (h _ (null_coker_toH X (K.X n)))⟩

def misses (x : X.Point) : ObjectProperty (X.Rep R) := fun M => x ∉ X.supp M

theorem misses_of_null (x : X.Point) (M : X.Rep R) (h : X.Null M) : misses x M := by simp [misses, h.supp_eq]

theorem null_of_isZero {M : X.Rep R} (z : IsZero M) : X.Null M := fun m => (isZero_rep.1 z).elim 0 m ▸ zero_mem _

instance (x : X.Point) : (misses (R := R) x).IsSerreClass := isSerreClass_of_exact (misses_of_null _ _ (null_of_isZero (isZero_zero _)))
  fun e a c m => (supp_subset_of_exact ((exact_rep _).1 e) m).elim a c

def homologyEquiv {S : Type} [Ring S] (T : X.Rep R ⥤ ModuleCat.{0} S) [T.Additive] [T.PreservesHomology] (K : CochainComplex (X.Rep R) ℤ) (j : ℤ) :
    T.obj (K.homology j) ≃ₗ[S] _ ⧸ (T.map (K.d (j - 1) j)).hom.range.comap (T.map (K.d j (j + 1))).hom.ker.subtype :=
  (T.mapIso (K.homologyIsoSc' (j - 1) j (j + 1) (by simp) (by simp)) ≪≫ (ShortComplex.mapHomologyIso _ T).symm ≪≫
    ShortComplex.moduleCatHomologyIso _).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict ..)

end Cut.Support

variable [X.Projective] [Norm R] [Neumann R]
open Support

theorem Cut.of_sheaves (K : CochainComplex (X.Rep R) ℤ) (T : Finset ℤ) (s : ∀ j ∈ T, (K.X j).IsSheaf) (z : ∀ j ∉ T, X.Null (K.X j)) :
    isFin _ ((Cx.Q X R).obj K) ∧ ((Cx.Q X R).obj K).cl = ∑ j ∈ T, (-1 : ℝ) ^ j • (K.X j).cl ∧ ((Cx.Q X R).obj K).supp ⊆ ⋃ j, X.supp (K.homology j) := by
  let L := (sat.mapHomologicalComplex _).obj K
  have e : _ ≅ (Cx.Q X R).obj L := @asIso _ _ _ _ _ ((Derived.isIso_Q_iff _).2 (isoMod_toSat K _ fun _ => negligible_of_torsion))
  have o j (h : j ∉ T) i : Subsingleton (X.H i (K.X j)) := subsingleton_of_forall_eq 0 (z j h).H_eq_zero
  have S : OfSheaves L := ⟨fun j => (K.X j).like_H.isSheaf ((em _).elim (s j) (Variety.Rep.isSheaf_of_null ∘ z j)), T.sup Int.natAbs, fun j l =>
    isZero_rep.2 (o j (fun m => by have := T.le_sup (f := Int.natAbs) m; grind) 0)⟩
  refine ⟨S.isFin.of_iso e.symm, ?_, fun x m => by_contra fun n => ?_⟩
  · rw [Cx.cl_congr e, S.cl, show ∑ᶠ j : ℤ, (-1 : ℝ) ^ j • (L.X j).cl = _ from finsum_congr fun j => congrArg ((-1 : ℝ) ^ j • ·) (K.X j).like_H.cl.symm]
    exact finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun j h => by rw [ClassSpace.cl_of_null (z j h), smul_zero])
  rw [supp_iso e, supp_eq S.isFin] at m
  obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
  have h : misses x (L.homology j) := (Serre.isZero_q _).1 <| ((Serre.isZero_q (misses x)).2 fun m => n (Set.mem_iUnion_of_mem j m)).of_iso
    (@asIso _ _ _ _ _ ((Serre.isIso_q ..).2 (isoMod_toSat K _ (misses_of_null x) j))).symm
  refine ((Cx.H X R j).obj _).toMod.notMem_supp_of_deg (fun g c d => ?_) m
  obtain ⟨n, ⟨t, p, q⟩, r⟩ := ((X.ample_pol x (-g)).and (T.eventually_all.2 fun j m => (s j m).eventually X.ample_pol 0)).exists
  have fine j : (K.X j).Fine (0 + n • X.pol) := (em _).elim (fun m => (r j m).fine) fun m =>
    have := o j m
    have : Subsingleton (((K.X j).H 0).Part (0 + n • X.pol)) := Variety.Rep.Part.val_injective.subsingleton
    ⟨fun _ => Subsingleton.elim .., inferInstance, inferInstance⟩
  have fin j : Module.Finite R ((partF R (0 + n • X.pol)).obj (L.X j)) := (fine j).finite
  have proj j : Module.Projective R ((partF R (0 + n • X.pol)).obj (L.X j)) := (fine j).projective
  have : Module.Finite R ((L.homology j).Part (0 + n • X.pol)) := .equiv (homologyEquiv (partF R (0 + n • X.pol)) L j).symm
  have : Module.Projective R ((L.homology j).Part (0 + n • X.pol)) := .of_equiv (homologyEquiv (partF R (0 + n • X.pol)) L j).symm
  obtain ⟨b, w⟩ := (Cx.toCohomology_part_bijective (K := L) (j := j) fun j => (fine j).good).2 ⟨t • c, Mod.smul_mem' _ p d (by abel)⟩
  obtain ⟨a, u, v⟩ := notMem_supp.1 h b.1
  refine ⟨a * t, x.isPrime.mul_notMem u q, ?_⟩
  rw [mul_smul, ← show (Cx.toH X R j).app L b.1 = t • c from congrArg Variety.Rep.Part.val w]
  exact (((Cx.toH X R j).app L).hom.map_smul a b.1).symm.trans ((congrArg _ v).trans (map_zero _))

theorem Cut.supp_of_subset {M : X.Rep R} (s : M.IsSheaf) : ((Cx.of X R).obj M).supp ⊆ X.supp M :=
  (of_sheaves ((HomologicalComplex.single _ _ 0).obj M) {0} (by simpa) fun j h =>
    null_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simpa using h))).2.2.trans <| Set.iUnion_subset fun j => by
      obtain rfl | n := eq_or_ne j 0
      · exact supp_subset_of_injective _ (Variety.Rep.bijective_iso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M)).1
      · simp [(null_of_isZero (HomologicalComplex.isZero_single_obj_homology (.up ℤ) _ M j n)).supp_eq]

namespace ClassSpace
variable {ι : Type} [Fintype ι] {Y : ι → Variety k} [∀ i, (Y i).Projective] (f : ∀ i, Map (Y i) X) [∀ i, (f i).Linear] [∀ i, Immersion (f i)]

theorem exists_sum_push_complex (K : CochainComplex (X.Rep R) ℤ) (T : Finset ℤ) (s : ∀ j ∈ T, (K.X j).IsSheaf) (z : ∀ j ∉ T, X.Null (K.X j))
    (e : ∀ j, X.ExactOn (⋃ i, X.zeros (idealOf (f i)))ᶜ (K.d (j - 1) j).hom (K.d j (j + 1)).hom) :
    ∃ y : ∀ i, ClassSpace (Y i) R, ∑ j ∈ T, (-1 : ℝ) ^ j • (K.X j).cl = ∑ i, push (f i) (y i) :=
  have ⟨fin, c, l⟩ := of_sheaves K T s z
  have : (Variety.Rep.forget X R ⋙ Mod.toModuleCat X).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ e => (e.map (Variety.Rep.forget X R)).map (Mod.toModuleCat X)
  c ▸ exists_cl_eq_sum f fin (l.trans (Set.iUnion_subset fun j => (supp_congr (homologyEquiv (Variety.Rep.forget X R ⋙ Mod.toModuleCat X) K j)).trans_subset
    (Set.disjoint_compl_left_iff_subset.1 ((exactOn_iff_disjoint fun m => congr($(K.d_comp_d (j - 1) j (j + 1)) m)).1 (e j)))))

theorem exists_sum_push (E : X.Rep R) (h : X.supp E ⊆ ⋃ i, X.zeros (idealOf (f i))) : ∃ y : ∀ i, ClassSpace (Y i) R, E.cl = ∑ i, push (f i) (y i) := by
  by_cases s : E.IsSheaf
  exacts [Cx.cl_of s ▸ exists_cl_eq_sum f (Cx.isFin_of s) ((supp_of_subset s).trans h), ⟨0, by simp [cl_of_not s]⟩]

theorem mem_of_cover (h : ∀ x : X.Point, ∃ i, idealOf (f i) ≤ x.ideal) {A : Submodule ℝ (ClassSpace X R)} (c : IsClosed (A : Set (ClassSpace X R)))
    (m : ∀ i y, push (f i) y ∈ A) (x : ClassSpace X R) : x ∈ A :=
  mem_of_twist c X.ample_pol 0 (fun E _ => .of_forall fun n =>
    have ⟨_, e⟩ := exists_sum_push f (E.twist (n • X.pol)) fun x _ => Set.mem_iUnion.2 (h x); e ▸ sum_mem fun _ _ => m ..) x

theorem ext_cover (h : ∀ x : X.Point, ∃ i, idealOf (f i) ≤ x.ideal) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {S T : ClassSpace X R →L[ℝ] B}
    (e : ∀ i y, S (push (f i) y) = T (push (f i) y)) : S = T :=
  ContinuousLinearMap.ext (mem_of_cover f h (A := S.toLinearMap.eqLocus T) (isClosed_eq S.continuous T.continuous) e)

end ClassSpace
end GaussianCohomology
