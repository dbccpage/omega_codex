import Gln.GaussianModel.Cohomology.Complexes.Abelian
import Gln.GaussianModel.Cohomology.Complexes.Derived
import Gln.GaussianModel.Cohomology.Classes.Sheaf.Defs
import Gln.GaussianModel.Ramanujan.Module.Large.Size
import Gln.GaussianModel.Ramanujan.Module.Large.Affine
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

noncomputable section
namespace GaussianCohomology
open CategoryTheory Limits RamanujanBound RamanujanBound.Variety Cut
open RamanujanBound.Pairing (moduleLength_quotient_le_of_ker)
open scoped ENNReal

variable {k : Type} [Field k] (X : Variety k) (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] {r : ℕ}

namespace Cut

structure Polar (r : ℕ) extends X.System (Fin (r + 1)) where
  polarises : X.Polarises deg

variable {X} in
abbrev Polar.axes (S : Polar X r) : Axes X.deg r := S.toSystem.axes S.polarises

def polar [X.Projective] : Polar X (X.width + 1) :=
  ⟨⟨X.pol, Fin.cons 0 (Fin.cons 0 X.coordinates.val), by simp [Fin.forall_fin_succ, X.coordinates.mem], by simpa [Fin.range_cons] using X.coordinates.irr_le⟩,
    X.polarises_pol⟩

@[simp] theorem polar_deg [X.Projective] : (polar X).deg = X.pol := rfl

variable {X R} in
def torsionPart (M : X.Rep R) (a : X.G) : Submodule R (M.Part a) where
  carrier := {m | m.1 ∈ X.torsion M}
  zero_mem' := zero_mem (X.torsion M)
  add_mem' := (X.torsion M).add_mem
  smul_mem' c _ := map_mem_torsion (M.act c)

def negligible : ObjectProperty (X.Rep R) := fun M => ∀ a, moduleLength R (M.Part a ⧸ torsionPart M a) = 0

variable {X R}

theorem Polar.negligible_iff (S : Polar X r) {M : X.Rep R} : S.axes.negligible R (toGr M) ↔ negligible X R M := by
  let T i a : Submodule R (M.Part a) := ⨆ n : ℕ, ((toGr M).act a (n • S.deg + a) (S.val i ^ n)).hom.ker
  have mem i a (m : M.Part a) : m ∈ T i a ↔ ∃ n : ℕ, S.val i ^ n • m.1 = 0 := by
    have e (n : ℕ) (m : M.Part a) : m ∈ ((toGr M).act a (n • S.deg + a) (S.val i ^ n)).hom.ker ↔ S.val i ^ n • m.1 = 0 := by
      rw [← toGr_act (b := n • S.deg + a) (by simpa using X.pow_mem (S.mem i) n)]; exact Variety.Rep.Part.val_eq_zero.symm
    refine (Submodule.mem_iSup_of_directed _ (Monotone.directed_le (monotone_nat_of_le_succ fun n m h => ?_))).trans (exists_congr fun n => e n m)
    exact (e _ m).2 (by rw [pow_succ', mul_smul, (e n m).1 h, smul_zero])
  refine Axes.negligible_iff.trans (show (∀ i a, moduleLength R (M.Part a ⧸ T i a) = 0) ↔ _ from ⟨fun h a => ?_, fun h i a => ?_⟩) <;> rw [← nonpos_iff_eq_zero]
  · refine (moduleLength_quotient_le_of_ker (LinearMap.pi fun i => (T i a).mkQ) fun m z => ?_).trans ((moduleLength_pi_le _).trans (by simp [h]))
    exact mem_torsion_iff_radical.2 (S.irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      (mem i a m).1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun z i))))))
  · refine (moduleLength_quotient_le_of_ker (torsionPart M a).mkQ fun m z => (mem i a m).2 ?_).trans (h a).le
    exact Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 ((Submodule.Quotient.mk_eq_zero (torsionPart M a)).1 z)) (S.polarises.mem_radical (S.mem i))

theorem negligible.part {Y : Variety k} {M : X.Rep R} (h : negligible X R M) {N : Y.Rep R} {a b} (f : N.Part b →ₗ[R] M.Part a)
    (t : ∀ n, (f n).1 ∈ X.torsion M → n.1 ∈ Y.torsion N) : moduleLength R (N.Part b ⧸ torsionPart N b) = 0 :=
  nonpos_iff_eq_zero.1 <| (moduleLength_quotient_le_of_ker ((torsionPart M a).mkQ ∘ₗ f) fun n z => t n ((Submodule.Quotient.mk_eq_zero (torsionPart M a)).1 z)).trans (h a).le

theorem negligible_of_null {M : X.Rep R} (h : ∀ a, moduleLength R (M.Part a) = 0) : negligible X R M :=
  fun a => nonpos_iff_eq_zero.1 ((moduleLength_quotient_le _).trans (h a).le)

theorem negligible_of_torsion {M : X.Rep R} (h : X.Null M) : negligible X R M := fun a =>
  have := Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 fun m => h m.1 : torsionPart M a = ⊤)
  moduleLength_of_subsingleton

instance [X.Projective] : (negligible X R).IsSerreClass := by
  rw [show negligible X R = ((polar X).axes.negligible R).inverseImage (parts X R) from funext fun _ => propext (polar X).negligible_iff.symm]
  infer_instance

end Cut

variable [X.Projective]

abbrev Cx := Derived (negligible X R)

namespace Cx

abbrev Q : CochainComplex (X.Rep R) ℤ ⥤ Cx X R := Derived.Q _

abbrev of : X.Rep R ⥤ Cx X R := Derived.of _

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (Q X R) := Derived.preservesSums fun F h => (polar X).negligible_iff.1 <|
  ObjectProperty.prop_of_iso _ (preservesColimitIso (parts X R) F).symm fun i => Axes.faint_colimit _ fun j => (polar X).negligible_iff.2 (h j) i

instance : HasCoproducts.{0} (Cx X R) := fun _ => Serre.hasCoproducts (Q X R)

instance (g : X.G) : Derived.Derives (negligible X R) (negligible X R) (twistF R g) :=
  .of_exact _ _ _ fun M h a => h.part (M.twistPart g a).toLinearMap fun _ => id

def twist (g : X.G) : Cx X R ⥤ Cx X R := Derived.derive _ _ (twistF R g)

instance (g : X.G) : (twist X R g).CommShift ℤ := inferInstanceAs ((Derived.derive ..).CommShift ℤ)
instance (g : X.G) : (twist X R g).IsTriangulated := inferInstanceAs (Derived.derive ..).IsTriangulated
instance (g : X.G) : (twist X R g).Linear k := inferInstanceAs ((Derived.derive ..).Linear k)

def twistQ (g : X.G) : Q X R ⋙ twist X R g ≅ (twistF R g).mapHomologicalComplex _ ⋙ Q X R := Derived.deriveQ ..
def twistOf (g : X.G) : of X R ⋙ twist X R g ≅ twistF R g ⋙ of X R := Derived.deriveOf ..

def twistZero : twist X R 0 ≅ 𝟭 _ := Derived.deriveId _ (NatIso.ofComponents (fun M => M.twistZero) fun _ => rfl)

def twistAdd (a b c : X.G) (e : a + b = c) : twist X R a ⋙ twist X R b ≅ twist X R c :=
  Derived.deriveComp _ _ _ (NatIso.ofComponents (fun M => M.twistTwist a b c e) fun _ => rfl)

instance (g : X.G) : (twist X R g).IsEquivalence :=
  .mk' (twist X R (-g)) (twistAdd X R _ _ 0 (by simp) ≪≫ twistZero X R).symm (twistAdd X R _ _ 0 (by simp) ≪≫ twistZero X R)

variable {X}

def _root_.GaussianCohomology.Cut.mulFormNatTrans (s : X.Form) (a b : X.G) (e : a + s.deg = b) : twistF R a ⟶ twistF R b where
  app M := ⟨⟨LinearMap.lsmul X.A M s.val, fun h => M.smul_mem' s.mem h (by rw [← e]; abel)⟩, (M.mul s).comm⟩
  naturality _ _ u := Variety.Rep.hom_ext fun m => (u.hom.map_smul s.val m).symm

def mul (s : X.Form) (a b : X.G) (e : a + s.deg = b) : twist X R a ⟶ twist X R b := Derived.deriveMap _ _ (mulFormNatTrans R s a b e)

def times (s : X.Form) : 𝟭 _ ⟶ twist X R s.deg := (twistZero X R).inv ≫ mul R s 0 _ (zero_add _)

section
variable {Y : Variety k} [Y.Projective] (f : Map Y X) [f.Linear] [f.Affine]

omit [X.Projective] [Y.Projective] in
variable {R} in
theorem _root_.GaussianCohomology.Cut.negligible.push {M : Y.Rep R} (h : negligible Y R M) : negligible X R (M.push f) := fun a =>
  h.part (M.pushPart f a).toLinearMap fun n t => mem_torsion_iff_forms.2 fun x => by
    obtain ⟨_, _, e⟩ := exists_forms X.irr_fg
    obtain ⟨s, i, m⟩ : ∃ s : X.Form, s.val ∈ X.irr ∧ s.val ∉ x.ideal := by
      by_contra! z
      exact x.relevant (e.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => z _ (e.le (Ideal.subset_span ⟨j, rfl⟩)))))
    obtain ⟨l, e⟩ := Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 t) (Map.Affine.mem_radical f (Ideal.le_radical i))
    exact ⟨⟨_, _, X.pow_mem s.mem l⟩, fun z => m (x.isPrime.mem_of_pow_mem _ z),
      f.push_eq ((f.push M.toMod).smul_mem (X.pow_mem s.mem l) n.2) (zero_mem _) (by rw [map_smulₛₗ, map_pow, map_zero]; exact e)⟩

instance : Derived.Derives (negligible Y R) (negligible X R) (repPushforwardFunctor R f) := .of_exact _ _ _ fun _ h => h.push f

def push : Cx Y R ⥤ Cx X R := Derived.derive _ _ (repPushforwardFunctor R f)

instance : (push R f).CommShift ℤ := inferInstanceAs ((Derived.derive ..).CommShift ℤ)
instance : (push R f).IsTriangulated := inferInstanceAs (Derived.derive ..).IsTriangulated
instance : (push R f).Linear k := inferInstanceAs ((Derived.derive ..).Linear k)

def pushLocalizationIso : Q Y R ⋙ push R f ≅ (repPushforwardFunctor R f).mapHomologicalComplex _ ⋙ Q X R := Derived.deriveQ ..
def pushOf : of Y R ⋙ push R f ≅ repPushforwardFunctor R f ⋙ of X R := Derived.deriveOf ..

end
end Cx

namespace Cut.Polar
variable {X} (S : Polar X r)

variable {R} in
theorem isZero_Q {K : CochainComplex (X.Rep R) ℤ} :
    IsZero ((S.axes.Q R).obj (((parts X R).mapHomologicalComplex _).obj K)) ↔ Serre.Within (negligible X R) K :=
  Axes.isZero_Q_iff.trans (forall_congr' fun j => ((S.axes.negligible R).prop_iff_of_iso ((Serre.homologyIso (parts X R) j).app K)).trans S.negligible_iff)

def toLarge : Cx X R ⥤ S.axes.Large R := Derived.descend ((parts X R).mapHomotopyCategory _ ⋙ S.axes.LargeLocalisation R) fun _ => S.isZero_Q.2

instance : (S.toLarge R).CommShift ℤ := by unfold toLarge; infer_instance
instance : (S.toLarge R).IsTriangulated := inferInstanceAs (Derived.descend ((parts X R).mapHomotopyCategory _ ⋙ S.axes.LargeLocalisation R) _).IsTriangulated

theorem toLarge_map {K L} (f : K ⟶ L) : (S.toLarge R).map ((Cx.Q X R).map f) = (S.axes.Q R).map (((parts X R).mapHomologicalComplex _).map f) :=
  Derived.descend_Qh ..

def toLargeQ : Cx.Q X R ⋙ S.toLarge R ≅ (parts X R).mapHomologicalComplex _ ⋙ S.axes.Q R :=
  NatIso.ofComponents (fun _ => .refl _) fun f => (Category.comp_id _).trans ((S.toLarge_map R f).trans (Category.id_comp _).symm)

def toLargeOf : Cx.of X R ⋙ S.toLarge R ≅ parts X R ⋙ S.axes.of R :=
  Functor.isoWhiskerLeft (HomologicalComplex.single _ _ 0) (S.toLargeQ R) ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex (parts X R) _ 0) (S.axes.Q R)

def toLargeTwist (g : X.G) : Cx.twist X R g ⋙ S.toLarge R ≅ S.toLarge R ⋙ S.axes.twist R g :=
  have e : twistF R g ⋙ parts X R ≅ parts X R ⋙ GrMod.twistF _ _ g := NatIso.ofComponents
    (fun M => Axes.Hom.isoMk' (fun a => (M.twistPart g a).toModuleIso) fun a b x h => ModuleCat.hom_ext <| LinearMap.ext fun m => Variety.Rep.Part.ext <|
      (toGr_act h m).trans (toGr_act (b := b + g) (by simpa) (M.twistPart g a m)).symm) fun _ => rfl
  Derived.natIso <| Functor.isoWhiskerRight (Cx.twistQ X R g) (S.toLarge R) ≪≫ Functor.isoWhiskerLeft ((twistF R g).mapHomologicalComplex _) (S.toLargeQ R) ≪≫
    Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _) (S.axes.Q R) ≪≫
    Functor.isoWhiskerLeft ((parts X R).mapHomologicalComplex _) (S.axes.twistQ R g).symm ≪≫ Functor.isoWhiskerRight (S.toLargeQ R).symm (S.axes.twist R g)

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (S.toLarge R) :=
  Derived.preservesSums_of_Q _ (preservesColimitsOfShape_of_natIso (S.toLargeQ R).symm)

variable {R} in
theorem isZero_toLarge {E : Cx X R} : IsZero ((S.toLarge R).obj E) ↔ IsZero E := S.isZero_Q.trans (Derived.isZero_Q_iff (K := E.cx)).symm

end Cut.Polar

instance : Sized (Cx X R) where
  esize E := esize (((polar X).toLarge R).obj E)
  esize_le_add t := esize_le_add (t.map _)
  esize_shift E n := (esize_iso ((((polar X).toLarge R).commShiftIso n).app E)).trans (esize_shift ..)
  esize_eq_zero := esize_eq_zero.trans (polar X).isZero_toLarge

abbrev FiniteComplexes := FinPart (Cx X R)

end GaussianCohomology
