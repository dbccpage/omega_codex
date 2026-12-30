import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Defs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
open Ch
open GammaSpaceModel (Tot totalComplexDiagram IsDiagramQuasiIso GammaLift)
variable {m : ℕ} {J R M N : Type} [SmallCategory J] [CommRing R] [AddCommGroup M] [DifferentialGrading M] [AddCommGroup N] [DifferentialGrading N]

def cyclesMap₂ {f : M →+ N} (h : IsHom 0 f) (i : ℤ) : cycles M i →+ cycles N i :=
  (f.comp (cycles M i).subtype).codRestrict _ fun x =>
    ⟨by simpa using h.deg x.2.1, (h.comm x.1).trans ((congrArg f x.2.2).trans (map_zero f))⟩

@[simp] lemma cyclesMap_val {f : M →+ N} (h : IsHom 0 f) (i x) : (cyclesMap₂ h i x).1 = f x.1 := rfl

def IsHomologyDiagram (X : Cx m J) (i : ℤ) (F : J ⥤ ModuleCat.{0} R) : Prop := ∃ e : ∀ c, cycles (X.M c) i →+ F.obj c,
  (∀ c, Function.Surjective (e c)) ∧ (∀ c x, e c x = 0 ↔ ∃ y, d y = x.1) ∧
    ∀ c c' (φ : c ⟶ c') x, F.map φ (e c x) = e c' (cyclesMap₂ (X.isHom φ) i x)

theorem isHomologyDiagram_iff_of_quasiIso {X Y : Cx m J} {f} (h : IsDiagramQuasiIso X Y f) (i : ℤ) (F : J ⥤ ModuleCat.{0} R) : IsHomologyDiagram X i F ↔ IsHomologyDiagram Y i F := by
  obtain ⟨f, rfl⟩ : ∃ g : ∀ c, X.M c →+ Y.M c, f = fun c => ⇑(g c) := ⟨fun c => .mk' (f c) (h.1.add c), rfl⟩
  have hf (c) : IsHom 0 (f c) := ⟨h.1.deg c, h.1.comm c⟩
  have nat {c c'} (φ : c ⟶ c') (x) : f c' (X.map φ x) = Y.map φ (f c x) := h.1.nat φ x
  have sur (c) (y : cycles (Y.M c) i) : ∃ (x : cycles (X.M c) i) (z : _), d z = f c x - y := by
    obtain ⟨x, z, a, b⟩ := (h.2 c).surj y y.2.2
    refine ⟨⟨(X.isDG c).part i x, (X.isDG c).part_mem _ _, ((X.isDG c).d_part _ _).trans (by rw [a, map_zero])⟩, (Y.isDG c).part (i + 1) z, ?_⟩
    dsimp only at b ⊢
    rw [(hf c).deg.map_part (X.isDG c) (Y.isDG c), b, add_zero, map_add, (Y.isDG c).part_self y.2.1, IsDifferentialGraded.d_part,
      add_sub_cancel_right, add_sub_cancel_left]
  have inj (c) (x : cycles (X.M c) i) : (∃ y, d y = f c x) ↔ ∃ y, d y = x.1 :=
    ⟨fun ⟨y, a⟩ => (h.2 c).inj _ y x.2.2 a, fun ⟨y, a⟩ => ⟨f c y, by rw [(hf c).comm, a]⟩⟩
  choose s z hs using sur
  constructor <;> rintro ⟨e, e1, e2, e3⟩
  · have key (c) (x : cycles (X.M c) i) (y : cycles (Y.M c) i) (w) (a : d w = f c x - y) : e c (s c y) = e c x := by
      rw [← sub_eq_zero, ← map_sub, e2, ← inj]
      exact ⟨z c y - w, by simp [hs, a]⟩
    refine ⟨fun c => .mk' (fun y => e c (s c y)) fun x y => ?_, fun c v => ?_, fun c y => ?_, fun c c' φ y => ?_⟩
    · rw [← map_add]
      exact key c _ _ (z c x + z c y) (by simp [hs, add_sub_add_comm])
    · obtain ⟨x, rfl⟩ := e1 c v
      exact ⟨cyclesMap₂ (hf c) i x, key c _ _ 0 (by simp)⟩
    · exact ((e2 _ _).trans (inj _ _).symm).trans
        ⟨fun ⟨w, a⟩ => ⟨w - z c y, by simp [a, hs]⟩, fun ⟨w, a⟩ => ⟨w + z c y, by simp [a, hs]⟩⟩
    · exact (e3 _ _ φ _).trans (key c' _ _ (Y.map φ (z c y)) (by simp [(Y.isHom φ).comm, hs, nat])).symm
  · refine ⟨fun c => (e c).comp (cyclesMap₂ (hf c) i), fun c v => ?_, fun c x => (e2 _ _).trans (inj c x),
      fun c c' φ x => (e3 _ _ φ _).trans (congrArg (e c') (Subtype.ext (nat φ x).symm))⟩
    obtain ⟨y, rfl⟩ := e1 c v
    refine ⟨s c y, ?_⟩
    rw [AddMonoidHom.comp_apply, ← sub_eq_zero, ← map_sub, e2]
    exact ⟨_, hs c y⟩

section
variable (K : ChainComplex (ModuleCat.{0} R) ℕ) (i : ℕ)

lemma of_inj : Function.Injective (Tot.of K i) := Function.LeftInverse.injective (Tot.get_of i)

lemma exists_cyc : ∃ u : K.cycles i ≃+ cycles (Tot K) i, ∀ x, (u x).1 = Tot.of K i (K.iCycles i x) := by
  let u : K.cycles i →+ cycles (Tot K) i := (Tot.of K i ∘ₗ (K.iCycles i).hom).toAddMonoidHom.codRestrict _ fun x =>
    ⟨Tot.of_mem _ _, (Tot.d_of i (K.iCycles i x)).trans (by rw [← ModuleCat.comp_apply, K.iCycles_d]; simp)⟩
  refine ⟨.ofBijective u ⟨fun x y e => (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
    (of_inj K i (congrArg Subtype.val e)), ?_⟩, fun _ => rfl⟩
  rintro ⟨_, ⟨x, rfl⟩, h⟩
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.mk _ _ (K.iCycles_d i (i - 1))).exact_of_f_is_kernel
    (K.cyclesIsKernel i (i - 1) (by cases i <;> simp))) x (of_inj K _ ((Tot.d_of i x).symm.trans (Eq.trans h (map_zero _).symm)))
  exact ⟨y, Subtype.ext (congrArg (Tot.of K i) hy)⟩

lemma π_eq_zero (x : K.cycles i) : K.homologyπ i x = 0 ↔ ∃ y, d y = Tot.of K i (K.iCycles i x) := by
  have e : K.homologyπ i x = 0 ↔ ∃ y, K.toCycles (i + 1) i y = x :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (i + 1) i)).exact_of_g_is_cokernel (K.homologyIsCokernel (i + 1) i (by simp))) x
  have t (y) : d (Tot.of K (i + 1) y) = Tot.of K i (K.iCycles i (K.toCycles (i + 1) i y)) := by
    rw [Tot.d_of_succ, ← ModuleCat.comp_apply, K.toCycles_i]
  refine e.trans ⟨fun ⟨y, h⟩ => ⟨_, h ▸ t y⟩, fun ⟨y, h⟩ => ?_⟩
  obtain ⟨z, hz⟩ := Tot.mem_nat.1 ((Tot.isDifferentialGraded_tot K).part_mem (i + 1 : ℕ) y)
  refine ⟨z, (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance (of_inj K i ?_)⟩
  rw [← t, hz, IsDifferentialGraded.d_part, h, Nat.cast_succ, add_sub_cancel_right, IsDifferentialGraded.part_self _ (Tot.of_mem _ _)]
end

theorem isH_cxOf_homologyFunctor (C : J ⥤ ChainComplex (ModuleCat.{0} (ZMod m)) ℕ) (i : ℕ) :
    IsHomologyDiagram (totalComplexDiagram C) i (C ⋙ HomologicalComplex.homologyFunctor _ _ i) := by
  choose u hu using fun c => exists_cyc (C.obj c) i
  let e (c) : cycles (Tot (C.obj c)) i →+ (C.obj c).homology i := ((C.obj c).homologyπ i).hom.toAddMonoidHom.comp (u c).symm.toAddMonoidHom
  have he (c x) : e c (u c x) = (C.obj c).homologyπ i x := by simp [e]
  refine ⟨e, fun c => ((ModuleCat.epi_iff_surjective ((C.obj c).homologyπ i)).1 inferInstance).comp (u c).symm.surjective,
    fun c => (u c).surjective.forall.2 fun x => ?_, fun c c' φ => (u c).surjective.forall.2 fun x => ?_⟩
  · have := π_eq_zero _ i x
    rwa [← he, ← hu] at this
  · have : cyclesMap₂ ((totalComplexDiagram C).isHom φ) i (u c x) = u c' (HomologicalComplex.cyclesMap (C.map φ) i x) := Subtype.ext <| by
      rw [cyclesMap_val, hu, hu, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
      exact Tot.map_of _ _ _
    rw [this]
    exact (congrArg _ (he c x)).trans
      ((ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (C.map φ) i) x).trans (he _ _).symm)

theorem isHomologyDiagram_lift {X : Cx m J} (a : GammaLift X) (i : ℕ) : IsHomologyDiagram X i (a.sp ⋙ GammaSpaceModel.H (ZMod m) i) :=
  (isHomologyDiagram_iff_of_quasiIso a.quasiIso_toComplex _ _).1 ((isHomologyDiagram_iff_of_quasiIso a.quasiIso_toSpace _ _).2 (isH_cxOf_homologyFunctor _ i))

attribute [local irreducible] GammaSpaceModel.H in
theorem isModule_lift_space {κ : Type} [Field κ] {X : Cx m (J × SingleObj κˣ)} (h : Pat.IsMod X) (l : GammaLift X) : GammaSpaceModel.IsMod m l.sp := by
  refine ⟨fun j n a b c s => ?_, h.bounded.imp fun b hb n hn j => ?_⟩ <;> obtain ⟨e, e1, e2, e3⟩ := isHomologyDiagram_lift l n
  · let j' : J × SingleObj κˣ := (j, .star _)
    let t (a : κˣ) : j' ⟶ j' := (𝟙 j, a)
    refine ConcreteCategory.hom_ext _ _ ((e1 j').forall.2 fun x => ?_)
    refine (congrArg₂ (· + ·) (e3 _ _ (t a) x) (e3 _ _ (t b) x)).trans (Eq.trans ?_ (e3 _ _ (t c) x).symm)
    refine (map_add (e j') _ _).symm.trans (sub_eq_zero.1 ((map_sub (e j') _ _).symm.trans ((e2 _ _).2 ?_)))
    exact h.add j' a b c s x.1 x.2.2
  · have : Subsingleton ((l.sp ⋙ GammaSpaceModel.H (ZMod m) n).obj j) :=
      subsingleton_of_forall_eq 0 ((e1 j).forall.2 fun x => (e2 j x).2 (hb n (by omega) j x.1 x.2.1 x.2.2))
    exact ModuleCat.isZero_of_subsingleton ((l.sp ⋙ GammaSpaceModel.H (ZMod m) n).obj j)

end ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
