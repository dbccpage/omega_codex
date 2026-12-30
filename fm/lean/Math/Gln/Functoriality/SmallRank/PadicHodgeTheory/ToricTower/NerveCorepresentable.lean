import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.RootSystems

open CategoryTheory Function Ideal PadicHodge WittVector
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
namespace ToricTowerCochains
open PerfectTestObject
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R]
variable {T : Fin d → R}
theorem rel_map {c c' : TestObjectOver ι R} (a : c ⟶ c') {τ τ' : (compatibleRootsFunctor ι T).obj c}
    {g : C(PrimeSpectrum c.1.A, Gam p d)} (h : compatibleRootsFunctor.Rel ι τ τ' g) :
    compatibleRootsFunctor.Rel ι ((compatibleRootsFunctor ι T).map a τ) ((compatibleRootsFunctor ι T).map a τ') (g.comp (cm a.1)) := by
  rw [rel_iff] at h ⊢
  intro q k j
  have := near_map a.1 (h (cm a.1 q) k j)
  have hz : ∀ x, a.1.g (zf c.1 k x) = zf c'.1 k x := fun x => by
    rw [zf, map_pow]; exact congrArg (· ^ x.val) (RingHom.congr_fun (PerfectTestObject.hom_o a.1) _)
  have hs : ∀ y : c.1.T, a.1.g (c.1.sh (c.1.rt k y)) = c'.1.sh (c'.1.rt k (a.1.f.f y)) := fun y => by
    rw [(basic c.1).hom_sh, c.1.map_iterateRoot]
  rw [map_mul, hz, hs, hs] at this
  exact this
variable (hT : ∀ j, IsUnit (T j)) {a : ℕ} {c : TestObjectOver ι R} (z : (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj c)
def gOf : C(PrimeSpectrum c.1.A, Fin a → Gam p d) :=
  ⟨fun q i => ((tor hT).ex c (z.1 0) (z.1 i.succ)).exists.choose q,
    continuous_pi fun _ => ContinuousMap.continuous _⟩
theorem gOf_rel (i : Fin a) : compatibleRootsFunctor.Rel ι (z.1 0) (z.1 i.succ) ((ContinuousMap.eval i).comp (gOf hT z)) :=
  ((tor hT).ex c (z.1 0) (z.1 i.succ)).exists.choose_spec
theorem gOf_eq {g : C(PrimeSpectrum c.1.A, Fin a → Gam p d)}
    (h : ∀ i : Fin a, compatibleRootsFunctor.Rel ι (z.1 0) (z.1 i.succ) ((ContinuousMap.eval i).comp g)) :
    g = gOf hT z :=
  ContinuousMap.ext fun q => funext fun i => DFunLike.congr_fun (rel_uniq hT (h i) (gOf_rel hT z i)) q
def eN : (TiltedToricTower ι T).lc (Fin a → Gam p d) ⟶ c.1.toPf := locallyConstantEvalHom (TiltedToricTower.e c (z.1 0)) (gOf hT z)
theorem cechNerveTuples_corepr_naturality {c c' : TestObjectOver ι R} (b : c ⟶ c') (y : (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj c) :
    eN hT ((cechNerveTuples (compatibleRootsFunctor.u ι T) a).map b y) = eN hT y ≫ b.1.f := by
  have e1 : (gOf hT y).comp (cm b.1) = gOf hT ((cechNerveTuples (compatibleRootsFunctor.u ι T) a).map b y) :=
    gOf_eq hT _ fun i => rel_map b (gOf_rel hT y i)
  rw [eN, eN, ← e1, ← locallyConstantEvalHom_naturality, ← TiltedToricTower.e_nat]
  rfl
theorem cst_comp_eN : cst _ _ ≫ eN hT z = TiltedToricTower.e c (z.1 0) := const_comp_locallyConstantEvalHom _ _
theorem cechNerveTuples_corepr_inj {r₀ : CorepresentationOver (compatibleRootsFunctor ι T) (TiltedToricTower ι T)} (hr : r₀.e = TiltedToricTower.e) (C : PerfectTestObject p)
    {x x' : (ptR ι R).obj C} {z : (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj (CategoryTheory.Functor.Elements.mk (obj := C) x)}
    {z' : (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj (CategoryTheory.Functor.Elements.mk (obj := C) x')} (h : eN hT z = eN hT z') :
    (⟨x, z⟩ : Σ x : (ptR ι R).obj C, (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj (CategoryTheory.Functor.Elements.mk (obj := C) x)) = ⟨x', z'⟩ := by
  have h0 : r₀.e (CategoryTheory.Functor.Elements.mk (obj := C) x) (z.1 0) = r₀.e (CategoryTheory.Functor.Elements.mk (obj := C) x') (z'.1 0) := by
    rw [hr, ← cst_comp_eN hT z, ← cst_comp_eN hT z', h]
  have := (r₀.bij C).1 (a₁ := ⟨x, z.1 0⟩) (a₂ := ⟨x', z'.1 0⟩) h0
  obtain rfl : x = x' := congrArg Sigma.fst this
  have e0 : z.1 0 = z'.1 0 := eq_of_heq (Sigma.mk.inj this).2
  have hg : gOf hT z = gOf hT z' := by
    refine locallyConstantEvalHom_inj (e := TiltedToricTower.e (CategoryTheory.Functor.Elements.mk (obj := C) x) (z.1 0)) ?_
    change eN hT z = locallyConstantEvalHom _ _
    rw [h, e0]; rfl
  have es : ∀ i : Fin a, z.1 i.succ = z'.1 i.succ := fun i => by
    have h1 := gOf_rel hT z i
    have h2 := gOf_rel hT z' i
    rw [← hg, ← e0] at h2
    exact rel_uniq' h1 h2
  exact congrArg (Sigma.mk x) (Subtype.ext (funext fun i => Fin.cases e0 es i))
end ToricTowerCochains
namespace L
open ToricTowerCochains in
theorem nvRep (ac : ChartCohomologyComparison p) : RootNerveCorepresented p := by
  intro R₀ _ ι d R _ _ T ch a
  obtain ⟨r₀, hr⟩ := (ac ι T ch).1.crp
  have hT := ch.1
  refine ⟨⟨fun c z => eN hT z, fun b y => cechNerveTuples_corepr_naturality hT b y, fun C => ⟨?_, fun b => ?_⟩⟩, fun c z g h φ => ?_⟩
  · rintro ⟨x, z⟩ ⟨x', z'⟩ h
    exact cechNerveTuples_corepr_inj hT hr C h
  · obtain ⟨⟨x, τ⟩, h⟩ := (r₀.bij C).2 (cst _ _ ≫ b)
    obtain ⟨g, hg⟩ := ex_g b
    have ex := fun i : Fin a => ((tor hT).ex' (CategoryTheory.Functor.Elements.mk (obj := C) x) τ
      (show C(PrimeSpectrum C.A, Gam p d) from (ContinuousMap.eval i).comp g)).exists
    choose y hy using ex
    let z : (cechNerveTuples (compatibleRootsFunctor.u ι T) a).obj (CategoryTheory.Functor.Elements.mk (obj := C) x) := ⟨Fin.cons τ y, fun _ _ => rfl⟩
    refine ⟨⟨x, z⟩, ?_⟩
    have e0 : z.1 0 = τ := rfl
    have eg := gOf_eq hT z (g := g) hy
    change locallyConstantEvalHom (TiltedToricTower.e (CategoryTheory.Functor.Elements.mk (obj := C) x) (z.1 0)) (gOf hT z) = b
    rw [← eg, e0, ← congrFun (congrFun hr (CategoryTheory.Functor.Elements.mk (obj := C) x)) τ]
    exact (congrArg (fun u => locallyConstantEvalHom u g) h).trans hg.symm
  · obtain rfl := gOf_eq hT z h
    exact locallyConstantEvalHom_apply _ _ φ
end L
end
end PerfectRingCohomology
