import Gln.GaussianModel.Cohomology.Complexes.FlatResolution
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety HomologicalComplex TensorProduct
open Cx (Q)

variable {k : Type} [Field k] {X Y : Variety k} (R : Type) [Ring R] [Algebra k R] (f : Map Y X) [f.Linear]

abbrev tensorF (V : X.Mod) : X.Rep R ⥤ X.Rep R where
  obj M := M.tensor V
  map u := Variety.Rep.tensorMap u (𝟙 V)
  map_id _ := Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => rfl)
  map_comp _ _ := Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => rfl)

instance (V : X.Mod) : (tensorF R V).Additive := ⟨Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => add_tmul ..)⟩

def tensorN {V W : X.Mod} (v : V ⟶ W) : tensorF R V ⟶ tensorF R W :=
  ⟨fun M => Variety.Rep.tensorMap (𝟙 M) v, fun _ _ _ => Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => rfl)⟩

variable {R} in
def homOfMod {M N : X.Rep R} (u : M.toMod ⟶ N.toMod) (h : ∀ c, M.op c ≫ u = u ≫ N.op c) : M ⟶ N := ⟨u, fun c m => congr($(h c) m)⟩

def tensorO : tensorF R X.O ≅ 𝟭 _ := NatIso.ofComponents
  (fun M => Variety.Rep.isoOfBijective (homOfMod (M := M.tensor X.O) (N := M) M.toMod.tensorRid.hom fun c => Mod.tensor_ext fun m a => ((M.act c).map_smul a m).symm)
    (TensorProduct.rid X.A M).bijective) fun u => Variety.Rep.mod_injective (Mod.tensor_ext fun m a => (u.hom.map_smul a m).symm)

def tensorLine (g : X.G) : tensorF R (X.O.twist g) ≅ twistF R g := NatIso.ofComponents
  (fun M => Variety.Rep.isoOfBijective (homOfMod (M := M.tensor (X.O.twist g)) (N := M.twist g) (M.toMod.tensorLine g).hom fun c =>
    Mod.tensor_ext fun m a => ((M.act c).map_smul a m).symm) (TensorProduct.rid X.A M).bijective)
  fun u => Variety.Rep.mod_injective (Mod.tensor_ext fun m a => (u.hom.map_smul a m).symm)

abbrev repPullbackFunctor : X.Rep R ⥤ Y.Rep R where
  obj M := M.pull f
  map u := Variety.Rep.pullMap u f
  map_id _ := Variety.Rep.mod_injective (f.pullFunctor.map_id _)
  map_comp _ _ := Variety.Rep.mod_injective (f.pullFunctor.map_comp ..)

instance : (repPullbackFunctor R f).Additive := ⟨Variety.Rep.mod_injective f.pullFunctor.map_add⟩

def pullAdj : repPullbackFunctor R f ⊣ repPushforwardFunctor R f where
  unit := ⟨fun M => homOfMod (M := M) (N := (M.pull f).push f) (f.unit M.toMod) fun c => f.adjunction.unit.naturality (M.op c),
    fun _ _ u => Variety.Rep.mod_injective (f.adjunction.unit.naturality u.mod)⟩
  counit := ⟨fun M => homOfMod (M := (M.push f).pull f) (N := M) (f.counit M.toMod) fun c => f.adjunction.counit.naturality (M.op c),
    fun _ _ u => Variety.Rep.mod_injective (f.adjunction.counit.naturality u.mod)⟩
  left_triangle_components M := Variety.Rep.mod_injective (f.adjunction.left_triangle_components M.toMod)
  right_triangle_components M := Variety.Rep.mod_injective (f.adjunction.right_triangle_components M.toMod)

abbrev complexPullbackFunctor := (repPullbackFunctor R f).mapHomologicalComplex (.up ℤ)
abbrev complexPushforwardFunctor := (repPushforwardFunctor R f).mapHomologicalComplex (.up ℤ)

def pullAdjC : complexPullbackFunctor R f ⊣ complexPushforwardFunctor R f :=
  ⟨(pullAdj R f).unit.mapHomologicalComplex _, (pullAdj R f).counit.mapHomologicalComplex _,
    fun K => HomologicalComplex.hom_ext _ _ fun n => (pullAdj R f).left_triangle_components (K.X n),
    fun K => HomologicalComplex.hom_ext _ _ fun n => (pullAdj R f).right_triangle_components (K.X n)⟩

omit [f.Linear] in
theorem projection_natural (N : Y.Mod) {M M' : X.Mod} (u : M ⟶ M') :
    Mod.tensorMap u (𝟙 _) ≫ f.projection N M' = f.projection N M ≫ f.pushMap (Mod.tensorMap (f.pullMap u) (𝟙 N)) :=
  f.push_ext fun x => x.inductionOn (fun m n => (f.fromPush_projection N M' (u m) n).trans
    ((f.fromPush_pushMap (Mod.tensorMap (f.pullMap u) (𝟙 N)) _).trans (congrArg _ (f.fromPush_projection N M m n))).symm) fun _ _ a b => by simp only [map_add, a, b]

def projection (N : Y.Mod) : tensorF R (f.push N) ≅ repPullbackFunctor R f ⋙ tensorF R N ⋙ repPushforwardFunctor R f := NatIso.ofComponents
  (fun M => Variety.Rep.isoOfBijective (homOfMod (M := M.tensor (f.push N)) (N := ((M.pull f).tensor N).push f) (f.projection N M.toMod) fun c =>
    projection_natural f N (M.op c)) (f.projection_bijective N M.toMod)) fun u => Variety.Rep.mod_injective (projection_natural f N u.mod)

def projectionTwist (b : Y.G) : tensorF R (f.push (Y.O.twist b)) ≅ repPullbackFunctor R f ⋙ twistF R b ⋙ repPushforwardFunctor R f :=
  projection R f _ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLine R b) _)

variable {R} {K L : CochainComplex (X.Rep R) ℤ} {n : ℤ}

abbrev tensorC (K : CochainComplex (X.Rep R) ℤ) : X.Mod ⥤ CochainComplex (X.Rep R) ℤ where
  obj V := ((tensorF R V).mapHomologicalComplex _).obj K
  map v := ((tensorN R v).mapHomologicalComplex _).app K
  map_id _ := HomologicalComplex.hom_ext _ _ fun _ => Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => rfl)
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun _ => Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => rfl)

instance : (tensorC K).Additive := ⟨HomologicalComplex.hom_ext _ _ fun _ => Variety.Rep.mod_injective (Mod.tensor_ext fun _ _ => tmul_add ..)⟩

def tensorCofan (M : X.Rep R) {ι : Type} [DecidableEq ι] (F : ι → X.Mod) :
    IsColimit (Cofan.mk (M.tensor (.sum F)) fun i => Variety.Rep.tensorMap (𝟙 M) (Mod.sumIncl F i)) :=
  have ext {N : X.Mod} {u v : M.toMod.tensor (.sum F) ⟶ N} (h : ∀ i m x, u (m ⊗ₜ DirectSum.lof X.A ι (F ·) i x) = v (m ⊗ₜ DirectSum.lof X.A ι (F ·) i x)) : u = v :=
    Mod.hom_injective (by ext; apply h)
  have ex (N : X.Rep R) (u : ∀ i, M.tensor (F i) ⟶ N) : ∃ v, ∀ i, Variety.Rep.tensorMap (𝟙 M) (Mod.sumIncl F i) ≫ v = u i := by
    obtain ⟨v, e⟩ : ∃ v : M.toMod.tensor (.sum F) ⟶ N.toMod, ∀ i m x, v (m ⊗ₜ DirectSum.lof X.A ι (F ·) i x) = u i (m ⊗ₜ x) :=
      ⟨(M.toMod.tensorSum F).hom ≫ Mod.sumDesc fun i => (u i).mod, fun i m x =>
        (congrArg (DirectSum.toModule X.A ι N fun i => (u i).hom) (directSumRight_tmul_lof X.A X.A (M₂ := (F ·)) m i x)).trans (DirectSum.toModule_lof ..)⟩
    exact ⟨homOfMod v fun c => ext fun i m x => (e i (M.act c m) x).trans (((u i).comm c (m ⊗ₜ x)).trans (congrArg (N.act c) (e i m x).symm)),
      fun i => Variety.Rep.mod_injective (Mod.tensor_ext (e i))⟩
  Cofan.IsColimit.mk _ (fun s => (ex _ s.inj).choose) (fun s => (ex _ s.inj).choose_spec) fun s _ h =>
    Variety.Rep.mod_injective (ext fun i m x => congr(Variety.Rep.Hom.hom $((h i).trans ((ex _ s.inj).choose_spec i).symm) (m ⊗ₜ x)))

open Classical in
instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (tensorC K) := preservesColimitsOfShape_of_eval _ fun n =>
  have _i (F : ι → X.Mod) := preservesColimit_of_preserves_colimit_cocone (F := tensorC K ⋙ eval _ _ n) (Mod.isCoproduct F)
    ((isColimitMapCoconeCofanMkEquiv ..).symm (tensorCofan (K.X n) F))
  preservesColimitsOfShape_of_discrete _

theorem IsFlatComplex.shortExact (h : IsFlatComplex K) {S : ShortComplex X.Mod} (s : S.ShortExact) : (S.map (tensorC K)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n =>
    have := h.flat n
    have ⟨i, e, s⟩ := (Mod.shortExact_iff S).1 s
    (shortExact_rep _).2 ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := K.X n) _ i, Module.Flat.lTensor_exact (K.X n) e, LinearMap.lTensor_surjective (K.X n) s⟩

variable [X.Projective] [Y.Projective] [Norm R] [Neumann R]

open Classical in
theorem exactAt_tensor_free {j : ℤ} (e : ((Q X R).obj K).ExactAt j) {ι : Type} (g : ι → X.G) : ((Q X R).obj ((tensorC K).obj (X.free g))).ExactAt j := by
  refine (exactAt_sigma fun i => ?_).of_iso (PreservesCoproduct.iso (tensorC K ⋙ Q X R) (fun i => X.O.twist (g i))).symm |>.of_iso <|
    (tensorC K ⋙ Q X R).mapIso (colimit.isoColimitCocone ⟨_, Mod.isCoproduct _⟩ ≪≫ (Mod.freeIsoSum g).symm)
  exact (negligible X R).prop_of_iso ((homologyFunctor _ _ j).mapIso ((NatIso.mapHomologicalComplex (tensorLine R (g i)) _).app K) ≪≫
    (Serre.homologyIso (twistF R (g i)) j).app K).symm fun a => negligible.part (M := K.homology j) e ((K.homology j).twistPart (g i) a).toLinearMap fun _ => id

theorem IsFlatComplex.exactAt_tensor (h : IsFlatComplex K) (e : ∀ j > n, ((Q X R).obj K).ExactAt j) (V : X.Mod) : ∀ j > n, ((Q X R).obj ((tensorC K).obj V)).ExactAt j := by
  classical
  obtain ⟨m, z⟩ := h.bdd
  intro j l
  obtain ⟨d, b⟩ : ∃ d : ℕ, m < j + d := ⟨(m + 1 - j).toNat, by omega⟩
  induction d generalizing V j with
  | zero => exact exactAt_of_term ((tensorF R V).map_isZero (z j (by omega)))
  | succ d ih =>
    obtain ⟨ι, g, u, s⟩ := V.exists_free
    refine .ext (Derived.isTri_Q _ (h.shortExact (Mod.shortExact (u := Mod.incl _ u.hom.ker) Subtype.val_injective (Mod.exact_incl u) s))).isExt.rot
      (exactAt_tensor_free (e j l) g) (Derived.exactAt_shift.2 (ih _ _ (by omega) (by omega)))

theorem IsFlatComplex.exactAt_pull (h : IsFlatComplex K) (e : ∀ j > n, ((Q X R).obj K).ExactAt j) : ∀ j > n, ((Q Y R).obj ((complexPullbackFunctor R f).obj K)).ExactAt j := fun j l b => by
  have : negligible X R (((((complexPullbackFunctor R f).obj K).homology j).twist b).push f) := (negligible X R).prop_of_iso
    ((homologyFunctor _ _ j).mapIso ((NatIso.mapHomologicalComplex (projectionTwist R f b) _).app K) ≪≫ (Serre.homologyIso (repPushforwardFunctor R f) j).app
      (((twistF R b).mapHomologicalComplex _).obj ((complexPullbackFunctor R f).obj K)) ≪≫ (repPushforwardFunctor R f).mapIso ((Serre.homologyIso (twistF R b) j).app _)) (h.exactAt_tensor e _ j l)
  change moduleLength R (_ ⧸ torsionPart (((complexPullbackFunctor R f).obj K).homology j) b) = 0
  generalize ((complexPullbackFunctor R f).obj K).homology j = M at this ⊢
  exact this.part (M.partCongr (by simp) ≪≫ₗ ((M.twist b).pushPart f 0 ≪≫ₗ M.twistPart b _).symm).toLinearMap fun m t =>
    (congrArg (· ∈ Y.torsion M) (f.fromPush_toPush (M.twist b).toMod (g := 0) ⟨m.1, by simpa using m.2⟩)).mp (f.mem_torsion (f.fromPush (M.twist b).toMod) t)

theorem IsFlatComplex.isIso_pull (h : IsFlatComplex K) (h' : IsFlatComplex L) (u : K ⟶ L) (i : IsIso ((Q X R).map u)) : IsIso ((Q Y R).map ((complexPullbackFunctor R f).map u)) :=
  (Derived.isTri_cone _ _).isIso_left.2 <| Derived.isZero_iff_exactAt.2 fun j =>
    ((h.cone h' u).exactAt_pull f (n := j - 1) (fun j _ => Derived.isZero_iff_exactAt.1 ((Derived.isTri_cone _ u).isIso_left.1 i) j) j (by omega)).of_iso
      ((Q Y R).mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso u (repPullbackFunctor R f)))

theorem IsFlatComplex.exists_over (h : IsFlatComplex K) (s : L ⟶ K) [IsIso ((Q X R).map s)] : ∃ (P : _) (t : P ⟶ L), IsIso ((Q X R).map (t ≫ s)) ∧ IsFlatComplex P := by
  obtain ⟨n, z⟩ := h.bdd
  obtain ⟨P, t, _, p⟩ := exists_flat_model fun j l => (exactAt_of_term (z j l)).of_iso (asIso ((Q X R).map s)).symm
  exact ⟨P, t, by rw [Functor.map_comp]; infer_instance, p⟩

end GaussianCohomology.Cut
