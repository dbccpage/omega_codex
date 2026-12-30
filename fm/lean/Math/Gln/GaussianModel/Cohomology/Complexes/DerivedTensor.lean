import Gln.GaussianModel.Cohomology.Complexes.Product

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]

def structureSheafUnit (f : Map Y X) : X.O ⟶ f.push Y.O := f.pushLift Y.O X.O f.ring.toSemilinearMap fun _ _ => f.map_mem

def IsPull (f : Map Y X) [f.Linear] [f.Affine] {E : Cx X R} {P : Cx Y R} (η : E ⟶ (Cx.push R f).obj P) : Prop :=
  ∀ F, Bijective fun u : P ⟶ F => η ≫ (Cx.push R f).map u

structure Tensor (E : Cx X R) where
  T : X.Mod ⥤ Cx X R
  [additive : T.Additive]
  [sums : ∀ ι : Type, PreservesColimitsOfShape (Discrete ι) T]
  tri {S : ShortComplex X.Mod} : S.ShortExact → IsTri (T.map S.f) (T.map S.g)
  null {V : X.Mod} : X.Null V → IsZero (T.obj V)
  exactAt {n : ℤ} : (∀ j > n, E.ExactAt j) → ∀ V, ∀ j > n, (T.obj V).ExactAt j
  unit : T.obj X.O ≅ E
  twist (a : X.G) : T.obj (X.O.twist a) ≅ (Cx.twist X R a).obj E
  twist_zero : T.map X.O.twistZero.hom ≫ unit.hom = (twist 0).hom ≫ (Cx.twistZero X R).hom.app E
  mul (s : X.Form) {a b : X.G} (e : a + s.deg = b) (u : X.O.twist a ⟶ X.O.twist b) : (∀ m, u m = s.val • m) →
    T.map u ≫ (twist b).hom = (twist a).hom ≫ (Cx.mul R s a b e).app E
  times (s : X.Form) {V : X.Mod} : (∀ v : V, s.val • v = 0) → (Cx.times R s).app (T.obj V) = 0
  pull {Y : Variety k} [Y.Projective] (f : Map Y X) [f.Linear] [f.Affine] :
    ∃ (P : Cx Y R) (e : T.obj (f.push Y.O) ≅ (Cx.push R f).obj P), IsPull f (unit.inv ≫ T.map (structureSheafUnit f) ≫ e.hom)

attribute [instance] Tensor.additive Tensor.sums

variable {K : CochainComplex (X.Rep R) ℤ}
open Cx (Q)

theorem IsFlatComplex.isPull (h : IsFlatComplex K) (f : Map Y X) [f.Linear] [f.Affine] :
    IsPull f (E := (Q X R).obj K) (P := (Q Y R).obj ((complexPullbackFunctor R f).obj K)) ((Q X R).map ((pullAdjC R f).unit.app K)) := by
  obtain ⟨θ, e⟩ : ∃ θ : ∀ K, (Q X R).obj K ⟶ (Cx.push R f).obj ((Q Y R).obj ((complexPullbackFunctor R f).obj K)), ∀ K, θ K = (Q X R).map ((pullAdjC R f).unit.app K) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, w⟩ : ∃ c : ∀ L, (Q X R).obj ((complexPushforwardFunctor R f).obj L) ≅ (Cx.push R f).obj ((Q Y R).obj L),
      ∀ {K L} (v : (complexPullbackFunctor R f).obj K ⟶ L), θ K ≫ (Cx.push R f).map ((Q Y R).map v) = (Q X R).map ((pullAdjC R f).homEquiv _ _ v) ≫ (c L).hom :=
    ⟨fun _ => .refl _, fun v => by
      rw [e]; exact (congrArg _ (Derived.derive_map _ _ (repPushforwardFunctor R f) v)).trans (((Q X R).map_comp ..).symm.trans (Category.comp_id _).symm)⟩
  have nat {K L} (u : K ⟶ L) : (Q X R).map u ≫ θ L = θ K ≫ (Cx.push R f).map ((Q Y R).map ((complexPullbackFunctor R f).map u)) := by
    rw [← Category.comp_id ((complexPullbackFunctor R f).map u), w, Adjunction.homEquiv_naturality_left, Functor.map_comp_assoc, ← w,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine (congrArg (IsPull f) (e K)).mp ?_
  have ex {L} (s : L ⟶ K) [IsIso ((Q X R).map s)] : ∃ (P : _) (t : P ⟶ L), IsIso ((Q X R).map (t ≫ s)) ∧ IsIso ((Q Y R).map ((complexPullbackFunctor R f).map (t ≫ s))) :=
    have ⟨P, t, i, p⟩ := h.exists_over s; ⟨P, t, i, p.isIso_pull f h _ i⟩
  have hom {K L} {u : K ⟶ L} (o : Homotopy u 0) : (Q Y R).map ((complexPullbackFunctor R f).map u) = 0 :=
    ((Derived.HomotopyToDerived _).congr_map (HomotopyCategory.eq_of_homotopy _ _ ((repPullbackFunctor R f).mapHomotopy o))).trans ((complexPullbackFunctor R f ⋙ Q Y R).map_zero ..)
  clear e
  generalize pullAdjC R f = a at w
  generalize complexPullbackFunctor R f = Φ at *
  generalize complexPushforwardFunctor R f = Ψ at *
  intro F
  obtain ⟨L, rfl⟩ := Derived.exists_Q F
  refine ⟨fun φ ψ (z : _ ≫ _ = _ ≫ _) => sub_eq_zero.1 ?_, fun φ => ?_⟩
  · obtain ⟨M, v, s, _, e⟩ := Derived.exists_left_fraction (φ - ψ)
    replace z : (Q X R).map (a.homEquiv _ _ v) = 0 := by rw [← cancel_mono (c M).hom, ← w, ← e]; simp [reassoc_of% z]
    obtain ⟨⟨N⟩, ⟨u : N ⟶ K⟩, i, z⟩ := (MorphismProperty.map_eq_iff_precomp (Derived.HomotopyToDerived _) (Derived.null (negligible X R)).trW
      ((HomotopyCategory.quotient _ _).map (a.homEquiv _ _ v)) 0).1 (z.trans (Functor.map_zero ..).symm)
    have : IsIso ((Q X R).map u) := Localization.inverts (Derived.HomotopyToDerived _) _ _ i
    obtain ⟨P, t, -, _⟩ := ex u
    have := hom (((HomotopyCategory.homotopyOfEq (u ≫ a.homEquiv _ _ v) 0 (z.trans (comp_zero.trans ((HomotopyCategory.quotient _ _).map_zero N _).symm))).compLeft t).trans (.ofEq comp_zero))
    rw [← cancel_mono ((Q Y R).map s), e, ← cancel_epi ((Q Y R).map (Φ.map (t ≫ u))), ← Functor.map_comp, ← (a.homEquiv ..).symm_apply_apply (_ ≫ v),
      a.homEquiv_naturality_left, a.homEquiv_counit, Functor.map_comp, Category.assoc, this]
    simp
  · obtain ⟨M, v, s, _, e⟩ := Derived.exists_right_fraction (φ ≫ (c L).inv)
    obtain ⟨P, t, _, _⟩ := ex s
    refine ⟨inv ((Q Y R).map (Φ.map (t ≫ s))) ≫ (Q Y R).map ((a.homEquiv ..).symm (t ≫ v)), (cancel_epi ((Q X R).map (t ≫ s))).1 ?_⟩
    rw [reassoc_of% nat, ← Functor.map_comp, IsIso.hom_inv_id_assoc, w]
    simp [← e]

theorem Q_square {K L L' M : CochainComplex (X.Rep R) ℤ} {u : K ⟶ L} {v : L ⟶ M} {u' : K ⟶ L'} {v' : L' ⟶ M} (h : ∀ n, (u.f n).mod ≫ (v.f n).mod = (u'.f n).mod ≫ (v'.f n).mod) :
    (Q X R).map u ≫ (Q X R).map v = (Q X R).map u' ≫ (Q X R).map v' := by
  simpa using (Q X R).congr_map (HomologicalComplex.hom_ext (u ≫ v) (u' ≫ v') fun n => Variety.Rep.mod_injective (h n))

def IsFlatComplex.tensor (h : IsFlatComplex K) : Tensor ((Q X R).obj K) where
  T := tensorC K ⋙ Q X R
  tri s := Derived.isTri_Q _ (h.shortExact s)
  null {V} z := Derived.isZero_Q_iff.2 <| Serre.within_of_terms fun n => negligible_of_torsion fun x =>
    TensorProduct.inductionOn x (fun m v => map_mem_torsion (TensorProduct.mk X.A (K.X n) V m) (z v)) fun _ _ => Submodule.add_mem _
  exactAt := h.exactAt_tensor
  unit := (Q X R).mapIso ((NatIso.mapHomologicalComplex (tensorO R) _).app K)
  twist a := (Q X R).mapIso ((NatIso.mapHomologicalComplex (tensorLine R a) _).app K)
  twist_zero := Q_square fun _ => Mod.tensor_ext fun _ _ => rfl
  mul s _ _ _ u e := Q_square fun _ => Mod.tensor_ext fun m x => (congrArg (fun y : X.A => y • m) (e x)).trans (mul_smul s.val x m)
  times s V z := by
    have : ((mulFormNatTrans R s 0 _ (zero_add _)).mapHomologicalComplex _).app ((tensorC K).obj V) = 0 := HomologicalComplex.hom_ext _ _ fun n =>
      Variety.Rep.mod_injective <| Mod.hom_injective <| TensorProduct.ext' fun m v => (TensorProduct.tmul_smul s.val m v).symm.trans (by rw [z]; exact TensorProduct.tmul_zero ..)
    exact (congrArg _ (((Q X R).congr_map this).trans (Functor.map_zero ..))).trans comp_zero
  pull {Y} _ f _ _ := by
    let e := (NatIso.mapHomologicalComplex (projection R f Y.O ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorO R) _)) (.up ℤ)).app K
    refine ⟨(Q Y R).obj ((complexPullbackFunctor R f).obj K), (Q X R).mapIso e, (congrArg (IsPull f) ((Iso.inv_comp_eq _).2 (Q_square fun n => f.push_ext fun x => ?_))).mpr (h.isPull f)⟩
    obtain ⟨m, rfl⟩ := (TensorProduct.rid X.A (K.X n)).symm.surjective x
    refine (f.fromPush_pushMap (f.pull (K.X n).toMod).tensorRid.hom _).trans (.trans ?_ (f.fromPush_pushLift (f.pull (K.X n).toMod) (K.X n).toMod (f.toPull _) (fun _ _ => f.toPull_mem) _).symm)
    refine (congrArg (TensorProduct.rid Y.A _) (f.fromPush_projection Y.O _ m (structureSheafUnit f 1))).trans ?_
    change f.fromPush Y.O (structureSheafUnit f 1) • f.toPull _ m = f.toPull _ ((1 : X.A) • m)
    rw [show f.fromPush Y.O (structureSheafUnit f 1) = 1 from (f.fromPush_pushLift Y.O X.O _ (fun _ _ => f.map_mem) _).trans f.ring.map_one, one_smul, one_smul]

def Tensor.ofIso {E F : Cx X R} (T : Tensor E) (e : E ≅ F) : Tensor F :=
  { T with
    exactAt h := T.exactAt fun j l => (h j l).of_iso e.symm
    unit := T.unit ≪≫ e
    twist a := T.twist a ≪≫ Functor.mapIso _ e
    twist_zero := by simp [reassoc_of% T.twist_zero]
    mul s _ _ w u h := by simp [reassoc_of% T.mul s w u h]
    pull f _ _ := have ⟨P, i, h⟩ := T.pull f; ⟨P, i, fun F => by simpa [comp_def] using e.homFromEquiv.bijective.comp (h F)⟩ }

theorem nonempty_tensor {E : Cx X R} {n : ℤ} (h : ∀ j > n, E.ExactAt j) : Nonempty (Tensor E) := by
  obtain ⟨K, rfl⟩ := Derived.exists_Q E
  obtain ⟨L, u, _, f⟩ := exists_flat_model h
  exact ⟨f.tensor.ofIso (asIso ((Q X R).map u))⟩

end GaussianCohomology.Cut
