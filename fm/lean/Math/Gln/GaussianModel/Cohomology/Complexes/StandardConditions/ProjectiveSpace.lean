import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Basic
import Gln.GaussianModel.Ramanujan.Module.Free.FiniteResolution

noncomputable section
namespace GaussianCohomology.Cut.Conditions
open CategoryTheory Limits RamanujanBound MvPolynomial
open scoped ModuleCat.Algebra

section
variable (k : Type) [Field k] (r : ℕ) {R : Type} [Ring R] [Algebra k R]

abbrev polyDeg := weightedHomogeneousSubmodule k fun _ : Fin (r + 1) => (1 : ℤ)

local instance : GradedAlgebra (polyDeg k r) := weightedGradedAlgebra ..

theorem map_mem (g : ℤ) : ∀ x ∈ Axes.spaceDeg r g, MvPolynomial.map (Int.castRingHom k) x ∈ polyDeg k r (AddMonoidHom.id ℤ g) :=
  fun x h d n => h fun e => n (by simp [coeff_map, e])

variable (R) in
abbrev res := GrMod.restrictF (ModuleCat.{0} R) _ _ (map_mem k r)

variable {k r}

theorem monomial_eq (d : Fin (r + 1) →₀ ℕ) (c : k) : monomial d c = c • MvPolynomial.map (Int.castRingHom k) (monomial d 1) := by simp [smul_monomial]

theorem res_full {M N : GrMod (polyDeg k r) (ModuleCat.{0} R)} (h : M.IsLinear k) (h' : N.IsLinear k) (f : (res k r R).obj M ⟶ (res k r R).obj N) :
    ∃ g, (res k r R).map g = f := by
  let u a : M.obj a ⟶ N.obj a := f.app a
  refine ⟨GrMod.homMk u fun a b x m => ?_, rfl⟩
  induction m using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ p q => simp [p, q]
  | monomial d c e =>
    have m : monomial d 1 ∈ Axes.spaceDeg r (b - a) := isWeightedHomogeneous_monomial _ _ _ e
    rw [monomial_eq, h, h', Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ ((M.restrict_act _ _ (map_mem k r) m =≫ _).symm.trans ((f.comm a b _).trans (_ ≫= N.restrict_act _ _ (map_mem k r) m)))

variable (k) in
theorem res_onto (N : GrMod (Axes.spaceDeg r) (ModuleCat.{0} R)) : ∃ M : GrMod (polyDeg k r) (ModuleCat.{0} R), M.IsLinear k ∧ Nonempty ((res k r R).obj M ≅ N) := by
  obtain ⟨α, e⟩ : ∃ α : ∀ a b, MvPolynomial (Fin (r + 1)) k →ₗ[k] (N.obj a ⟶ N.obj b), ∀ a b d c, α a b (monomial d c) = c • N.act a b (monomial d 1) :=
    ⟨fun a b => (basisMonomials _ k).constr k fun d => N.act a b (monomial d 1), fun a b d c => by
      rw [show monomial d c = c • basisMonomials _ k d by simp [smul_monomial], map_smul, Module.Basis.constr_basis]⟩
  have mem {d g} (e : Finsupp.weight (fun _ => (1 : ℤ)) d = g) : monomial d 1 ∈ Axes.spaceDeg r g := isWeightedHomogeneous_monomial _ _ _ e
  refine ⟨⟨N.obj, fun a b => (α a b).toAddMonoidHom, @fun g a b x m n => ?_, fun a => (e a a 0 1).trans (by simp), @fun g a b x c y m n => ?_⟩,
    fun a b => (α a b).map_smul, ⟨Axes.Hom.isoMk' (fun _ => .refl _) fun a b x m => ?_⟩⟩
  · induction m using IsWeightedHomogeneous.induction_on with
    | zero => exact map_zero _
    | add _ _ _ _ p q => rw [map_add, p, q, add_zero]
    | monomial d c w => simp [e, N.act_of_ne (mem w) n]
  · induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp only [mul_add, map_add, p, q, Preadditive.add_comp]
    | monomial d _ w =>
      induction y using MvPolynomial.induction_on' with
      | add _ _ p q => simp only [add_mul, map_add, p, q, Preadditive.comp_add]
      | monomial => simp [e, ← N.act_mul c _ (mem w) n, mul_smul]
  · refine (Category.comp_id _).trans ((GrMod.restrict_act _ _ (map_mem k r) _ m).trans (.trans ?_ (Category.id_comp _).symm))
    change α a b _ = N.act a b x
    clear m
    induction x using MvPolynomial.induction_on' with
    | add _ _ p q => simp only [map_add, p, q]
    | monomial d c => rw [map_monomial, e, eq_intCast, Int.cast_smul_eq_zsmul, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]

end

variable {k : Type} [Field k] {X : Variety k} {r : ℕ} {R : Type} [Ring R] [Algebra k R]

theorem isLin_iff_isLinear {N : GrMod X.deg (ModuleCat.{0} R)} : IsLin N ↔ N.IsLinear k := by
  refine isLin_iff.trans ⟨fun h a b c x => ?_, fun h c a m => ?_⟩
  · rw [Algebra.smul_def, mul_comm, N.act_mul b x (SetLike.algebraMap_mem_graded X.deg c) (zero_add a),
      show N.act a a (algebraMap k _ c) = c • 𝟙 _ from ModuleCat.hom_ext (LinearMap.ext (h c a))]
    simp
  · rw [Algebra.algebraMap_eq_smul_one, h, N.act_one]; rfl

variable (k r R)

abbrev Sp := Variety.space k (Fin (r + 1))

def spacePolar : Polar (Sp k r) r := ⟨Free.coordinates k _, (Variety.ordinary_space k _).polarises⟩

def red : Axes.Hom (Axes.space r) (spacePolar k r).axes := ⟨.id ℤ, MvPolynomial.map (Int.castRingHom k), map_mem k r, rfl, map_X _⟩

instance isEquivalence_res : (parts (Sp k r) R ⋙ (red k r).res R).IsEquivalence where
  faithful := ⟨fun e => (parts _ R).map_injective (GrMod.hom_ext fun a => by have := GrMod.congr_app e a; exact this)⟩
  full := ⟨fun {M N} f => by
    obtain ⟨g, e⟩ := res_full (isLin_iff_isLinear.1 (isLin_toGr M)) (isLin_iff_isLinear.1 (isLin_toGr N)) f
    obtain ⟨g, rfl⟩ := (parts (Sp k r) R).map_surjective (X := M) (Y := N) g
    exact ⟨g, e⟩⟩
  essSurj := ⟨fun N => have ⟨M, l, ⟨e⟩⟩ := res_onto k N
    ⟨_, ⟨((red k r).res R).mapIso ((isLin_iff_isLinear (X := Sp k r) (N := M)).2 l).essImage.getIso ≪≫ e⟩⟩⟩

variable [Norm R] [Neumann R]

variable {k r R} in
theorem isEquivalence_of [X.Projective] (P : Cx X R ⥤ (Axes.space r).Large R) [P.CommShift ℤ] [P.IsTriangulated]
    (W : CochainComplex (X.Rep R) ℤ ⥤ GradedComplex (Axes.spaceDeg r) R) (_ : W.IsEquivalence) (e : Cx.Q X R ⋙ P ≅ W ⋙ (Axes.space r).Q R)
    (z : ∀ E, IsZero (P.obj E) → IsZero E) : P.IsEquivalence := by
  have : P.ReflectsIsomorphisms := ⟨fun f i => have ⟨_, _, t⟩ := IsTri.cone f; t.isIso_left.2 (z _ ((t.map P).isIso_left.1 i))⟩
  have frac {K L} := Axes.exists_right_fraction (𝔸 := Axes.space r) (R := R) (K := K) (L := L)
  have onto : ((Axes.space r).Q R).EssSurj := inferInstance
  generalize (Axes.space r).Q R = Q at e frac onto
  let i K : P.obj ((Cx.Q X R).obj K) ≅ Q.obj (W.obj K) := e.app K
  have n {K L} (u : K ⟶ L) : P.map ((Cx.Q X R).map u) = (i K).hom ≫ Q.map (W.map u) ≫ (i L).inv := (NatIso.naturality_2 e u).symm
  have : P.Full := ⟨fun {E F} f => by
    obtain ⟨K, rfl⟩ := E.exists_Q
    obtain ⟨L, rfl⟩ := F.exists_Q
    obtain ⟨Y, u, s, _, w⟩ := frac ((i K).inv ≫ f ≫ (i L).hom)
    obtain ⟨u', hu⟩ := W.map_surjective ((W.objObjPreimageIso Y).hom ≫ u)
    obtain ⟨s', hs⟩ := W.map_surjective ((W.objObjPreimageIso Y).hom ≫ s)
    have : IsIso (P.map ((Cx.Q X R).map s')) := by rw [n, hs, Q.map_comp]; infer_instance
    have := isIso_of_reflects_iso ((Cx.Q X R).map s') P
    refine ⟨inv ((Cx.Q X R).map s') ≫ (Cx.Q X R).map u', ?_⟩
    rw [P.map_comp, P.map_inv, IsIso.inv_comp_eq, n, n, hu, hs]
    simp [← w]⟩
  refine ⟨⟨fun {E F} f f' h => sub_eq_zero.1 ?_⟩, this, ⟨fun Z => ⟨_, ⟨e.app _ ≪≫ (W ⋙ Q).objObjPreimageIso Z⟩⟩⟩⟩
  obtain ⟨C, g, t⟩ := IsTri.cone (f - f')
  obtain ⟨v, w⟩ := (t.map P).desc (𝟙 _) (by simpa [sub_eq_zero] using h)
  obtain ⟨v, rfl⟩ := P.map_surjective v
  have : IsIso (P.map (g ≫ v)) := by rw [P.map_comp, w]; infer_instance
  have := isIso_of_reflects_iso (g ≫ v) P
  rw [← cancel_mono (g ≫ v), t.zero_assoc, zero_comp, zero_comp]

abbrev toSpace : Cx (Sp k r) R ⥤ (Axes.space r).Large R := (spacePolar k r).toLarge R ⋙ (red k r).push R

instance : (toSpace k r R).IsEquivalence :=
  isEquivalence_of _ ((parts (Sp k r) R ⋙ (red k r).res R).mapHomologicalComplex _)
    (letI : (parts (Sp k r) R ⋙ (red k r).res R).asEquivalence.functor.PreservesZeroMorphisms :=
      inferInstanceAs (parts (Sp k r) R ⋙ (red k r).res R).PreservesZeroMorphisms
    ((parts (Sp k r) R ⋙ (red k r).res R).asEquivalence.mapHomologicalComplex (.up ℤ)).isEquivalence_functor)
    (Functor.isoWhiskerRight ((spacePolar k r).toLargeQ R) ((red k r).push R) ≪≫
      Functor.isoWhiskerLeft ((parts (Sp k r) R).mapHomologicalComplex _) ((red k r).localisationCompPushIso R))
    fun _ z => (spacePolar k r).isZero_toLarge.1 (esize_eq_zero.1 (((red k r).esize_push R _).symm.trans (esize_eq_zero.2 z)))

variable {k r} [X.Projective] (S : Polar X r)

omit [X.Projective] in
theorem over_space : S.Over S.map (spacePolar k r) := ⟨one_zsmul _, aeval_X S.val⟩

instance instAffineMapFinHAddNatOfNat : S.map.Affine := ⟨(Ideal.map_mono Free.irr_space.le).trans <| Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
  Set.mem_of_eq_of_mem (s := (X.irr.radical : Set X.A)) ((over_space S).val i) (S.polarises.mem_radical (S.mem i))⟩

def pushSpace : Cx.push R S.map ⋙ toSpace k r R ≅ S.toLarge R ⋙ S.axes.toSpace.push R :=
  have : S.map.ring.comp (red k r).ring = S.axes.toSpace.ring := MvPolynomial.ringHom_ext' (Subsingleton.elim ..) fun i =>
    (congrArg S.map.ring ((red k r).ring_x i)).trans (((over_space S).val i).trans (S.axes.toSpace.ring_x i).symm)
  Functor.isoWhiskerRight ((over_space S).toLargePush R) ((red k r).push R) ≪≫
    Functor.isoWhiskerLeft (S.toLarge R) ((over_space S).hom.pushComp R (red k r) S.axes.toSpace (fun _ => rfl) (RingHom.congr_fun this))

end GaussianCohomology.Cut.Conditions
