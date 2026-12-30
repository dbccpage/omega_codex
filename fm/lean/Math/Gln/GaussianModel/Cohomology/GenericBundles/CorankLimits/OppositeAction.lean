import Gln.GaussianModel.Cohomology.GenericBundles.ComplexAction
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.OppositeHardField
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.Pencil
import Gln.GaussianModel.Cohomology.Rank.Tensor
import Gln.GaussianModel.Cohomology.Rank.Action
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GaussianCohomology.Angles.Exact

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall FormsAsCovers.Hall.Angles
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField Lies exists_lies)
open FormsAsCovers.Hall.Angles.Values (copy_congr copy_copy copy_commute)

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] Linear.preadditiveIntLinear

variable (R M : Type) [OpField R] [AddCommGroup M] [Module R M]

def right : Mirror R →+* Module.End R (Induced (odds (R := R)) M) where
  toFun y := Induced.lift ⟨⟨fun u => evens (Mirror.of.symm y) • Induced.of _ u, by simp⟩, by simp [smul_smul, (commute _ _).eq]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul]

@[simp] theorem right_of (y) (u : M) : right R M y (Induced.of _ u) = evens (Mirror.of.symm y) • Induced.of _ u := Induced.lift_of ..

variable {R M} in
theorem exists_spectators [Module.Finite R M] [Module.Projective R M] {α : Type} [Finite α] (f : α → Module.End R M) (S : Set Site) :
    ∃ σ : Mirror R →+* Module.End R (Induced (odds (R := R)) M), (∀ a x, Induced.map odds (f a) * σ x = σ x * Induced.map odds (f a)) ∧
      (∀ x, Lies S x → σ x = right R M x) ∧ ∀ x, Lies Sᶜ x → ∃ b, σ x = Induced.map odds b := by
  classical
  obtain ⟨n, u, v, total⟩ : ∃ (n : ℕ) (u : M →ₗ[R] Fin n → R) (v : _ → M), ∀ z, ∑ i, u z i • v i = z := by
    obtain ⟨n, v, u, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    exact ⟨n, u, _, fun z => (v.pi_apply_eq_sum_univ _).symm.trans congr($h z)⟩
  obtain ⟨A, c, l⟩ := exists_lies fun (a : Option α) i => u (a.elim (v i) (f · (v i)))
  obtain ⟨w, out⟩ := exists_onto_compl c
  let mix : Site ↪ Site := ⟨fun s => if s ∈ S then halves (.inr s) else halves (.inl (w s)), fun _ _ => by dsimp only; split_ifs <;> simp⟩
  let m (x : Mirror R) := copyAlong mix (Mirror.of.symm x)
  let s (x) : Module.End R (Induced (odds (R := R)) M) := Induced.lift ⟨⟨fun z => ∑ i, odds (u z i) • m x • Induced.of _ (v i),
    by simp [add_smul, Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum, mul_smul]⟩
  have ext {p q : Module.End R (Induced (odds (R := R)) M)} (h : ∀ i, p (Induced.of _ (v i)) = q (Induced.of _ (v i))) : p = q := by
    ext z; rw [← total z]; simp [h]
  have key (a : Option α) (i x) : s x (Induced.of _ (a.elim (v i) (f · (v i)))) = m x • Induced.of _ (a.elim (v i) (f · (v i))) := by
    conv_rhs => rw [← total (a.elim ..), map_sum, Finset.smul_sum]
    simp only [s, Induced.lift_of, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, smul_smul, smul_smul]; congr 1
    exact copy_commute (((l.apply a).apply i).apply j) (fun s h t => by
      by_cases k : t ∈ S <;> simp [mix, k, ne_of_mem_of_not_mem h (out.le ⟨t, rfl⟩)]) _
  have one (i x) : s x (Induced.of _ (v i)) = m x • Induced.of _ (v i) := key none i x
  refine ⟨.mk' ⟨⟨s, ext (by simp [one, m])⟩, fun x y => ext (by simp [one, m, mul_smul])⟩ fun x y => ext (by simp [one, m, add_smul]),
    fun a x => ext fun i => ?_, fun x l => ext fun i => (one i x).trans ?_, fun x l => ?_⟩
  · change Induced.map odds (f a) (s x _) = s x (Induced.map odds (f a) _)
    simpa [one] using (key (some a) i x).symm
  · rw [right_of]; congr 1; exact copy_congr (Mirror.lies_symm l) fun _ h => ite_eq_left h
  · have : m x = odds (copyAlong w (Mirror.of.symm x)) := (copy_congr (Mirror.lies_symm l) fun _ h => ite_eq_right h).trans (copy_copy ..).symm
    refine ⟨∑ i, (LinearMap.proj i ∘ₗ u).smulRight (copyAlong w (Mirror.of.symm x) • v i), show s x = _ from ?_⟩
    ext; rw [Induced.map_of]; simp [s, this]

@[reducible] def spread : Values R ⥤ Values R := (BigLength.finite R).lift ((BigLength.finite R).ι ⋙ induce odds) fun X =>
  (Induced.moduleLength_induced (φ := odds (R := R)) (M := X.obj)).trans_lt X.2

instance : (spread R).Additive := ⟨ObjectProperty.hom_ext _ (induce odds).map_add⟩

instance : Scales (spread R) 1 := ⟨fun X => (Induced.realModuleDim_induced (φ := odds (R := R)) (M := X.obj)).trans (one_mul _).symm⟩

instance : PreservesFiniteLimits (spread R) :=
  have : PreservesFiniteLimits (spread R ⋙ (BigLength.finite R).ι) := comp_preservesFiniteLimits (BigLength.finite R).ι (induce odds)
  preservesFiniteLimits_of_reflects_of_preserves _ (BigLength.finite R).ι

instance : PreservesFiniteColimits (spread R) :=
  have : PreservesFiniteColimits (spread R ⋙ (BigLength.finite R).ι) := comp_preservesFiniteColimits (BigLength.finite R).ι (induce odds)
  preservesFiniteColimits_of_reflects_of_preserves _ (BigLength.finite R).ι

def times : LenFunctor ℤ (Values R) (NullSerreQuotient (Values R)) 1 :=
  LenFunctor.trans ({ toFunctor := spread R } : LenFunctor ℤ _ _ 1) { toFunctor := NullSerreQuotient.Q _ }

variable {R}

def onTimes (X : Values R) (σ : Mirror R →+* Module.End R (Induced (odds (R := R)) X.obj)) : Mirror R →+* End ((times R).obj X) :=
  mapAction (X := (spread R).obj X) (.comp (.mk' ⟨⟨fun f => .of (ObjectProperty.homMk (ModuleCat.ofHom f)), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl) σ) (NullSerreQuotient.Q _)

theorem onTimes_comm {X Y : Values R} {σ τ x} {f : X ⟶ Y} (h : Induced.map odds f.hom.hom ∘ₗ DFunLike.coe (F := _ →+* Module.End R _) σ x =
    DFunLike.coe (F := Mirror R →+* Module.End R _) τ x ∘ₗ Induced.map odds f.hom.hom) : act (onTimes X σ) x ≫ (times R).map f = (times R).map f ≫ act (onTimes Y τ) x :=
  ((NullSerreQuotient.Q _).map_comp ..).symm.trans (((NullSerreQuotient.Q _).congr_map (by exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext h))).trans ((NullSerreQuotient.Q _).map_comp ..))

theorem right_natural {X Y : Values R} (f : X ⟶ Y) (x) : act (onTimes X (right R _)) x ≫ (times R).map f = (times R).map f ≫ act (onTimes Y (right R _)) x :=
  onTimes_comm (by ext; simp)

theorem neglect_congr {X Y : Values R} {f g : X ⟶ Y} (h : f.hom.hom = g.hom.hom) : (NullSerreQuotient.Q _).map f = (NullSerreQuotient.Q _).map g :=
  congrArg _ (ObjectProperty.hom_ext _ (ModuleCat.hom_ext h))

instance _root_.GaussianCohomology.Angles.acts : Acts (Mirror R) (Values R) where
  M := NullSerreQuotient (Values R)
  T := times R
  ρ X := onTimes X (right R _)
  natural := right_natural
  spectators {X α _} f S _ := by
    have : FinDim R X.obj := ⟨X.2.ne⟩
    obtain ⟨V, e, inj, onto⟩ := exists_space R X.obj
    choose g h using fun a => exists_extend e inj (e ∘ₗ (f a).hom.hom)
    obtain ⟨σ, u, v, w⟩ := exists_spectators g S
    let Y : Values R := ⟨V.obj, (FinDim.ne_top (R := R) (M := V.obj)).lt_top⟩
    let i : X ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom e)
    let hom (b : Module.End R V.obj) : Y ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom b)
    have r : rank i = linearMapRealRank e := BigLength.rank_eq i
    have : IsIso ((times R).map i) := (NullSerreQuotient.isIso_map_iff ((spread R).map i)).2 <| by
      rw [rank_map (spread R), len_obj (spread R), len_obj (spread R), r]
      exact ⟨congrArg _ (linearMapRealRank_of_null_ker inj), congrArg _ (Eq.trans (by rw [realDim_eq_zero_of_moduleDim_eq_zero onto, add_zero]) (linearMapRealRank_add_coker e))⟩
    obtain ⟨τ, k⟩ : ∃ τ : Mirror R →+* End ((times R).obj X), ∀ x, act τ x ≫ (times R).map i = (times R).map i ≫ act (onTimes Y σ) x :=
      ⟨(conjRingHom (asIso ((times R).map i))).comp (onTimes Y σ), fun x => (IsIso.eq_comp_inv _).1 (by rw [Category.assoc]; rfl)⟩
    refine ⟨τ, fun a x => ?_, fun x l => ?_, fun x l => ?_⟩
    · have := (times R).congr_map (show f a ≫ i = i ≫ hom (g a) from ObjectProperty.hom_ext _ (ModuleCat.hom_ext (h a).symm))
      rw [Functor.map_comp, Functor.map_comp] at this
      simp only [← cancel_mono ((times R).map i), Category.assoc, this, reassoc_of% this, k, reassoc_of% k, onTimes_comm (f := hom (g a)) (u a x)]
    · rw [← cancel_mono ((times R).map i), k, right_natural]; exact _ ≫= neglect_congr (v x l)
    · obtain ⟨b, w⟩ := w x l
      have p := (IsPullback.of_hasPullback (i ≫ hom b) i).map (times R).toFunctor
      refine ⟨_, pullback.fst (i ≫ hom b) i, pullback.snd _ _, p.isIso_fst_of_isIso, ?_⟩
      rw [← cancel_mono ((times R).map i), ← p.w, Category.assoc, k, Functor.map_comp]; exact _ ≫= _ ≫= neglect_congr w

variable {ι p q : Type} [Fintype ι] [Fintype p] [Fintype q]

abbrev free (A : p → q → ι → R) : Pencil ι (Values R) := ⟨⨁ fun _ : p => unit R, ⨁ fun _ : q => unit R, fun i => biproduct.matrix fun s t => scalar (A s t i)⟩

theorem sum_matrix {C D : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [Category* D] [Preadditive D] [HasFiniteBiproducts D] (G : C ⥤ D) [G.Additive]
    {X : C} (β : ι → (G ⟶ G)) (f : p → q → ι → (X ⟶ X)) : ∑ i, G.map (biproduct.matrix fun s t => f s t i) ≫ (β i).app _ =
      (G.mapBiproduct fun _ : p => X).hom ≫ (biproduct.matrix fun s t => ∑ i, G.map (f s t i) ≫ (β i).app X) ≫ (G.mapBiproduct fun _ : q => X).inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Functor.mapBiproduct_inv, Functor.mapBiproduct_hom]
  refine biproduct.hom_ext _ _ fun t => biproduct.hom_ext' _ _ fun s => ?_
  simp [Preadditive.comp_sum, Preadditive.sum_comp, ← Functor.map_comp, ← Functor.map_comp_assoc]

theorem rank_free (A : p → q → ι → R) (y : ι → Mirror R) : rank ((action (Mirror R) (Values R)).mat y (free A).map) = pencilRank A fun i => Mirror.of.symm (y i) := by
  let τ : Mirror R →+* Module.End R (Induced (odds (R := R)) R) :=
    .mk' ⟨⟨fun y => Induced.lift ⟨⟨fun u => odds u • Mirror.of.symm y • Induced.of _ 1, by simp [add_smul]⟩, by simp [mul_smul]⟩,
      by ext; simp [← map_smulₛₗ]⟩, fun _ _ => by ext; simp [mul_smul]⟩ fun _ _ => by ext; simp [add_smul]
  have of (y u) : τ y (Induced.of _ u) = (odds u * Mirror.of.symm y) • Induced.of _ 1 := (Induced.lift_of ..).trans (mul_smul ..).symm
  have a (x) : (times R).map (scalar x) = act (onTimes (unit R) τ) (Mirror.of (odds x)) :=
    neglect_congr (show Induced.map _ (.toSpanSingleton R R x) = τ _ from Induced.hom_ext (by simp [of, ← map_mul, ← map_smulₛₗ]))
  have b (y) : act (onTimes (unit R) (right R _)) y = act (onTimes (unit R) τ) (Mirror.of (evens (Mirror.of.symm y))) :=
    neglect_congr (show right R R y = τ _ from Induced.hom_ext fun u => by
      rw [of, right_of, AddEquiv.symm_apply_apply, ← (commute ..).eq, mul_smul, ← map_smulₛₗ _ u, smul_eq_mul, mul_one])
  refine (congrArg rank (sum_matrix (times R).toFunctor (fun i => ⟨fun X => act (onTimes X (right R _)) (y i), fun _ _ f => (right_natural f _).symm⟩) _)).trans ?_
  have := rank_mat_neumann (onTimes (unit R) τ) (Mirror.tr (.of fun s t => dot (A s t) fun i => Mirror.of.symm (y i)))
  rw [Mirror.mrank_tr, len_obj (times R).toFunctor, show len (unit R) = 1 from realDim_self, one_mul, one_mul] at this
  rw [rank_epi_comp, rank_comp_mono]
  refine .trans (congrArg (fun f => rank (biproduct.matrix f)) ?_) this
  ext; simp [a, b, Mirror.tr, dot]

end GaussianCohomology.Angles.Exact
