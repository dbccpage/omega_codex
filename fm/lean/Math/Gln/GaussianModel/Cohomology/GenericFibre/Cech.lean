import Gln.GaussianModel.Cohomology.Complexes.Defs

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety CategoryTheory Limits Pretriangulated Function Cut TensorProduct RamanujanBound.Serre CochainComplex

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {a : X.A} {M N : X.Rep R} (s : X.Form)

variable (R) in
def nilp (a : X.A) : ObjectProperty (X.Rep R) := fun M => ∀ m : M, ∃ n : ℕ, a ^ n • m = 0

instance : (nilp R a).IsSerreClass := isSerreClass_of_exact (fun _ => ⟨0, (isZero_rep.1 (isZero_zero _)).elim ..⟩) fun {S} e h h' m => by
  obtain ⟨n, z⟩ := h' (S.g m)
  obtain ⟨w, q⟩ := ((exact_rep S).1 e (a ^ n • m)).1 (by simpa)
  obtain ⟨l, z⟩ := h w
  exact ⟨l + n, by rw [pow_add, mul_smul, ← q, ← map_smul, z, map_zero]⟩

variable (R) in
abbrev away : X.Rep R ⥤ X.Rep R where
  obj M := M.tensor (X.O.away s)
  map u := Variety.Rep.tensorMap u (𝟙 _)
  map_id _ := Variety.Rep.mod_injective ((Variety.Rep.tensorFunctor _).map_id _)
  map_comp _ _ := Variety.Rep.mod_injective ((Variety.Rep.tensorFunctor _).map_comp ..)

instance : (away R s).Additive := ⟨Variety.Rep.mod_injective (Variety.Rep.tensorFunctor _).map_add⟩
instance : (away R s).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S e =>
  (exact_rep _).2 (Module.Flat.rTensor_exact (R := X.A) (Localization (.powers s.val)) ((exact_rep S).1 e))

variable (R) in
def toAway : 𝟭 _ ⟶ away R s where
  app M := ⟨⟨(TensorProduct.mk X.A M _).flip (1 : Localization (.powers s.val)), fun h =>
    M.tmul_mem (X.O.away s) h (Set.mem_of_eq_of_mem Localization.mk_one.symm ((X.O.toAway s).map_mem X.one_mem)) (add_zero _)⟩, fun _ _ => rfl⟩

theorem nilp.away (h : nilp R a M) : nilp R a ((away R s).obj M) := fun x => by
  induction x using TensorProduct.inductionOn with
  | tmul m b => exact (h m).imp fun _ e => by rw [smul_tmul', e, zero_tmul]
  | add x y p q =>
    obtain ⟨n, p⟩ := p; obtain ⟨l, q⟩ := q
    exact ⟨n + l, by rw [smul_add, pow_add, mul_smul, mul_smul, q, smul_comm, p]; simp⟩

theorem isoModSerre_toAway (M : X.Rep R) : (nilp R s.val).isoModSerre ((toAway R s).app M) := by
  let f : M →ₗ[X.A] M ⊗[X.A] Localization (.powers s.val) := (TensorProduct.comm ..).toLinearMap ∘ₗ TensorProduct.mk X.A _ M 1
  have : IsLocalizedModule (.powers s.val) f := IsLocalizedModule.of_linearEquiv ..
  refine ⟨(nilp R _).prop_of_iso (kernelIso _).symm fun m => ?_, (nilp R _).prop_of_iso (cokernelIso _).symm ((Submodule.mkQ_surjective _).forall.2 fun x => ?_)⟩
  · obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers s.val) f (m := m.1)).1 m.2
    exact ⟨n, Subtype.ext e⟩
  · obtain ⟨⟨m, _, n, rfl⟩, e⟩ := IsLocalizedModule.surj (.powers s.val) f x
    exact ⟨n, (Submodule.Quotient.mk_eq_zero _).2 ⟨m, e.symm⟩⟩

variable [X.Projective] [Norm R] [Neumann R]

set_option backward.isDefEq.respectTransparency false in
theorem exists_cech (P : X.Rep R → Prop) (chart : ∀ a ∈ X.irr, ∀ g, a ∈ X.deg g → ∀ M : X.Rep R, (Bijective fun m : M => a • m) → P M)
    (sum : ∀ {L M N} (p : L ⟶ M) (s : M ⟶ L) (p' : L ⟶ N) (s' : N ⟶ L), p ≫ s + p' ≫ s' = 𝟙 L → P M → P N → P L) (E : Cx X R) :
    ∃ K : CochainComplex (X.Rep R) ℤ, (∀ n, P (K.X n)) ∧ Nonempty (E ≅ (Cx.Q X R).obj K) := by
  obtain ⟨n, s, hs⟩ := exists_forms X.irr_fg
  let q := HomotopyCategory.quotient (X.Rep R) (.up ℤ)
  let Qh := Derived.HomotopyToDerived (negligible X R)
  suffices ∀ (T : Finset (Fin n)) K, (∀ a ∉ T, Within (nilp R (s a).val) K) → ∃ (C : _) (f : q.obj K ⟶ q.obj C), (∀ n, P (C.X n)) ∧ IsIso (Qh.map f) from
    let ⟨C, f, p, _⟩ := this .univ E.cx (by simp); ⟨C, p, ⟨asIso (Qh.map f)⟩⟩
  intro T K h
  induction T using Finset.cons_induction generalizing K with
  | empty =>
    refine ⟨.zero, 0, fun _ => chart 0 (zero_mem _) 0 (zero_mem _) _ (@bijective_of_subsingleton _ (isZero_rep.1 (isZero_zero _)) _),
      IsZero.isIso (Derived.isZero_Q_iff.2 fun j => negligible_of_torsion fun m b hb => ?_) ((Cx.Q X R).map_isZero HomologicalComplex.isZero_zero) _⟩
    exact (hs.ge.trans (Ideal.span_le (I := Ideal.radical (LinearMap.toSpanSingleton X.A _ m).ker) |>.2 (Set.range_subset_iff.2 fun a => h a (by simp) j m))) hb
  | cons a T _ ih =>
    let η : K ⟶ _ := ((toAway R (s a)).mapHomologicalComplex _).app K
    obtain ⟨C, f, p, i⟩ := ih (mappingCone η) fun b n => by
      obtain rfl | ne := eq_or_ne b a
      · exact (isoMod_iff_cone η).1 (isoMod_of_terms fun _ => isoModSerre_toAway ..)
      have w := h b (by simp [n, ne])
      exact (isoMod_iff_cone η).1 fun j => ⟨(nilp R _).prop_of_mono (kernel.ι _) (w j),
        (nilp R _).prop_of_epi (cokernel.π _) (w.map (P' := nilp R _) (away R (s a)) (fun _ => nilp.away _) j)⟩
    obtain ⟨g, e⟩ := q.map_surjective (q.map (mappingCone.inr η) ≫ f)
    have t := rot_of_distTriang _ (HomotopyCategory.mappingCone_triangleh_distinguished η)
    have t' := HomotopyCategory.mappingCone_triangleh_distinguished g
    let φ := completeDistinguishedTriangleMorphism _ _ t t' (𝟙 _) f (e.symm.trans (Category.id_comp _).symm)
    let c : (q.obj K)⟦(1 : ℤ)⟧ ⟶ q.obj (mappingCone g) := φ.hom₃
    have : IsIso (Qh.map c) := isIso₃_of_isIso₁₂ (Qh.mapTriangle.map φ) (Qh.map_distinguished _ t) (Qh.map_distinguished _ t') (Qh.map_isIso (𝟙 _)) i
    have : IsIso (Qh.map (c⟦(-1 : ℤ)⟧')) := (NatIso.isIso_map_iff (Qh.commShiftIso (-1 : ℤ)) c).2 (Functor.map_isIso (CategoryTheory.shiftFunctor _ (-1 : ℤ)) (Qh.map c))
    refine ⟨(mappingCone g)⟦(-1 : ℤ)⟧, (shiftShiftNeg _ (1 : ℤ)).inv ≫ c⟦(-1 : ℤ)⟧' ≫ ((q.commShiftIso (-1 : ℤ)).app _).inv, fun n => ?_,
      by rw [Qh.map_comp, Qh.map_comp]; infer_instance⟩
    exact sum _ _ _ _ (mappingCone.id_X g (n + -1) _ rfl)
      (chart _ (hs.le (Ideal.subset_span ⟨a, rfl⟩)) _ (s a).mem _ (smul_bijective_right _ (smul_bijective_away X.A _))) (p _)

omit [X.Projective] [Norm R] [Neumann R] in
theorem good_of_split {L : X.Rep R} {p : L ⟶ M} {s : M ⟶ L} {p' : L ⟶ N} {s' : N ⟶ L} (e : p ≫ s + p' ≫ s' = 𝟙 L) {g : X.G} (a : M.Good g) (b : N.Good g) :
    L.Good g := (Mod.good_prod.2 ⟨a, b⟩).retract (Mod.pair p.mod p'.mod) (Mod.copair s.mod s'.mod) fun m => congr($e m)

end GaussianCohomology.Extend
