import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.CastelnuovoMumfordPresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large MvPolynomial

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  {V' G' : Type} [Fintype V'] [DecidableEq V'] [AddCommGroup G'] [DecidableEq G'] [PartialOrder G'] [IsOrderedAddMonoid G'] {ω' : V' → G'}
  [GradedRing (Deg ω')] [Height ω'] {𝔸' : Axes (Deg ω') r} [Cells 𝔸] [Cells 𝔸'] {ι κ : Type} [Fintype ι] [Fintype κ] {F F' : RankFn (𝔸.Mod R)}

structure Fits (F : RankFn (𝔸.Mod R)) : Prop where
  low (Y : 𝔸.Mod R) : (∀ b ≥ 0, ∀ j ≥ 0, Y.obj.hl b j = 0) → F.dim Y = 0
  free (a : G) (W : Val R) : a ≤ 0 → ∀ j < (0 : ℤ), F.dim (((O 𝔸 R a).obj W)⟦j⟧) = 0

theorem Fits.isGood (h : Fits F) (l : d + 𝔸.h ≤ 0) : IsGood d F :=
  ⟨fun Y z => h.low Y fun b m => z b (l.trans m), fun a W _ m => h.free a W ((le_add_of_le_of_nonneg m Cells.h_nonneg).trans l)⟩

theorem Fits.congr (h : Fits F) (e : F.dim = F'.dim) : Fits F' := ⟨e ▸ h.1, e ▸ h.2⟩

theorem Fits.corank_eq (h : Fits F) (e : F.dim = F'.dim) (l : d + 𝔸.h ≤ 0) (x : ι → _) : corank d x F = corank d x F' := funext fun A => by
  obtain ⟨_, _, t⟩ := IsTri.cone (lin 𝔸 d x A)
  rw [(Presents.of_tri t).dim (h.isGood l), (Presents.of_tri t).dim ((h.congr e).isGood l), e]

theorem corank_comap (F : RankFn (𝔸'.Mod R)) (Φ : 𝔸.Mod R ⥤ 𝔸'.Mod R) [Φ.CommShift ℤ] [Φ.IsTriangulated] {d'} {x : ι → _} {y : ι → _}
    (e : O 𝔸' R d' ⟶ O 𝔸 R d ⋙ Φ) (e' : O 𝔸' R (d' + 𝔸'.h) ⟶ O 𝔸 R (d + 𝔸.h) ⋙ Φ) (_ : ∀ W, IsIso (e.app W)) (_ : ∀ W, IsIso (e'.app W))
    (h : ∀ i W, (timesO 𝔸' R (y i) _ _).app W ≫ e.app W = e'.app W ≫ Φ.map ((timesO 𝔸 R (x i) _ _).app W)) :
    corank d x (F.comap Φ) = corank d' y F := funext fun A => by
  refine congrArg₂ HSub.hSub ((F.comap_dim Φ _).trans (F.dim_iso (asIso (e.app A.tgt))).symm) ?_
  rw [RankFn.comap_r, ← F.iso_comp (e'.app A.src), ← F.comp_iso (lin ..) (e.app A.tgt)]
  simp only [lin, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, h, e'.naturality_assoc, Functor.map_comp, Functor.comp_map]

section

variable {T : GrMod (Deg ω) (ModuleCat.{0} R) ⥤ GrMod (Deg ω') (ModuleCat.{0} R)} {a' b' : G'}
  (J : GrMod.eval _ _ a ⟶ T ⋙ GrMod.eval _ _ a') (K : GrMod.eval _ _ b ⟶ T ⋙ GrMod.eval _ _ b')
  {Φ : 𝔸.Large R ⥤ 𝔸'.Large R} [KeepsFin Φ] (e : 𝔸.of R ⋙ Φ ≅ T ⋙ 𝔸'.of R)

def mate : Fr ω' a' ⟶ Fr ω a ⋙ T where
  app W := lift (M := T.obj _) (gen ω a W ≫ J.app ((Fr ω a).obj W))
  naturality W Y f := by
    rw [map_lift, lift_comp, Category.assoc]
    exact congrArg _ ((Signs.ι_map_assoc ..).symm.trans (_ ≫= J.naturality ((Fr ω a).map f)))

def mateO : O 𝔸' R a' ⟶ O 𝔸 R a ⋙ FinPart.map Φ where
  app W := ObjectProperty.homMk ((𝔸'.of R).map ((mate J).app W.obj) ≫ e.inv.app _)
  naturality _ _ f := ObjectProperty.hom_ext _ ((Functor.whiskerRight (mate J) (𝔸'.of R) ≫ Functor.whiskerLeft (Fr ω a) e.inv).naturality f.hom)

theorem times_mateO {x y} (h : ∀ E, J.app E ≫ (T.obj E).act a' b' y = E.act a b x ≫ K.app E) (W) :
    (timesO 𝔸' R y _ _).app W ≫ (mateO J e).app W = (mateO K e).app W ≫ (FinPart.map Φ).map ((timesO 𝔸 R x _ _).app W) := by
  have : (timesFr ω' y a' b').app W.obj ≫ (mate J).app W.obj = (mate K).app W.obj ≫ T.map ((timesFr ω x a b).app W.obj) := by
    refine (lift_comp ..).trans (.trans (congrArg _ ?_) (lift_comp ..).symm)
    rw [Category.assoc, ((mate J).app W.obj).comm, Category.assoc]
    refine (gen_lift_assoc ..).trans (.trans ?_ (_ ≫= K.naturality ((timesFr ω x a b).app W.obj)))
    refine ((Category.assoc ..).trans (gen ω a W.obj ≫= h ((Fr ω a).obj W.obj))).trans ((Category.assoc ..).symm.trans ?_)
    exact (gen_lift_assoc (M := (Fr ω a).obj W.obj) (gen ω a W.obj ≫ ((Fr ω a).obj W.obj).act a b x) _).symm
  refine ObjectProperty.hom_ext _ (((𝔸'.of R).map_comp_assoc ..).symm.trans ?_)
  rw [this, Functor.map_comp_assoc]
  exact (_ ≫= e.inv.naturality _).trans (Category.assoc ..).symm

end

variable (𝔸 R) in
theorem exists_twist (n) {a' b'} (h : a + n = a') (k : b + n = b') : ∃ (e : O 𝔸 R a ⟶ O 𝔸 R a' ⋙ FinPart.map (𝔸.twist R n))
    (e' : O 𝔸 R b ⟶ O 𝔸 R b' ⋙ FinPart.map (𝔸.twist R n)), (∀ W, IsIso (e.app W)) ∧ (∀ W, IsIso (e'.app W)) ∧
    ∀ x W, (timesO 𝔸 R x _ _).app W ≫ e.app W = e'.app W ≫ (FinPart.map (𝔸.twist R n)).map ((timesO 𝔸 R x _ _).app W) := by
  subst h k
  let J (a) : GrMod.eval (Deg ω) (ModuleCat.{0} R) (a + n) ⟶ GrMod.twistF _ _ n ⋙ GrMod.eval _ _ a := 𝟙 _
  have i (a W) : IsIso ((mateO (J a) (𝔸.twistOf R n)).app W) := by
    have : IsIso ((mate (J a)).app W.obj) := (GrMod.isIso_iff _).2 fun b => by
      have has (d) : (Signs.poly ω (a + n)).Has (b + n) d ↔ (Signs.poly ω a).Has b d := and_congr .rfl (by simp [← add_assoc])
      have e (d) (h : (Signs.poly ω a).Has b d) : Signs.ι _ _ b d ≫ ((mate (J a)).app W.obj).app b = (Signs.poly ω (a + n)).ι W.obj (b + n) d := by
        obtain ⟨m, rfl, -⟩ := Signs.has_poly.1 h
        rw [← gen_act, ← gen_act, Category.assoc, ((mate (J a)).app W.obj).comm]
        exact gen_lift_assoc ..
      refine ⟨Signs.desc _ _ (Signs.ι _ _ b), Signs.hom_ext fun d h => ?_, Signs.hom_ext fun d h => ?_⟩
      · rw [← Category.assoc, e d h]; exact Signs.ι_desc ((has d).2 h) _
      · exact (Signs.ι_desc_assoc h ..).trans (e d ((has d).1 h))
    exact (isIso_iff_of_reflects_iso _ (isFin _).ι).1 (IsIso.comp_isIso' ((𝔸.of R).map_isIso ((mate (J a)).app W.obj)) inferInstance)
  exact ⟨_, _, i a, i b, fun x => times_mateO (J a) (J b) _ fun _ => rfl⟩

theorem corank_twist (F : RankFn (𝔸.Mod R)) (n) (x : ι → _) : corank d x (F.comap (FinPart.map (𝔸.twist R n))) = corank (d - n) x F :=
  have ⟨e, e', i, j, h⟩ := exists_twist 𝔸 R n (sub_add_cancel d n) (show d - n + 𝔸.h + n = d + 𝔸.h by abel)
  corank_comap F _ e e' i j fun _ => h _

theorem Fits.twist (h : Fits F) {n} (p : 0 ≤ n) : Fits (F.comap (FinPart.map (𝔸.twist R n))) := by
  refine ⟨fun Y z => (F.comap_dim ..).trans (h.low _ fun b l j m => (cohomologyLength_twist₂ ..).trans (z _ (add_nonneg l p) j m)), fun a W l j m => ?_⟩
  obtain ⟨e, -, _, -⟩ := exists_twist 𝔸 R n (sub_add_cancel a n) (sub_add_cancel a n)
  rw [F.comap_dim]
  exact (F.dim_iso (((FinPart.map (𝔸.twist R n)).commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso (asIso (e.app W)).symm)).trans
    (h.free _ W (sub_nonpos.2 (l.trans p)) j m)

variable (𝔸 d) in
theorem exists_subst (x : ι → MvPolynomial V ℤ) [Spans 𝔸 x] (y : κ → MvPolynomial V ℤ) (h : ∀ k, y k ∈ Deg ω 𝔸.h) : ∃ m : ι → κ → ℤ,
    ∀ (R : Type) [Ring R] [BigLength R] (A : Pencil κ (Val R)), lin 𝔸 d y A = lin 𝔸 d x ⟨A.src, A.tgt, fun i => ∑ k, m i k • A.map k⟩ := by
  have s {y} (h : y ∈ Deg ω 𝔸.h) : y ∈ Submodule.span ℤ (.range x) := by
    induction h using IsWeightedHomogeneous.induction_on with
    | zero => exact zero_mem _
    | add _ _ _ _ p q => exact add_mem p q
    | monomial m k e =>
      rw [← mul_one k, ← smul_eq_mul, ← smul_monomial]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Spans.out m e))
  choose m e using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (s (h k))
  refine ⟨fun i k => m k i, fun R _ _ A => ?_⟩
  obtain ⟨t, w⟩ : ∃ t : MvPolynomial V ℤ →+ _, ∀ y, (timesO 𝔸 R y d (d + 𝔸.h)).app A.tgt = t y := by
    refine ⟨.mk' (fun y => (timesO 𝔸 R y d (d + 𝔸.h)).app A.tgt) fun u v => ObjectProperty.hom_ext _ (((𝔸.of R).congr_map ?_).trans (𝔸.of R).map_add), fun _ => rfl⟩
    show lift _ = lift _ + lift _
    rw [map_add, Preadditive.comp_add, lift, Functor.map_add, Preadditive.add_comp]; rfl
  simp only [lin, w, ← e, map_sum, map_zsmul, Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]
  exact Finset.sum_comm

end FormsAsCovers.Hall.Angles.Free
