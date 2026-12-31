import Gln.GaussianModel.Cohomology.GenericBundles.LineBundleSum
import Gln.GaussianModel.Cohomology.GenericBundles.DenseProjective

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free MvPolynomial
open FormsAsCovers.Hall.Angles (Split Pencil)

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G} [GradedRing (Deg ω)]
  [Height ω] {A : Type} [Fintype A] [DecidableEq A] {deg : A → G} {r : ℕ} {𝔸 : Axes (Deg ω) r} [Cells 𝔸] {R : Type} [Ring R] [Norm R] [Neumann R]
  {W T : Val R} {a b d : G}

theorem exists_hull (W : Val R) : ∃ (T : Val R) (e : W ⟶ T), isSpace R T.obj ∧ (BigLength.null R).isoModSerre e.hom := by
  have : FinDim R W.obj := ⟨W.2.ne⟩
  obtain ⟨T, f, h⟩ := exists_space R W.obj
  exact ⟨⟨T.obj, (FinDim.ne_top (R := R) (M := T.obj)).lt_top⟩, ObjectProperty.homMk (ModuleCat.ofHom f), T.2, (null_iff _).2 h⟩

variable (𝔸 R deg) in
abbrev frame : Frame R (Ord ω deg) (𝔸.Mod R) := ⟨(bundles 𝔸 R).sum deg, (bundles 𝔸 R).operates deg⟩

variable (𝔸 a) in
theorem isIso_O {e : W ⟶ T} (h : (BigLength.null R).isoModSerre e.hom) : IsIso ((O 𝔸 R a).map e) :=
  (isIso_iff_of_reflects_iso _ (isFin _).ι).1 (isIso_free 𝔸 _ h)

theorem exists_basis (h : isSpace R T.obj) : ∃ (n : ℕ) (c : Fin n → (T ⟶ unit R)) (w : Fin n → (unit R ⟶ T)), ∑ l, c l ≫ w l = 𝟙 T := by
  have := h.1; have := h.2
  obtain ⟨n, f, g, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R T.obj
  refine ⟨n, fun l => ObjectProperty.homMk (ModuleCat.ofHom (.proj l ∘ₗ g)), fun l => ObjectProperty.homMk (ModuleCat.ofHom (f ∘ₗ .single R (fun _ => R) l)),
    (BigLength.finite R).ι.map_injective ((Functor.map_sum ..).trans (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))⟩
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact (map_sum f (fun l => Pi.single l (g x l)) _).symm.trans ((congrArg f (Finset.univ_sum_single _)).trans congr($e x))

theorem exists_monomials (h : isSpace R T.obj) (l : a ≤ b) (f : (O 𝔸 R b).obj W ⟶ (O 𝔸 R a).obj T) :
    ∃ (v : Mon ω a b → (W ⟶ T)) (y : Mon ω a b → Deg ω (b - a)), f = ∑ m, (O 𝔸 R b).map (v m) ≫ (timesO 𝔸 R (y m) a b).app T := by
  have := h.1; have := h.2
  obtain ⟨P, e, z, i, w, -⟩ := exists_strict (K := freeComplex ω a T.obj) f.hom (Cells.good _ (le_add_ρ 𝔸 l)) (cohomologyLength_ne_top₂ (isFin_free T) _ _)
  obtain ⟨z, rfl⟩ := (HomologicalComplex.single _ (.up ℤ) 0).map_surjective z
  have ex (m : Mon ω a b) : ∃ y : Deg ω (b - a), gen ω a T.obj ≫ ((Fr ω a).obj T.obj).act a b y = Signs.ι _ _ _ m.1 := by
    obtain ⟨n, u, v⟩ := Signs.has_poly.1 m.2
    exact ⟨⟨monomial n 1, isWeightedHomogeneous_monomial _ _ _ ((weight_exponent n).trans (eq_sub_of_add_eq v))⟩, by rw [gen_act, u]⟩
  choose y hy using ex
  choose v hv using fun m => exists_extend e.hom ((null_iff e).1 i).1 ((gen ω _ P.obj ≫ z.app b) ≫ coef T.obj m).hom
  refine ⟨fun m => ObjectProperty.homMk (ModuleCat.ofHom (v m)), y, ?_⟩
  have := isIso_O 𝔸 b (e := (ObjectProperty.homMk e : P ⟶ W)) i
  have k : z = ∑ m, (Fr ω _).map (e ≫ ModuleCat.ofHom (v m)) ≫ (timesFr ω (y m) a b).app T.obj := by
    refine .trans ?_ (Finset.sum_congr rfl fun m _ => (map_lift (M := (Fr ω a).obj T.obj) _ _).symm)
    simp only [hy, fun m => (ModuleCat.hom_ext (hv m) : e ≫ ModuleCat.ofHom (v m) = _)]
    rw [← lift_sum]
    refine free_ext (.trans ?_ (gen_lift _).symm)
    exact (Category.comp_id _).symm.trans ((_ ≫= (coef_total T.obj).symm).trans (Preadditive.comp_sum ..))
  rw [← cancel_epi ((O 𝔸 R b).map (ObjectProperty.homMk e : P ⟶ W)), Preadditive.comp_sum]
  refine (isFin _).ι.map_injective (w.trans (((𝔸.of R).congr_map k).trans ?_))
  rw [Functor.map_sum, Functor.map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(Fr ω b).map_comp_assoc, (𝔸.of R).map_comp, (𝔸.of R).map_comp]; rfl

theorem lowest_induction {P : ((frame deg 𝔸 R).G.obj W ⟶ (frame deg 𝔸 R).G.obj T) → Prop} (h : isSpace R T.obj) {a : A} (l : ∀ b, deg a ≤ deg b)
    (add : ∀ f g, P f → P g → P (f + g)) (pure : ∀ v o, P ((frame deg 𝔸 R).G.map v ≫ ((frame deg 𝔸 R).op.act o).app T)) (f) : P (biproduct.π _ a ≫ f) := by
  have zero : P 0 := by simpa only [AddMonoidHom.map_zero, zero_app, comp_zero] using pure 0 0
  rw [← Category.comp_id f, ← biproduct.total, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_induction _ P add zero fun b _ => ?_
  obtain ⟨v, y, e⟩ := exists_monomials h (neg_le_neg (l b)) (f ≫ biproduct.π _ b)
  rw [reassoc_of% e, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_induction _ P add zero fun m _ => ?_
  simpa [Ord.single, Twists.mat_single] using pure (v m) (Ord.single deg a b (y m) (neg_sub_neg (deg a) (deg b) ▸ (y m).2))

theorem cohomologyLength_biproduct₂ (X : A → 𝔸.Mod R) (b j) : (⨁ X).obj.hl b j = ∑ a, (X a).obj.hl b j := (cohomologyLength_congr₂ ((isFin _).ι.mapBiproduct X) b j).trans (cohomologyLength_biproduct ..)

theorem cohomologyDim_frame (l : ∀ a, -deg a ≤ b + Cells.ρ 𝔸) (j) :
    ((frame deg 𝔸 R).G.obj W).obj.hl b j = if j = 0 then Fintype.card (Σ a, Mon ω (-deg a) b) * elen W.obj else 0 := by
  simp [cohomologyLength_biproduct₂, cohomologyLength_O_eq_ite W (l _), Finset.sum_mul]

theorem exists_desc {C D : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] [Category D] [Preadditive D] (Γ : C ⥤ D) [Γ.Additive] {S T W : C}
    (i : S ⊞ T ⟶ W) (_ : IsIso (Γ.map i)) {Y} (f : _ ⟶ Y) (g) : ∃ p, Γ.map (biprod.inl ≫ i) ≫ p = f ∧ Γ.map (biprod.inr ≫ i) ≫ p = g := by
  refine ⟨inv (Γ.map i) ≫ (Γ.map biprod.fst ≫ f + Γ.map biprod.snd ≫ g), ?_, ?_⟩ <;>
    simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc] <;> simp [← Functor.map_comp_assoc]

theorem exists_relations [LocallyFiniteOrder G] {a a' : A} (l : ∀ b, deg a ≤ deg b) (h : -deg a = -deg a' + 𝔸.h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Val R) (Y) (u : (frame deg 𝔸 R).G.obj T ⟶ Y), ∃ (W T' : Val R) (v : T ⟶ T') (m : (O 𝔸 R (-deg a)).obj W ⟶ (frame deg 𝔸 R).G.obj T') (Y' : _) (p : _ ⟶ Y')
      (e : Y ⟶ Y'), isSpace R T'.obj ∧ len W + len T' ≤ C * (len T + ‖Y‖) ∧ (frame deg 𝔸 R).G.map v ≫ p = u ≫ e ∧
        ∀ F, IsGood (-deg a') F → F.IsExact m p ∧ F.r e = F.dim Y := by
  obtain ⟨C, con⟩ := exists_connective 𝔸 (-deg a')
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (Σ b, Mon ω (-deg b) (-deg a)) = N := ⟨_, rfl⟩
  refine ⟨(N + 1) * (C + 1), by positivity, fun T Y u => ?_⟩
  obtain ⟨Y', e, harmless, conn, size⟩ := con R Y
  obtain ⟨S, c, lenS, onto⟩ := exists_cover (-deg a') Y'
  obtain ⟨T', i, space, null⟩ := exists_hull (T ⊞ S)
  have (b : G) := isIso_O 𝔸 b null
  obtain ⟨p, hu, hc⟩ := exists_desc (frame deg 𝔸 R).G i (biproduct.mapIso fun b => asIso ((O 𝔸 R (-deg b)).map i)).isIso_hom (u ≫ e) (biproduct.π _ a' ≫ c)
  have h0 := Cells.h_nonneg (𝔸 := 𝔸)
  have gen (b) (m : -deg a' ≤ b) : hrank p.hom b 0 = Y'.obj.hl b 0 := le_antisymm (hrank_le_tgt ..) <| by
    obtain ⟨Z, q, t⟩ := IsTri.cone c
    grw [cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 t), hrank_le_tgt q.hom, conn.reg.cone t onto b 0 le_rfl (le_add_ρ 𝔸 m) (by simpa), add_zero,
      ← (biproduct.ι _ a' ≫= hc).trans (biproduct.ι_π_self_assoc ..), ← Category.assoc]
    exact hrank_comp_le_right ..
  obtain ⟨Z, q, t⟩ := IsTri.cone p
  obtain ⟨k, s⟩ := t.inv
  have high (b) (m : -deg a ≤ b + Cells.ρ 𝔸) := cohomologyDim_frame (W := T') fun i => (neg_le_neg (l i)).trans m
  have reg : Reg (Cells.ρ 𝔸) (-deg a) (Z⟦(-1 : ℤ)⟧).obj := fun b j pos m n => by
    rw [cohomologyLength_shift_obj]
    obtain rfl | ne := eq_or_ne j 1
    · exact cohomologyLength_cone_zero t (gen b (by simpa [h] using n)) (high b m 1)
    grw [← nonpos_iff_eq_zero, homology_length_cone_le t.isExt, conn b ((h ▸ le_add_of_nonneg_right h0).trans m) _ (by omega), high b m]
    simp [pos.ne']
  obtain ⟨W, m, lenW, onto⟩ := exists_cover (-deg a) (Z⟦(-1 : ℤ)⟧)
  refine ⟨W, T', _, m ≫ k, Y', p, e, space, ?_, hu, fun F g => ⟨⟨by rw [Category.assoc, s.zero, comp_zero], ?_⟩, harmless.inj g⟩⟩
  · have x : len T' = len T + (Y'.obj.hl (-deg a') 0).toReal := by
      rw [← lenS]
      exact (congrArg ENNReal.toReal (elen_eq_of_isoModSerre_null null)).symm.trans (len_biprod T S)
    have y : elen W.obj ≤ Y'.obj.hl (-deg a) (-1) + N * elen T'.obj := by
      grw [lenW, cohomologyLength_shift_obj, homology_length_cone_le t.isExt, high _ (le_add_ρ 𝔸 le_rfl), hN]; rfl
    replace y : len W ≤ _ := ENNReal.toReal_le_add y (cohomologyLength_ne_top₂ Y'.2 _ _) (ENNReal.mul_ne_top (by simp) T'.2.ne)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← BigLength.len_eq] at y
    rw [width, ← h] at size
    have u : len T' + (Y'.obj.hl (-deg a) (-1)).toReal ≤ (C + 1) * (len T + ‖Y‖) := by
      linarith [mul_nonneg C.cast_nonneg (len_nonneg T), FinPart.norm_nonneg Y]
    grw [mul_assoc, ← u]
    linarith [mul_nonneg N.cast_nonneg (Y'.obj.hl (-deg a) (-1)).toReal_nonneg]
  · rw [F.onto_comp (reg.onto onto g h.le), F.exact s]

end GaussianCohomology.Angles
