import Gln.GaussianModel.Cohomology.GenericBundles.CokernelPresentation
import Gln.GaussianModel.Cohomology.GenericBundles.ProductOfLinesRanks
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.Main

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free Preadditive
open FormsAsCovers.Hall.Angles (Pencil)
open FormsAsCovers.Hall

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] {r : ℕ}

@[reassoc] theorem ι_biproductBiproductIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {f : A → Type} [∀ a, Fintype (f a)] (W : C) (a p) :
    biproduct.ι (fun _ : Σ a, f a => W) ⟨a, p⟩ ≫ (biproductBiproductIso f fun _ _ => W).inv = biproduct.ι (fun _ => W) p ≫ biproduct.ι (fun a => ⨁ fun _ : f a => W) a := by
  classical
  ext c q
  obtain rfl | n := eq_or_ne a c <;> simp [biproduct.ι_π, biproduct.ι_π_ne_assoc, *]

namespace Frame

variable {R O : Type} [Ring R] [Norm R] [Neumann R] [Ring O] {D : Type*} [Category* D] [Preadditive D] (Φ : Frame R O D) (x : ι → O) {W : Values R}

theorem lin_comp (P : Pencil ι (Values R)) (t : P.tgt ⟶ W) : Φ.lin x P ≫ Φ.G.map t = Φ.lin x ⟨P.src, W, (P.map · ≫ t)⟩ := by simp [lin, sum_comp]

theorem comp_lin (P : Pencil ι (Values R)) (s : W ⟶ P.src) : Φ.G.map s ≫ Φ.lin x P = Φ.lin x ⟨W, P.tgt, (s ≫ P.map ·)⟩ := by simp [lin, comp_sum]

theorem lin_comm {P Q : Pencil ι (Values R)} (u : P.Hom Q) : Φ.lin x P ≫ Φ.G.map u.tgt = Φ.G.map u.src ≫ Φ.lin x Q := by
  rw [lin_comp, comp_lin]; simp only [lin, u.comm]

theorem exists_join (P Q : Pencil ι (Values R)) (v : P.tgt ⟶ Q.tgt) : ∃ y : ι → (P.src ⊞ Q.src ⟶ Q.tgt), (∀ i, P.map i ≫ v = biprod.inl ≫ y i) ∧
    Φ.G.map biprod.inr ≫ Φ.lin x ⟨_, _, y⟩ = Φ.lin x Q ∧ ∀ {Y} (p : _ ⟶ Y), Φ.lin x P ≫ Φ.G.map v ≫ p = 0 → Φ.lin x Q ≫ p = 0 → Φ.lin x ⟨_, _, y⟩ ≫ p = 0 := by
  refine ⟨fun i => biprod.desc (P.map i ≫ v) (Q.map i), by simp, by simp [lin, comp_sum, ← Functor.map_comp_assoc, -NatTrans.naturality], fun p h k => ?_⟩
  trans Φ.G.map biprod.fst ≫ Φ.lin x P ≫ Φ.G.map v ≫ p + Φ.G.map biprod.snd ≫ Φ.lin x Q ≫ p
  · simp [lin, biprod.desc_eq, sum_comp, comp_sum, Finset.sum_add_distrib]
  · simp [h, k]

end Frame

section

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G} [GradedRing (Deg ω)]
  [Height ω] {deg : A → G} {𝔸 : Axes (Deg ω) r} [Cells 𝔸] {R : Type} [Ring R] [Norm R] [Neumann R] {W T : Val R} {b : G} {x : ι → Ord ω deg}

theorem gain_eq {F : Angles.RankFn (𝔸.Mod R)} {P Y} {p : _ ⟶ Y} (h : F.IsExact ((frame deg 𝔸 R).lin x P) p) (v : W ⟶ P.tgt) (c : ℝ) :
    P.gain (c * (frame deg 𝔸 R).corank x F ·) v = c * F.r ((frame deg 𝔸 R).G.map v ≫ p) := by
  have e : F.IsExact ((frame deg 𝔸 R).G.map v) ((frame deg 𝔸 R).G.map (cokernel.π v)) := by
    refine Angles.RankFn.IsExact.map (f := fun a => (O 𝔸 R (-deg a)).map v) (g := fun a => (O 𝔸 R (-deg a)).map (cokernel.π v)) fun a => ?_
    refine .of_comp (u := section_ ((O 𝔸 R (-deg a)).map (Abelian.factorThruImage v))) ?_ (by simp [← Functor.map_comp])
    convert F.isExact (isTri_kernel 𝔸 (-deg a) (cokernel.π v))
    exact (_ ≫= ((O 𝔸 R _).congr_map (Abelian.image.fac v).symm).trans (Functor.map_comp ..)).trans (IsSplitEpi.id_assoc ..)
  have o : F.r ((frame deg 𝔸 R).G.map (cokernel.π v)) = F.dim ((frame deg 𝔸 R).G.obj (cokernel v)) :=
    le_antisymm (F.le_tgt _) (F.le_of_eq_comp (biproduct.map fun a => section_ ((O 𝔸 R (-deg a)).map (cokernel.π v))) (𝟙 _)
      (biproduct.hom_ext _ _ fun _ => by simp))
  have k := h.swap e
  rw [Frame.lin_comp] at k
  rw [Pencil.gain, ← mul_sub, Frame.corank, Frame.corank]
  congr 1
  linarith [e.add]

theorem exists_pencil (span : Submodule.span ℤ (.range x) = ⊤) (h : isSpace R T.obj) {a : A} (l : ∀ b, deg a ≤ deg b) (f : _ ⟶ (frame deg 𝔸 R).G.obj T) :
    ∃ v, biproduct.π (fun a => (O 𝔸 R (-deg a)).obj W) a ≫ f = (frame deg 𝔸 R).lin x ⟨W, T, v⟩ := by
  refine lowest_induction (P := fun f => ∃ v, f = (frame deg 𝔸 R).lin x ⟨W, T, v⟩) h l ?_ (fun v o => ?_) f <;> generalize frame deg 𝔸 R = Φ
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, by simp [Frame.lin, Finset.sum_add_distrib]⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (span.ge (Submodule.mem_top (x := o)))
    exact ⟨(c · • v), by simp [Frame.lin, comp_sum, sum_comp, -zsmul_eq_mul]⟩

theorem norm_sum_le (X : A → 𝔸.Mod R) : ‖⨁ X‖ ≤ ∑ a, ‖X a‖ := by
  classical
  have e (Y : 𝔸.Mod R) : esize Y.obj = ∑ n ∈ .range (r + 1), ∑' j, Y.obj.hl (n • 𝔸.h) j := (ite_eq_or_eq ..).resolve_right Y.2.ne
  simp only [FinPart.norm_def, ← ENNReal.toReal_sum fun a _ => (X a).2.ne]
  simp only [e, cohomologyLength_biproduct₂, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  rw [Finset.sum_comm]

theorem hrank_matrix {M N : A → GrMod (Deg ω) (ModuleCat.{0} R)} (h : ∀ a, 𝔸.Good (M a) b) (k : ∀ a, 𝔸.Good (N a) b) (f : ∀ a c, M a ⟶ N c) :
    hrank (biproduct.matrix fun a c => (𝔸.of R).map (f a c)) b 0 = erank (biproduct.matrix fun a c => (f a c).app b) := by
  have i {M : A → _} (h : ∀ a, 𝔸.Good (M a) b) : IsIso ((𝔸.toH₀ R b).app (⨁ M)) := by
    have e (a) := (good_iff.1 (h a)).1
    have : IsIso ((Discrete.functor M).whiskerLeft (𝔸.toH₀ R b)) := (NatTrans.isIso_iff_isIso_app _).2 fun a => e a.1
    exact isIso_app_coconePt_of_preservesColimit _ _ _ (biproduct.isColimit M)
  have := i h; have := i k
  have e : _ = erank ((GrMod.eval _ _ b).map _) := hrank_of_map_eq_imageLength (𝔸 := 𝔸) (biproduct.matrix f) b
  rw [map_matrix, map_matrix] at e
  simpa using e

variable (𝔸 R x) in
theorem exists_integral (l : ∀ a, -deg a ≤ b + Cells.ρ 𝔸) : ∃ y : ι → Matrix (Σ a, Mon ω (-deg a) b) (Σ a, Mon ω (-deg a) b) ℤ, ∀ P X (q : _ ⟶ X),
    IsTri ((frame deg 𝔸 R).lin x P) q →
      (X.obj.hl b 0).toReal = len (cokernel (biproduct.matrix (f := fun _ => P.src) (g := fun _ => P.tgt) fun p q => ∑ i, y i p q • P.map i)) := by
  choose n h using fun i (p q : Σ a, Mon ω (-deg a) b) => exists_entry ((x i).1 p.1 q.1) p.2 q.2
  refine ⟨n, fun P X q t => ?_⟩
  let f (a c) := ∑ i, (Fr ω (-deg a)).map (P.map i).hom ≫ (timesFr ω ((x i).1 a c) (-deg c) _).app P.tgt.obj
  let g (a c) : partVal ω (-deg a) b P.src ⟶ partVal ω (-deg c) b P.tgt := ObjectProperty.homMk ((f a c).app b)
  let e (W : Val R) := (biproductBiproductIso _ fun a (_ : Mon ω (-deg a) b) => W).symm ≪≫ biproduct.mapIso fun a => valIso ω (-deg a) b W
  have u : (biproduct.matrix fun p q => ∑ i, n i p q • P.map i) = (e _).hom ≫ biproduct.matrix g ≫ (e _).inv := by
    refine biproduct.hom_ext _ _ fun ⟨c, q⟩ => biproduct.hom_ext' _ _ fun ⟨a, p⟩ => ?_
    simp only [e, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, ι_biproductBiproductIso_assoc]
    trans ObjectProperty.homMk (Signs.ι _ _ b p.1) ≫ g a c ≫ ObjectProperty.homMk (coef _ q)
    · rw [biproduct.matrix_π, biproduct.ι_desc]
      refine (BigLength.finite R).ι.map_injective ?_
      simp only [Functor.map_sum, Functor.map_zsmul]
      simp [f, g, sum_comp, comp_sum, fun i => h i ⟨a, p⟩ ⟨c, q⟩, -NatTrans.naturality]
    · simp [valIso]
  have v : hrank ((frame deg 𝔸 R).lin x P).hom b 0 = erank (biproduct.matrix g).hom := by
    have : (frame deg 𝔸 R).lin x P = biproduct.matrix fun a c => ObjectProperty.homMk ((𝔸.of R).map (f a c)) := by
      refine biproduct.hom_ext _ _ fun c => biproduct.hom_ext' _ _ fun a => ?_
      trans ∑ i, (O 𝔸 R _).map (P.map i) ≫ (timesO 𝔸 R ((x i).1 a c) _ _).app P.tgt
      · simp [Frame.lin, sum_comp, comp_sum, Twists.mat, -NatTrans.naturality]
      rw [biproduct.matrix_π, biproduct.ι_desc]
      refine (isFin _).ι.map_injective ?_
      simp only [f, Functor.map_sum, Functor.map_comp]; rfl
    show hrank ((isFin _).ι.map _) b 0 = erank ((BigLength.finite R).ι.map _)
    rw [this, map_matrix, map_matrix, hrank_iso_comp, hrank_comp_iso]
    exact (hrank_matrix (fun a => Cells.good _ (l a)) (fun a => Cells.good _ (l a)) f).trans (by simp [g])
  have z : _ = (0 : ENNReal) := cohomologyDim_frame (W := P.src) l 1
  have c := homology_length_cone t b 0
  rw [zero_add, z, nonpos_iff_eq_zero.1 ((hrank_le_src ..).trans z.le), add_zero, zero_add, v, cohomologyDim_frame l] at c
  replace c := congrArg ENNReal.toReal c
  rw [ENNReal.toReal_add (cohomologyLength_ne_top₂ X.2 _ _) ((imageLength_le_tgt _).trans_lt (ObjectProperty.FullSubcategory.property (P := BigLength.finite R) _)).ne, ← BigLength.rank_eq] at c
  rw [len_cokernel, u, eq_sub_of_add_eq c, len_biproduct]
  simp [BigLength.len_eq, -Fintype.card_sigma]

end

variable {R : Type} [GaussianFoundations.Laurent.OpField R] [IsHard (GaussianFoundations.Laurent.lin R)] {deg : A → Fin r → ℤ} {a a' : A}

theorem Generic.explicit {F : Angles.RankFn ((lines r).Mod R)} (g : Generic F) (pos : 0 ≤ deg a) (l : ∀ b, deg a ≤ deg b) (h : -deg a = -deg a' + (lines r).h)
    {x : ι → _} (span : Submodule.span ℤ (.range x) = ⊤) : IsExplicit ((frame deg (lines r) R).corank x F) := by
  have le {b} (m : 0 ≤ b) (c) : -deg c ≤ b + Cells.ρ (lines r) := le_add_ρ _ ((neg_nonpos.2 (pos.trans (l c))).trans m)
  have low {P X} {q : _ ⟶ X} (t : IsTri ((frame deg (lines r) R).lin x P) q) : Low X := fun b m n p => by
    grw [← nonpos_iff_eq_zero, homology_length_cone_le t.isExt, cohomologyDim_frame (le m), cohomologyDim_frame (le m), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have onto {F P X} {q : _ ⟶ X} (t : IsTri ((frame deg (lines r) R).lin x P) q) (f : Angles.Free.Fits F) : F.r q = F.dim X :=
    F.onto' t (f.low _ fun b m n p => by rw [cohomologyLength_shift_obj, cohomologyDim_frame (le m), ite_eq_right (by omega)])
  have dim {F P X} {q : _ ⟶ X} (t : IsTri ((frame deg (lines r) R).lin x P) q) (f : Angles.Free.Fits F) : (frame deg (lines r) R).corank x F P = F.dim X := by
    rw [Frame.corank, ← F.exact t, onto t f]; ring
  induction g with
  | base c b f c0 b0 e =>
    obtain ⟨y, k⟩ := exists_integral (lines r) R x (le b0)
    unfold IsExplicit
    convert (explicit_integral R y).const_mul c0 with _ P
    obtain ⟨X, q, t⟩ := IsTri.cone ((frame deg (lines r) R).lin x P)
    rw [dim t f, e X (low t), k P X q t]
  | @step F F₀ F₁ a₀ a₁ C f p₀ p₁ C0 g₀ g₁ e i₀ i₁ =>
    obtain ⟨D, D0, rel⟩ := exists_relations (𝔸 := lines r) (R := R) l h
    obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ W, ‖(frame deg (lines r) R).G.obj W‖ ≤ N * len W := by
      choose N k using fun a => exists_norm_O_le (lines r) (-deg a)
      refine ⟨∑ a, (N a : ℝ), fun W => ?_⟩
      rw [Finset.sum_mul]
      exact (norm_sum_le _).trans (Finset.sum_le_sum fun a _ => k a R W)
    refine (i₀.const_mul p₀).of_cuts (i₁.const_mul p₁) (1 + D * (1 + C * N)) (fun _ P Q v => ?_) fun _ P => ?_ <;>
      obtain ⟨X, q, t⟩ := IsTri.cone ((frame deg (lines r) R).lin x P) <;> rw [dim t f]
    · obtain ⟨Y, p, s⟩ := IsTri.cone ((frame deg (lines r) R).lin x Q)
      obtain ⟨u, w⟩ := t.map_cone s _ _ (Frame.lin_comm _ x v)
      rw [gain_eq (F₀.isExact s), gain_eq (F₁.isExact s), ← w, F₀.onto_comp (onto t g₀.fits), F₁.onto_comp (onto t g₁.fits)]
      exact (e X (low t)).1 Y u
    obtain ⟨Y, u, size, best⟩ := (e X (low t)).2
    obtain ⟨W, T, v, m, Y', p, j, space, size', sq, ex⟩ := rel P.tgt Y (q ≫ u)
    replace ex {F} (g : Generic F) := ex F (g.fits.isGood (h ▸ neg_nonpos.2 pos))
    obtain ⟨y, hy⟩ := exists_pencil span space l m
    obtain ⟨z, comm, right, zero⟩ := (frame deg (lines r) R).exists_join x P ⟨W, T, y⟩ v
    have k {F} (g : Generic F) : F.IsExact ((frame deg (lines r) R).lin x ⟨_, _, z⟩) p := by
      refine .of_comp (u := biproduct.ι _ a ≫ (frame deg (lines r) R).G.map biprod.inr) ?_ (zero p ?_ ?_)
      · rw [Category.assoc, right, ← hy, biproduct.ι_π_self_assoc]; exact (ex g).1
      · rw [sq, Category.assoc, t.zero_assoc, zero_comp]
      · rw [← hy, Category.assoc, (ex g).1.zero, comp_zero]
    refine ⟨⟨_, _, z⟩, ⟨biprod.inl, v, comm⟩, ?_, ?_⟩
    · have sizeX : ‖X‖ ≤ N * P.size := by rw [Pencil.size]; linarith [FinPart.isNorm.le₃ t.isExt, hN P.src, hN P.tgt]
      grw [size, sizeX, show len P.tgt ≤ P.size from le_add_of_nonneg_left (len_nonneg _)] at size'
      simp only [Pencil.size, len_biprod] at size' ⊢
      linarith [len_nonneg P.tgt]
    · rw [gain_eq (k g₀), gain_eq (k g₁), sq, F₀.comp_inj _ (ex g₀).2, F₁.comp_inj _ (ex g₁).2, F₀.onto_comp (onto t g₀.fits), F₁.onto_comp (onto t g₁.fits), best]

end GaussianCohomology.Angles
