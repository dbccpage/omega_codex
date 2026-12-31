import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ConnectiveTruncation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  [Cells 𝔸] {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → MvPolynomial V ℤ} {X Y Z K : 𝔸.Mod R} {W T : Val R} {A B : Pencil ι (Val R)}
  {F : RankFn (𝔸.Mod R)}

theorem lin_comp (t : A.tgt ⟶ T) : lin 𝔸 d x A ≫ (O 𝔸 R d).map t = lin 𝔸 d x ⟨A.src, T, (A.map · ≫ t)⟩ := by simp [lin, Preadditive.sum_comp]

theorem comp_lin (s : W ⟶ A.src) : (O 𝔸 R _).map s ≫ lin 𝔸 d x A = lin 𝔸 d x ⟨W, A.tgt, (s ≫ A.map ·)⟩ := by simp [lin, Preadditive.comp_sum]

@[reassoc] theorem lin_comm (u : A.Hom B) : (O 𝔸 R _).map u.src ≫ lin 𝔸 d x B = lin 𝔸 d x A ≫ (O 𝔸 R d).map u.tgt := by
  rw [lin_comp, comp_lin]; simp only [lin, u.comm]

theorem IsGood.shift (h : IsGood d F) (l : a ≤ d + 𝔸.h) (W) : F.dim (((O 𝔸 R a).obj W)⟦(1 : ℤ)⟧) = 0 :=
  h.low _ fun _ m _ _ => (cohomologyLength_shift_obj ..).trans (cohomologyLength_O_of_ne_zero W (le_add_ρ 𝔸 (l.trans m)) (by omega))

theorem Presents.of_tri {p : _ ⟶ Y} (t : IsTri (lin 𝔸 d x B) p) : Presents d x B p :=
  ⟨t.zero, fun _ => sub_eq_of_eq_add' (RankFn.exact _ t).symm, fun h => RankFn.onto' _ t (h.shift le_rfl _)⟩

theorem Presents.dim {p : _ ⟶ Y} (h : Presents d x B p) (g : IsGood d F) : corank d x F B = F.dim Y := (h.exact g).trans (h.onto g)

variable [Split R]

variable (𝔸 a) in
theorem isTri_kernel (e : W ⟶ T) [Epi e] : IsTri ((O 𝔸 R a).map (kernel.ι e)) ((O 𝔸 R a).map e) :=
  isTri_O 𝔸 (S := .mk _ _ (kernel.condition e)) ⟨ShortComplex.exact_kernel e⟩ a

instance (e : W ⟶ T) [Epi e] : IsSplitEpi ((O 𝔸 R a).map e) := by
  obtain ⟨h, t⟩ := (isTri_kernel 𝔸 a e).rot
  obtain ⟨s, w⟩ := t.lift (𝟙 _) (eq_zero_of_hrank _ (nonpos_iff_eq_zero.1 ((hrank_le_tgt ..).trans
    ((cohomologyLength_shift_obj ..).trans (cohomologyLength_O_of_ne_zero _ (le_add_ρ 𝔸 le_rfl) (by simp))).le)))
  exact ⟨s, w⟩

theorem r_desc {f : X ⟶ Y} {g : Y ⟶ Z} (z : f ≫ g = 0) (h : F.r f + F.r g = F.dim Y) {k : K ⟶ Y} (i : X ⟶ K) (e : i ≫ k = f) :
    F.r k = F.r f + F.r (k ≫ g) := by
  have := F.frobenius i k g
  rw [reassoc_of% e, e, z, F.zero] at this
  linarith [F.sylvester k g]

theorem Presents.gain {p : _ ⟶ Y} (h : Presents d x B p) (g : IsGood d F) (v : W ⟶ B.tgt) :
    Pencil.gain (corank d x F) B v = F.r ((O 𝔸 R d).map v ≫ p) := by
  have epi {W T} (e : W ⟶ T) [Epi e] : F.r ((O 𝔸 R d).map e) = F.dim ((O 𝔸 R d).obj T) :=
    (F.le_tgt _).antisymm (by simpa using F.right (section_ ((O 𝔸 R d).map e)) ((O 𝔸 R d).map e))
  have e := F.exact (isTri_kernel 𝔸 d (cokernel.π v))
  rw [← F.onto_comp (epi (Abelian.factorThruImage v)), ← Functor.map_comp, Abelian.image.fac] at e
  have z : (O 𝔸 R d).map v ≫ (O 𝔸 R d).map (cokernel.π v) = 0 := by simp [← Functor.map_comp]
  let s := biprod.desc (lin 𝔸 d x B) ((O 𝔸 R d).map v)
  have u := r_desc (k := s) h.zero (add_eq_of_eq_sub' (h.exact g).symm) biprod.inl (by simp [s])
  have w := r_desc (k := s) z e biprod.inr (by simp [s])
  have k {X Y Z : 𝔸.Mod R} (q : X ⟶ Y) [IsSplitEpi q] (f : Y ⟶ Z) : F.r (q ≫ f) = F.r f :=
    (F.right ..).antisymm (by simpa using F.right (section_ q) (q ≫ f))
  rw [show s ≫ p = biprod.snd ≫ (O 𝔸 R d).map v ≫ p by apply biprod.hom_ext' <;> simp [s, h.zero], k] at u
  rw [show s ≫ _ = biprod.fst ≫ lin 𝔸 d x B ≫ (O 𝔸 R d).map (cokernel.π v) by apply biprod.hom_ext' <;> simp [s, z], k, lin_comp] at w
  simp only [Pencil.gain, corank]
  linarith [epi (cokernel.π v)]

theorem Presents.gain_desc {p : _ ⟶ Y} (h : Presents d x B p) (g : IsGood d F) (v : κ → (W ⟶ B.tgt)) :
    Pencil.gain (corank d x F) B (biproduct.desc v) = F.r (biproduct.desc fun l => (O 𝔸 R d).map (v l) ≫ p) := by
  rw [h.gain g, ← F.iso_comp ((O 𝔸 R d).mapBiproduct _).inv, ← Category.assoc, biproduct.mapBiproduct_inv_map_desc]
  exact congrArg _ (biproduct.hom_ext' _ _ fun l => (biproduct.ι_desc_assoc ..).trans (biproduct.ι_desc (fun l => (O 𝔸 R d).map (v l) ≫ p) l).symm)

theorem Presents.exists_map {p : _ ⟶ Y} (h : Presents d x B p) {q : _ ⟶ X} (t : IsTri (lin 𝔸 d x A) q) (u : κ → A.Hom B) :
    ∃ f : κ → (X ⟶ Y), (∀ l, q ≫ f l = (O 𝔸 R d).map (u l).tgt ≫ p) ∧
      ∀ F, IsGood d F → Pencil.gain (corank d x F) B (biproduct.desc fun l => (u l).tgt) = F.r (biproduct.desc f) := by
  choose f e using fun l => t.desc ((O 𝔸 R d).map (u l).tgt ≫ p) (by rw [← lin_comm_assoc, h.zero, comp_zero])
  refine ⟨f, e, fun F g => ?_⟩
  obtain ⟨δ, t⟩ := t.rot
  obtain ⟨Z, c, s⟩ := IsTri.cone (biproduct.map fun _ : κ => q)
  have z (l : κ) : F.r (biproduct.π (fun _ => X) l ≫ biproduct.ι (fun _ => X) l ≫ c) ≤ 0 := by
    obtain ⟨k, w⟩ := t.desc (biproduct.ι (fun _ => X) l ≫ c) (by simpa using biproduct.ι _ l ≫= s.zero)
    grw [← w, F.right, F.right, F.le_src, g.shift le_rfl]
  have := (F.sum_le .univ _).trans (Finset.sum_nonpos fun l _ => z l)
  simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp] at this
  rw [h.gain_desc g, ← F.onto_comp (f := biproduct.map fun _ : κ => q) (by linarith [F.exact s, F.nonneg c])]
  simp [e]

theorem Reg.cone {p : (O 𝔸 R a).obj W ⟶ Y} {q : Y ⟶ Z} (h : Reg (Cells.ρ 𝔸) a Y.obj) (t : IsTri p q) (o : hrank p.hom a 0 = Y.obj.hl a 0) :
    ∀ b, ∀ j ≥ (0 : ℤ), a ≤ b + Cells.ρ 𝔸 → a ≤ b + j • 𝔸.h → Z.obj.hl b j = 0 := by
  have k : Reg (Cells.ρ 𝔸) a Z.obj := fun b j p l m => by
    simpa [h b j p l m, cohomologyLength_O_of_ne_zero W l (show j + 1 ≠ 0 by omega)] using homology_length_cone_le t.isExt b j
  intro b j p l m
  obtain rfl | p := p.eq_or_lt
  exacts [Cells.generate k (cohomologyLength_cone_zero t o (cohomologyLength_O_of_ne_zero W (le_add_ρ 𝔸 le_rfl) one_ne_zero)) b (by simpa using m), k b j p l m]

theorem Reg.onto {p : (O 𝔸 R a).obj W ⟶ Y} (h : Reg (Cells.ρ 𝔸) a Y.obj) (o : hrank p.hom a 0 = Y.obj.hl a 0) (g : IsGood d F) (l : a ≤ d + 𝔸.h) :
    F.r p = F.dim Y :=
  have ⟨_, _, t⟩ := IsTri.cone p
  F.onto t (g.low _ fun b m j k => h.cone t o b j k (le_add_ρ 𝔸 (l.trans m)) (le_add_of_le_of_nonneg (l.trans m) (zsmul_nonneg Cells.h_nonneg k)))

theorem Connective.reg (h : Connective d Y) : Reg (Cells.ρ 𝔸) d Y.obj := fun b j p l _ => h b l j p

theorem Presents.of_fibre {k : K ⟶ _} {p : _ ⟶ Y} (t : IsTri k p) (h : Reg (Cells.ρ 𝔸) d Y.obj) (z : lin 𝔸 d x B ≫ p = 0)
    (o : hrank p.hom d 0 = Y.obj.hl d 0) {l : (O 𝔸 R (d + 𝔸.h)).obj W ⟶ K} (m) (e : l ≫ k = m ≫ lin 𝔸 d x B)
    (o' : hrank l.hom (d + 𝔸.h) 0 = K.obj.hl (d + 𝔸.h) 0) : Presents d x B p := by
  have le : d ≤ d + 𝔸.h := le_add_of_nonneg_right Cells.h_nonneg
  refine ⟨z, fun {F} g => ?_, fun g => h.onto o g le⟩
  obtain ⟨_, s⟩ := t.rot
  have reg : Reg (Cells.ρ 𝔸) (d + 𝔸.h) K.obj := fun b j _ u v => by
    simpa [cohomologyLength_shift_obj] using h.cone s o b (j - 1) (by omega) (le.trans u) (by rwa [sub_smul, one_smul, ← add_sub_assoc, le_sub_iff_add_le])
  have u := F.onto_comp (reg.onto o' g le_rfl) k
  have v := F.sylvester (lin 𝔸 d x B) p
  rw [z, F.zero] at v
  rw [e] at u
  rw [corank]
  linarith [F.exact t, F.right m (lin 𝔸 d x B)]

theorem Presents.presents_of_hrank {p : _ ⟶ Y} (h : Reg (Cells.ρ 𝔸) d Y.obj) (z : lin 𝔸 d x B ≫ p = 0) (o : hrank p.hom d 0 = Y.obj.hl d 0)
    (n : Y.obj.hl (d + 𝔸.h) (-1) = 0)
    (e : ((O 𝔸 R d).obj B.tgt).obj.hl (d + 𝔸.h) 0 ≤ hrank (lin 𝔸 d x B).hom (d + 𝔸.h) 0 + hrank p.hom (d + 𝔸.h) 0) : Presents d x B p := by
  obtain ⟨K, k, t⟩ := IsTri.cocone p
  obtain ⟨l, w⟩ := t.lift _ z
  obtain ⟨_, s⟩ := t.rot
  refine .of_fibre t h z o (l := l) (𝟙 _) (by simpa) ((hrank_le_tgt ..).antisymm ?_)
  have := le_self_add.trans (homology_length_cone s (d + 𝔸.h) (-1)).le
  rw [cohomologyLength_shift_obj, n, add_zero, neg_add_cancel] at this
  refine (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ Y.2 _ _) (hrank_le_tgt ..)) (this.trans e)).trans ?_
  exact w ▸ hrank_comp_le_left ..

omit [Split R] in
theorem size_nonneg (A : Pencil ι (Val R)) : 0 ≤ A.size := add_nonneg (len_nonneg _) (len_nonneg _)

variable (𝔸 d x) in
theorem exists_presents [Spans 𝔸 x] : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Split R] (A : Pencil ι (Val R)) (Y) (f : _ ⟶ Y),
    Connective d Y → lin 𝔸 d x A ≫ f = 0 →
    ∃ (B : _) (u : A.Hom B) (p : _), Presents d x B p ∧ (O 𝔸 R d).map u.tgt ≫ p = f ∧ B.size ≤ C * (A.size + width d Y) := by
  refine ⟨Fintype.card (Mon ω d (d + 𝔸.h)) + 1, fun R _ _ _ A Y f h z => ?_⟩
  obtain ⟨W, c, e, o⟩ := exists_cover d Y
  obtain ⟨p, p₁, p₂⟩ : ∃ p, (O 𝔸 R d).map biprod.inl ≫ p = f ∧ (O 𝔸 R d).map biprod.inr ≫ p = c :=
    ⟨(O 𝔸 R d).map biprod.fst ≫ f + (O 𝔸 R d).map biprod.snd ≫ c, by simp [← Functor.map_comp_assoc]⟩
  obtain ⟨K, k, t⟩ := IsTri.cocone p
  obtain ⟨W', l, e', o'⟩ := exists_cover (d + 𝔸.h) K
  obtain ⟨P, i, v, _, w, e''⟩ := exists_lin x (l ≫ k)
  let B : Pencil ι (Val R) := ⟨A.src ⊞ P, A.tgt ⊞ W, fun i => biprod.desc (A.map i ≫ biprod.inl) (v i)⟩
  let u : A.Hom B := ⟨biprod.inl, biprod.inl, fun _ => (biprod.inl_desc ..).symm⟩
  have u' := lin_comm (𝔸 := 𝔸) (d := d) (x := x) (A := ⟨P, _, v⟩) (B := B) ⟨biprod.inr, 𝟙 _, by simp [B]⟩
  rw [CategoryTheory.Functor.map_id, Category.comp_id, ← w] at u'
  refine ⟨B, u, p, .of_fibre (B := B) t h.reg ?_ ((hrank_le_tgt ..).antisymm (o ▸ p₂ ▸ hrank_comp_le_right ..)) _ ((Category.assoc ..).trans u'.symm)
    ((hrank_iso_comp ((isFin _).ι.map ((O 𝔸 R _).map i)) l.hom ..).trans o'), p₁, ?_⟩
  · have a : (O 𝔸 R _).map biprod.inl ≫ lin 𝔸 d x B ≫ p = 0 := (lin_comm_assoc u p).trans ((_ ≫= p₁).trans z)
    have b : (O 𝔸 R _).map biprod.inr ≫ lin 𝔸 d x B ≫ p = 0 := by simp [reassoc_of% u', t.zero]
    rw [← Category.id_comp (_ ≫ p), ← CategoryTheory.Functor.map_id, ← biprod.total]
    simp [-biprod.total, a, b]
  · have := cohomologyLength_le_add (FinPart.isExt_iff.1 t.isExt).inv (d + 𝔸.h) 0
    rw [cohomologyLength_shift₂, zero_add, ← e'] at this
    replace := ENNReal.toReal_le_add this (cohomologyLength_ne_top₂ Y.2 _ _) (cohomologyLength_ne_top₂ ((O ..).obj _).2 _ _)
    rw [cohomologyLength_O_eq_ite _ (le_add_ρ 𝔸 (le_add_of_nonneg_right Cells.h_nonneg))] at this
    simp only [ite_true, ENNReal.toReal_mul, ← BigLength.len_eq, len_biprod, ENNReal.toReal_natCast] at this
    simp only [Pencil.size, B, len_biprod, width, ← e, ← BigLength.len_eq, e'']
    push_cast
    have n := Nat.cast_nonneg (α := ℝ) (Fintype.card (Mon ω d (d + 𝔸.h)))
    linarith [mul_nonneg n (len_nonneg A.src), mul_nonneg n (Y.obj.hl (d + 𝔸.h) (-1)).toReal_nonneg]

end FormsAsCovers.Hall.Angles.Free
