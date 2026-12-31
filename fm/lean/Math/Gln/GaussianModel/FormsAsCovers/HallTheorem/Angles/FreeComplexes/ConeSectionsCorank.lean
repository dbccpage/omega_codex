import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ConnectiveTruncation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large MvPolynomial

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}

theorem exists_entry (y : MvPolynomial V ℤ) (p : Mon ω a b) (q : Mon ω d b) : ∃ n : ℤ, ∀ (R : Type) [Ring R] (W : ModuleCat.{0} R),
    Signs.ι _ W b p.1 ≫ ((timesFr ω y d a).app W).app b ≫ coef W q = n • 𝟙 W := by
  obtain ⟨m, e, -⟩ := Signs.has_poly.1 p.2
  have k (R : Type) [Ring R] (W : ModuleCat.{0} R) : Signs.ι _ W b p.1 ≫ ((timesFr ω y d a).app W).app b ≫ coef W q =
      (Signs.poly ω d).ι W d 0 ≫ Signs.act _ W d a y ≫ Signs.act _ W a b (monomial m 1) ≫ coef W q := by
    rw [← e, ← gen_act, Category.assoc, ← Category.assoc _ _ (coef W q), ((timesFr ω y d a).app W).comm]
    exact gen_lift_assoc (M := (Fr ω d).obj W) _ (Signs.act _ W a b (monomial m 1) ≫ coef W q)
  simp only [k]
  clear k
  induction y using MvPolynomial.induction_on' with
  | add _ _ u v => obtain ⟨⟨i, u⟩, j, v⟩ := And.intro u v; exact ⟨i + j, by simp [u, v, add_smul]⟩
  | monomial n k =>
    simp only [Signs.ι_act_assoc (show (Signs.poly ω d).Has d 0 from Signs.has_poly.2 ⟨0, by simp⟩), add_zero]
    by_cases u : (Signs.poly ω d).Has a (expo n); swap; exact ⟨0, by simp [Signs.ι_zero u]⟩
    by_cases v : (Signs.poly ω d).Has b (expo m + expo n); swap; exact ⟨0, by simp [Signs.ι_act_assoc u, Signs.ι_zero v]⟩
    exact ⟨if ⟨_, v⟩ = q then k else 0, by simp [Signs.ι_act_assoc u, ι_coef ⟨_, v⟩]⟩

variable (ω a b) in
abbrev partVal (W : Val R) : Val R := ⟨(Signs.poly ω a).part W.obj b, (elength_free_eq_card_mul W.obj).trans_lt (ENNReal.mul_lt_top (by simp) W.2)⟩

variable (ω a b) in
def valIso (W : Val R) : (⨁ fun _ : Mon ω a b => W) ≅ partVal ω a b W where
  hom := biproduct.desc fun p => ObjectProperty.homMk (Signs.ι _ _ b p.1)
  inv := biproduct.lift fun p => ObjectProperty.homMk (coef _ p)
  hom_inv_id := biproduct.hom_ext _ _ fun q => biproduct.hom_ext' _ _ fun p => by
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp, biproduct.ι_π]
    exact ObjectProperty.hom_ext _ ((ι_coef p q).trans (by split_ifs <;> rfl))
  inv_hom_id := biproduct.lift_desc.trans ((BigLength.finite R).ι.map_injective ((Functor.map_sum ..).trans (coef_total _)))

variable [Cells 𝔸] {ι : Type} [Fintype ι] (𝔸 d) (x : ι → MvPolynomial V ℤ)

def linFr (A : Pencil ι (Val R)) : (Fr ω (d + 𝔸.h)).obj A.src.obj ⟶ (Fr ω d).obj A.tgt.obj :=
  ∑ i, (Fr ω _).map (A.map i).hom ≫ (timesFr ω (x i) d _).app A.tgt.obj

theorem lin_hom (A : Pencil ι (Val R)) : (lin 𝔸 d x A).hom = (𝔸.of R).map (linFr 𝔸 d x A) := by
  simp only [linFr, Functor.map_sum, Functor.map_comp]; exact (isFin _).ι.map_sum ..

theorem exists_rep (l : d + 𝔸.h ≤ b) : ∃ y : Rep ι, ∀ (R : Type) [Ring R] [BigLength R] [Linear ℚ (Val R)] (A : Pencil ι (Val R)) (X) (p : _ ⟶ X),
    IsTri (lin 𝔸 d x A) p → (X.obj.hl b 0).toReal = y.corank A := by
  choose n h using fun i (p : Mon ω (d + 𝔸.h) b) (q : Mon ω d b) => exists_entry (x i) p q
  refine ⟨⟨_, _, fun i p q => n i p q⟩, fun R _ _ _ A X p t => ?_⟩
  let f : partVal ω (d + 𝔸.h) b A.src ⟶ partVal ω d b A.tgt := ObjectProperty.homMk ((linFr 𝔸 d x A).app b)
  have e : kron (fun i p q => n i p q) A.map = (valIso ω _ b _).hom ≫ f ≫ (valIso ω _ b _).inv := by
    refine biproduct.hom_ext _ _ fun q => biproduct.hom_ext' _ _ fun p => ?_
    simp only [kron, valIso, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.matrix_π, biproduct.ι_desc, Int.cast_smul_eq_zsmul]
    refine (BigLength.finite R).ι.map_injective ?_
    simp only [Functor.map_sum, Functor.map_zsmul]
    simp [f, linFr, Preadditive.sum_comp, Preadditive.comp_sum, h, -NatTrans.naturality]
  have l' := le_add_ρ 𝔸 ((le_add_of_nonneg_right (a := d) (Cells.h_nonneg (𝔸 := 𝔸))).trans l)
  have := (good_iff.1 (Cells.good (𝔸 := 𝔸) A.src.obj (le_add_ρ 𝔸 l))).1
  have := (good_iff.1 (Cells.good (𝔸 := 𝔸) A.tgt.obj l')).1
  have k : X.obj.hl b 0 + erank f.hom = elen (partVal ω d b A.tgt).obj := by
    have z := cohomologyLength_O_of_ne_zero A.src (le_add_ρ 𝔸 l) one_ne_zero
    have c := homology_length_cone t b 0
    rw [zero_add, z, nonpos_iff_eq_zero.1 ((hrank_le_src ..).trans z.le), add_zero, zero_add, lin_hom] at c
    exact (congrArg _ (hrank_of_map_eq_imageLength (𝔸 := 𝔸) (linFr 𝔸 d x A) b).symm).trans (c.trans (cohomologyLength_of_good₂ (Cells.good _ l') 0))
  have u := len_cokernel (kron (fun i p q => n i p q) A.map)
  refine .trans ?_ u.symm
  rw [len_congr (valIso ω d b A.tgt), BigLength.len_eq, ← k, ENNReal.toReal_add (cohomologyLength_ne_top₂ X.2 _ _) ((imageLength_le_tgt _).trans_lt (partVal ..).2).ne,
    ← BigLength.rank_eq, e]
  simp

variable {𝔸 d x} in
theorem cohomologyLength_cone_eq_zero_of_pos {A : Pencil ι (Val R)} {X} {p : _ ⟶ X} (t : IsTri (lin 𝔸 d x A) p) (l : d + 𝔸.h ≤ b) : ∀ j > 0, X.obj.hl b j = 0 := fun j p => by
  simpa [cohomologyLength_O_of_ne_zero A.src (le_add_ρ 𝔸 l) (show j + 1 ≠ 0 by omega),
    cohomologyLength_O_of_ne_zero A.tgt (le_add_ρ 𝔸 ((le_add_of_nonneg_right (Cells.h_nonneg (𝔸 := 𝔸))).trans l)) p.ne'] using homology_length_cone_le t.isExt b j

theorem exists_norm_O_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (W : Val R), ‖(O 𝔸 R d).obj W‖ ≤ C * len W := by
  obtain ⟨C, h⟩ := 𝔸.exists_esize_twist_le (-d)
  refine ⟨C * ∑ n ∈ .range (r + 1), Fintype.card (Mon ω d (n • 𝔸.h + d)), fun R _ _ W => ?_⟩
  have k (n : ℕ) := cohomologyLength_O_eq_ite W (le_add_ρ 𝔸 (le_add_of_nonneg_left (a := d) (nsmul_nonneg (Cells.h_nonneg (𝔸 := 𝔸)) n)))
  rw [BigLength.len_eq, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) W.2.ne)
    ((esize_iso ((𝔸.twistAdd R d (-d) 0 (by simp) ≪≫ 𝔸.twistZero R).app _)).ge.trans ((h R _).trans ?_))
  show _ * esize ((𝔸.twist R d).obj ((O 𝔸 R d).obj W).obj) ≤ _
  rw [Large.esize_eq 0 (by simp +contextual [k])]
  simp [k, mul_assoc, Finset.sum_mul]

theorem exists_norm_cone_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (A : Pencil ι (Val R)) (X) (p : _ ⟶ X),
    IsTri (lin 𝔸 d x A) p → ‖X‖ ≤ C * A.size := by
  obtain ⟨C, h⟩ := exists_norm_O_le 𝔸 d
  obtain ⟨D, k⟩ := exists_norm_O_le 𝔸 (d + 𝔸.h)
  refine ⟨C + D, fun R _ _ A X p t => ?_⟩
  rw [Pencil.size, Nat.cast_add]
  linarith [FinPart.isNorm.le₃ t.isExt, h R A.tgt, k R A.src, mul_nonneg C.cast_nonneg (len_nonneg A.src), mul_nonneg D.cast_nonneg (len_nonneg A.tgt)]

end FormsAsCovers.Hall.Angles.Free
