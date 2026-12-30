import Gln.GaussianModel.Cohomology.Family.Smooth.MatrixComplexes

noncomputable section
namespace GaussianCohomology.Family.Smooth
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free GaussianCohomology.Angles
open AddMonoidAlgebra (single)
variable {r : ℕ} {R J ι κ μ : Type} [Ring R] [Fintype J] [Fintype κ] {a o : ℤ} {α : ι → ℤ} {β : κ → ℤ} {γ : μ → ℤ}

theorem IsForm.eq_sum {p : Pol R J} (h : IsForm a p) : ∑ m : Mono J a, AddMonoidAlgebra.single m.1 (p.coeff m) = p := by
  induction h with
  | zero => simp
  | add _ _ x y => simp [Finset.sum_add_distrib, x, y]
  | @single m c e => rw [Finset.sum_eq_single ⟨m, e⟩] <;> simp +contextual

open Classical in
variable (R J o β) in
def cov : Matrix (Σ t, Mono J (β t - o)) κ (Pol R J) := .of fun p t => single p.2.1 (if p.1 = t then 1 else 0)

omit [Fintype J] [Fintype κ] in
theorem graded_cov : Graded (fun _ => o) β (cov R J o β) := fun p t => by
  obtain rfl | n := eq_or_ne p.1 t
  exacts [.single _ p.2.2, by simpa [cov, n] using .zero]

theorem mul_cov (A : Matrix ι (Σ t, Mono J (β t - o)) (Pol R J)) (s t) : (A * cov R J o β) s t = ∑ m, A s ⟨t, m⟩ * single m.1 1 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single t] <;> simp +contextual [cov]

theorem Graded.exists_cov {A : Matrix ι κ (Pol R J)} (h : Graded (fun _ => o) β A) :
    ∃ B : Matrix ι (Σ t, Mono J (β t - o)) R, B.map (single (0 : J →₀ ℕ)) * cov R J o β = A :=
  ⟨.of fun s p => (A s p.1).coeff p.2, Matrix.ext fun s t => by simpa [mul_cov] using (h s t).eq_sum⟩

omit [Fintype J] [Fintype κ] in
theorem Graded.rows {A : Matrix ι κ (Pol R J)} {B} (h : Graded α β A) (k : Graded γ β B) : Graded (Sum.elim α γ) β (A.fromRows B) := Sum.rec h k

variable [Norm R] [Neumann R] [Fintype ι] [Fintype μ] {F : FormsAsCovers.Hall.Angles.RankFn ((space r).Mod R)} {A : Matrix ι κ (Pol R (Fin (r + 1)))} {Y : (space r).Mod R}

theorem exists_rows (e : μ → ι) : ∃ u : fr r R (α ∘ e) ⟶ _, u ≫ mat α β A = mat (α ∘ e) β (A.submatrix e id) :=
  ⟨biproduct.desc fun s => biproduct.ι (fun s => ln r R (α s)) (e s), fr_ext fun s t => by rw [Category.assoc, biproduct.ι_desc_assoc]; exact (mat_entry ..).trans (mat_entry (α := α ∘ e) (A := A.submatrix e id) s t).symm⟩

variable (F) in
theorem rank_rows (B : Matrix μ κ _) : F.r (mat (Sum.elim α γ) β (A.fromRows B)) = F.r (biprod.desc (mat α β A) (mat γ β B)) := by
  obtain ⟨u, a⟩ := exists_rows (α := Sum.elim α γ) (β := β) (A := A.fromRows B) .inl
  obtain ⟨v, b⟩ := exists_rows (α := Sum.elim α γ) (β := β) (A := A.fromRows B) .inr
  refine (F.le_of_eq_comp (biproduct.desc fun | .inl s => biproduct.ι (fun s => ln r R (α s)) s ≫ biprod.inl | .inr s => biproduct.ι (fun s => ln r R (γ s)) s ≫ biprod.inr)
    (𝟙 _) (fr_ext fun s t => ?_)).antisymm (F.le_of_eq_comp (biprod.desc u v) (𝟙 _) ?_)
  · rw [Category.comp_id, Category.assoc, biproduct.ι_desc_assoc, mat_entry]
    cases s
    exacts [(Category.assoc ..).trans ((_ ≫= biprod.inl_desc_assoc ..).trans (mat_entry ..)), (Category.assoc ..).trans ((_ ≫= biprod.inr_desc_assoc ..).trans (mat_entry ..))]
  · rw [Category.comp_id]; exact biprod.hom_ext' _ _ (((biprod.inl_desc_assoc ..).trans a).trans (biprod.inl_desc (mat α β A) (mat γ β B)).symm)
      (((biprod.inr_desc_assoc ..).trans b).trans (biprod.inr_desc (mat α β A) (mat γ β B)).symm)

variable (F) in
theorem rank_cols (B : Matrix ι μ _) : F.r (biprod.lift (mat α β A) (mat α γ B)) ≤ F.r (mat α (Sum.elim β γ) (A.fromCols B)) := by
  have ex {ν : Type} [Fintype ν] (e : ν → κ ⊕ μ) : ∃ u, mat α (Sum.elim β γ) (A.fromCols B) ≫ u = mat α (fun t => Sum.elim β γ (e t)) ((A.fromCols B).submatrix id e) :=
    ⟨biproduct.lift fun t => biproduct.π _ (e t), fr_ext (by simp)⟩
  obtain ⟨u, a⟩ := ex .inl
  obtain ⟨v, b⟩ := ex .inr
  refine (congrArg F.r (biprod.hom_ext _ _ ?_ ?_)).trans_le (F.left _ (biprod.lift (X := fr r R β) (Y := fr r R γ) u v))
  · exact (biprod.lift_fst ..).trans ((Category.assoc ..).trans ((_ ≫= biprod.lift_fst ..).trans a)).symm
  · exact (biprod.lift_snd ..).trans ((Category.assoc ..).trans ((_ ≫= biprod.lift_snd ..).trans b)).symm

theorem reg_step (fits : Fits F) (pos : 0 ≤ a) (h : Reg (Cells.ρ (space r)) (-a) Y.obj) {p : fr r R (fun _ : ι => a) ⟶ Y} (o : hrank p.hom (-a) 0 = Y.obj.hl (-a) 0) :
    F.r p = F.dim Y ∧ ∀ Z (i : Z ⟶ _), IsTri i p → Reg (Cells.ρ (space r)) (-(a - 1)) Z.obj := by
  have : HasFiniteBiproducts (Values R) := Abelian.hasFiniteBiproducts
  obtain ⟨W, ⟨e⟩⟩ : ∃ W, Nonempty ((O (space r) R (-a)).obj W ≅ fr r R fun _ : ι => a) := ⟨_, ⟨sumIso _ fun _ => unit R⟩⟩
  replace o : hrank (e.hom ≫ p).hom (-a) 0 = Y.obj.hl (-a) 0 := (hrank_iso_comp e.hom.hom ..).trans o
  refine ⟨(F.iso_comp e.hom p).symm.trans (h.onto o (fits.isGood (d := -1) (by simp)) (by simpa)), fun Z i t b j _ _ _ => ?_⟩
  obtain ⟨q, t⟩ := t.rot
  have := h.cone (t.iso_comp e.hom) o b (j - 1) (by omega) (by simp at *; omega) (by simp at *; omega)
  rwa [cohomologyLength_shift_obj, sub_add_cancel] at this

theorem exists_linear (fits : Fits F) (pos : 1 ≤ o) (l : ∀ t, o ≤ β t) {B : Matrix ι _ _} (g : Graded (fun _ => o - 1) (fun _ => o) B) (z : B * cov R (Fin (r + 1)) o β = 0) :
    F.r (mat (fun _ => o) β (cov R _ o β)) = F.dim (fr r R β) ∧ ∃ (m : ℕ) (C : Matrix (ι ⊕ Fin m) _ _), Graded (fun _ => o - 1) (fun _ => o) C ∧
      (∀ s, C (.inl s) = B s) ∧ F.IsExact (mat (fun _ => o - 1) (fun _ => o) C) (mat _ β (cov R _ o β)) := by
  have one {a : ℤ} {ν : Type} [Fintype ν] {δ : ν → ℤ} {m} (l : ∀ t, a ≤ δ t) (f : Fin m → (ln r R a ⟶ fr r R δ)) :=
    mat_full (α := fun _ => a) (fun _ t => by have := l t; omega) (biproduct.desc f)
  obtain ⟨m, f, h⟩ := exists_generators o (fr r R β)
  obtain ⟨D, gD, e⟩ := one l f
  obtain ⟨D, rfl⟩ := gD.exists_cov
  rw [Graded.mat_mul (A := D.map _) (β := fun _ => o) fun _ _ => .single _ (by simp)] at e
  obtain ⟨onto, reg⟩ := reg_step fits (by omega) (fun b j _ _ _ => cohomologyDim_fr_eq_zero (fun t => by have := l t; simp at *; omega) (by omega))
    (h (mat (fun _ => o) β (cov R _ o β)) fun i => ⟨_, (Category.assoc ..).trans ((_ ≫= e).trans (biproduct.ι_desc f i))⟩)
  obtain ⟨Z, i, t⟩ := IsTri.cocone (mat (fun _ => o) β (cov R (Fin (r + 1)) o β))
  obtain ⟨m, f, h⟩ := exists_generators (o - 1) Z
  have sur := (reg_step fits (by omega) (reg Z i t) (h (biproduct.desc f) fun i => ⟨_, biproduct.ι_desc f i⟩)).1
  obtain ⟨C, gC, e⟩ := mat_full (α := fun _ => o - 1) (by omega) (biproduct.desc f ≫ i)
  have zero : mat (fun _ => o - 1) (fun _ => o) C ≫ mat _ β (cov R _ o β) = 0 := by rw [e, Category.assoc, t.zero, comp_zero]
  have gr : Graded (fun _ => o - 1) (fun _ => o) (B.fromRows C) := Sum.rec g gC
  obtain ⟨u, k⟩ := exists_rows (α := fun _ => o - 1) (β := fun _ => o) (A := B.fromRows C) .inr
  refine ⟨onto, m, _, gr, fun _ => rfl, .of_comp (u := u) (k ▸ ⟨zero, ?_⟩) ?_⟩
  · exact congr($((congrArg F.r e).trans (F.onto_comp sur i)) + _).trans (F.exact t)
  · rw [← gr.mat_mul, Matrix.fromRows_mul, z, gC.mul_eq_zero graded_cov zero, Matrix.fromRows_zero, map_zero]

end GaussianCohomology.Family.Smooth
