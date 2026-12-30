import Gln.GaussianModel.Cohomology.Rank.Uniqueness
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology
open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall
open Matrix (fromBlocks fromRows fromCols)
attribute [local instance] Abelian.hasFiniteBiproducts

open Classical in
abbrev Neumann.trivialNorm (k : Type) [DivisionRing k] : Norm k := ⟨fun x => if x = 0 then 0 else 1⟩

theorem Neumann.of_divisionRing (k : Type) [DivisionRing k] : letI := trivialNorm k; Neumann k := by
  let _ := trivialNorm k
  refine { norm_one := ?_, eq_zero := ?_, add_le := ?_, mul_le_left := ?_, mul_le_right := ?_, add := ?_, regular := RegularRing.regular,
           prime := fun a b => ⟨1, by simp [a, b]⟩, complete := fun x h => ⟨x 1, tendsto_atTop_of_eventually_const (i₀ := 1) fun n l => ?c⟩ }
  case c =>
    induction n, l using Nat.le_induction with
    | base => simp [norm]
    | succ n l e =>
      have := (h n).trans_lt (pow_lt_one₀ (by norm_num) two_inv_lt_one (by omega))
      simp only [norm] at e this ⊢; split_ifs at this with z
      · rwa [sub_eq_zero.1 z]
      · simp at this
  all_goals intros; simp only [norm] at *; split_ifs at * <;> simp_all

section
variable {k : Type} [Field k] {C D P : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D] [Category P] [Preadditive P] {X : C}
  {A R ι κ : Type} [Ring A] [Ring R] [Norm R] [Neumann R] [Fintype ι] [Fintype κ]

theorem isMatrixRank_mat (ρ : A →+* End X) : IsMatrixRank fun _ _ _ _ b => rank (mat ρ b) := ⟨rank_mat_le ρ, fun {ι κ μ ν} _ _ _ _ a b => by
  classical
  have F := rank_frobenius (mat ρ (fromRows (0 : Matrix κ ν A) (1 : Matrix ν ν A))) (mat ρ (fromBlocks a 0 0 b)) (mat ρ (fromCols (1 : Matrix ι ι A) (0 : Matrix ι μ A)))
  have u := rank_mat_le ρ (1 : Matrix ι ι A) (fromCols a (0 : Matrix ι ν A)) (fromRows (1 : Matrix κ κ A) 0)
  have v := rank_mat_le ρ (fromCols 0 (1 : Matrix μ μ A)) (fromRows (0 : Matrix ι ν A) b) (1 : Matrix ν ν A)
  have s := (rank_add_le ..).trans (add_le_add (rank_mat_le ρ (fromRows 1 (0 : Matrix μ ι A)) a (fromCols 1 (0 : Matrix κ ν A)) (μ := ι ⊕ μ) (ν := κ ⊕ ν))
    (rank_mat_le ρ (fromRows 0 1) b (fromCols 0 1) (μ := ι ⊕ μ) (ν := κ ⊕ ν)))
  have add (x y : Matrix (ι ⊕ μ) (κ ⊕ ν) A) : mat ρ x + mat ρ y = mat ρ (x + y) := by ext; simp [mat]
  have z : mat ρ (0 : Matrix ι ν A) = 0 := by ext; simp [mat]
  simp only [Matrix.fromRows_mul _ _ a, Matrix.fromRows_mul _ _ b, Matrix.fromRows_mul_fromCols, add, Matrix.fromBlocks_add] at s
  simp [← mat_mul, Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows, z] at F u v s
  linarith⟩

theorem rank_mat_unit {A : Type*} [Ring A] (ρ : A →+* End X) (b : Matrix Unit Unit A) : rank (mat ρ b) = rank (act ρ (b () ())) := by
  rw [show mat ρ b = (biproductUniqueIso _).hom ≫ act ρ (b () ()) ≫ (biproductUniqueIso fun _ => X).inv by ext; simp [mat], rank_epi_comp, rank_comp_mono]

theorem rank_mat_neumann (ρ : R →+* End X) (b : Matrix κ ι R) : rank (mat ρ b) = len X * mrank b := by
  simpa [rank_mat_unit] using (isMatrixRank_mat ρ).eq b

theorem rank_act_mul (ρ : R →+* End X) {q : End X} (c : ∀ x, Commute (ρ x) q) (x) : rank (ρ x * q).asHom = rank q.asHom * ‖x‖ := by
  have m := isMatrixRank_mat (X := X) (A := Polynomial R) (Polynomial.eval₂RingHom' ρ q c)
  have h : IsMatrixRank (A := R) fun _ _ _ _ b => rank (mat (Polynomial.eval₂RingHom' ρ q c) (b.map (Polynomial.monomial 1))) :=
    ⟨fun a b d => le_of_eq_of_le (by congr 2; ext : 2; simp [Matrix.mul_apply, Finset.sum_mul]) (m.mul_le (a.map Polynomial.C) _ (d.map Polynomial.C)),
      by simp [Matrix.fromBlocks_map, m.blocks]⟩
  have e (x) : act (Polynomial.eval₂RingHom' ρ q c) (Polynomial.monomial 1 x) = (ρ x * q).asHom := (Polynomial.eval₂_monomial ρ q).trans (congrArg (ρ x * ·) (pow_one q))
  simpa only [rank_mat_unit, mrank_unique, Matrix.map_apply, e, Matrix.of_apply, Matrix.one_apply_eq, map_one, one_mul] using h.eq (.of fun _ _ : Unit => x)

theorem rank_matrix_map [HasFiniteBiproducts P] (G : P ⥤ D) [G.Additive] {Y : P} (m : ι → κ → (Y ⟶ Y)) :
    rank (biproduct.matrix fun i j => G.map (m i j)) = rank (G.map (biproduct.matrix m)) := by
  rw [← rank_epi_comp (G.mapBiproduct _).inv (G.map _), ← rank_comp_mono (_ ≫ _) (G.mapBiproduct _).hom]
  change _ = rank (((biproduct.desc fun i => G.map (biproduct.ι (fun _ => Y) i)) ≫ _) ≫ biproduct.lift fun j => G.map (biproduct.π (fun _ => Y) j))
  congr 1; ext; simp [← G.map_comp]

variable (k) [Linear k C] [Linear k D] [Linear k P]

def mapEndAlg (G : P ⥤ D) [G.Additive] [G.Linear k] (Y : P) : End Y →ₐ[k] End (G.obj Y) :=
  .ofLinearMap (G.mapLinearMap k) (G.map_id Y) fun _ _ => G.map_comp ..

variable {k}

open scoped Freyd in
theorem exists_lenCat_action {A : Type*} [Ring A] [Algebra k A] [s : Small.{0} A] (ρ : A →ₐ[k] End X) : ∃ (D : LenCat k) (Y : D) (σ : A →ₐ[k] End Y),
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι A), rank (mat σ.toRingHom b) = rank (mat ρ.toRingHom b) := by
  let _ : Linear k (SingleObj A) := ⟨fun _ _ => inferInstanceAs (Module k A), fun _ _ _ c (f g : A) => mul_smul_comm c g f, fun _ _ _ (f : A) c (g : A) => smul_mul_assoc c g f⟩
  have : LocallySmall.{0} (SingleObj A) := ⟨fun _ _ => s⟩
  let F := SingleObj.functor ρ.toMonoidHom
  have : F.Additive := ⟨ρ.map_add' _ _⟩
  have : F.Linear k := ⟨fun (f : A) c => map_smul ρ c f⟩
  suffices ∃ (D : LenCat k) (G : SingleObj A ⥤ D), G.Additive ∧ G.Linear k ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (Z) (m : ι → κ → (Z ⟶ Z)),
      rank (biproduct.matrix fun i j => G.map (m i j)) = rank (biproduct.matrix fun i j => F.map (m i j)) by
    obtain ⟨D, G, _, _, h⟩ := this
    exact ⟨D, G.obj (.star A), .ofLinearMap (G.mapLinearMap k (X := .star A) (Y := .star A)) (G.map_id _) fun _ _ => G.map_comp .., fun b => h (.star A) fun i j => b j i⟩
  clear_value F
  have : (Freyd.matLift F).Additive := {}
  have : (Freyd.matLift F).Linear k := ⟨by intros; ext; simp [Freyd.mat_smul]⟩
  have : (Mat_.embedding (SingleObj A)).Linear k := ⟨fun _ _ => rfl⟩
  have := Freyd.essentiallySmall_mat (P := SingleObj A)
  obtain ⟨D, G, _, _, h⟩ := exists_shrink k (Freyd.matLift F)
  refine ⟨D, Mat_.embedding _ ⋙ G, inferInstance, inferInstance, fun {ι κ} _ _ Z m => (rank_matrix_map G _).trans ?_⟩
  let u : (⨁ fun _ : Unit => F.obj Z) ≅ F.obj Z := ⟨biproduct.π (fun _ => F.obj Z) (), biproduct.ι (fun _ => F.obj Z) (), by ext; simp, by simp⟩
  have e (f : Z ⟶ Z) : (Freyd.matLift F).map ((Mat_.embedding _).map f) ≫ u.hom = u.hom ≫ F.map f := by
    change (biproduct.matrix fun _ _ : Unit => F.map f) ≫ u.hom = u.hom ≫ F.map f; ext; simp [u]
  obtain ⟨u, e⟩ : ∃ u : (Freyd.matLift F).obj ((Mat_.embedding _).obj Z) ≅ F.obj Z, ∀ f, (Freyd.matLift F).map ((Mat_.embedding _).map f) ≫ u.hom = u.hom ≫ F.map f := ⟨u, e⟩
  rw [h, ← rank_matrix_map, ← rank_comp_mono _ (biproduct.mapIso fun _ : κ => u).hom, ← rank_epi_comp (biproduct.mapIso fun _ : ι => u).hom (biproduct.matrix _)]
  congr 1
  exact biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => by
    simpa only [Category.assoc, biproduct.mapIso_hom, biproduct.map_π, biproduct.ι_map_assoc, biproduct.ι_matrix_assoc, biproduct.lift_π_assoc, biproduct.lift_π] using e (m i j)

end

namespace Splitting
variable {k : Type} [Field k] {R : Type} [Ring R] [Norm R] [Neumann R]

section
variable {C : Type*} [Category C] [Abelian C] {X : C}

theorem min_le_formula [SemiLength C] (ρ : R →+* End X) {p q : End X} (cp : ∀ x, Commute (ρ x) p) (cq : ∀ x, Commute (ρ x) q) {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → R) (b : Matrix κ ι R) : min (rank p.asHom) (rank q.asHom) ≤ rank (p ≫ cokernel.π (solved ρ a b)) + rank (solved ρ a b ≫ q) := by
  classical
  obtain ⟨n, r⟩ := exists_quasi_matrix b
  obtain ⟨m, s⟩ := exists_quasi_matrix (Matrix.of (fun _ : Unit => a) * (1 - n * b))
  generalize hA : Matrix.of (fun _ : Unit => a) = A at s
  let i : (⨁ fun _ : Unit => X) ≅ X := ⟨biproduct.π _ (), biproduct.ι (fun _ => X) (), by ext; simp, by simp⟩
  have d : solved ρ a b = kernel.ι _ ≫ mat ρ A ≫ i.hom := _ ≫= by ext; simp [mat, i, ← hA]
  have k : kernel.ι (mat ρ b) ≫ mat ρ (1 - n * b) = kernel.ι _ := by
    rw [show mat ρ (1 - n * b) = 𝟙 _ - mat ρ (n * b) by ext; simp [mat, Matrix.one_apply, biproduct.ι_π, apply_ite, eq_comm]]; simp [mat_mul]
  obtain ⟨e, he⟩ : ∃ e, act ρ e = i.inv ≫ mat ρ (A * (1 - n * b) * m) ≫ i.hom := by
    generalize A * (1 - n * b) * m = z; exact ⟨z () (), by simp [mat, i]⟩
  have u := rank_comp_le_left (p ≫ cokernel.π (solved ρ a b)) (cokernel.desc _ (act ρ (1 - e)) (by
    simpa [he, d, mat_mul, reassoc_of% k, sub_eq_zero] using congr(kernel.ι (mat ρ b) ≫ mat ρ $s.symm ≫ i.hom)))
  have v := rank_comp_le_right (i.inv ≫ mat ρ m ≫ kernel.lift (mat ρ b) (mat ρ (1 - n * b))
    (by rw [← mat_mul, Matrix.mul_sub, ← Matrix.mul_assoc, r]; ext; simp [mat])) (solved ρ a b ≫ q)
  rw [show (p ≫ _) ≫ _ = (ρ (1 - e) * p).asHom by rw [Category.assoc, cokernel.π_desc]; rfl, rank_act_mul ρ cp] at u
  rw [show _ ≫ solved ρ a b ≫ q = act ρ e ≫ q by simp [d, he, mat_mul], show act ρ e ≫ q = (ρ e * q).asHom from (cq e).symm, rank_act_mul ρ cq] at v
  have := Neumann.add_le e (1 - e)
  rw [add_sub_cancel, Neumann.one] at this
  nlinarith [min_le_left (rank p.asHom) (rank q.asHom), min_le_right (rank p.asHom) (rank q.asHom), Neumann.nonneg e, Neumann.nonneg (1 - e),
    le_min (rank_nonneg p.asHom) (rank_nonneg q.asHom)]

theorem exists_quasi_of_rank [Length C] {f τ : X ⟶ X} (h : rank f ≤ rank (f ≫ τ ≫ f)) :
    ∃ g, f ≫ g ≫ f = f ∧ ∀ c, f ≫ c = c ≫ f → τ ≫ c = c ≫ τ → g ≫ c = c ≫ g := by
  obtain ⟨I, p, i, _, _, rfl⟩ : ∃ (I : C) (p : X ⟶ I) (i : I ⟶ X), StrongEpi p ∧ Mono i ∧ p ≫ i = f := ⟨_, _, _, inferInstance, inferInstance, image.fac f⟩
  rw [show (p ≫ i) ≫ τ ≫ p ≫ i = p ≫ (i ≫ τ ≫ p) ≫ i by simp, rank_epi_comp, rank_epi_comp, rank_comp_mono, rank_of_mono] at h
  have e := (rank_le_src (i ≫ τ ≫ p)).antisymm h
  have := (isIso_iff_rank _).2 ⟨e, e⟩
  obtain ⟨u, a, b⟩ := this.out
  simp only [Category.assoc] at a
  refine ⟨τ ≫ p ≫ u ≫ u ≫ i ≫ τ, by simp [reassoc_of% a, reassoc_of% b], fun c x y => ?_⟩
  have sq : CommSq (c ≫ p) p i (i ≫ c) := ⟨by simpa using x.symm⟩
  obtain ⟨d, l, r⟩ : ∃ d, p ≫ d = c ≫ p ∧ i ≫ c = d ≫ i := ⟨sq.lift, sq.fac_left, sq.fac_right.symm⟩
  have w : u ≫ d = d ≫ u := (cancel_epi (i ≫ τ ≫ p)).1 (by simp [reassoc_of% a, reassoc_of% l, reassoc_of% y, reassoc_of% r, a])
  simp [y, reassoc_of% r, reassoc_of% w, reassoc_of% l, reassoc_of% y]
end

variable {C D : LenCat k} {X : C} {Y : D}

def Keeps (φ : End X →ₐ[k] End Y) : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι (End X)), rank (mat (.id _) (b.map φ)) = rank (mat (.id _) b)

theorem Keeps.rank_eq {φ : End X →ₐ[k] End Y} (h : Keeps φ) (f) : rank (φ f).asHom = rank f.asHom :=
  (rank_mat_unit (.id _) (.of fun _ _ => φ f)).symm.trans ((h (.of fun _ _ => f)).trans (rank_mat_unit ..))

theorem exists_generic_end [Algebra k R] (σ : R →ₐ[k] End X) : ∃ (D : LenCat k) (Y : D) (φ : End X →ₐ[k] End Y) (τ : End Y), Keeps φ ∧ (∀ x, Commute (φ (σ x)) τ) ∧
    ∀ f g, (∀ x, Commute (σ x) f) → (∀ x, Commute (σ x) g) → min (rank g.asHom) (rank f.asHom) ≤ rank (φ f * τ * φ g).asHom := by
  obtain ⟨_, _, h⟩ := exists_genericMap σ.toRingHom σ.toRingHom k σ.commutes σ.commutes
  obtain ⟨E, τ, h⟩ := h.exists_self
  let j := mapEndAlg k E.J.toFunctor X
  let π := FreeAlgebra.lift k fun o : Option (End X) => o.elim (End.of τ) j
  have : Small.{0} π.range := small_of_surjective π.rangeRestrict_surjective
  obtain ⟨D, Y, ρ, e⟩ := exists_lenCat_action π.range.val
  have m (o : Option (End X)) : o.elim (End.of τ) j ∈ π.range := ⟨FreeAlgebra.ι k o, FreeAlgebra.lift_ι_apply ..⟩
  refine ⟨D, Y, ρ.comp (j.codRestrict _ fun f => m (some f)), ρ ⟨_, m none⟩, fun b => (e (b.map fun f => ⟨_, m (some f)⟩)).trans
    ((rank_matrix_map E.J.toFunctor _).trans ((rank_map ..).trans (one_mul _))), fun x => Commute.map (Subtype.ext (h.comm x).symm) ρ, fun f g a b => ?_⟩
  have one (z) : rank (ρ z).asHom = rank z.1.asHom := (rank_mat_unit ρ.toRingHom (.of fun _ _ => z)).symm.trans ((e _).trans (rank_mat_unit ..))
  simp only [AlgHom.comp_apply, ← map_mul, one]
  exact h.le_rank g f (min_le_formula σ.toRingHom b a)

theorem exists_step [Algebra k R] (σ : R →ₐ[k] End X) : ∃ (D : LenCat k) (Y : D) (φ : End X →ₐ[k] End Y), Keeps φ ∧ ∀ f g, ∃ y θ, φ f * y * φ f = φ f ∧
    min (rank g.asHom) (rank f.asHom) ≤ rank (φ f * θ * φ g).asHom ∧
    ((∀ x, Commute (σ x) f) → (∀ x, Commute (σ x) g) → ∀ x, Commute (φ (σ x)) y ∧ Commute (φ (σ x)) θ) := by
  let _ := Neumann.trivialNorm k; have := Neumann.of_divisionRing k
  obtain ⟨D, Y, φ, τ, a, c, l⟩ := exists_generic_end σ
  obtain ⟨D', Y', ψ, τ', b, -, l'⟩ := exists_generic_end (Algebra.ofId k (End Y))
  refine ⟨D', Y', ψ.comp φ, fun m => (b (m.map φ)).trans (a m), fun f g => ?_⟩
  have key {θ} (h : rank f.asHom ≤ rank (ψ (φ f) * θ * ψ (φ f)).asHom) := exists_quasi_of_rank (((b.rank_eq _).trans (a.rank_eq f)).trans_le h)
  by_cases h : (∀ x, Commute (σ x) f) ∧ ∀ x, Commute (σ x) g
  · obtain ⟨y, e, w⟩ := key (θ := ψ τ) (by simpa only [← map_mul, b.rank_eq, min_self] using l f f h.1 h.1)
    exact ⟨y, ψ τ, e, by simpa only [AlgHom.comp_apply, ← map_mul, b.rank_eq] using l f g h.1 h.2,
      fun _ _ x => ⟨w _ ((h.1 x).map (ψ.comp φ)) ((c x).map ψ), (c x).map ψ⟩⟩
  · replace l' (f g) := l' (φ f) (φ g) (Algebra.commutes · _) (Algebra.commutes · _)
    simp only [a.rank_eq] at l'
    obtain ⟨y, e, -⟩ := key ((min_self _).ge.trans (l' f f))
    exact ⟨y, τ', e, l' f g, fun u v => (h ⟨u, v⟩).elim⟩

end Splitting
end GaussianCohomology
