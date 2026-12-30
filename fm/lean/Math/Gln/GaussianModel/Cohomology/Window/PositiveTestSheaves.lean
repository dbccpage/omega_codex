import Gln.GaussianModel.Cohomology.Window.Complete
import Gln.GaussianModel.Cohomology.Window.PositiveTestSheaves.Kernel
import Gln.GaussianModel.Cohomology.Window.PositiveTestSheaves.Compression
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProjectiveSpace

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter GaussianFoundations.Laurent
open Algebra.TensorProduct (includeLeft includeRight)
variable {k : Type} [Field k] {X Y Z : Variety k} [X.Projective] [Y.Projective] [Z.Projective] {B B' B'' R S N Λ : Type} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  [Ring B''] [Algebra k B''] [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N]

namespace Window
variable {W : Window X B} {W' : Window Y B'} {W'' : Window Z B''} {ρ σ : B →ₐ[k] S} {t s : S}

variable [X.IsSmooth]

structure Positive (W : Window X B) {m n : Type} [Fintype m] [Fintype n] (a : Matrix m n (R ⊗[k] B)) (c : ℝ) (x : ClassSpace X R) : Prop where
  flat : (W.test.map (includeRight : B →ₐ[k] R ⊗[k] B)).Flat k a
  rank ⦃S N : Type⦄ [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N) ⦃ρ : B →ₐ[k] S⦄ ⦃t : S⦄ :
    W.Regular ρ t → mrank (P.right t • a.map (P.rep (.id k R) ρ)) = c * ‖t‖ + ClassSpace.chi (ClassSpace.cap P (.id X) x (W.cl ρ t))
  cl ⦃Y : Variety k⦄ [Y.Projective] [Y.IsSmooth] ⦃B' S N : Type⦄ [Ring B'] [Algebra k B'] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N]
    (P : Pairing k R S N) ⦃W' : Window Y B'⦄ ⦃ρ : B ⊗[k] B' →ₐ[k] S⦄ ⦃t : S⦄ : (W.prod W').Regular ρ t →
    ∀ (σ : (R ⊗[k] B) ⊗[k] B' →ₐ[k] N) h, (∀ r b b', σ ((r ⊗ₜ b) ⊗ₜ b') = P.left r * P.right (ρ (b ⊗ₜ b'))) →
      W'.clMod ((WindowAlgebraModule.ideal σ (P.right t) h).image a) =
        c • ClassSpace.map P.right (W'.cl (ρ.comp includeRight) t) + ClassSpace.push (X.snd Y) (ClassSpace.cap P (X.fst Y) x ((W.prod W').cl ρ t))

abbrev Trial (W : Window X B) (T : R ⊗[k] B) (x : ClassSpace X R) : Prop := W.Positive (.of fun _ _ : Unit => T) 2⁻¹ x

omit [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N] in
theorem commute_rep (P : Pairing k R S N) (h : ∀ b, Commute t (ρ b)) (T) : Commute (P.right t) (P.rep (.id k R) ρ T) :=
  TensorProduct.inductionOn T (fun r b => (P.commute r t).symm.mul_right ((h b).map P.right)) fun _ _ a b => by rw [map_add]; exact a.add_right b

omit [X.Projective] [X.IsSmooth] in
theorem Regular.modules (h : W.Regular ρ 1) (V : WindowAlgebraModule k Λ S) : W.test.Regular (V.comap ρ) := fun v z => by
  classical
  let D := W.test.mat.map ρ
  have ex : Exact D.vecMulLinear D.vecMulLinear := (exact_iff_mrank ..).2 ⟨(W.test.map ρ).sq, by simpa [two_mul] using (regular_iff.1 h).2⟩
  obtain ⟨s, e⟩ := exists_quasi_matrix D
  choose t q using fun i => (ex ((1 - D * s) i)).1 (congrFun (show (1 - D * s) * D = 0 by rw [sub_mul, e, one_mul, sub_self]) i)
  have : V.mat (1 - D * s) v = V.mat 1 v - V.mat (D * s) v := by ext; simp only [V.mat_apply, Matrix.sub_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, Pi.sub_apply]
  refine ⟨V.mat (.of t) v, (V.mat_mat D _ v).trans ?_⟩
  rw [show Matrix.of t * D = 1 - D * s from funext q, this, ← V.mat_mat, show V.mat D v = 0 from z, map_zero, sub_zero, Setting.mat_one]

open scoped GaussianCohomology.Window.Scalars in
variable (X) in
theorem exists_diagonal : ∃ (M : (X.prod X).Mod) (_ : Module.Finite (X.prod X).A M), ClassSpace.ord k M = ClassSpace.push ((Map.id X).pair (.id X)) 1 := by
  let Δ := (Map.id X).pair (.id X)
  have c : X.Coherent X.O := .of_finite
  obtain ⟨M, i, f, e⟩ := (Coherent.push_H (f := Δ) c 0).exists_finite
  refine ⟨M, i, ?_⟩
  rw [ClassSpace.ord_of_isoOn f e, ← ClassSpace.push_ord_of_le Δ (N := X.O.H 0) _ (c.H 0), ← ClassSpace.ord_of_isoOn X.O.toH (X.isoOn_toH _ _)]; rfl
  refine (Ideal.map_mono (show (X.prod X).irr ≤ X.irr.map (X.fst X).ring from Ideal.mul_le_inf.trans inf_le_left)).trans ?_
  rw [Ideal.map_map, show Δ.ring.comp (X.fst X).ring = .id _ from congrArg Map.ring (show (X.fst X).comp Δ = .id X by simp [Δ]), Ideal.map_id]
  exact Ideal.le_radical

open scoped GaussianCohomology.Window.Scalars in
theorem Positive.of_cl {m n : Type} [Fintype m] [Fintype n] {a : Matrix m n (R ⊗[k] B)} {c : ℝ} {x : ClassSpace X R} (flat : (W.test.map (includeRight : B →ₐ[k] R ⊗[k] B)).Flat k a)
    (cl : ∀ ⦃Y : Variety k⦄ [Y.Projective] [Y.IsSmooth] ⦃B' S N : Type⦄ [Ring B'] [Algebra k B'] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N]
    (P : Pairing k R S N) ⦃W' : Window Y B'⦄ ⦃ρ : B ⊗[k] B' →ₐ[k] S⦄ ⦃t : S⦄, (W.prod W').Regular ρ t →
    ∀ (σ : (R ⊗[k] B) ⊗[k] B' →ₐ[k] N) h, (∀ r b b', σ ((r ⊗ₜ b) ⊗ₜ b') = P.left r * P.right (ρ (b ⊗ₜ b'))) →
      W'.clMod ((WindowAlgebraModule.ideal σ (P.right t) h).image a) =
        c • ClassSpace.map P.right (W'.cl (ρ.comp includeRight) t) + ClassSpace.push (X.snd Y) (ClassSpace.cap P (X.fst Y) x ((W.prod W').cl ρ t))) : W.Positive a c x := by
  refine ⟨flat, fun S N _ _ _ _ _ _ _ _ P ρ t h => ?_, cl⟩
  have ⟨r, e⟩ := h.box (regular_pt (.id k k) 1) (.unit k S)
  rw [map_one, mul_one, cl_pt, Neumann.one, one_smul, ClassSpace.box_one, Pairing.unit_left, ClassSpace.map_id, AlgHom.id_apply] at e
  rw [map_one, mul_one, Pairing.unit_left, AlgHom.id_apply] at r
  let σ := (P.rep (.id k R) ρ).comp (Algebra.TensorProduct.rid k k (R ⊗[k] B)).toAlgHom
  have c (z) : Commute (P.right t) (σ z) := commute_rep P h.1 _
  have q := congrArg ClassSpace.chi (cl P r σ c (by simp [σ, ← Algebra.commutes, ← Algebra.smul_def]))
  have p := ClassSpace.pull_cap P (.id X) (X.fst (point k)) x (W.cl ρ t)
  simp only [Maps.id_comp] at p
  rw [e, ← p, ClassSpace.push_snd_pull_fst, cl_pt, clMod_pt] at q
  simp only [map_add, map_smul, ClassSpace.map_one, ClassSpace.chi_one_point, smul_eq_mul, mul_one] at q
  refine .trans (.trans ?_ (WindowAlgebraModule.linearMapRealRank_ideal c (a.map (includeLeft (S := k)))).symm) q
  congr 2; ext; simp [σ]

open scoped GaussianCohomology.Window.Scalars in
theorem against_diagonal [Y.IsSmooth] (P : Pairing k R S N) (x : ClassSpace X R) (y : ClassSpace (X.prod Y) S) :
    ClassSpace.push ((X.prod X).snd Y) (ClassSpace.cap (Pairing.unit k N).symm ((X.prod X).fst Y) (ClassSpace.push ((Map.id X).pair (.id X)) 1)
      (ClassSpace.pull (((X.fst X).comp ((X.prod X).fst Y)).pair ((X.snd X).prodMap (.id Y))) (ClassSpace.box P x y))) = ClassSpace.push (X.snd Y) (ClassSpace.cap P (X.fst Y) x y) := by
  have p (z) := ClassSpace.cap_pull (Pairing.unit k N).symm (.id _) ((X.prod X).fst Y) (ClassSpace.push ((Map.id X).pair (.id X)) 1) z
  simp only [Maps.comp_id] at p
  rw [← p, ClassSpace.pull_fst_push, ClassSpace.pull_one, cap_push_one, ClassSpace.push_push, ClassSpace.pull_pull, ClassSpace.cap_def]
  simp

open scoped GaussianCohomology.Window.Scalars in
variable (W) in
set_option maxHeartbeats 600000 in
theorem exists_universal {E : Type} [Ring E] [Algebra k E] (G : Window X E) : ∃ n > 0, ∃ a : Matrix (Fin (2 * n)) (Fin (2 * n)) (E ⊗[k] B),
    ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (γ : E →ₐ[k] R), G.Regular γ 1 → W.Positive (a.map (Algebra.TensorProduct.map γ (.id k B))) n (G.cl γ 1) := by
  obtain ⟨M, _, diag⟩ := exists_diagonal X
  obtain ⟨n, pos, a, flat, val⟩ := Setting.exists_square (Setting.ordinary_mem (G.prod W) M)
  refine ⟨n, pos, a, fun R _ _ _ _ γ g => ?_⟩
  generalize hφ : Algebra.TensorProduct.map γ (.id k B) = φ
  have eφ (e b) : φ (e ⊗ₜ b) = γ e ⊗ₜ b := hφ ▸ rfl
  refine .of_cl (flat.map fun Λ _ _ V r => Test.regular_prod.2 ⟨?_, ?_⟩) fun Y _ _ B' S N _ _ _ _ _ _ _ _ _ _ P W' ρ t h σ c e => ?_
  · change G.test.Regular (V.comap (φ.comp includeLeft))
    rw [show φ.comp includeLeft = includeLeft.comp γ from AlgHom.ext fun _ => eφ ..]
    exact g.modules V.left
  · change W.test.Regular (V.comap (φ.comp includeRight))
    rw [show φ.comp includeRight = includeRight by ext; simp [eφ]]
    exact r
  · have ⟨r, b⟩ := g.box h P
    rw [map_one, one_mul] at r b
    obtain ⟨τ, eτ⟩ : ∃ τ : (E ⊗[k] B) ⊗[k] B' →ₐ[k] N, ∀ z b, τ (z ⊗ₜ b) = σ (φ z ⊗ₜ b) := ⟨σ.comp (Algebra.TensorProduct.map φ (.id k B')), fun _ _ => rfl⟩
    have ⟨r, q⟩ := r.assoc (σ := τ) fun _ _ _ => by rw [eτ, eφ, e]; rfl
    have v := congrFun val ⟨Y, B', N, W', .ideal τ _ r.1, (Test.regular_prod.1 r.2).1, (Test.regular_prod.1 r.2).2⟩
    refine ((clMod_image_map c r.1 eτ a).trans v).trans (congrArg₂ _ ?_ ?_)
    · rw [Nat.cast_smul_eq_nsmul, ← (regular_prod.1 h).2.cl_map, show P.right.comp (ρ.comp includeRight) = τ.comp includeRight by
        ext; simp [eτ, Algebra.TensorProduct.one_def, eφ, e], cl_def _ (ρ := τ.comp _) fun _ => r.1 _]
      rfl
    · rw [cl_def _ r.1, b] at q
      rw [← against_diagonal, ← diag]
      exact congrArg _ (congrArg _ q)

variable (W) in
theorem exists_positive : ∃ n : ℕ, ∃ ε > (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], Full R → ∀ x : ClassSpace X R, ‖x‖ ≤ ε →
    ∃ a : Matrix (Fin (2 * n)) (Fin (2 * n)) (R ⊗[k] B), W.Positive a n x := by
  obtain ⟨E, _, _, _, G, ε, pos, ex⟩ := exists_complete X
  obtain ⟨n, -, a, h⟩ := W.exists_universal G
  exact ⟨n, ε, pos, fun R _ _ _ _ f x l => let ⟨γ, r, e⟩ := ex R f x l; ⟨_, e ▸ h R γ r⟩⟩

theorem Positive.compress {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a : Matrix ι ι (R ⊗[k] B)} {c : ℝ} {x : ClassSpace X R}
    (H : W.Positive a (Fintype.card ι * c) ((Fintype.card ι : ℝ) • x)) {T} (e : IsConjugateToScalar a T) : W.Positive (.of fun _ _ : Unit => T) c x := by
  have n : (Fintype.card ι : ℝ) ≠ 0 := by simp
  refine ⟨e.flat H.flat, fun S N _ _ _ _ _ _ _ _ P ρ t h => mul_left_cancel₀ n ?_, fun Y _ _ B' S N _ _ _ _ _ _ _ _ _ _ P W' ρ t h σ c q => smul_right_injective _ n ?_⟩
  · rw [← WindowAlgebraModule.linearMapRealRank_ideal (commute_rep P h.1), ← e.linearMapRealRank_mat_eq_card_mul, WindowAlgebraModule.linearMapRealRank_ideal, H.rank P h]
    simp [mul_add, mul_assoc]
  · have ⟨r, r'⟩ := (regular_prod.1 h).imp (regular_map P.right).2 (regular_map P.right).2
    rw [show P.right.comp (ρ.comp includeLeft) = (σ.comp includeLeft).comp includeRight by ext; simp [q]] at r
    rw [show P.right.comp (ρ.comp includeRight) = σ.comp includeRight by ext; simp [Algebra.TensorProduct.one_def, q]] at r'
    dsimp only
    rw [← e.clMod (V := .ideal σ _ c) ((e.flat H.flat).pure.regular_image r.2 r'.2), H.cl P h σ c q]
    simp [mul_smul]

variable (W) in
theorem exists_wild_trial : ∃ ε > (0 : ℝ), ∀ (F R N : Type) [OpField F] [Algebra k F] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring N] [Algebra k N] [Norm N] [Neumann N]
    (P : Pairing k F R N) (x : ClassSpace X R), ‖x‖ ≤ ε → ∃ T, W.Trial T (ClassSpace.map P.right x) := by
  obtain ⟨E, _, _, _, G, ε, pos, ex⟩ := exists_wild_complete X
  obtain ⟨n, p, a, h⟩ := W.exists_universal G
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨ε / (2 * n), by positivity, fun F R N _ _ _ _ _ _ _ _ _ _ P x l => ?_⟩
  obtain ⟨y, hy⟩ := allRanks F (Fintype.card (Fin (2 * n)))⁻¹ ⟨by positivity, Nat.cast_inv_le_one _⟩
  obtain ⟨M, P', Q, same⟩ := P.exists_commutant (nonempty_matrix_map k hy).some
  obtain ⟨γ, r, e⟩ := ex F R M P' (allRanks F) ((2 * n : ℝ) • x) (by rwa [norm_smul, Real.norm_of_nonneg (by positivity), ← le_div_iff₀' (by positivity)])
  let ψ := (includeLeft : N →ₐ[k] N ⊗[k] B).comp Q.left
  obtain ⟨T, c⟩ := exists_isConjugateToScalar (a.map (Algebra.TensorProduct.map (Q.right.comp γ) (.id k B))) (fun i j => ψ (.single i j 1))
    (fun _ j l _ => by rw [← map_mul]; obtain rfl | q := eq_or_ne j l; exacts [by simp, by simp [q]]) (by rw [← map_sum, Matrix.sum_single_one, map_one]) fun _ _ i j => by
      rw [Matrix.map_apply]
      exact (a i j).inductionOn (fun _ _ => (Q.commute ..).tmul (.one_left _)) fun _ _ a b => by rw [map_add]; exact a.add_right b
  refine ⟨T, Positive.compress ?_ c⟩
  convert h N (Q.right.comp γ) (map_one Q.right ▸ (regular_map Q.right).2 r) using 1
  · simp; ring
  · rw [← map_one Q.right, r.cl_map, e]; simp [same]

variable (W) in
theorem exists_trial : ∃ ε > (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (x : ClassSpace X R), ‖x‖ ≤ ε → ∃ T, W.Trial T x :=
  W.exists_wild_trial.imp fun _ => .imp_right fun h R _ _ x l => ClassSpace.map_sites_right x ▸ h R R R (.sites k R) x l

namespace Trial
variable {T : R ⊗[k] B} {x : ClassSpace X R} (H : W.Trial T x) (P : Pairing k R S N)
include H

theorem norm (h : W.Regular ρ t) : ‖P.rep (.id k R) ρ T * P.right t‖ = ‖t‖ / 2 + ClassSpace.chi (ClassSpace.cap P (.id X) x (W.cl ρ t)) := by
  rw [div_eq_inv_mul, ← H.rank P h, mrank_unique, ← (commute_rep P h.1 T).eq]; rfl

theorem apply [Y.IsSmooth] {ρ : B ⊗[k] B' →ₐ[k] S} (h : (W.prod W').Regular ρ t) :
    let v := P.rep (.id k R) (ρ.comp includeLeft) T * P.right t
    W'.Regular (P.right.comp (ρ.comp includeRight)) v ∧ W'.cl (P.right.comp (ρ.comp includeRight)) v =
      (2⁻¹ : ℝ) • ClassSpace.map P.right (W'.cl (ρ.comp includeRight) t) + ClassSpace.push (X.snd Y) (ClassSpace.cap P (X.fst Y) x ((W.prod W').cl ρ t)) := by
  obtain ⟨σ, c, q⟩ : ∃ σ : (R ⊗[k] B) ⊗[k] B' →ₐ[k] N, (∀ z, Commute (P.right t) (σ z)) ∧ ∀ r b b', σ ((r ⊗ₜ b) ⊗ₜ b') = P.left r * P.right (ρ (b ⊗ₜ b')) :=
    ⟨(P.rep (.id k R) ρ).comp (Algebra.TensorProduct.assoc k k k R B B').toAlgHom, fun _ => commute_rep P h.1 _, fun _ _ _ => rfl⟩
  have ⟨r, r'⟩ := (regular_prod.1 h).imp (regular_map P.right).2 (regular_map P.right).2
  dsimp only
  rw [show P.right.comp (ρ.comp includeLeft) = (σ.comp includeLeft).comp includeRight by ext; simp [q]] at r
  rw [show P.right.comp (ρ.comp includeRight) = σ.comp includeRight by ext; simp [Algebra.TensorProduct.one_def, q]] at r' ⊢
  rw [← H.cl P h σ c q, show P.rep (.id k R) (ρ.comp includeLeft) = σ.comp includeLeft from Algebra.TensorProduct.ext' fun _ _ => (q ..).symm]
  exact regular_element c T (H.flat.pure.regular_image r.2 r'.2)

end Trial

end Window
end GaussianCohomology
