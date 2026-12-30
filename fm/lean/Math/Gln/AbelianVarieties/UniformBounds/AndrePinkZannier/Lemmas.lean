import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.SymplecticSummand
open SiegelZilberPink Matrix Sum
open AbelianUniformBounds.P.MarkedBlockSum
variable {ι κ μ R S L : Type} [CommRing R] [CommRing S] (e : ι ⊕ κ ≃ μ)

theorem ap (A : Matrix ι ι R) (B : Matrix κ κ R) (a b : ι ⊕ κ) : bl e e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  rw [bl, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
theorem shape (f : L → R → S) (sep : ∀ a b, (∀ l, f l a = f l b) → a = b) (f0 : ∀ l, f l 0 = 0) {X : Matrix μ μ R} {B : Matrix κ κ R}
    (h : ∀ l, ∃ A, X.map (f l) = bl e e A (B.map (f l))) : X = bl e e (X.submatrix (e ∘ inl) (e ∘ inl)) B := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  refine sep _ _ fun l => ?_
  obtain ⟨A, q⟩ := h l
  have k : f l (X (e a) (e b)) = fromBlocks A 0 0 (B.map (f l)) a b := (congrFun (congrFun q (e a)) (e b)).trans (ap e _ _ a b)
  rw [ap]
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, k.trans (f0 l).symm, k.trans (f0 l).symm, k]
theorem sub (A A' : Matrix ι ι R) (B B' : Matrix κ κ R) : bl e e A B - bl e e A' B' = bl e e (A - A') (B - B') := by
  rw [sub_eq_add_neg, neg_blockSum, blockSum_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
theorem br [Fintype ι] [Fintype κ] [Fintype μ] (A B : Matrix ι ι R) (C : Matrix κ κ R) :
    bl e e A C * bl e e B 0 - bl e e B 0 * bl e e A C = bl e e (A * B - B * A) 0 := by
  rw [blockSum_mul, blockSum_mul, sub, Matrix.mul_zero, Matrix.zero_mul, sub_self]

theorem read {g h G : ℕ} (ε : Fin g ⊕ Fin h ≃ Fin G) {x : Pt G} {s : Pt h} (hx : x ∈ siegel G) (hs : s ∈ siegel h) {Z : Mat g ℝ}
    (q : cx x = bl (ee ε) (ee ε) Z (cx s)) : ∃ y ∈ siegel g, bl ε ε y s = x := by
  have inj : Function.Injective (ε ∘ inl) := ε.injective.comp inl_injective
  have ux := hx.2.det_pos.ne'.isUnit
  have us := hs.2.det_pos.ne'.isUnit
  rw [← fromBlocks_toBlocks Z, cx, cx, blockSum_fromBlocks, fromBlocks_inj] at q
  obtain ⟨q1, -, q3, -⟩ := q
  have p := hx.2.inv.submatrix inj
  rw [q3, show (bl ε ε Z.toBlocks₂₁ (s.map Complex.im)⁻¹).submatrix (ε ∘ inl) (ε ∘ inl) = Z.toBlocks₂₁ from
    Matrix.ext fun i j => ap ε _ _ (inl i) (inl j)] at p
  have i : x.map Complex.im = bl ε ε Z.toBlocks₂₁⁻¹ (s.map Complex.im) := by
    rw [← nonsing_inv_nonsing_inv _ ux, q3]
    exact inv_eq_right_inv (by rw [blockSum_mul, mul_nonsing_inv _ p.det_pos.ne'.isUnit, nonsing_inv_mul _ us, blockSum_one])
  have r : x.map Complex.re = bl ε ε (Z.toBlocks₁₁ * Z.toBlocks₂₁⁻¹) (s.map Complex.re) :=
    (nonsing_inv_mul_cancel_right _ _ ux).symm.trans (by rw [q1, i, blockSum_mul, nonsing_inv_mul_cancel_right _ _ us])
  exact ⟨_, ⟨hx.1.submatrix _, hx.2.submatrix inj⟩, (shape ε (fun l : Bool => cond l Complex.re Complex.im) (fun a b u => Complex.ext (u true) (u false))
    (Bool.forall_bool.2 ⟨rfl, rfl⟩) (Bool.forall_bool.2 ⟨⟨_, i⟩, _, r⟩)).symm⟩
end AndrePinkZannierTheory.P.SymplecticSummand

namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix SymplecticSummand
open AbelianUniformBounds.P.MarkedBlockSum
open SiegelEffective.U.FibrePowerBlockStatement (mem_realSpan_iff_map_mem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem fullSymplecticSummand_holds₂ (l1 : SiegelZilberPink.L1) (l4 : SiegelZilberPink.L4) : AndrePinkZannierTheory.FullSymplecticSummand := by
  intro g h
  obtain ⟨-, ⟨𝔰, s1, s2⟩, nr, -⟩ := l4 g
  obtain ⟨𝔩, hl⟩ : ∃ 𝔩 : Lie (g + h), ∀ X, X ∈ 𝔩 ↔ ∃ A ∈ 𝔰, X = bl (ee finSumFinEquiv) (ee finSumFinEquiv) A 0 :=
    ⟨{ carrier := {X | ∃ A ∈ 𝔰, X = bl (ee finSumFinEquiv) (ee finSumFinEquiv) A 0}
       add_mem' := fun ⟨A, a, p⟩ ⟨B, b, q⟩ => ⟨A + B, add_mem a b, by rw [p, q, blockSum_add, add_zero]⟩
       zero_mem' := ⟨0, zero_mem _, (blockSum_zero₂ _ _).symm⟩
       smul_mem' := fun c _ ⟨A, a, p⟩ => ⟨c • A, 𝔰.smul_mem c a, by rw [p, smul_blockSum, smul_zero]⟩
       lie_mem' := fun ⟨A, a, p⟩ ⟨B, b, q⟩ => ⟨⁅A, B⁆, 𝔰.lie_mem a b, by rw [p, q]; exact br _ A B 0⟩ }, fun _ => Iff.rfl⟩
  have u1 : ∀ Y ∈ rs 𝔰, bl (ee finSumFinEquiv) (ee finSumFinEquiv) Y 0 ∈ rs 𝔩 := fun Y y => (mem_realSpan_iff_map_mem _ _).2 fun l =>
    (hl _).2 ⟨_, (mem_realSpan_iff_map_mem _ _).1 y l, by rw [blockSum_map _ _ _ _ (map_zero l), Matrix.map_zero _ (map_zero l)]⟩
  have u2 : ∀ X ∈ rs 𝔩, ∃ Y, X = bl (ee finSumFinEquiv) (ee finSumFinEquiv) Y 0 := fun X x => ⟨_, shape _ (fun l : ℝ →ₗ[ℚ] ℚ => l)
    (fun a b u => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => (map_sub l a b).trans (sub_eq_zero.2 (u l)))) (fun l => map_zero l) fun l =>
      ((hl _).1 ((mem_realSpan_iff_map_mem _ _).1 x l)).imp fun _ p => p.2.trans (congrArg _ (Matrix.map_zero _ (map_zero l)).symm)⟩
  have c : ∀ τ ∈ siegel g, cx τ ∈ rs 𝔰 := fun τ t => (s2 _).2 ((l1 g).1 τ t).2.1
  refine ⟨𝔩, fun τ t s u => ⟨⟨sg _ t u, fun X x => ?_, fun X x => ?_⟩, Set.ext fun x => ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩⟩
  · obtain ⟨A, a, rfl⟩ := (hl X).1 x
    have a' : Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 := (s1 A).1 a
    rw [IsSymplecticLie, blockSum_transpose, J_eq_blockSum finSumFinEquiv, blockSum_mul, blockSum_mul, blockSum_add, a', transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, blockSum_zero₂]
  · obtain ⟨A, a, rfl⟩ := (hl X).1 x
    rw [blk, cxb _ t u, toR, blockSum_map _ _ _ _ Rat.cast_zero, Matrix.map_zero _ Rat.cast_zero, br]
    exact u1 _ ((nr 𝔰 _).1 ((mem_realSpan_iff_map_mem _ _).2 fun l => 𝔰.le_normalizer ((mem_realSpan_iff_map_mem _ _).1 (c τ t) l)) A a)
  · obtain ⟨Y, y⟩ := u2 _ b
    rw [blk, cxb _ t u, sub_eq_iff_eq_add, blockSum_add, zero_add] at y
    exact SymplecticSummand.read _ a u y
  · rintro ⟨y, v, rfl⟩
    refine ⟨sg _ v u, ?_⟩
    change cx (bl _ _ y s) - cx (bl _ _ τ s) ∈ _
    rw [cxb _ v u, cxb _ t u, SymplecticSummand.sub, sub_self]
    exact u1 _ (sub_mem (c y v) (c τ t))

end AndrePinkZannierTheory.P
