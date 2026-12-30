import Gln.GaussianModel.Cohomology.Field.Hardness.Flags
noncomputable section
namespace GaussianCohomology.Fields
open Filter MeasureTheory GaussianFoundations GaussianFoundations.Laurent RamanujanBound Matrix Equiv
open scoped BigOperators
variable {N N' R σ α κ : Type} [Ring N] [Ring N'] [OpField R] [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def ask (H : Perm σ → N) (B : Matrix (σ → Bool) (σ → Bool) ℤ →+* N) : N := ∑ π, ∑ b, H π * B (.single (b ∘ π) b 1)

def inner (Q : Nˣ) : N →+* N := MulSemiringAction.toRingHom _ N (ConjAct.toConjAct Q)

theorem inner_apply (Q : Nˣ) (x) : inner Q x = Q * x * ↑Q⁻¹ := rfl
theorem inner_eq {Q : Nˣ} {x y} : inner Q x = y ↔ Q * x = y * Q := Units.mul_inv_eq_iff_eq_mul _
theorem inner_map (φ : N →+* N') (Q x) : inner (Units.map φ.toMonoidHom Q) (φ x) = φ (inner Q x) := by simp [inner_apply]

theorem exists_split (B : Matrix κ κ ℤ →+* N) :
    ∃ χ : N →+* Matrix κ κ N, (∀ x, (∀ m, Commute (B m) x) → χ x = scalar κ x) ∧ ∀ m, χ (B m) = (Int.castRingHom N).mapMatrix m := by
  let S : Matrix κ κ N := .of fun b c => B (.single c b 1)
  have sq : S * S = 1 := by
    ext b c; simp only [S, Matrix.mul_apply, of_apply, ← map_mul, ← map_sum]
    by_cases h : b = c <;> simp [h, sum_single_one, Matrix.one_apply]
  refine ⟨(inner ⟨S, S, sq, sq⟩).comp (scalar κ), fun x h => inner_eq.2 (by ext; simpa [S] using (h _).eq), fun m => inner_eq.2 ?_⟩
  ext b c
  simp only [scalar_apply, mul_diagonal]
  simp only [S, Matrix.mul_apply, of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, ← zsmul_eq_mul, ← map_zsmul, ← map_mul, ← map_sum]
  congr 1; ext i j; simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and, -zsmul_eq_mul]

theorem exists_question (π : α → Perm σ) : ∃ Q : (Matrix (σ → Bool) (σ → Bool) (Matrix α α R))ˣ,
    ↑Q = ask (fun ρ => scalar _ (fibre R π ρ)) (Int.castRingHom _).mapMatrix ∧
    ∀ A, compRingEquiv _ α R (inner Q A) = (compRingEquiv _ α R A).submatrix (question π).symm (question π).symm := by
  let E : (Matrix ((σ → Bool) × α) ((σ → Bool) × α) R)ˣ := ⟨(question π).symm.toPEquiv.toMatrix, (question π).toPEquiv.toMatrix,
    by simp [← PEquiv.toMatrix_trans, ← toPEquiv_trans], by simp [← PEquiv.toMatrix_trans, ← toPEquiv_trans]⟩
  refine ⟨E.map (compRingEquiv _ α R).symm.toMonoidHom, ?_, fun A => ?_⟩
  · ext b c a a'
    simp only [ask, Matrix.sum_apply, scalar_apply, diagonal_mul, fibre, RingHom.mapMatrix_apply, map_single, map_one]
    simp [E, single_apply, ite_and, apply_ite fun A : Matrix α α R => A a a', Matrix.one_apply, ← eq_comp_symm]
    rw [Finset.sum_eq_single (π a) (fun _ _ n => by simp only [n.symm, ite_false, ite_self]) (by simp)]; simp
  · simp only [inner_apply, map_mul]
    change E.1 * compRingEquiv _ α R A * E.2 = _
    simp only [E, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

variable [Norm N] [Norm N']

structure Steady (ν : ℝ → N) (H : Perm σ → N) (δ : ℝ) : Prop extends IsFlag ν where
  parts : CompleteOrthogonalIdempotents H
  norm_le : gap ν (levels H 0) ≤ 1
  question : ∃ (B : _) (Q : Nˣ), (∀ m t π, Commute (DFunLike.coe (F := _ →+* N) B m) (ν t) ∧ Commute (B m) (H π)) ∧
    ↑Q = ask H B ∧ gap ν (fun t => inner Q (ν t)) ≤ δ

variable [Neumann N] [Neumann N'] {δ : ℝ}

theorem Steady.map {ν : ℝ → N} {H : Perm σ → N} (h : Steady ν H δ) (φ : N →+* N') : Steady (fun t => φ (ν t)) (fun π => φ (H π)) δ := by
  obtain ⟨B, Q, c, e, l⟩ := h.question
  refine ⟨h.toIsFlag.map φ, h.parts.map φ, ?_, φ.comp B, Q.map φ.toMonoidHom, fun m t π => ⟨(c m t π).1.map φ, (c m t π).2.map φ⟩,
    by simp [e, ask], by simpa only [inner_map, gap_map]⟩
  convert (gap_map φ ..).trans_le h.norm_le; simp [levels]

theorem parts_fibre {β : Type} [Fintype β] [DecidableEq β] (π : α → β) : CompleteOrthogonalIdempotents (fibre R π) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun a b n => by simp +contextual [fibre, n.symm], by
    ext a b; by_cases a = b <;> simp [fibre, Matrix.sum_apply, Matrix.one_apply, *]⟩

def moved (y : GaussianFoundations.Flag ((lin R).Sub α)) (π : α → Perm σ) : ℝ := normalisedDist (rep (σ → Bool) y) (move (question π) (rep (σ → Bool) y))

variable [Nonempty α] {y : GaussianFoundations.Flag ((lin R).Sub α)} {p : ℝ → Matrix α α R} {π : α → Perm σ}

variable (π) in
theorem Presents.question (h : Presents y p) : ∃ Q : (Matrix (σ → Bool) (σ → Bool) (Matrix α α R))ˣ,
    ↑Q = ask (fun ρ => scalar _ (fibre R π ρ)) (Int.castRingHom _).mapMatrix ∧
    gap (fun t => scalar _ (p t)) (fun t => inner Q (scalar _ (p t))) = moved y π ^ 2 :=
  (exists_question π).imp fun Q ⟨e, c⟩ => ⟨e, (gap_map (compRingEquiv _ α R).toRingHom ..).symm.trans <| by
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, c, moved] using (h.rep.excess (h.rep.move (RamanujanBound.question π))).2⟩

theorem Presents.steady (h : Presents y p) (f : IsFlag p) (l : normalisedDist y 0 ≤ 1) (m : moved y π ^ 2 ≤ δ) :
    Steady (fun t => scalar (σ → Bool) (p t)) (fun ρ => scalar _ (fibre R π ρ)) δ := by
  obtain ⟨Q, e, g⟩ := h.question π
  have c (m x) : Commute ((Int.castRingHom (Matrix α α R)).mapMatrix m) (scalar (σ → Bool) x) := Matrix.ext fun _ _ => by simp [Int.cast_comm]
  refine ⟨f.map _, (parts_fibre π).map _, ?_, _, Q, fun _ _ _ => ⟨c .., c ..⟩, e, g.trans_le m⟩
  convert ((gap_map (scalar (σ → Bool)) ..).trans (h.gap_zero π)).trans_le (pow_le_one₀ (normalisedDist_nonneg ..) l); simp only [levels, map_sum]

theorem Presents.moved_le (h : Presents y p) (s : Steady p (fibre R π) δ) : moved y π ^ 2 ≤ δ := by
  obtain ⟨B, Q, c, e, l⟩ := s.question
  obtain ⟨χ, u, v⟩ := exists_split B
  obtain ⟨Q', e', g⟩ := h.question π
  obtain rfl : Q.map χ.toMonoidHom = Q' := Units.ext <| show χ Q = _ by simp only [e, e', ask, map_sum, map_mul, v, fun ρ => u _ (c · 0 ρ |>.2)]
  rw [← gap_map χ] at l
  simpa only [← inner_map, fun t => u _ (c · t 1 |>.1), g] using l

theorem IsFlag.integrable {p q : ℝ → R} (h : IsFlag p) (k : IsFlag q) : Integrable (excess p q) := by
  obtain ⟨y, -, a⟩ := (h.map (scalar Unit)).exists_presents
  obtain ⟨z, -, b⟩ := (k.map (scalar Unit)).exists_presents
  exact (a.excess b).1.congr (.of_forall fun _ => by simp only [excess, norm_map_step])

omit [Nonempty α] in
theorem norm_diagonal (d : α → R) : ‖diagonal d‖ = 𝔼 a, ‖d a‖ :=
  (congrArg (· / _) (mrank_diagonal d)).trans (Fintype.expect_eq_sum_div_card _).symm

omit [Nonempty α] in
theorem gap_diagonal {p : ℝ → R} {q : α → ℝ → R} (h : IsFlag p) (k : ∀ a, IsFlag (q a)) :
    gap (fun t => scalar α (p t)) (fun t => diagonal (q · t)) = 𝔼 a, gap p (q a) := by
  have e : excess (fun t => scalar α (p t)) (fun t => diagonal (q · t)) = fun u => 𝔼 a, excess p (q a) u := by
    ext u; unfold excess; split
    · simp only [← diagonal_one, scalar_apply, diagonal_sub, diagonal_mul_diagonal, norm_diagonal, Finset.expect_add_distrib]
    · simp
  simp only [Finset.expect_eq_sum_div_card, fun a => gap_eq (h.integrable (k a))] at e ⊢
  rw [gap_eq (e ▸ (integrable_finsetSum _ fun a _ => h.integrable (k a)).div_const _), e, integral_div,
    integral_finsetSum _ fun a _ => h.integrable (k a), ← Finset.mul_sum, mul_div_assoc]

variable {ν : ℝ → R} {H : Perm σ → R}

theorem levels_renumber (f) : levels (fun π => diagonal fun τ => H (π * τ⁻¹)) f = fun t => diagonal fun τ => levels H (fun π => f (π * τ)) t := by
  ext t a b; by_cases e : a = b <;> simp [levels, Matrix.sum_apply, e]
  exact Finset.sum_equiv (.mulRight b⁻¹) (by simp) (by simp)

namespace Steady
variable (h : Steady ν H δ)
include h

theorem renumber : Steady (fun t => scalar (Perm σ) (ν t)) (fun π => diagonal fun τ => H (π * τ⁻¹)) δ := by
  obtain ⟨B, Q, c, e, l⟩ := h.question
  let T (τ : Perm σ) : Matrix (σ → Bool) (σ → Bool) ℤ := ∑ b, .single (b ∘ τ) b 1
  have mul (τ π) : B (T τ) * B (T π) = B (T (π * τ)) := by
    rw [← map_mul, Finset.mul_sum]
    exact congrArg B (Finset.sum_congr rfl fun b _ => by
      rw [Finset.sum_mul, Finset.sum_eq_single (b ∘ π)] <;> simp +contextual [Function.comp_assoc])
  have one : B (T 1) = 1 := by simp [T, sum_single_one]
  let U (τ) : Rˣ := ⟨B (T τ), B (T τ⁻¹), by simp [mul, one], by simp [mul, one]⟩
  have parts : CompleteOrthogonalIdempotents fun π τ => H (π * τ⁻¹) := ⟨⟨fun _ => funext fun _ => h.parts.idem _, fun _ _ n => funext fun _ => h.parts.ortho (by simpa)⟩,
    funext fun τ => by simpa using (Equiv.sum_comp (.mulRight τ⁻¹) H).trans h.parts.complete⟩
  refine ⟨h.toIsFlag.map _, parts.map (diagonalRingHom (Perm σ) R), ?_,
    (scalar _).comp B, (MulEquiv.piUnits.symm (U · * Q)).map (diagonalRingHom _ R).toMonoidHom,
    fun m t π => ⟨(c m t π).1.map (scalar (Perm σ)), (Commute.pi (x := fun _ => B m) fun _ => (c m t _).2).map (diagonalRingHom _ R)⟩, ?_, ?_⟩
  · rw [levels_renumber, gap_diagonal h.toIsFlag fun _ => isFlag_levels h.parts _]; exact Finset.expect_le Finset.univ_nonempty fun _ _ => h.norm_le
  · change diagonal (fun τ => B (T τ) * Q) = _
    simp only [e, ask, ← Finset.mul_sum, ← map_sum]
    change diagonal (fun τ => B (T τ) * ∑ π, H π * B (T π)) = ∑ π, diagonal _ * diagonal fun _ => B (T π)
    ext a b; by_cases e : a = b <;> simp [Matrix.sum_apply, e, Finset.mul_sum, fun m π => (c m 0 π).2.left_comm, mul]
    exact Fintype.sum_equiv (.mulRight b) _ _ (by simp)
  · have e (V : Perm σ → Rˣ) (x : R) : inner ((MulEquiv.piUnits.symm V).map (diagonalRingHom _ R).toMonoidHom) (scalar _ x) = diagonal fun τ => inner (V τ) x :=
      inner_map (diagonalRingHom (Perm σ) R) (MulEquiv.piUnits.symm V) fun _ => x
    simp only [e]
    rw [gap_diagonal h.toIsFlag fun τ => h.toIsFlag.map (inner (U τ * Q))]
    refine Finset.expect_le Finset.univ_nonempty fun τ _ => ?_
    refine le_of_eq_of_le (congrArg₂ gap (funext fun t => ?_) (funext fun t => ?_)) ((gap_map (inner (U τ)) ..).trans_le l)
    exacts [((inner_eq (Q := U τ)).2 (c (T τ) t 1).1).symm, by simp only [inner_apply, _root_.mul_inv_rev, Units.val_mul, mul_assoc]]

theorem width_renumber (f) :
    width (fun t => scalar (Perm σ) (ν t)) (fun π => diagonal fun τ => H (π * τ⁻¹)) f = 𝔼 τ, width ν H fun π => f (π * τ) := by
  have g (f) : gap (fun t => scalar (Perm σ) (ν t)) (levels (fun π => diagonal fun τ => H (π * τ⁻¹)) f) = 𝔼 τ, gap ν (levels H fun π => f (π * τ)) := by
    rw [levels_renumber, gap_diagonal h.toIsFlag fun _ => isFlag_levels h.parts _]
  simp only [width, g, Finset.expect_sub_distrib, ← Finset.expect_div, Finset.expect_add_distrib, norm_diagonal, Finset.expect_mul, ← Finset.expect_sum_comm]
  exact congrArg₂ _ rfl (Finset.expect_congr rfl fun τ _ => Fintype.sum_equiv (.mulRight τ⁻¹) _ _ (by simp))

theorem exists_flag : ∃ y : GaussianFoundations.Flag ((lin R).Sub (Perm σ)), IsBdd y ∧ normalisedDist y 0 ≤ 1 ∧ moved y id ^ 2 ≤ δ ∧
    ∀ f, wid y f = 𝔼 τ, width ν H fun π => f (π * τ) := by
  let U : (Matrix (Perm σ) (Perm σ) R)ˣ := ⟨.of fun π τ => H (π * τ⁻¹), .of fun τ π => H (π * τ⁻¹), by
      ext a b; by_cases e : a = b <;> simp [Matrix.mul_apply, h.parts.mul_eq, e, Matrix.one_apply]; exact ((Equiv.divLeft b).sum_comp H).trans h.parts.complete, by
      ext a b; by_cases e : a = b <;> simp [Matrix.mul_apply, h.parts.mul_eq, e, Matrix.one_apply]; exact (Equiv.sum_comp (.mulRight b⁻¹) H).trans h.parts.complete⟩
  have e : (fun π => inner U (diagonal fun τ => H (π * τ⁻¹))) = fibre R id :=
    funext fun π => inner_eq.2 (by ext; simp [U, fibre, h.parts.mul_eq])
  have s := e ▸ h.renumber.map (inner U)
  obtain ⟨y, b, p⟩ := s.exists_presents
  exact ⟨y, b, le_of_sq_le_sq (by simpa only [p.gap_zero, one_pow] using s.norm_le) zero_le_one, p.moved_le s,
    fun f => (p.width id f).symm.trans (by rw [← e, width_map, h.width_renumber])⟩

end Steady
end GaussianCohomology.Fields
