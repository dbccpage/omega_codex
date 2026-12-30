import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.InvariantTensor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.HomogeneousPart

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset Module
variable {k I n m E W : Type} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup W] [Module k W] [Fintype I] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
theorem finrank_le_finrank_range_add_one [Module.Finite k W] (g : E →ₗ[k] W) (l : E →ₗ[k] k) (h : ∀ v, g v = 0 → l v = 0 → v = 0) : finrank k E ≤ finrank k (LinearMap.range g) + 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := g.rangeRestrict.prod l) ((injective_iff_map_eq_zero _).2 fun v o => h v (congrArg (·.1.1) o) (congrArg (·.2) o))
theorem finrank_mul_le_and_add_le_card (U V : Submodule k (m → k)) : (∀ B : Submodule k (Matrix m m k), (∀ u ∈ U, ∀ v ∈ V, vecMulVec u v ∈ B) → finrank k U * finrank k V ≤ finrank k B) ∧ ((∀ u ∈ U, ∀ v ∈ V, v ⬝ᵥ u = 0) → finrank k U + finrank k V ≤ Fintype.card m) := by
  refine ⟨fun B h => ?_, fun h => ?_⟩
  · have b (U : Submodule k (m → k)) := Fintype.linearIndependent_iff.1 ((finBasis k U).linearIndependent.map' U.subtype U.ker_subtype)
    simpa using LinearIndependent.fintype_card_le_finrank (R := k) (b := fun x : _ × _ => (⟨_, h _ (finBasis k U x.1).2 _ (finBasis k V x.2).2⟩ : B)) (Fintype.linearIndependent_iff.2 fun g z x => b V (fun j => g (x.1, j)) (funext fun s => b U (fun i => (∑ j, g (i, j) • (finBasis k V j).1) s) (funext fun r => by
      simpa [Matrix.sum_apply, Fintype.sum_prod_type, vecMulVec_apply, mul_sum, mul_comm, mul_left_comm, mul_assoc] using congrArg (·.1 r s) z) x.1) x.2)
  rw [← finrank_fintype_fun_eq_card k, ← Subspace.finrank_add_finrank_dualAnnihilator_eq U, ← (dotProductEquiv k m).finrank_map_eq V]
  exact Nat.add_le_add_left (Submodule.finrank_mono (by rintro _ ⟨v, i, rfl⟩; exact (U.mem_dualAnnihilator _).2 fun u j => h u j v i)) _
theorem exists_sq_le_finrank_range_pr_or_ca [CharZero k] {ω : Matrix n n k} {a : Matrix I n k} (w : ωᵀ = -ω) (w' : ω.det ≠ 0) (la : LinearIndependent k a.row) {T : (Fin 4 → n × n) → MvPolynomial I k} (hT : ∀ s, (T s).IsHomogeneous 4) {y : Fin 4 → Bool} (hy : y = ![true, false, true, false])
    (sl : ∀ x, (∀ j, sa ω a (y j) x ≠ 0) → (fun s => (T s).eval x) ∈ WedgePureTensorSpan (fun j => sa ω a (y j) x) fun j => sa ω a (!y j) x) {x z} (o : sa ω a false z ⬝ᵥ sa ω a true x ≠ 0) {S S' : Matrix m (n × n) k} {κ c : k} (k0 : κ ≠ 0)
    (F : IsSubquotientCoordinates (sa ω a true x) (sa ω a false x) (S' * WedgeMatrix₂ (sa ω a false x))ᵀ (κ • (S * WedgeMatrix₂ (sa ω a true x)))) {D} (e : D = c • tn ![S, S', S, S'] *ᵥ fun s => (T s).eval x) (al : IsAlgebraProjector 1 1 D) (l : Fintype.card m ^ 2 < 2 * (Fintype.card I - 2) ^ 2) :
    ∃ f ∈ [pr D, ca D], (Fintype.card I - 2) ^ 2 ≤ finrank k (LinearMap.range f) := by
  have iα : ∀ v, sa ω a true v = 0 → v = 0 := (injective_iff_map_eq_zero _).1 (vecMul_injective_iff.2 la)
  have iβ (v) (h : sa ω a false v = 0) : v = 0 := iα v (eq_zero_of_vecMul_eq_zero w' ((vecMul_vecMul ..).trans h))
  have as := dotProduct_antisymm (α := fun _ : Fin 1 => sa ω a true) (β := fun _ => sa ω a false) (fun _ => dotProduct_eq_zero_of_skew w true) 0
  have tr := fun v o N => triangle_identity (x := x) (y := z) (v := v) (N := N) (S := ![S, S', S, S']) (fun j => dotProduct_eq_zero_of_skew w (y j)) hT sl rfl o
  subst hy
  simp only [Fin.forall_fin_succ, cons_val_zero, cons_val_succ, Bool.not_true, Bool.not_false, IsEmpty.forall_iff, and_true] at tr
  generalize sa ω a true = α, sa ω a false = β at iα iβ as tr o F
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ • (S * WedgeMatrix₂ (α x)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (S' * WedgeMatrix₂ (β x))ᵀ := ⟨_, rfl⟩
  rw [← hQ, ← hP] at F
  obtain ⟨-, f1, f2, e₀, f₀, f3⟩ := F
  have h1 (u) (q : β x ⬝ᵥ u = 0) : P *ᵥ Q *ᵥ u = u - (f₀ ⬝ᵥ u) • α x := by simp [f3, sub_mulVec, vecMulVec_mulVec, q]
  have h2 (u) (q : u ⬝ᵥ α x = 0) : u ᵥ* P ᵥ* Q = u - (u ⬝ᵥ e₀) • β x := by simp [f3, vecMul_sub, vecMul_vecMulVec, q]
  have h3 (u v) (q : u ⬝ᵥ α x = 0) (r : β x ⬝ᵥ v = 0) : u ᵥ* P ⬝ᵥ Q *ᵥ v = u ⬝ᵥ v := by rw [← dotProduct_mulVec, h1 v r, dotProduct_sub, dotProduct_smul, q, smul_zero, sub_zero]
  let V := LinearMap.ker (dotProductBilin k k (β x) ∘ₗ α)
  have v1 (v : V) : β x ⬝ᵥ α v = 0 := v.2
  have v2 (v : V) : β v ⬝ᵥ α x = 0 := by rw [as, v1, neg_zero]
  let p := Q.mulVecLin ∘ₗ α ∘ₗ V.subtype
  let q := P.vecMulLinear ∘ₗ β ∘ₗ V.subtype
  have r0 := (dotProductBilin k k (β x) ∘ₗ α).finrank_range_add_finrank_ker
  have r1 := (LinearMap.range (dotProductBilin k k (β x) ∘ₗ α)).finrank_le
  have r2 := finrank_le_finrank_range_add_one p (dotProductBilin k k f₀ ∘ₗ α ∘ₗ V.subtype) fun v (i : Q *ᵥ α v = 0) (j : f₀ ⬝ᵥ α v = 0) => Subtype.ext (iα _ (by simpa only [i, j, mulVec_zero, zero_smul, sub_zero] using (h1 _ (v1 v)).symm))
  have r3 := finrank_le_finrank_range_add_one q ((dotProductBilin k k).flip e₀ ∘ₗ β ∘ₗ V.subtype) fun v (i : β v ᵥ* P = 0) (j : β v ⬝ᵥ e₀ = 0) => Subtype.ext (iβ _ (by simpa only [i, j, zero_vecMul, zero_smul, sub_zero] using (h2 _ (v2 v)).symm))
  rw [finrank_fintype_fun_eq_card] at r0
  rw [finrank_self] at r1
  have r4 : Fintype.card I - 2 ≤ finrank k (LinearMap.range p) ∧ Fintype.card I - 2 ≤ finrank k (LinearMap.range q) := by change _ + finrank k V = _ at r0; omega
  obtain ⟨u₀, v₀, n⟩ : ∃ u v, q u ⬝ᵥ p v ≠ 0 := by
    by_contra! h
    have := (finrank_mul_le_and_add_le_card (LinearMap.range p) (LinearMap.range q)).2 (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact h ..)
    nlinarith [r4.1, r4.2]
  refine (algebra_or_commutant_large (u₀ := u₀) (v₀ := (q u₀ ⬝ᵥ p v₀)⁻¹ • v₀) al (fun u v => (h3 _ _ (v2 u) (v1 v)).trans ((as ..).trans (congrArg _ (h3 _ _ (v2 v) (v1 u)).symm))) (by rw [map_smul, dotProduct_smul]; exact inv_mul_cancel₀ n) fun v θ h => ?_).imp fun f i =>
    ⟨i.1, (sq _).trans_le ((Nat.mul_le_mul r4.1 r4.2).trans ((finrank_mul_le_and_add_le_card _ _).1 _ (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact i.2 ..)))⟩
  obtain ⟨t, t0, rfl⟩ : ∃ t ≠ (0 : k), θ = t⁻¹ • vecMulVec (Q *ᵥ α v) (β v ᵥ* P) := h.elim (fun h => ⟨1, one_ne_zero, by rw [inv_one, one_smul]; exact h⟩) fun h => ⟨-1, by simp, by rw [inv_neg, inv_one, neg_one_smul]; exact neg_eq_iff_eq_neg.1 h⟩
  obtain ⟨u, u1, u2, u3, u4, rfl⟩ : ∃ u, β x ⬝ᵥ α u = 0 ∧ β u ⬝ᵥ α x = 0 ∧ Q *ᵥ α u = Q *ᵥ α v ∧ β u ᵥ* P = β v ᵥ* P ∧ β u ⬝ᵥ α z = t := by
    have := CharZero.eq_neg_self_iff.1 (as x x)
    exact ⟨v + ((β v ⬝ᵥ α z - t) / β z ⬝ᵥ α x) • x, by simp [v1, this], by simp [v2, this], by simp [mulVec_add, mulVec_smul, f1], by simp [add_vecMul, smul_vecMul, f2], by simp [as x z, o]⟩
  rw [← u3, ← u4, e, mulVec_smul, mulVec_mulVec, kroneckerFamily_mul₂]
  have a1 : α z ⬝ᵥ β x ≠ 0 ∧ α u ⬝ᵥ β x = 0 ∧ α u ⬝ᵥ β z ≠ 0 := by simpa [dotProduct_comm (α _), as x z, u1, as z u] using And.intro o t0
  have b1 (w) : S *ᵥ wg (α x) w = κ⁻¹ • Q *ᵥ w := by rw [hQ, smul_mulVec, inv_smul_smul₀ k0, ← mulVec_mulVec, wm_mulVec_eq_wg]
  have b2 (w) : S' *ᵥ wg (β x) w = w ᵥ* P := by rw [hP, vecMul_transpose, ← mulVec_mulVec, wm_mulVec_eq_wg]
  refine congrArg _ (tr u ⟨⟨o, u2, t0⟩, a1, ⟨o, u2, t0⟩, a1⟩ _ ((and_assoc.symm.trans and_self_iff).2 ⟨fun w r => ?_, fun w r => ?_⟩))
  · simp only [cons_val_zero, ← mulVec_mulVec, b1, mulVec_smul, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, h3 _ _ u2 r, mulVec_add, op_smul_eq_smul]
    module
  simp only [cons_val_zero, cons_val_succ, ← mulVec_mulVec, b2, mulVec_transpose, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, h3 _ _ (dotProduct_comm w _ ▸ r) u1, add_vecMul, smul_vecMul, dotProduct_comm (α u), as z u]
  module
end ProPGrothendieck.MonodromyTensorLemmas.K
