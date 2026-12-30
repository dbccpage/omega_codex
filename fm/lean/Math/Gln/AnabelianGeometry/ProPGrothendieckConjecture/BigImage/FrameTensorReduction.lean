import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Finset Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
theorem frame_action_on_two_and_four_tensors {K n m Γ : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ρ d : n → K} {P : Matrix n m K} {Q : Matrix m n K} (F : IsSubquotientCoordinates ρ d P Q) (ρ0 : ρ ≠ 0) (d0 : d ≠ 0) {σ : Γ → RingAut K} {J : Γ → GL n K} {u u' : Γ → K}
    (g1 : ∀ g, PreservesLinesSemilinearly ρ d (σ g) (J g).1 (u g) (u' g)) (g) : ∃ γ : GL m K, (∀ w, d ⬝ᵥ w = 0 → Q *ᵥ (J g).1 *ᵥ (σ g ∘ w) = γ.1 *ᵥ (σ g ∘ (Q *ᵥ w))) ∧ (∀ D, ac ![true, true] (J g) *ᵥ (σ g ∘ (tn ![WedgeMatrix₂ ρ * P, WedgeMatrix₂ ρ * P] *ᵥ D)) = u g ^ 2 • tn ![WedgeMatrix₂ ρ * P, WedgeMatrix₂ ρ * P] *ᵥ tn ![γ.1, γ.1] *ᵥ (σ g ∘ D)) ∧
    ∀ D, u' g ^ 2 • ac ![true, false, true, false] (J g) *ᵥ (σ g ∘ (CoordinatesToTensorSlots ρ d P Q *ᵥ D)) = u g ^ 2 • CoordinatesToTensorSlots ρ d P Q *ᵥ tn ![γ.1, γ⁻¹.1ᵀ, γ.1, γ⁻¹.1ᵀ] *ᵥ (σ g ∘ D) := by
  let τ g : K →+* K := σ g
  have F' g := F.mp (τ g)
  have k1 {a : Type} {σ b u u'} {Y : Matrix a n K} (k : PreservesLinesSemilinearly ρ d σ b u u') (y : Y *ᵥ ρ = 0) : (Y * b) *ᵥ (σ ∘ ρ) = 0 := by rw [← mulVec_mulVec, k.1, mulVec_smul, y, smul_zero]
  have k2 {a : Type} {σ b u u'} {X : Matrix n a K} (k : PreservesLinesSemilinearly ρ d σ b u u') (y : (σ ∘ d) ᵥ* X = 0) : d ᵥ* (b * X) = 0 := by rw [← vecMul_vecMul, k.2, smul_vecMul, y, smul_zero]
  have j1 g : u g • (J g)⁻¹.1 *ᵥ ρ = τ g ∘ ρ := by rw [← mulVec_smul, ← (g1 g).1, mulVec_mulVec, Units.inv_mul, one_mulVec]; rfl
  have j2 g : u' g • (τ g ∘ d) ᵥ* (J g)⁻¹.1 = d := by rw [← smul_vecMul]; erw [← (g1 g).2]; rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  have j3 g : (Q.map (τ g) * (J g)⁻¹.1) *ᵥ ρ = 0 := (smul_eq_zero.1 (by rw [← mulVec_mulVec, ← mulVec_smul, j1, (F' g).2.1])).resolve_left fun z : u g = 0 => ρ0 (funext fun i => by simpa [z] using (congrFun (j1 g) i).symm)
  have j4 g : (τ g ∘ d) ᵥ* ((J g)⁻¹.1 * P) = 0 := (smul_eq_zero.1 (by rw [← vecMul_vecMul, ← smul_vecMul, j2, F.2.2.1])).resolve_left fun z : u' g = 0 => d0 (by simpa [z] using (j2 g).symm)
  have j5 g : Q * (J g).1 * P.map (τ g) * (Q.map (τ g) * ((J g)⁻¹.1 * P)) = 1 := by rw [(F' g).cx (k1 (g1 g) F.2.1) (j4 g), Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P, Units.mul_inv, Matrix.one_mul, F.1]
  let γ g : RingAut K × GL m K := (σ g, ⟨_, _, j5 g, mul_eq_one_comm.1 (j5 g)⟩)
  have wd : d ᵥ* (WedgeMatrix₂ d)ᵀ = 0 := (vecMul_transpose ..).trans wm_mulVec_self
  have a1 : (1 : K) • ((J g).1 ⊗ₖ (J g).1 * (WedgeMatrix₂ ρ * P).map (τ g)) = u g • (WedgeMatrix₂ ρ * P * (γ g).2.1) := by
    rw [one_smul, Matrix.map_mul, wedgeMatrix_map, ← Matrix.mul_assoc, kronecker_mul_wm]
    erw [(g1 g).1]
    rw [wm_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← F.cx wm_mulVec_self (k2 (g1 g) (F' g).2.2.1), ← Matrix.mul_assoc Q]
  have a2 : u' g • ((J g)⁻¹.1ᵀ ⊗ₖ (J g)⁻¹.1ᵀ * (WedgeMatrix₂ d * Qᵀ).map (τ g)) = (1 : K) • (WedgeMatrix₂ d * Qᵀ * (γ g).2⁻¹.1ᵀ) := by
    rw [one_smul, Matrix.map_mul, wedgeMatrix_map, ← Matrix.mul_assoc, kronecker_mul_wm, ← Matrix.smul_mul, ← Matrix.smul_mul, ← wm_smul, mulVec_transpose, j2]
    refine transpose_injective ?_
    simp only [transpose_mul, transpose_transpose, transpose_map]
    rw [← Matrix.mul_assoc, ← F.cx (j3 g) wd, Matrix.mul_assoc (Q.map _) _ P]; rfl
  refine ⟨(γ g).2, fun w z => ?_, fun D => ?_, fun D => ?_⟩
  · have := congrArg (· *ᵥ 1) ((F' g).cx (k1 (g1 g) F.2.1) (X := replicateCol Unit (τ g ∘ w)) (funext fun _ => ((τ g).map_dotProduct ..).symm.trans (z ▸ map_zero _)))
    simp only [← mulVec_mulVec, show replicateCol Unit (τ g ∘ w) *ᵥ 1 = τ g ∘ w from funext fun _ => by simp [mulVec, dotProduct]] at this
    exact this.symm.trans (by rw [mulVec_mulVec, mulVec_mulVec _ (Q * _)]; exact congrArg _ (funext fun i => ((τ g).map_mulVec ..).symm))
  · rw [show u g ^ 2 = ∏ j, ![u g, u g] j by simp [sq], show σ g ∘ _ = _ from map_tn_mulVec (τ g) _ D, mulVec_mulVec, mulVec_mulVec, ← smul_mulVec,
      show ac _ (J g) = tn fun j => (bif ![true, true] j then (J g).1 else (J g)⁻¹.1ᵀ) ⊗ₖ (bif ![true, true] j then (J g).1 else (J g)⁻¹.1ᵀ) from rfl, kroneckerFamily_mul₂, kroneckerFamily_mul₂, prod_smul_tn]
    rw [one_smul] at a1
    exact congrArg (tn · *ᵥ (σ g ∘ D)) (funext fun j => by fin_cases j; exacts [a1, a1])
  rw [show u' g ^ 2 = ∏ j, ![1, u' g, 1, u' g] j by simp [Fin.prod_univ_four, sq], show u g ^ 2 = ∏ j, ![u g, 1, u g, 1] j by simp [Fin.prod_univ_four, sq], CoordinatesToTensorSlots, show σ g ∘ _ = _ from map_tn_mulVec (τ g) _ D, mulVec_mulVec, mulVec_mulVec, ← smul_mulVec, ← smul_mulVec,
    show ac _ (J g) = tn fun j => (bif ![true, false, true, false] j then (J g).1 else (J g)⁻¹.1ᵀ) ⊗ₖ (bif ![true, false, true, false] j then (J g).1 else (J g)⁻¹.1ᵀ) from rfl, kroneckerFamily_mul₂, kroneckerFamily_mul₂, prod_smul_tn, prod_smul_tn]
  exact congrArg (tn · *ᵥ (σ g ∘ D)) (funext fun j => by fin_cases j; exacts [a1, a2, a1, a2])
theorem quartic_tensor_isFixedByTransvections {k I n m : Type} [Field k] [Fintype I] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CharZero k] {ω : Matrix n n k} {a : Matrix I n k} (w : ωᵀ = -ω) (w' : ω.det ≠ 0) (su : Function.Surjective (sa ω a true)) {y : Fin 4 → Bool} (hy : y = ![true, false, true, false])
    {x} (x0 : sa ω a true x ≠ 0) {S S' : Matrix m (n × n) k} {κ : k} (k0 : κ ≠ 0) (F : IsSubquotientCoordinates (sa ω a true x) (sa ω a false x) (S' * WedgeMatrix₂ (sa ω a false x))ᵀ (κ • (S * WedgeMatrix₂ (sa ω a true x)))) : ∃ Ω : Matrix m m k, Ωᵀ = -Ω ∧ Ω.det ≠ 0 ∧
    ∀ T : (Fin 4 → n × n) → MvPolynomial I k, (∀ s, (T s).IsHomogeneous 4) → (∀ x, (∀ j, sa ω a (y j) x ≠ 0) → (fun s => (T s).eval x) ∈ WedgePureTensorSpan (fun j => sa ω a (y j) x) fun j => sa ω a (!y j) x) → ∀ D, (D = tn ![S, S', S, S'] *ᵥ fun s => (T s).eval x) →
      IsFixedByTransvections Ω D ∧ (D = 0 → (fun s => (T s).eval x) = 0) := by
  have ab (v) : sa ω a false v = sa ω a true v ᵥ* ω := (vecMul_vecMul ..).symm
  have as := dotProduct_antisymm (α := fun _ : Fin 1 => sa ω a true) (β := fun _ => sa ω a false) (fun _ => dotProduct_eq_zero_of_skew w true) 0
  have b0 : sa ω a false x ≠ 0 := fun o => x0 (eq_zero_of_vecMul_eq_zero w' (ab x ▸ o))
  obtain ⟨z, o⟩ : ∃ z, sa ω a false z ⬝ᵥ sa ω a true x ≠ 0 := by_contra fun c => b0 (dotProduct_eq_zero_iff.1 (su.forall.2 fun z => by rw [as, not_not.1 (not_exists.1 c z), neg_zero]))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ • (S * WedgeMatrix₂ (sa ω a true x)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (S' * WedgeMatrix₂ (sa ω a false x))ᵀ := ⟨_, rfl⟩
  rw [← hQ, ← hP] at F
  obtain ⟨f0, f1, f2, e₀, f₀, f3⟩ := F
  suffices h : (Pᵀ * ω * P).det ≠ 0 ∧ ∀ t ∈ WedgePureTensorSpan (fun j => sa ω a (y j) x) fun j => sa ω a (!y j) x, (∀ v (N : Fin 4 → Matrix m (n × n) k), (∀ j, sa ω a (!y j) z ⬝ᵥ sa ω a (y j) x ≠ 0 ∧ sa ω a (!y j) v ⬝ᵥ sa ω a (y j) x = 0 ∧ sa ω a (!y j) v ⬝ᵥ sa ω a (y j) z ≠ 0) →
      (∀ j w, sa ω a (!y j) x ⬝ᵥ w = 0 → N j *ᵥ wg (sa ω a (y j) x) w = ![S, S', S, S'] j *ᵥ wg (sa ω a (y j) x) (w + (sa ω a (!y j) v ⬝ᵥ w / sa ω a (!y j) v ⬝ᵥ sa ω a (y j) z) • sa ω a (y j) v)) → tn N *ᵥ t = tn ![S, S', S, S'] *ᵥ t) → IsFixedByTransvections (Pᵀ * ω * P) (tn ![S, S', S, S'] *ᵥ t) ∧ (tn ![S, S', S, S'] *ᵥ t = 0 → t = 0) from
    ⟨_, by simp [w, Matrix.mul_assoc], h.1, fun T hT sl D e => e ▸ h.2 _ (sl x fun j => by cases y j; exacts [b0, x0]) fun v N o => triangle_identity (fun j => dotProduct_eq_zero_of_skew w (y j)) hT sl rfl o⟩
  have cg := fun t (m : t ∈ WedgePureTensorSpan (fun j => sa ω a (y j) x) fun j => sa ω a (!y j) x) => tn_mulVec_eq_prod_smul_tn_mulVec m (M := fun j => ![WedgeMatrix₂ (sa ω a true x) * P, WedgeMatrix₂ (sa ω a false x) * Qᵀ, WedgeMatrix₂ (sa ω a true x) * P, WedgeMatrix₂ (sa ω a false x) * Qᵀ] j * ![S, S', S, S'] j) (N := fun _ => 1) ![κ⁻¹, 1, κ⁻¹, 1]
  generalize (WedgePureTensorSpan (fun j => sa ω a (y j) x) fun j => sa ω a (!y j) x) = U at cg ⊢
  subst hy
  simp only [Fin.forall_fin_succ, cons_val_zero, cons_val_succ, Bool.not_true, Bool.not_false, IsEmpty.forall_iff, and_true] at cg ⊢
  generalize sa ω a true = α, sa ω a false = β at *
  have h1 (u) (q : β x ⬝ᵥ u = 0) : P *ᵥ Q *ᵥ u = u - (f₀ ⬝ᵥ u) • α x := by simp [f3, sub_mulVec, vecMulVec_mulVec, q]
  have h2 (u) (q : u ⬝ᵥ α x = 0) : u ᵥ* P ᵥ* Q = u - (u ⬝ᵥ e₀) • β x := by simp [f3, vecMul_sub, vecMul_vecMulVec, q]
  have h3 (u v) (q : u ⬝ᵥ α x = 0) (r : β x ⬝ᵥ v = 0) : u ᵥ* P ⬝ᵥ Q *ᵥ v = u ⬝ᵥ v := by rw [← dotProduct_mulVec, h1 v r, dotProduct_sub, dotProduct_smul, q, smul_zero, sub_zero]
  have b1 (w) : S *ᵥ wg (α x) w = κ⁻¹ • Q *ᵥ w := by rw [hQ, smul_mulVec, inv_smul_smul₀ k0, ← mulVec_mulVec, wm_mulVec_eq_wg]
  have b2 (w) : S' *ᵥ wg (β x) w = w ᵥ* P := by rw [hP, vecMul_transpose, ← mulVec_mulVec, wm_mulVec_eq_wg]
  have pv (v) : ∃ u, α u = P *ᵥ v ∧ β x ⬝ᵥ α u = 0 ∧ β u ⬝ᵥ α x = 0 ∧ Q *ᵥ α u = v ∧ β u ᵥ* P = v ᵥ* (Pᵀ * ω * P) := (su (P *ᵥ v)).imp fun u e => have q : β x ⬝ᵥ α u = 0 := by rw [e, dotProduct_mulVec, f2, zero_dotProduct]
    ⟨e, q, by rw [as, q, neg_zero], by rw [e, mulVec_mulVec, f0, one_mulVec], by rw [ab, e, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose]⟩
  refine ⟨fun c => ?_, fun t m tr => ⟨fun v₀ θ h => ?_, fun e => ?_⟩⟩
  · obtain ⟨v, v0, c⟩ := exists_vecMul_eq_zero_iff.2 c
    obtain ⟨u, -, -, u2, rfl, u4⟩ := pv v
    have := h2 _ u2
    rw [u4, c, zero_vecMul, ab x, ← smul_vecMul, eq_comm, sub_eq_zero, ab, ← sub_eq_zero, ← sub_vecMul] at this
    exact v0 (by rw [sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero w' this), mulVec_smul, f1, smul_zero])
  swap
  · have := cg t m ((and_assoc.symm.trans and_self_iff).2 ⟨fun w r => by simp only [← mulVec_mulVec, b1, mulVec_smul, h1 w r, mulVec_sub, wm_mulVec_self, one_mulVec, smul_zero, sub_zero, wm_mulVec_eq_wg _ w], fun w r => by
      simp only [← mulVec_mulVec, b2, mulVec_transpose, h2 w (dotProduct_comm w _ ▸ r), mulVec_sub, mulVec_smul, wm_mulVec_self, one_mulVec, smul_zero, sub_zero, wm_mulVec_eq_wg _ w, one_smul]⟩)
    rw [← kroneckerFamily_mul₂, ← mulVec_mulVec, e, mulVec_zero, kroneckerFamily_one₂, one_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by simp [Fin.prod_univ_four, k0])
  obtain ⟨v, -, v1, v2, rfl, v4⟩ := pv v₀
  rw [← v4] at h
  obtain ⟨τ, t0, rfl⟩ : ∃ t ≠ (0 : k), θ = t⁻¹ • vecMulVec (Q *ᵥ α v) (β v ᵥ* P) := h.elim (fun h => ⟨1, one_ne_zero, by rw [inv_one, one_smul]; exact h⟩) fun h => ⟨-1, by simp, by rw [inv_neg, inv_one, neg_one_smul]; exact neg_eq_iff_eq_neg.1 h⟩
  obtain ⟨u, u1, u2, u3, u4, rfl⟩ : ∃ u, β x ⬝ᵥ α u = 0 ∧ β u ⬝ᵥ α x = 0 ∧ Q *ᵥ α u = Q *ᵥ α v ∧ β u ᵥ* P = β v ᵥ* P ∧ β u ⬝ᵥ α z = τ := by
    have := CharZero.eq_neg_self_iff.1 (as x x)
    exact ⟨v + ((β v ⬝ᵥ α z - τ) / β z ⬝ᵥ α x) • x, by simp [v1, this], by simp [v2, this], by simp [mulVec_add, mulVec_smul, f1], by simp [add_vecMul, smul_vecMul, f2], by simp [as x z, o]⟩
  rw [← u3, ← u4, mulVec_mulVec, kroneckerFamily_mul₂]
  have a1 : α z ⬝ᵥ β x ≠ 0 ∧ α u ⬝ᵥ β x = 0 ∧ α u ⬝ᵥ β z ≠ 0 := by simpa [dotProduct_comm (α _), as x z, u1, as z u] using And.intro o t0
  refine (tr u _ ⟨⟨o, u2, t0⟩, a1, ⟨o, u2, t0⟩, a1⟩ ((and_assoc.symm.trans and_self_iff).2 ⟨fun w r => ?_, fun w r => ?_⟩))
  · simp only [cons_val_zero, ← mulVec_mulVec, b1, mulVec_smul, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, h3 _ _ u2 r, mulVec_add, op_smul_eq_smul]
    module
  simp only [cons_val_zero, cons_val_succ, ← mulVec_mulVec, b2, mulVec_transpose, vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, h3 _ _ (dotProduct_comm w _ ▸ r) u1, add_vecMul, smul_vecMul, dotProduct_comm (α u), as z u]
  module
theorem exists_subring_extending_specialization {A K L k : Type} [CommRing A] [Field K] [Field L] [Field k] {ψ : A →+* L} (i : Function.Injective ψ) (ε : A →+* k) (χ : K →+* L) : ∃ (O : Subring K) (e : O →+* k), ∀ x a b, ε b ≠ 0 → χ x * ψ b = ψ a → ∃ h : x ∈ O, e ⟨x, h⟩ = ε a / ε b := by
  let O : Subring K := ⟨⟨⟨⟨{x | ∃ a b, ε b ≠ 0 ∧ χ x * ψ b = ψ a}, fun ⟨a, b, u, v⟩ ⟨a', b', u', v'⟩ => ⟨a * a', b * b', by simp [*], by simp only [map_mul, ← v, ← v']; ring⟩⟩, 1, 1, by simp⟩,
    fun ⟨a, b, u, v⟩ ⟨a', b', u', v'⟩ => ⟨a * b' + b * a', b * b', by simp [*], by simp only [map_mul, map_add, ← v, ← v']; ring⟩, 0, 1, by simp⟩, fun ⟨a, b, u, v⟩ => ⟨-a, b, u, by simp [v]⟩⟩
  choose a b u v using fun x : O => x.2
  have q : ∀ (x : O) a' b', ε b' ≠ 0 → χ x * ψ b' = ψ a' → ε (a x) / ε (b x) = ε a' / ε b' := fun x a' b' u' v' => by
    rw [div_eq_div_iff (u x) u', ← map_mul, ← map_mul]; exact congrArg ε (i (by simp only [map_mul, ← v, ← v']; ring))
  exact ⟨O, .mk' ⟨⟨fun x => ε (a x) / ε (b x), (q 1 1 1 (by simp) (by simp)).trans (by simp)⟩, fun x y => (q _ (a x * a y) (b x * b y) (by simp [u]) (by simp only [Subring.coe_mul, map_mul, ← v]; ring)).trans (by simp only [map_mul, div_mul_div_comm])⟩
    fun x y => (q _ (a x * b y + b x * a y) (b x * b y) (by simp [u]) (by simp only [Subring.coe_add, map_mul, map_add, ← v]; ring)).trans (by simp only [map_mul, map_add]; exact (div_add_div _ _ (u x) (u y)).symm), fun x a b u v => ⟨⟨a, b, u, v⟩, q _ a b u v⟩⟩
end ProPGrothendieck.BigImage₂
