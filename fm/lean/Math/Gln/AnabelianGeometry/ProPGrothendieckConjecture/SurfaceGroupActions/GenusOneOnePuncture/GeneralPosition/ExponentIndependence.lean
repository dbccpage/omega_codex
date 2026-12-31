import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.GeneralPosition.PositiveExponents
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Genericity.ContinuousLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix ProPGrothendieck.SurfaceGroupOuterActions.A
section
variable {C A n : Type} [Field C] [CharZero C] [CommRing A] [Algebra C A] [Fintype n] [DecidableEq n] {S : Set ℕ} {a : n → C}
def exponentFunctionsIndependent (S : Set ℕ) (a : n → C) : Prop := (∀ m ∈ S, 1 ≤ m) ∧ c2g 2 a ∧ ∀ x y : n → n → C, (∀ m ∈ S, ∑ i, ∑ j, (x i j + m * y i j) * (a i - a j) ^ m = 0) →
  ∀ i j, i ≠ j → x i j + x j i = 0 ∧ y i j + y j i = 0
theorem map_offDiagonal_products_eq_zero_key (φ : A →ₗ[C] C) (hp : exponentFunctionsIndependent S a) (w u v : Matrix n n A)
    (h : ∀ m ∈ S, φ (fq m (c2d (diagonal fun i => algebraMap C A (a i)) w) (c2d u v)).snd = 0) (i j : n) (ij : i ≠ j) :
    φ ((w i i - w j j) * (u i j * u j i)) = 0 ∧
      φ (u i j * (v - (c2z a w * u - u * c2z a w)) j i + (v - (c2z a w * u - u * c2z a w)) i j * u j i) = 0 := by
  obtain ⟨m1, ha, hp⟩ := hp
  simp only [← c2_gauge _ (c2z a w) _ w, sub_commutator_diagonal_eq_diagonal ha] at h
  generalize v - (c2z a w * u - u * c2z a w) = v at h ⊢
  have e : c2d (diagonal fun i => algebraMap C A (a i)) (diagonal fun i => w i i) = diagonal fun i => (.inl (algebraMap C A (a i)) + .inr (w i i) : DualNumber A) := by
    ext k l <;> by_cases h : k = l <;> simp [h]
  obtain ⟨t1, t2⟩ := hp (fun i j => φ (u i j * v j i + v i j * u j i)) (fun i j => (a i - a j)⁻¹ * φ ((w i i - w j j) * (u i j * u j i)))
    (fun m hm => by
      rw [← h m hm, e, c2_diag]
      simp only [TrivSqZeroExt.snd_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (m1 m hm)
      by_cases ij : i = j
      · simp [ij]
      have hd := sub_ne_zero.2 (ha i j ij).1
      have : (((.inl (algebraMap C A (a i)) + .inr (w i i) : DualNumber A) - (.inl (algebraMap C A (a j)) + .inr (w j j))) ^ (N + 1) * (c2d u v i j * c2d u v j i)).snd =
          (a i - a j) ^ (N + 1) • (u i j * v j i + v i j * u j i) + ((N + 1) * (a i - a j) ^ N) • ((w i i - w j j) * (u i j * u j i)) := by
        simp [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
        ring
      rw [this, map_add φ (_ • _), map_smul, map_smul, smul_eq_mul, smul_eq_mul, pow_succ, Nat.cast_succ]
      field_simp) i j ij
  have hd := sub_ne_zero.2 (ha i j ij).1
  rw [show u j i * v i j + v j i * u i j = u i j * v j i + v i j * u j i by ring, add_self_eq_zero] at t1
  rw [show (w j j - w i i) * (u j i * u i j) = -((w i i - w j j) * (u i j * u j i)) by ring, ← neg_sub (a i), map_neg, inv_neg, neg_mul_neg, add_self_eq_zero] at t2
  exact ⟨by simpa [hd] using t2, t1⟩
def vanishesFirstOrderOnFrames (S : Set ℕ) (D V ξ η : Matrix n n C) : Prop := ∀ s : C, ∀ m ∈ S, (fq m (c2d D ξ + s • c2d V η) (c2d V η)).snd = 0
variable {D V ξ η : Matrix n n C}
omit [CharZero C] in
theorem vanishesFirstOrderOnFrames_sub_commutator_sub_scalar (m1 : ∀ m ∈ S, 1 ≤ m) (h : vanishesFirstOrderOnFrames S D V ξ η) (Z : Matrix n n C) (c c' : C) :
    vanishesFirstOrderOnFrames S D V (ξ - (Z * D - D * Z) - scalar n c) (η - (Z * V - V * Z) - scalar n c') := fun s m hm => by
  rw [← h s m hm, show c2d D ξ + s • c2d V η = c2d (D + s • V) (ξ + s • η) by ext i j <;> simp, ← c2_gauge m Z (D + s • V),
    ← c2_tr m (m1 m hm) (c2d (D + s • V) _) _ (.inr (c + s * c')) (.inr c')]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 2 <;> ext i j <;> by_cases h : i = j <;> simp [h] <;> ring
theorem dual_entry_vanishing_of_independent (hp : exponentFunctionsIndependent S a) (h : vanishesFirstOrderOnFrames S (diagonal a) V 0 η) (W) (hW : W = c2d V η) (i j : n) (ij : i ≠ j) : V i j * η j i + η i j * V j i = 0 ∧
    ((W i i - W j j) * (W i j * W j i)).snd = 0 ∧ (W i j * (0 - (c2z a W * W - W * c2z a W)) j i + (0 - (c2z a W * W - W * c2z a W)) i j * W j i).snd = 0 := by
  have z : c2z a (0 : Matrix n n C) = 0 := by ext; simp [c2z]
  refine ⟨by simpa [z] using (map_offDiagonal_products_eq_zero_key (A := C) .id hp 0 V η (fun m hm => by simpa using h 0 m hm) i j ij).2,
    map_offDiagonal_products_eq_zero_key (TrivSqZeroExt.sndHom C C) hp W W 0 (fun m hm => c2_der _ _ _ _ _ _ fun s => ?_) i j ij⟩
  rw [← h s m hm, TrivSqZeroExt.sndHom_apply, smul_zero, add_zero, hW]
  congr 3
  ext i j <;> by_cases h : i = j <;> simp [h, TrivSqZeroExt.algebraMap_eq_inl]
theorem exists_commutator_add_scalar (hp : exponentFunctionsIndependent S a) (v1 : ∀ i j, V i j ≠ 0) (ht : cocycleClause a V) (h : vanishesFirstOrderOnFrames S (diagonal a) V ξ η) :
    ∃ (Z : Matrix n n C) (c c' : C), ξ = Z * diagonal a - diagonal a * Z + scalar n c ∧ η = Z * V - V * Z + scalar n c' := by
  obtain ⟨c, hc⟩ := c2_const (fun i => ξ i i) fun i j ij => by
    simpa [v1, sub_eq_zero] using (map_offDiagonal_products_eq_zero_key (A := C) .id hp ξ V η (fun m hm => by simpa using h 0 m hm) i j ij).1
  have e : ξ - (c2z a ξ * diagonal a - diagonal a * c2z a ξ) - scalar n c = 0 := by
    rw [sub_eq_zero]
    refine (sub_commutator_diagonal_eq_diagonal hp.2.1 ξ).trans ?_
    simp [hc]
  have k := vanishesFirstOrderOnFrames_sub_commutator_sub_scalar hp.1 h (c2z a ξ) c
  rw [e] at k
  obtain ⟨c', hc'⟩ := c2_const (fun i => (η - (c2z a ξ * V - V * c2z a ξ) - scalar n 0 : Matrix n n C) i i) fun i j ij => by
    obtain ⟨q, p, -⟩ := dual_entry_vanishing_of_independent hp (k 0) _ rfl i j ij
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, dualPairMatrix_fst, dualPairMatrix_snd, q, mul_zero, zero_add] at p
    exact sub_eq_zero.1 ((mul_eq_zero.1 p).resolve_right (mul_ne_zero (v1 i j) (v1 j i)))
  have k := k c'
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = η - (c2z a ξ * V - V * c2z a ξ) - scalar n c' := ⟨_, rfl⟩
  rw [← hζ] at k
  obtain ⟨t, t2⟩ : ∃ t : n → n → C, ∀ i j, ζ i j = t i j * V i j := ⟨fun i j => ζ i j / V i j, fun i j => (div_mul_cancel₀ _ (v1 i j)).symm⟩
  have t1 : ∀ i j, t i j = -t j i := fun i j => by
    have q : V i j * ζ j i + ζ i j * V j i = 0 := by
      by_cases ij : i = j
      · have : ζ j j = 0 := by simpa [hζ, sub_eq_zero] using hc' j
        simp [ij, this]
      exact (dual_entry_vanishing_of_independent hp k _ rfl i j ij).1
    rw [t2, t2] at q
    refine mul_right_cancel₀ (mul_ne_zero (v1 i j) (v1 j i)) ?_
    linear_combination q
  obtain ⟨τ, hτ⟩ := ht t t1 fun i j ij => by
    have p := (dual_entry_vanishing_of_independent hp k _ rfl i j ij).2.2
    rw [zero_sub, neg_sub] at p
    simp only [Matrix.sub_apply, mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, TrivSqZeroExt.snd_sum] at p
    rw [← p]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c2z, t2]
    rw [t1 j i, t1 k j, t1 i k, ← neg_sub (a i) (a k), ← neg_sub (a j) (a k), inv_neg, inv_neg]
    ring
  have z : ζ = diagonal τ * V - V * diagonal τ := by
    ext i j
    simp [t2, hτ]
    ring
  refine ⟨c2z a ξ + diagonal τ, c, c', ?_, ?_⟩
  · rw [add_mul, mul_add, (commute_diagonal τ a).eq, ← sub_eq_zero, ← e]; abel
  · rw [add_mul, mul_add, ← sub_eq_zero, ← sub_eq_zero.2 (hζ.symm.trans z)]; abel
end
theorem le_C4 : C4 := by
  intro p _ n _ _ S hS m2 n3
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have := c1_baire (K := ℂ_[p]) (n := n)
  obtain ⟨a, a0, ha⟩ := exists_pos_int_general_position (C := ℂ_[p]) (n := n)
  obtain ⟨V, v1, v2⟩ := (dense_of_mem_residual (generic_imp_exists_eq_sub_potential _ (fun i j ij => (ha i j ij).1) fun i j k ij ik e => by
    have := (ha i k ik).2 j k (by rw [e, neg_sq])
    rw [Sym2.eq_iff] at this
    grind)).nonempty
  refine ⟨Sum.elim (fun _ => diagonal fun i => (a i : ℂ_[p])) fun _ => V, fun Z h => c1_sc _ V Z (fun i j ij => (ha i j ij).1) v1 (h (.inl 0)) (h (.inr 0)), ⟨.inl 0, ?_⟩, fun l₀ ξ h => ?_⟩
  · rw [Sum.elim_inl, trace_diagonal]
    exact_mod_cast (Finset.sum_pos (fun i _ => a0 i) Finset.univ_nonempty).ne'
  have i := hS.sdiff (Set.finite_le_nat l₀)
  obtain ⟨Z, c, c', e, e'⟩ := exists_commutator_add_scalar (ξ := ξ (.inl 0)) (η := ξ (.inr 0)) ⟨fun m hm => Nat.one_le_of_lt (not_le.1 hm.2), ha, add_swap_eq_zero_of_sum_sub_pow_eq_zero i (fun m hm => m2 m hm.1) ha⟩ v1 v2 fun s m hm => by
    have := h (Sum.elim 1 fun _ => s) (Sum.elim 0 1) m hm.1 (not_le.1 hm.2).le
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, one_smul, zero_smul, zero_add] at this
    exact this
  refine ⟨Z, Sum.elim (fun _ => c) fun _ => c', ?_⟩
  rintro (k | k) <;> obtain rfl := Subsingleton.elim k 0
  exacts [e, e']
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
