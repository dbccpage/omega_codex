import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open Matrix Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground
namespace Lin
section
variable {G k : Type} [Group G] [Field k]

theorem factor {n : ℕ} (P : Matrix (Fin n) (Fin n) k) (h : P * P = P) :
    ∃ (e : ℕ) (B : Matrix (Fin n) (Fin e) k) (A : Matrix (Fin e) (Fin n) k), B * A = P ∧ A * B = 1 := by
  let f := Matrix.toLin' P
  let b := (Module.finBasis k (LinearMap.range f)).equivFun
  refine ⟨_, LinearMap.toMatrix' ((LinearMap.range f).subtype ∘ₗ b.symm.toLinearMap), LinearMap.toMatrix' (b.toLinearMap ∘ₗ f.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_toLin' P]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨_, y, rfl⟩, rfl⟩ := b.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    congr 1
    refine Subtype.ext ?_
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [mulVec_mulVec, h]

theorem split {d n : ℕ} (r : G →* GL (Fin d) k) (s : G →* GL (Fin n) k) (A : Matrix (Fin d) (Fin n) k) (B : Matrix (Fin n) (Fin d) k) (h : A * B = 1)
    (c : (∀ g, (s g).val * B = B * (r g).val) ∨ ∀ g, A * (s g).val = (r g).val * A) : (∀ g, s g = 1 → r g = 1) ∧
    ∃ (d' : ℕ) (r' : G →* GL (Fin d') k), ∀ g, (s g).val.trace = (r g).val.trace + (r' g).val.trace := by
  have e (g) : (r g).val = A * (s g).val * B := by
    rcases c with c | c
    · rw [Matrix.mul_assoc, c, ← Matrix.mul_assoc, h, Matrix.one_mul]
    · rw [c, Matrix.mul_assoc, h, Matrix.mul_one]
  refine ⟨fun g hg => Units.ext (by rw [e, hg]; simpa using h), ?_⟩
  have hB : (1 - B * A) * B = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one, sub_self]
  have hA : A * (1 - B * A) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one, sub_self]
  obtain ⟨d', B', A', p, q⟩ := factor (1 - B * A) (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, hB, Matrix.zero_mul, Matrix.mul_one, sub_zero])
  have h1 : A' * B = 0 := by
    have : A' * (B' * A' * B) = 0 := by rw [p, hB, Matrix.mul_zero]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, q, Matrix.one_mul] at this
  have h2 : A * B' = 0 := by
    have : A * (B' * A') * B' = 0 := by rw [p, hA, Matrix.zero_mul]
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, q, Matrix.mul_one] at this
  refine ⟨d', MonoidHom.toHomUnits ⟨⟨fun g => A' * (s g).val * B', by simpa using q⟩, fun g g' => ?_⟩, fun g => ?_⟩
  · have z : A' * (s g).val * B * (A * (s g').val * B') = 0 := by
      rcases c with c | c
      · rw [Matrix.mul_assoc A', c, ← Matrix.mul_assoc A', h1, Matrix.zero_mul, Matrix.zero_mul]
      · rw [c, Matrix.mul_assoc _ A, h2, Matrix.mul_zero, Matrix.mul_zero]
    have : A' * (s g).val * B' * (A' * (s g').val * B') = A' * (s g).val * (B' * A') * (s g').val * B' := by simp only [Matrix.mul_assoc]
    change A' * (s (g * g')).val * B' = _
    rw [this, p, map_mul, Units.val_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one] at z ⊢
    rw [z, sub_zero]
  · change _ = _ + (A' * (s g).val * B').trace
    rw [e, trace_mul_cycle, trace_mul_cycle A', ← trace_add, ← Matrix.add_mul, p, add_sub_cancel, Matrix.one_mul]
end

theorem card_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly.roots.card = n := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem eval_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) : (x • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = (A.charpoly.roots.map (x - ·)).prod := by
  rw [← (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic, eval_charpoly, smul_one_eq_diagonal, scalar_apply]

theorem det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) : (1 - x • A).det = eulerFactorPolynomial A.charpoly.roots x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [eulerFactorPolynomial]
  have : 1 - x • A = x • (x⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hx, one_smul]
  rw [this, det_smul, eval_eq, Fintype.card_fin, eulerFactorPolynomial]
  nth_rewrite 1 [← card_roots A]
  rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  field_simp

theorem inv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1) : B.charpoly.roots = A.charpoly.roots.map (·⁻¹) := by
  have dA : (-A).det = (A.charpoly.roots.map (-·)).prod := by simpa using eval_eq A 0
  have ne : (-A).det ≠ 0 := left_ne_zero_of_mul_eq_one (b := (-B).det) (by rw [← det_mul, neg_mul_neg, h, det_one])
  have nz : ∀ z ∈ A.charpoly.roots, z ≠ 0 := by
    rintro z hz rfl
    exact ne (dA.trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨0, hz, neg_zero⟩)))
  have : B.charpoly = ((A.charpoly.roots.map (·⁻¹)).map fun a => X - C a).prod := by
    refine Polynomial.funext fun x => mul_left_cancel₀ ne ?_
    have e : -A * (scalar (Fin n) x - B) = 1 - x • A := by
      rw [scalar_apply, ← smul_one_eq_diagonal, neg_mul, mul_sub, h, Matrix.mul_smul, Matrix.mul_one, neg_sub]
    rw [eval_charpoly, ← det_mul, e, det, dA, eval_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul, eulerFactorPolynomial]
    refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
    have := nz z hz
    simp only [Function.comp, eval_sub, eval_X, eval_C]
    field_simp
    ring
  rw [this, roots_multiset_prod_X_sub_C]
end Lin

theorem s_lin : St_lin where
  sub G k _ _ d n r s := by
    rintro ⟨m, t, B, A, hB, hA, h⟩
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' B) (LinearMap.ker_eq_bot.2 hB)
    obtain ⟨R, hR⟩ := mulVec_surjective_iff_exists_right_inverse.1 hA
    obtain ⟨a, d₁, r₁, e₁⟩ := Lin.split t s (LinearMap.toMatrix' L) B
      (by rw [← LinearMap.toMatrix'_toLin' B, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]) (.inl fun g => (h g).1)
    obtain ⟨b, d₂, r₂, e₂⟩ := Lin.split r t A R hR (.inr fun g => (h g).2)
    exact ⟨fun g hg => b g (a g hg), _, BlockSum.add r₂ r₁, fun g => by rw [e₁, e₂, BlockSum.trace, add_assoc]⟩
  det _ := Lin.det
  inv _ := Lin.inv
end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
