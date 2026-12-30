import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.MatrixEquivalence
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.Spread
open Matrix Module Function Gal.Mx
variable {B k a b σ V W : Type} [CommRing B] [IsDomain B] [Field k] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype σ]

theorem pivots_field (N : Matrix a b k) : ∃ (r : ℕ) (P : Matrix (Fin r) a k) (Q : Matrix b (Fin r) k), P * N * Q = 1 ∧ N * Q * P * N = N := by
  obtain ⟨f, rfl⟩ := LinearMap.toMatrix'.surjective N
  obtain ⟨r, ⟨e⟩⟩ : ∃ r, Nonempty (f.range ≃ₗ[k] Fin r → k) := ⟨_, ⟨(finBasis k _).equivFun⟩⟩
  obtain ⟨P, hP⟩ := e.toLinearMap.exists_extend
  obtain ⟨Q, hQ⟩ := projective_lifting_property f.rangeRestrict e.symm.toLinearMap f.surjective_rangeRestrict
  have hP (x : f.range) : P x = e x := LinearMap.congr_fun hP x
  have hQ (x) : f (Q x) = e.symm x := congrArg Subtype.val (LinearMap.congr_fun hQ x)
  refine ⟨r, P.toMatrix', Q.toMatrix', ?_⟩
  simp only [ext_iff_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hQ, hP, one_mulVec]
  exact ⟨e.apply_symm_apply, fun x => by rw [hP ⟨f x, x, rfl⟩, e.symm_apply_apply]⟩

theorem denom (P : Matrix a b (FractionRing B)) : ∃ s ≠ (0 : B), ∃ Q : Matrix a b B, Q.map (algebraMap _ _) = algebraMap B (FractionRing B) s • P := by
  obtain ⟨s, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) fun i : a × b => P i.1 i.2
  choose Q e using h
  exact ⟨s, nonZeroDivisors.ne_zero s.2, .of fun i j => Q (i, j), Matrix.ext fun i j => (e (i, j)).trans (Algebra.smul_def _ _)⟩

theorem map_smul_matrix₃ (f : B →+* k) (s : B) (N : Matrix a b B) : (s • N).map f = f s • N.map f := Matrix.ext fun _ _ => f.map_mul _ _

theorem pivots (N : Matrix a b B) : ∃ s ≠ (0 : B), ∃ (r : ℕ) (P : Matrix (Fin r) a B) (Q : Matrix b (Fin r) B), P * N * Q = s • 1 ∧ N * Q * P * N = s • N := by
  obtain ⟨r, P, Q, h, k⟩ := pivots_field (N.map (algebraMap B (FractionRing B)))
  obtain ⟨s, s0, P, eP⟩ := denom P
  obtain ⟨t, t0, Q, eQ⟩ := denom Q
  refine ⟨s * t, mul_ne_zero s0 t0, r, P, Q, ?_, ?_⟩ <;> apply Matrix.map_injective (IsFractionRing.injective B (FractionRing B)) <;>
    simp only [Matrix.map_mul, map_smul_matrix₃, eP, eQ, Matrix.smul_mul, Matrix.mul_smul, h, k, smul_smul, _root_.map_mul, mul_comm,
      Matrix.map_one _ (algebraMap B (FractionRing B)).map_zero (algebraMap B (FractionRing B)).map_one]

theorem rank_generic (N : Matrix a b B) : ∃ s ≠ 0, ∃ r, ∀ {k : Type} [Field k] (f : B →+* k), f s ≠ 0 → (N.map f).rank = r := by
  obtain ⟨s, s0, r, P, Q, h, l⟩ := pivots N
  refine ⟨s, s0, r, fun {k} _ f n => le_antisymm ?_ ?_⟩
  · have : N.map f = ((f s)⁻¹ • (N * Q).map f) * (P * N).map f := by rw [Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, l, map_smul_matrix₃, inv_smul_smul₀ n]
    rw [this]; exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin r).le)
  · have := (rank_mul_le_left (P.map f * N.map f) ((f s)⁻¹ • Q.map f)).trans (rank_mul_le_right _ _)
    rwa [Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, h, map_smul_matrix₃, inv_smul_smul₀ n, Matrix.map_one _ f.map_zero f.map_one, rank_one, Fintype.card_fin] at this

theorem doubles_iff {M G : Matrix a a k} {s : k} (n : s ≠ 0) (e : M * G * M = s • M) (X) :
    matrixNullity (dbl M X) = 2 * matrixNullity M ↔ (s • 1 - M * G) * X * (s • 1 - G * M) = 0 := by
  refine ⟨fun h => ext_iff_mulVec.2 fun x => ?_, fun h => nullity_dbl_eq_two_mul _ _ fun x y hx hy => ?_⟩
  · have l : lifted M X = M.mulVecLin.ker := Submodule.eq_of_le_of_finrank_eq (fun x h => ((mem_lifted ..).1 h).choose_spec.2)
      (by rw [nullity_dbl_eq_add_finrank, two_mul] at h; exact Nat.add_left_cancel h)
    obtain ⟨y, k, -⟩ := (mem_lifted ..).1 (l.ge (x := (s • 1 - G * M) *ᵥ x) (show M *ᵥ _ = 0 by rw [mulVec_mulVec, mul_sub, ← mul_assoc, e]; simp))
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_neg_of_add_eq_zero_right k, mulVec_neg, mulVec_mulVec, sub_mul, e]; simp
  · have u : (s • 1 - G * M) *ᵥ x = s • x := by rw [sub_mulVec, ← mulVec_mulVec, hx, smul_mulVec]; simp
    have v : y ᵥ* (s • 1 - M * G) = s • y := by rw [vecMul_sub, ← vecMul_vecMul, hy, vecMul_smul]; simp
    have := congrArg (fun Z => y ⬝ᵥ Z *ᵥ x) h
    simp only [← mulVec_mulVec, u] at this
    rw [dotProduct_mulVec, v] at this
    simpa [mulVec_smul, n] using this

theorem doubles_generic (M : Matrix a a B) (X : σ → Matrix a a B) : ∃ s ≠ 0, ∃ (m : ℕ) (N : Matrix (a × a) σ B), ∀ {k : Type} [Field k] (f : B →+* k), f s ≠ 0 →
    matrixNullity (M.map f) = m ∧ ∀ c : σ → k, matrixNullity (dbl (M.map f) (∑ i, c i • (X i).map f)) = 2 * m ↔ N.map f *ᵥ c = 0 := by
  obtain ⟨s, s0, G, e⟩ : ∃ s ≠ (0 : B), ∃ G, M * G * M = s • M :=
    let ⟨s, n, _, P, Q, _, e⟩ := pivots M; ⟨s, n, Q * P, by rw [← Matrix.mul_assoc, e]⟩
  obtain ⟨t, t0, r, h⟩ := rank_generic M
  obtain ⟨Y, eY⟩ : ∃ Y : σ → Matrix a a B, ∀ i, Y i = (s • 1 - M * G) * X i * (s • 1 - G * M) := ⟨_, fun _ => rfl⟩
  refine ⟨s * t, mul_ne_zero s0 t0, Fintype.card a - r, .of fun j i => Y i j.1 j.2, fun {k} _ f n => ?_⟩
  rw [f.map_mul, mul_ne_zero_iff] at n
  rw [← h f n.2, ← nullity_eq_card_sub_rank]
  refine ⟨rfl, fun c => ?_⟩
  have y (i : σ) : (f s • 1 - M.map f * G.map f) * (X i).map f * (f s • 1 - G.map f * M.map f) = (Y i).map f := by
    simp only [eY, Matrix.map_mul, Matrix.map_sub _ f.map_sub, map_smul_matrix₃, Matrix.map_one _ f.map_zero f.map_one]
  rw [doubles_iff (G := G.map f) n.1 (by rw [← Matrix.map_mul, ← Matrix.map_mul, e, map_smul_matrix₃])]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, y]
  simp [← Matrix.ext_iff, funext_iff, Matrix.sum_apply, mulVec, dotProduct, mul_comm]

theorem transverse [AddCommGroup V] [Module k V] (C : (σ → k) →ₗ[k] V) (N : Matrix a σ k) {Φ : V → Prop} (h : ∀ c, Φ (C c) ↔ N *ᵥ c = 0) (n : ℕ) :
    (∃ U ≤ C.range, finrank k U = n ∧ ∀ x ∈ U, Φ x → x = 0) ↔ n ≤ N.rank := by
  constructor
  · rintro ⟨U, l, rfl, z⟩
    obtain ⟨s, e⟩ := projective_lifting_property C.rangeRestrict (Submodule.inclusion l) C.surjective_rangeRestrict
    have e (x : U) : C (s x) = x := congrArg Subtype.val (LinearMap.congr_fun e x)
    exact LinearMap.finrank_le_finrank_of_injective (f := N.mulVecLin.rangeRestrict ∘ₗ s)
      ((injective_iff_map_eq_zero _).2 fun x o => Subtype.ext (z x x.2 (by rw [← e, h]; exact congrArg Subtype.val o)))
  intro l
  obtain ⟨g, li⟩ := exists_linearIndependent_of_le_finrank l
  obtain ⟨s, e⟩ := projective_lifting_property N.mulVecLin.rangeRestrict (Fintype.linearCombination k g) N.mulVecLin.surjective_rangeRestrict
  have z (x : Fin n → k) (o : Φ (C (s x))) : x = 0 :=
    funext (Fintype.linearIndependent_iff.1 li x ((LinearMap.congr_fun e x).symm.trans (Subtype.ext ((h _).1 o))))
  refine ⟨(C ∘ₗ s).range, LinearMap.range_comp_le_range _ _, (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x (o : C (s x) = 0) => z x ?_)).trans
    (finrank_fin_fun k), ?_⟩
  · rw [o, ← C.map_zero, h, mulVec_zero]
  · rintro _ ⟨x, rfl⟩ o; rw [z x o, _root_.map_zero]

end ArtinAllFields.EF.RankInduction₂.Purity₃.Spread
