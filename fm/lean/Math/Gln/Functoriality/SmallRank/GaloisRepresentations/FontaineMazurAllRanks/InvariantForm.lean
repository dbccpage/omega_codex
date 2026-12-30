import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur

section lin
variable {K : Type} [Field K] {n : ℕ} {H : Subgroup G} {r r' : Rep n K} {c : G → K}

lemma schur [IsAlgClosed K] (hn : 0 < n) (h : Irr H r) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ g ∈ H, M * (r g).val = (r g).val * M) : ∃ a : K, M = a • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨a, ?_⟩
  have st : ∀ g ∈ H, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' M) a,
      (r g).val *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' M) a := fun g hg v hv => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hM g hg, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases h _ st with h0 | h1
  · exact absurd h0 ha
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have : v ∈ Module.End.eigenspace (Matrix.toLin' M) a := h1 ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at this
    rw [this]
    simp

def Sol (H : Subgroup G) (c : G → K) (r' r : Rep n K) (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ g ∈ H, c g • ((r' g).val * X * (r g).valᵀ) = X

lemma tr_inv (x : GL (Fin n) K) : x.valᵀ * (x⁻¹.val)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

lemma inv_tr (x : GL (Fin n) K) : (x⁻¹.val)ᵀ * x.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

lemma unit_of_sol (hc : ∀ g ∈ H, c g ≠ 0) (h : Irr H r) {X : Matrix (Fin n) (Fin n) K} (h0 : X ≠ 0)
    (S : Sol H c r' r X) : IsUnit X.det := by
  have st : ∀ g ∈ H, ∀ v ∈ LinearMap.range (Matrix.mulVecLin Xᵀ),
      (r g).val *ᵥ v ∈ LinearMap.range (Matrix.mulVecLin Xᵀ) := by
    rintro g hg _ ⟨y, rfl⟩
    have e := congrArg Matrix.transpose (S g hg)
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose] at e
    have e1 : (r g).val * Xᵀ = (c g)⁻¹ • (Xᵀ * ((r' g)⁻¹.val)ᵀ) := by
      conv_rhs => rw [← e]
      rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ (hc g hg), one_smul, Matrix.mul_assoc, Matrix.mul_assoc,
        tr_inv, Matrix.mul_one]
    refine ⟨(c g)⁻¹ • (((r' g)⁻¹.val)ᵀ *ᵥ y), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [e1, Matrix.smul_mulVec]
  rcases h _ st with h1 | h1
  · exfalso
    apply h0
    have : Xᵀ = 0 := Matrix.toLin'.injective (LinearMap.ext fun v => by
      have : Xᵀ *ᵥ v ∈ LinearMap.range (Matrix.mulVecLin Xᵀ) := ⟨v, rfl⟩
      rw [h1] at this
      simpa using this)
    simpa using congrArg Matrix.transpose this
  · have sj : Function.Surjective Xᵀ.mulVec := fun v => by
      have : v ∈ LinearMap.range (Matrix.mulVecLin Xᵀ) := h1 ▸ Submodule.mem_top
      exact this
    have := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 sj)
    rwa [Matrix.det_transpose] at this

lemma sol_uniq [IsAlgClosed K] (hn : 0 < n) (hc : ∀ g ∈ H, c g ≠ 0) (h : Irr H r)
    {X Y : Matrix (Fin n) (Fin n) K} (S : Sol H c r' r X) (S' : Sol H c r' r Y) (u : IsUnit X.det) :
    ∃ a : K, Y = a • X := by
  have xi : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ u
  have ix : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul _ u
  set T := X⁻¹ * Y with hT
  have hY : Y = X * T := by rw [hT, ← Matrix.mul_assoc, xi, Matrix.one_mul]
  have key : ∀ g ∈ H, T * (r g).valᵀ = (r g).valᵀ * T := fun g hg => by
    have e1 : c g • ((r' g).val * X) = X * ((r g)⁻¹.val)ᵀ := by
      conv_rhs => rw [← S g hg]
      rw [smul_mul_assoc, Matrix.mul_assoc ((r' g).val * X), tr_inv, Matrix.mul_one]
    have e2 := S' g hg
    rw [hY, ← Matrix.mul_assoc ((r' g).val), ← smul_mul_assoc, ← smul_mul_assoc, e1, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc] at e2
    have e3 := congrArg (X⁻¹ * ·) e2
    simp only [← Matrix.mul_assoc X⁻¹, ix, Matrix.one_mul] at e3
    have e4 := congrArg ((r g).valᵀ * ·) e3
    simp only [← Matrix.mul_assoc, tr_inv, Matrix.one_mul] at e4
    exact e4
  obtain ⟨a, ha⟩ := schur hn h Tᵀ fun g hg => by
    have := congrArg Matrix.transpose (key g hg)
    simpa [Matrix.transpose_mul] using this.symm
  refine ⟨a, ?_⟩
  have : T = a • 1 := by simpa using congrArg Matrix.transpose ha
  rw [hY, this, Matrix.mul_smul, Matrix.mul_one]

end lin

section frob
variable {K : Type} [Field K] {n p a f : ℕ} [Fact p.Prime] [CharP K p]

lemma pow_fix {x : K} (h : x ^ (p ^ a) = x) (haf : a ∣ f) : x ^ (p ^ f) = x := by
  obtain ⟨k, rfl⟩ := haf
  have : ∀ k : ℕ, x ^ ((p ^ a) ^ k) = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, h]
  rw [pow_mul]; exact this k

lemma fix_mono {M : Matrix (Fin n) (Fin n) K} (h : C.Fix (p ^ a) M) (haf : a ∣ f) : C.Fix (p ^ f) M :=
  fun i j => pow_fix (h i j) haf

lemma det_fix {M : Matrix (Fin n) (Fin n) K} (h : C.Fix (p ^ a) M) : M.det ^ (p ^ a) = M.det := by
  have e := RingHom.map_det (iterateFrobenius K p a) M
  rw [iterateFrobenius_def] at e
  rw [e]
  congr 1
  ext i j
  simp [iterateFrobenius_def, h i j]

def EntrywiseFrobenius (p a : ℕ) [Fact p.Prime] [CharP K p] (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (iterateFrobenius K p a).mapMatrix X

lemma entrywiseFrobenius_apply (X : Matrix (Fin n) (Fin n) K) (i j : Fin n) : EntrywiseFrobenius p a X i j = X i j ^ (p ^ a) := by
  simp [EntrywiseFrobenius, iterateFrobenius_def]

lemma Fm_eq_self_of_fix {X : Matrix (Fin n) (Fin n) K} (h : C.Fix (p ^ a) X) : EntrywiseFrobenius p a X = X := by
  ext i j; rw [entrywiseFrobenius_apply, h]

lemma sol_frob {H : Subgroup G} {c : G → K} {r r' : Rep n K} {X : Matrix (Fin n) (Fin n) K}
    (hc : ∀ g ∈ H, c g ^ (p ^ a) = c g) (hr : ∀ g ∈ H, C.Fix (p ^ a) (r g).val)
    (hr' : ∀ g ∈ H, C.Fix (p ^ a) (r' g).val) (S : Sol H c r' r X) : Sol H c r' r (EntrywiseFrobenius p a X) := fun g hg => by
  have e := congrArg (EntrywiseFrobenius p a) (S g hg)
  have h1 : ∀ A B : Matrix (Fin n) (Fin n) K, EntrywiseFrobenius p a (A * B) = EntrywiseFrobenius p a A * EntrywiseFrobenius p a B := fun A B => map_mul _ A B
  have h2 : ∀ (t : K) (A : Matrix (Fin n) (Fin n) K), EntrywiseFrobenius p a (t • A) = t ^ (p ^ a) • EntrywiseFrobenius p a A := fun t A => by
    ext i j
    simp [entrywiseFrobenius_apply, mul_pow]
  have h3 : EntrywiseFrobenius p a ((r g).val)ᵀ = ((r g).val)ᵀ := by
    ext i j
    rw [entrywiseFrobenius_apply]
    exact hr g hg j i
  rw [h2, h1, h1, h3, Fm_eq_self_of_fix (hr' g hg), hc g hg] at e
  exact e

lemma frob_scale [IsAlgClosed K] (ha : 0 < a) {X : Matrix (Fin n) (Fin n) K} (h0 : X ≠ 0) {b : K}
    (hb : EntrywiseFrobenius p a X = b • X) : ∃ t : K, t ≠ 0 ∧ C.Fix (p ^ a) (t • X) := by
  have b0 : b ≠ 0 := by
    rintro rfl
    apply h0
    ext i j
    have := congrFun (congrFun hb i) j
    rw [entrywiseFrobenius_apply] at this
    simpa [(Fact.out : p.Prime).ne_zero, ha.ne'] using this
  obtain ⟨μ, hμ⟩ := DworkFamily.F.RationalPolarisationFq.exists_root_frobenius_pow_eq (K := K) p a ha (Units.mk0 b b0)
  refine ⟨μ, μ.ne_zero, fun i j => ?_⟩
  have e : X i j ^ (p ^ a) = b * X i j := by
    have := congrFun (congrFun hb i) j
    rw [entrywiseFrobenius_apply] at this
    simpa using this
  have e2 : ((μ : K)) ^ (p ^ a) * b = μ := by
    simpa using congrArg Units.val hμ
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, e]
  rw [← mul_assoc, e2]

lemma root_fix [IsAlgClosed K] {m : ℕ} (hm : 0 < m) (ha : 0 < a) {x : K} (x0 : x ≠ 0) (hx : x ^ (p ^ a) = x)
    (hd : m * (p ^ a - 1) ∣ p ^ f - 1) : ∃ y : K, y ^ (p ^ f) = y ∧ y ^ m = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hm
  have y0 : y ≠ 0 := by
    rintro rfl
    exact x0 (by rw [← hy, zero_pow hm.ne'])
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  have hx1 : x ^ (p ^ a - 1) = 1 := by
    have : x ^ (p ^ a - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel h1, hx, one_mul]
    exact mul_right_cancel₀ x0 this
  have hy1 : y ^ (m * (p ^ a - 1)) = 1 := by rw [pow_mul, hy, hx1]
  obtain ⟨k, hk⟩ := hd
  have hf1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  refine ⟨y, ?_, hy⟩
  calc y ^ (p ^ f) = y ^ (p ^ f - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hf1]
    _ = y := by rw [hk, pow_mul, hy1, one_pow, one_mul]

lemma det_sq [IsAlgClosed K] (hn : Even n) (ha : 0 < a) (haf : a ∣ f) (hd : 2 * (p ^ a - 1) ∣ p ^ f - 1)
    {J : Matrix (Fin n) (Fin n) K} (hJ : C.Fix (p ^ a) J) (u : IsUnit J.det) {ν : K} (ν0 : ν ≠ 0)
    (hν : C.Fix (p ^ f) (ν • J)) : ∃ x : K, x ^ (p ^ f) = x ∧ x ^ 2 = (ν • J).det := by
  have d0 : J.det ≠ 0 := u.ne_zero
  obtain ⟨y, y1, y2⟩ := root_fix (p := p) (a := a) (f := f) (m := 2) (by norm_num) ha d0 (det_fix hJ) hd
  rcases Nat.eq_zero_or_pos n with rfl | hp0
  · exact ⟨1, by simp, by simp⟩
  have : Nonempty (Fin n) := ⟨⟨0, hp0⟩⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, J i j ≠ 0 := by
    by_contra c
    push_neg at c
    exact d0 (by rw [show J = 0 from Matrix.ext c, Matrix.det_zero])
  have hνq : ν ^ (p ^ f) = ν := by
    have e := hν i j
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, pow_fix (hJ i j) haf] at e
    exact mul_right_cancel₀ hij e
  obtain ⟨m, rfl⟩ := hn
  refine ⟨ν ^ m * y, ?_, ?_⟩
  · rw [mul_pow, y1, ← pow_mul, mul_comm m, pow_mul, hνq]
  · rw [Matrix.det_smul, Fintype.card_fin, mul_pow, y2, ← pow_mul, pow_add, mul_two, pow_add]

end frob

end DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
