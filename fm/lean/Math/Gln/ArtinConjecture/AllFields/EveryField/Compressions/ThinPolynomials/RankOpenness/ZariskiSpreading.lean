import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.TriangleLines
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.RankOneProjector
namespace ArtinAllFields.EF.Rat.ThinPolynomials.RankOpenness
open CategoryTheory Polynomial ParallelLoci.RegularCompressions
open ArtinAllFields.OperatorCalculus (tens RankAt Htpy)
open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open RankInduction₂.Purity₃.FlatPurity (of_id)
variable {A R K K₀ : Type} [CommRing A] [CommRing R] [Field K] [Field K₀] {Y : ArtinAllFields.OperatorCalculus.Cx A} {i j : ℤ} {r n : ℕ} {z : End Y} {a u : A} {φ : A →+* K}

theorem rank_at {r} (B : Sh.Betti u Y r) {y : A →+* R} (un : IsUnit (y u)) (f : Y ⟶ Y) (i) : RankAt y f i (r i) :=
  let ⟨k, h⟩ := B i; ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (((of_id h).of_smul (map_pow y u k ▸ un.pow k)).precomp f) (Category.comp_id _)

theorem clear {M : Submonoid A} {f : Y ⟶ Y} (h : RankAt (algebraMap A (Localization M)) f i r) : ∃ c ∈ M, RankAt (.id A) (c • f) i r := by
  obtain ⟨h, un, a, b, s, t, m⟩ := h
  obtain ⟨_, mh, d, rfl⟩ := (IsLocalization.algebraMap_isUnit_iff M).1 un
  obtain ⟨c, mc, e⟩ := Submodule.smul_induction_on (p := fun F => ∃ c ∈ M, c • F = 0) m
    (fun a z F _ => let ⟨c, e⟩ := (IsLocalization.map_eq_zero_iff M _ _).1 z; ⟨c, c.2, by rw [smul_smul, e, zero_smul]⟩)
    fun F G ⟨c, m, e⟩ ⟨c', m', e'⟩ => ⟨c * c', mul_mem m m', by linear_combination (norm := module) c' • e + c • e'⟩
  refine ⟨_, mul_mem mc mh, 1, isUnit_one, (c * d) • a, (c * d) • b, (c * d) • s, t, ?_⟩
  convert Submodule.zero_mem _
  simp only [HomologicalComplex.smul_f_apply, Linear.smul_comp, Linear.comp_smul]
  linear_combination (norm := module) d • e

theorem spread_null (pf : Sh.Perf u Y) (hu : φ u ≠ 0) (ha : φ a ≠ 0) {s : ℤ → Prop} (h : ∀ i, s i → ∃ n : ℕ, RankAt φ (z ^ n : End Y) i 0) :
    ∃ Q : A[X], φ (Q.eval a) ≠ 0 ∧ ∀ {k : Type} [Field k] (y : A →+* k), y (Q.eval a) ≠ 0 → ∀ i, s i → RankAt y (aeval z Q : End Y) i 0 := by
  obtain ⟨r, B⟩ := pf
  have := RingHom.ker_isPrime φ
  have this (i) : ∃ Q : A[X], φ (Q.eval a) ≠ 0 ∧ (s i → RankAt (.id A) (aeval z Q : End Y) i 0) := by
    by_cases m : s i; swap; · exact ⟨1, by simp [m]⟩
    obtain ⟨n, h⟩ := h i m
    let M := (RingHom.ker φ).primeCompl
    obtain ⟨Q, k, un⟩ := exists_poly (rank_at B (IsLocalization.map_units (Localization M) (⟨u, hu⟩ : M)) z i) h
    obtain ⟨c, mc, k⟩ := clear k
    refine ⟨c • Q, ?_, fun _ => by rw [map_smul]; exact k⟩
    rw [eval_smul, smul_eq_mul, map_mul]
    exact mul_ne_zero mc (un a ha fun h => (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (RingHom.ker φ)) (RingHom.ker φ) h).1)
  choose Q ne k using this
  refine ⟨C u * ∏ i ∈ r.support, Q i, by simp [eval_prod, Finset.prod_eq_zero_iff, hu, ne], fun y ne i m => ?_⟩
  by_cases e : r i = 0
  · exact e ▸ rank_at B (Ne.isUnit fun z => ne (by simp [z])) _ i
  · exact ArtinAllFields.OperatorCalculus.RieszCalculus.of_dvd (of_id (k i m)) ((Finset.dvd_prod_of_mem Q (Finsupp.mem_support_iff.2 e)).mul_left _)

open Matrix in
theorem exists_adj (M : Matrix (Fin r) (Fin r) A) (x y : Fin r → A) (h : ∀ i k, φ (M i k) = φ (x i) * φ (y k)) (ne : φ a ≠ 0) (z : φ (M.charpoly.eval a) = 0) :
    ∃ (Q : A[X]) (x y : _) (N : Matrix (Fin r) (Fin r) A), φ (Q.eval a) ≠ 0 ∧ aeval M Q = M.charpoly.eval a • N + vecMulVec x y := by
  have ev (Q : A[X]) (a) : φ (Q.eval a) = (Q.map φ).eval (φ a) := by rw [Polynomial.eval_map, eval₂_at_apply]
  have der : φ (M.charpoly.derivative.eval a) ≠ 0 := by
    rw [ev] at z; rw [ev, ← derivative_map]
    rw [← charpoly_map, show M.map φ = vecMulVec (φ ∘ x) (φ ∘ y) from Matrix.ext h, charpoly_vecMulVec] at z ⊢
    obtain _ | r := r
    · simp at z
    rw [Fintype.card_fin, pow_succ', Nat.add_sub_cancel, smul_eq_C_mul, ← sub_mul] at z ⊢
    simp [ne] at z; simp [z, ne]
  obtain ⟨Q, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := M.charpoly)
  generalize M.charpoly.eval a = c at e
  obtain ⟨B, hB⟩ : ∃ B, B = algebraMap A _ a - M + vecMulVec x y := ⟨_, rfl⟩
  have : φ B.det ≠ 0 := by
    rw [RingHom.map_det, show φ.mapMatrix B = diagonal fun _ => φ a by
      ext i k; simp [hB, algebraMap_matrix_apply, vecMulVec_apply, h, diagonal_apply, apply_ite φ]]
    simp [ne]
  have ch := congrArg (aeval M) e
  simp only [map_mul, map_sub, aeval_X, aeval_C, M.aeval_self_charpoly, zero_sub] at ch
  refine ⟨B.det • Q, B.adjugate *ᵥ x, y ᵥ* aeval M Q, B.adjugate, by simpa [eq_add_of_sub_eq e, this] using der, ?_⟩
  rw [← mul_vecMulVec, ← vecMulVec_mul, map_smul, ← smul_one_mul, ← adjugate_mul, mul_assoc, ← mul_smul_one c, ← mul_add]
  congr 1
  rw [hB, add_mul, ← neg_sub, neg_mul, ← ch, neg_neg, Algebra.algebraMap_eq_smul_one]

open Matrix in
theorem spread_one (pf : Sh.Perf u Y) (hu : φ u ≠ 0) (ha : φ a ≠ 0) {J : Ideal A} (le : J ≤ RingHom.ker φ)
    (ro : ∀ Q : A[X], RankAt (.id A) (aeval z Q : End Y) j 0 → Q.eval a ∈ J) (h : RankAt φ (z ^ n : End Y) j 1) :
    ∃ Q : A[X], φ (Q.eval a) ≠ 0 ∧ ∀ {k : Type} [Field k] (y : A →+* k), J ≤ RingHom.ker y → RankAt y (aeval z Q : End Y) j 1 := by
  obtain ⟨r, l, fin⟩ : ∃ r l : ℕ, RankAt (.id A) (u ^ l • 1 : End Y) j r := let ⟨_, B⟩ := pf; ⟨_, B j⟩
  obtain ⟨s, t, m⟩ := rank_iff.1 fin
  obtain ⟨c, uc, σ, τ, α, β, k⟩ := rankAt_iff_triv.1 h
  obtain ⟨F, mF, k⟩ : ∃ F, deg j (c • z ^ n) - F ∈ triv (.id A) Y j ∧ F - (σ 0).smulRight (τ 0) ∈ RingHom.ker φ • (⊤ : Submodule A (Module.End A (Y.X j))) :=
    ⟨deg j (c • z ^ n) - ((Y.d _ _).hom ∘ₗ α + β ∘ₗ (Y.d _ _).hom), mem_triv.2 ⟨α, β, sub_sub_cancel ..⟩, mem_of k .id (by simp; abel)⟩
  have K := key_aeval (key m mF)
  have hG (y) : ((∑ k, (s k).smulRight (t k)) * F) y = Fintype.linearCombination A t fun k => s k (F y) := by simp [Fintype.linearCombination_apply]
  generalize (∑ k, (s k).smulRight (t k)) * F = G at K hG
  obtain ⟨P, ne, eP⟩ : ∃ P : A[X], φ (P.eval a) ≠ 0 ∧ u ^ l • 1 * c • z ^ n = aeval z P :=
    ⟨u ^ l • 1 * c • X ^ n, by simp [hu, ha, uc.ne_zero], by rw [map_mul, map_smul, map_smul, map_one, aeval_X_pow]⟩
  simp only [eP, ← aeval_comp] at K
  let M : Matrix (Fin r) (Fin r) A := .of fun i k => s i (F (t k))
  have st (y) : G (Fintype.linearCombination A t y) = Fintype.linearCombination A t (M *ᵥ y) := by
    rw [hG]; congr 1; ext i; simp [Fintype.linearCombination_apply, M, mulVec, dotProduct, mul_comm]
  have ev (Q : A[X]) (y) : aeval G Q (Fintype.linearCombination A t y) = Fintype.linearCombination A t (aeval M Q *ᵥ y) := by
    induction Q using Polynomial.induction_on generalizing y with
    | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
    | add _ _ a b => simp [add_mulVec, a, b]
    | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval M), aeval_X, aeval_X, Module.End.mul_apply, st, i, mulVec_mulVec]
  have ro := ro ((M.charpoly * X).comp P) (rank_iff.2 ⟨0, 0, by convert K (M.charpoly * X) using 2; ext; simp [hG, ev, aeval_self_charpoly]⟩)
  rw [eval_comp, eval_mul_X] at ro
  obtain ⟨Q, x, y, N, un, e⟩ := exists_adj M (s · (τ 0)) (fun k => σ 0 (t k))
    (fun i l => by simpa [M, mul_comm, sub_eq_zero] using mem_of k (s i ∘ₗ LinearMap.applyₗ (t l)) rfl) ne (by simpa [ne] using le ro)
  refine ⟨(P.eval a • Q * X).comp P, by simp [un, ne], fun ψ le => ?_⟩
  obtain ⟨α, β, K⟩ := mem_triv.1 (K (P.eval a • Q * X))
  refine rankAt_iff_triv.2 ⟨1, by simp, fun _ => ∑ k, y k • s k ∘ₗ F, fun _ => P.eval a • Fintype.linearCombination A t x, α, β, ?_⟩
  convert Submodule.smul_mem_smul (le ro) (Submodule.mem_top (R := A) (x := Fintype.linearCombination A t ∘ₗ N.mulVecLin ∘ₗ .pi s ∘ₗ F)) using 1
  rw [one_smul, eq_add_of_sub_eq K]
  ext v
  simp [hG, ev, e, vecMulVec_mulVec, dotProduct, add_mulVec, smul_mulVec, -Finset.op_sum, show LinearMap.pi s (F v) = fun k => s k (F v) from rfl]
  module

end ArtinAllFields.EF.Rat.ThinPolynomials.RankOpenness
