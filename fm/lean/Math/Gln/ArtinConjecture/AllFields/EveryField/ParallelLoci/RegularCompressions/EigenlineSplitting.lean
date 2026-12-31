import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.Rank
namespace ArtinAllFields.EF.ParallelLoci.RegularCompressions
open CategoryTheory Polynomial IsLocalRing TensorProduct
open ArtinAllFields.OperatorCalculus (tens RankAt Htpy)
open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open RankInduction₂ (Vec)
variable {A R : Type} [CommRing A] [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ} {r : ℕ} {f z : End Y} {a u : A}

theorem mem_triv {F} : F ∈ triv (.id A) Y j ↔ ∃ (α : Y.X j →ₗ[A] Y.X (j - 1)) (β : Y.X (j + 1) →ₗ[A] Y.X j), F = (Y.d _ _).hom ∘ₗ α + β ∘ₗ (Y.d _ _).hom :=
  exists₂_congr fun _ _ => by rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero]

theorem rank_iff {x : A →+* R} [IsLocalHom x] : RankAt x f j r ↔ ∃ (s : Fin r → Y.X j →ₗ[A] A) (t : Fin r → Y.X j), deg j f - ∑ k, (s k).smulRight (t k) ∈ triv x Y j := by
  refine rankAt_iff_triv.trans ⟨fun ⟨h, u, s, t, m⟩ => ?_, fun h => ⟨1, by simp, by rwa [one_smul]⟩⟩
  obtain ⟨c, e⟩ := (IsUnit.of_map x h u).exists_left_inv
  refine ⟨c • s, t, ?_⟩
  convert Submodule.smul_mem _ c m using 1
  ext; simp [smul_sub, Finset.smul_sum, smul_smul, e]

theorem exists_null (h : RankAt (.id A) f j 0) (i) (e : j - 1 = i) :
    ∃ (α : Y.X j →ₗ[A] Y.X i) (β : Y.X (j + 1) →ₗ[A] Y.X j), deg j f = (Y.d _ _).hom ∘ₗ α + β ∘ₗ (Y.d _ _).hom := by
  subst e; obtain ⟨_, _, m⟩ := rank_iff.1 h; exact mem_triv.1 (by simpa using m)

theorem val_null (c : Vec Y j) (h : RankAt (.id A) f j 0) : c.val f = 0 := by
  obtain ⟨α, β, e⟩ := exists_null h _ rfl
  change c.ℓ (deg j f c.v) = 0
  simpa [e, c.cyc] using LinearMap.congr_fun c.cocyc (α c.v)

theorem of_perf (h : Sh.Perf u Y) (hu : IsUnit u) : ∃ r : ℤ →₀ ℕ, ∀ (f : End Y) i, RankAt (.id A) f i (r i) := h.imp fun _ h f i =>
  let ⟨k, h⟩ := h i; ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq ((h.of_smul (hu.pow k)).precomp f) (Category.comp_id _)

variable [IsLocalRing A]

open Matrix in
theorem exists_char (M : Matrix (Fin r) (Fin r) A) (x y : Fin r → A) (h : ∀ i k, M i k - x i * y k ∈ maximalIdeal A) (ua : IsUnit a) (nil : IsNilpotent (M.charpoly.eval a)) :
    ∃ (Q : A[X]) (x y : _), IsUnit (Q.eval a) ∧ aeval M Q = vecMulVec x y := by
  replace h (i k) : residue A (M i k) = residue A (x i) * residue A (y k) := Ideal.Quotient.eq.2 (h i k)
  have ev (Q : A[X]) (a) : residue A (Q.eval a) = (Q.map (residue A)).eval (residue A a) := by rw [Polynomial.eval_map, eval₂_at_apply]
  have ne := (ua.map (residue A)).ne_zero
  have der : residue A (M.charpoly.derivative.eval a) ≠ 0 := by
    have z := (nil.map (residue A)).eq_zero
    rw [ev] at z; rw [ev, ← derivative_map]
    rw [← charpoly_map, show M.map (residue A) = vecMulVec (residue A ∘ x) (residue A ∘ y) from Matrix.ext h, charpoly_vecMulVec] at z ⊢
    obtain _ | r := r
    · simp at z
    rw [Fintype.card_fin, pow_succ', Nat.add_sub_cancel, smul_eq_C_mul, ← sub_mul] at z ⊢
    simp [ne] at z; simp [z, ne]
  obtain ⟨l, ⟨n, ro⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (P := M.charpoly) (x := a) nil ((residue_ne_zero_iff_isUnit _).1 der)
  have al : residue A a = residue A l := sub_eq_zero.1 (n.map (residue A)).eq_zero
  obtain ⟨Q, e⟩ := (dvd_iff_isRoot (a := l) (p := M.charpoly)).2 ro
  have : IsUnit (algebraMap A _ l - M + vecMulVec x y) := by
    rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, show (residue A).mapMatrix (algebraMap A _ l - M + vecMulVec x y) = diagonal fun _ => residue A a by
      ext i k; simp [algebraMap_matrix_apply, vecMulVec_apply, h, diagonal_apply, al, apply_ite (residue A)]]
    simp [ne]
  obtain ⟨N, i⟩ := this.exists_left_inv
  have ch := M.aeval_self_charpoly
  rw [e, map_mul, map_sub, aeval_X, aeval_C] at ch
  refine ⟨Q, N *ᵥ x, y ᵥ* aeval M Q, (residue_ne_zero_iff_isUnit _).1 fun z => der (by simp [e, z, al, -residue_eq_zero_iff]), ?_⟩
  rw [← mul_vecMulVec, ← vecMulVec_mul]
  conv_lhs => rw [← one_mul (aeval M Q), ← i, mul_assoc, add_mul, ← neg_sub, neg_mul, ch, neg_zero, zero_add]

variable (j z a) in
def Root : Prop := IsUnit a ∧ ∀ Q : A[X], RankAt (.id A) (aeval z Q : End Y) j 0 → IsNilpotent (Q.eval a)

open Matrix in
theorem Root.exists_one (ro : Root j z a) (fin : RankAt (.id A) (1 : End Y) j r) (h : RankAt (residue A) z j 1) :
    ∃ Q : A[X], IsUnit (Q.eval a) ∧ RankAt (.id A) (aeval z Q : End Y) j 1 := by
  obtain ⟨s, t, m⟩ := rank_iff.1 fin
  obtain ⟨σ, τ, α, β, k⟩ := rank_iff.1 h
  obtain ⟨F, mF, k⟩ : ∃ F, deg j z - F ∈ triv (.id A) Y j ∧ F - (σ 0).smulRight (τ 0) ∈ maximalIdeal A • (⊤ : Submodule A (Module.End A (Y.X j))) :=
    ⟨deg j z - ((Y.d _ _).hom ∘ₗ α + β ∘ₗ (Y.d _ _).hom), mem_triv.2 ⟨α, β, sub_sub_cancel ..⟩, by rw [ker_residue] at k; exact mem_of k .id (by simp; abel)⟩
  have K := key_aeval (key m mF)
  have hG (y) : ((∑ k, (s k).smulRight (t k)) * F) y = Fintype.linearCombination A t fun k => s k (F y) := by simp [Fintype.linearCombination_apply]
  generalize (∑ k, (s k).smulRight (t k)) * F = G at K hG
  rw [one_mul] at K
  let M : Matrix (Fin r) (Fin r) A := .of fun i k => s i (F (t k))
  have st (y) : G (Fintype.linearCombination A t y) = Fintype.linearCombination A t (M *ᵥ y) := by
    rw [hG]; congr 1; ext i; simp [Fintype.linearCombination_apply, M, mulVec, dotProduct, mul_comm]
  have ev (Q : A[X]) (y) : aeval G Q (Fintype.linearCombination A t y) = Fintype.linearCombination A t (aeval M Q *ᵥ y) := by
    induction Q using Polynomial.induction_on generalizing y with
    | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
    | add _ _ a b => simp [add_mulVec, a, b]
    | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval M), aeval_X, aeval_X, Module.End.mul_apply, st, i, mulVec_mulVec]
  obtain ⟨Q, x, y, un, e⟩ := exists_char M (s · (τ 0)) (fun k => σ 0 (t k)) (fun i l => by simpa [M, mul_comm] using mem_of k (s i ∘ₗ LinearMap.applyₗ (t l)) rfl) ro.1 <| by
    have := ro.2 (M.charpoly * X) (rank_iff.2 ⟨0, 0, by convert K (M.charpoly * X) using 2; ext; simp [hG, ev, aeval_self_charpoly]⟩)
    rwa [eval_mul, eval_X, ro.1.isNilpotent_mul_unit_of_commute_iff (.all ..)] at this
  refine ⟨Q * X, by simpa using un.mul ro.1, rank_iff.2 ⟨fun _ => ∑ k, y k • s k ∘ₗ F, fun _ => Fintype.linearCombination A t x, ?_⟩⟩
  convert K (Q * X) using 2; ext; simp [hG, ev, e, vecMulVec_mulVec, dotProduct, -Finset.op_sum]

theorem Root.exists_cyclic (ro : Root j z a) (pf : Sh.Perf u Y) (hu : IsUnit u) (h : ArtinAllFields.OperatorCalculus.Cuts (residue A) z j) :
    ∃ (Q : A[X]) (v : Y.X j) (ℓ : Y.X j →ₗ[A] A), IsUnit (Q.eval a) ∧ (Y.d j (j + 1)).hom v = 0 ∧ ℓ v = 1 ∧ (∀ i > j, RankAt (.id A) (aeval z Q : End Y) i 0) ∧
      deg j (aeval z Q) - ℓ.smulRight v ∈ triv (.id A) Y j := by
  obtain ⟨r, fin⟩ := of_perf pf hu
  obtain ⟨Q, uQ, one⟩ : ∃ Q : A[X], IsUnit (Q.eval a) ∧ RankAt (.id A) (aeval z Q : End Y) j 1 := by
    obtain ⟨n, h⟩ := h.one
    have : Root j (z ^ n) (a ^ n) := ⟨ro.1.pow n, fun Q => by simpa [aeval_comp] using ro.2 (Q.comp (X ^ n))⟩
    obtain ⟨Q, k⟩ := this.exists_one (fin 1 j) h
    exact ⟨Q.comp (X ^ n), by simpa [aeval_comp] using k⟩
  obtain ⟨P, uP, up⟩ : ∃ P : A[X], IsUnit (P.eval a) ∧ ∀ i > j, RankAt (.id A) (aeval z P : End Y) i 0 := by
    choose! P k un using fun i l => (h.above i l).elim fun _ => exists_poly (fin z i)
    refine ⟨∏ i ∈ r.support with j < i, P i, ?_, fun i l => ?_⟩
    · rw [eval_prod, IsUnit.prod_iff]
      exact fun i m => (residue_ne_zero_iff_isUnit _).1 (un i (Finset.mem_filter.1 m).2 a (ro.1.map _).ne_zero fun _ u => (u.map (residue A)).ne_zero)
    · by_cases e : r i = 0
      exacts [e ▸ fin _ i, ArtinAllFields.OperatorCalculus.RieszCalculus.of_dvd (k i l) (Finset.dvd_prod_of_mem P (by simpa [e] using l))]
  obtain ⟨v, ℓ, cy, m⟩ : ∃ (v : Y.X j) (ℓ : Y.X j →ₗ[A] A), (Y.d j (j + 1)).hom v = 0 ∧ deg j (aeval z (P * Q)) - ℓ.smulRight v ∈ triv (.id A) Y j := by
    obtain ⟨σ, τ, m⟩ := rank_iff.1 one
    obtain ⟨α, β, e⟩ := exists_null (up (j + 1) (by omega)) j (by omega)
    refine ⟨(deg j (aeval z P) - α ∘ₗ (Y.d j (j + 1)).hom) (τ 0), σ 0, by simp [d_deg, e, dd], ?_⟩
    rw [map_mul]
    convert key (f := aeval z P) (F := deg j (aeval z P) - α ∘ₗ (Y.d _ _).hom) (by simpa using comp_d_triv α) m using 2
    ext; simp
  have : IsUnit (ℓ v) := by
    have := (ro.2 (P * Q * (P * Q) - ℓ v • (P * Q)) (rank_iff.2 ⟨0, 0, by
      convert sub_mem (key m m) (Submodule.smul_mem _ (ℓ v) m) using 1
      ext; simp; module⟩)).not_isUnit
    rw [← residue_ne_zero_iff_isUnit] at this uP uQ ⊢
    exact fun z => this (by simp [z, uP, uQ, -residue_eq_zero_iff])
  obtain ⟨c, e⟩ := this.exists_left_inv
  refine ⟨c • (P * Q), v, c • ℓ, by simpa using (IsUnit.of_mul_eq_one _ e).mul (uP.mul uQ), cy, e, fun i l => ArtinAllFields.OperatorCalculus.RieszCalculus.of_dvd (up i l) ⟨c • Q, by simp⟩, ?_⟩
  convert Submodule.smul_mem _ c m using 1
  ext; simp; module

variable {φ : A →+* R} (c : Vec ((tens φ).cx.obj Y) j)

omit [IsLocalRing A] in
theorem cocyc_of {v} {ℓ : Y.X j →ₗ[A] A} (m : deg j f - ℓ.smulRight v ∈ triv (.id A) Y j) (un : IsUnit (c.val ((tens φ).cx.map f))) (y) : φ (ℓ ((Y.d (j - 1) j).hom y)) = 0 := by
  let := φ.toAlgebra
  obtain ⟨v₀, ℓ₀, cy, co, va⟩ := RankInduction₂.ThetaCoefficients.exists_pair c
  obtain ⟨α, β, e⟩ := mem_triv.1 m
  obtain ⟨l, hl⟩ : ∃ l : R ⊗[A] Y.X j →ₗ[R] R, ∀ x, l (1 ⊗ₜ x) = algebraMap A R (ℓ x) := ⟨(Algebra.linearMap A R ∘ₗ ℓ).liftBaseChange R, by simp⟩
  have d : (ℓ.smulRight v).baseChange R = l.smulRight (1 ⊗ₜ v) := by ext; simp [hl]
  have k (x) (h : (Y.d j (j + 1)).hom.baseChange R x = 0) : ℓ₀ ((f.f j).hom.baseChange R x) = l x * ℓ₀ (1 ⊗ₜ v) := by
    rw [show (f.f j).hom = _ from eq_add_of_sub_eq e]; simp [LinearMap.baseChange_comp, d, h, co]
  rw [va f, k _ cy] at un
  have := k _ (RankInduction₂.ThetaCoefficients.dd (j - 1) _ _ (1 ⊗ₜ y))
  rw [← RankInduction₂.ThetaCoefficients.d_comm f, co, LinearMap.baseChange_tmul, hl] at this
  exact (isUnit_of_mul_isUnit_right un).mul_left_eq_zero.1 this.symm

theorem exists_vec [IsLocalRing R] (inj : Function.Injective φ) (nil : ∀ a, residue R (φ a) = 0 → IsNilpotent a) (pf : Sh.Perf u Y) (hu : IsUnit u)
    (h : ArtinAllFields.OperatorCalculus.Cuts (residue A) z j) (ua : IsUnit a) (pw : ∀ Q : A[X], residue R (c.val ((tens φ).cx.map (aeval z Q : End Y))) = residue R (φ (Q.eval a))) :
    ∃ (Q : A[X]) (c' : Vec Y j), IsUnit (Q.eval a) ∧ c'.IsProj (aeval z Q : End Y) := by
  have ro : Root j z a := ⟨ua, fun Q k => nil _ ((pw Q).symm.trans ((congrArg _ (val_null c ((tens φ).rankAt (k.of_ker (by simp) fun _ u => u.map φ)))).trans (map_zero _)))⟩
  obtain ⟨Q, v, ℓ, un, cy, one, up, m⟩ := ro.exists_cyclic pf hu h
  obtain ⟨α, β, e⟩ := mem_triv.1 m
  exact ⟨Q, ⟨v, ℓ, cy, LinearMap.ext fun y => (map_eq_zero_iff φ inj).1 (cocyc_of c m (.of_map (residue R) _ (pw Q ▸ (un.map φ).map _)) y), one⟩, un, up,
    ModuleCat.ofHom α, ModuleCat.ofHom β, ModuleCat.hom_ext ((eq_add_of_sub_eq' e).trans (add_assoc ..).symm)⟩

end ArtinAllFields.EF.ParallelLoci.RegularCompressions
