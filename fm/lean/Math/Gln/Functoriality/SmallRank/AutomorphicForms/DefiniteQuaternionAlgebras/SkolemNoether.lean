import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
open scoped NumberField Quaternion Classical TensorProduct Topology
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ finitePlaceEmbeddingGL Cusp Hecke reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UAlg
variable {F : Type} [Field F] [NumberField F] (Q : Quat F)

theorem φInj (w : RP F) : Function.Injective (Q.φ w) := (Q.φ w).injective

theorem notReal (w : RP F) (d : Q.D) (h : d ∉ (algebraMap F Q.D).range) :
    ¬ ((Q.φ w d).imI = 0 ∧ (Q.φ w d).imJ = 0 ∧ (Q.φ w d).imK = 0) := by
  rintro ⟨h1, h2, h3⟩
  apply h
  apply central Q
  intro x
  apply φInj Q w
  have e : Q.φ w d = (((Q.φ w d).re : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [h1, h2, h3]
  rw [map_mul, map_mul, e]
  exact (Quaternion.coe_commutes _ _).symm

theorem quaternion_reducedCharpoly_eq_zero_realPlace (w : RP F) (d : Q.D) : Q.φ w d * Q.φ w d - ((reE w (Q.trd d) : ℝ) : ℍ[ℝ]) * Q.φ w d +
    ((reE w (Q.reducedNorm₂ d) : ℝ) : ℍ[ℝ]) = 0 := by
  have := congrArg (Q.φ w) (quad Q d)
  simpa [Algebra.smul_def, Q.φ_alg] using this

theorem comps (h : ℍ[ℝ]) (t n : ℝ) (e : h * h - (t : ℍ[ℝ]) * h + (n : ℍ[ℝ]) = 0)
    (hn : ¬ (h.imI = 0 ∧ h.imJ = 0 ∧ h.imK = 0)) : t = 2 * h.re ∧ n = Quaternion.normSq h := by
  have e0 := congrArg (fun q : ℍ[ℝ] => q.re) e
  have e1 := congrArg (fun q : ℍ[ℝ] => q.imI) e
  have e2 := congrArg (fun q : ℍ[ℝ] => q.imJ) e
  have e3 := congrArg (fun q : ℍ[ℝ] => q.imK) e
  simp at e0 e1 e2 e3
  have ht : t = 2 * h.re := by
    by_contra hc
    have hc' : 2 * h.re - t ≠ 0 := fun x => hc (by linarith)
    apply hn
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.1 (show (2 * h.re - t) * h.imI = 0 by linear_combination e1)).resolve_left hc'
    · exact (mul_eq_zero.1 (show (2 * h.re - t) * h.imJ = 0 by linear_combination e2)).resolve_left hc'
    · exact (mul_eq_zero.1 (show (2 * h.re - t) * h.imK = 0 by linear_combination e3)).resolve_left hc'
  refine ⟨ht, ?_⟩
  rw [Quaternion.normSq_def']
  subst ht
  linear_combination e0

theorem φData (w : RP F) (d : Q.D) :
    reE w (Q.reducedNorm₂ d) = Quaternion.normSq (Q.φ w d) ∧ reE w (Q.trd d) = 2 * (Q.φ w d).re := by
  by_cases h : d ∈ (algebraMap F Q.D).range
  · obtain ⟨a, rfl⟩ := h
    rw [reducedNorm_algebraMap, reducedTrace_algebraMap, Q.φ_alg, map_pow, map_mul, map_ofNat]
    simp [Quaternion.normSq_def']
  · have := comps (Q.φ w d) _ _ (quaternion_reducedCharpoly_eq_zero_realPlace Q w d) (notReal Q w d h)
    exact ⟨this.2, this.1⟩

theorem disc (w : RP F) (d : Q.D) (h : d ∉ (algebraMap F Q.D).range) :
    reE w (Q.trd d ^ 2 - 4 * Q.reducedNorm₂ d) < 0 := by
  obtain ⟨h1, h2⟩ := φData Q w d
  have hn := notReal Q w d h
  simp only [map_sub, map_pow, map_mul, map_ofNat, h1, h2, Quaternion.normSq_def']
  set q := Q.φ w d
  have hp : 0 < q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    by_contra hc
    apply hn
    refine ⟨?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_ <;>
      nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  nlinarith

def bar (y : Q.D) : Q.D := algebraMap F _ (Q.trd y) - y

theorem mulBar (x : Q.D) : x * bar Q x = algebraMap F _ (Q.reducedNorm₂ x) := by
  have h := quad Q x
  have e : x * bar Q x = algebraMap F _ (Q.reducedNorm₂ x) - (x * x - Q.trd x • x + algebraMap F _ (Q.reducedNorm₂ x)) := by
    rw [bar, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]; abel
  rw [e, h, sub_zero]

theorem barAdd (x y : Q.D) : bar Q (x + y) = bar Q x + bar Q y := by
  simp only [bar, reducedTrace_add, map_add]; abel

theorem barSmul (c : F) (y : Q.D) : bar Q (c • y) = c • bar Q y := by
  simp only [bar, reducedTrace_smul, map_mul, smul_sub]
  rw [Algebra.smul_def c (algebraMap F _ _)]

def B : Q.D →ₗ[F] Q.D →ₗ[F] F := LinearMap.mk₂ F (fun x y => Q.trd (x * bar Q y))
  (fun a b c => by rw [add_mul, reducedTrace_add])
  (fun c a b => by rw [smul_mul_assoc, reducedTrace_smul, smul_eq_mul])
  (fun a b c => by rw [barAdd, mul_add, reducedTrace_add])
  (fun c a b => by rw [barSmul, mul_smul_comm, reducedTrace_smul, smul_eq_mul])

theorem BApply (x y : Q.D) : B Q x y = Q.trd (x * bar Q y) := rfl

theorem gramDet (b : Module.Basis (Fin 4) F Q.D) :
    (Matrix.of fun i j => B Q (b i) (b j)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hG⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  have h1 : ∀ j, B Q (∑ i, v i • b i) (b j) = 0 := fun j => by
    have := congrFun hG j
    simpa [Matrix.vecMul, dotProduct, map_sum, LinearMap.sum_apply] using this
  have h2' : ∀ u : Fin 4 → F, B Q (∑ i, v i • b i) (∑ i, u i • b i) = 0 := fun u => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h1, smul_zero]
  have h2 := h2' v
  rw [BApply, mulBar, reducedTrace_algebraMap] at h2
  have h3 : ∑ i, v i • b i = 0 := by
    by_contra hx
    exact reducedNorm_ne_zero Q _ hx (by simpa using h2)
  funext i
  exact Fintype.linearIndependent_iff.1 b.linearIndependent v h3 i

theorem exBasisR (b : Module.Basis (Fin 4) F Q.D) (w : RP F) :
    ∃ b' : Module.Basis (Fin 4) ℝ ℍ[ℝ], ∀ i, b' i = Q.φ w (b i) := by
  have li : LinearIndependent ℝ (fun i => Q.φ w (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hd : ((Matrix.of fun i j => B Q (b i) (b j)).map (reE w)).det ≠ 0 := by
      have := RingHom.map_det (reE w) (Matrix.of fun i j => B Q (b i) (b j))
      rw [RingHom.mapMatrix_apply] at this
      rw [← this]
      exact fun e => gramDet Q b ((map_eq_zero _).1 e)
    have hz : c ᵥ* ((Matrix.of fun i j => B Q (b i) (b j)).map (reE w)) = 0 := by
      funext j
      let L : ℍ[ℝ] →ₗ[ℝ] ℝ :=
        { toFun := fun q => (q * Q.φ w (bar Q (b j))).re
          map_add' := fun x y => by simp [add_mul]
          map_smul' := fun r x => by simp }
      have h1 : ∀ i, reE w (B Q (b i) (b j)) = 2 * L (Q.φ w (b i)) := fun i => by
        rw [BApply, (φData Q w _).2, map_mul]; rfl
      have h2 := congrArg L hc
      rw [map_sum, map_zero] at h2
      simp only [map_smul, smul_eq_mul] at h2
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, h1, Pi.zero_apply]
      calc ∑ i, c i * (2 * L (Q.φ w (b i))) = 2 * ∑ i, c i * L (Q.φ w (b i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h2, mul_zero]
    intro i
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hd hz) i
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [Quaternion.finrank_eq_four]), fun i => ?_⟩
  simp

theorem dSq (d : Q.D) : d * d = Q.trd d • d - Q.reducedNorm₂ d • (1 : Q.D) := by
  have h := quad Q d
  rw [Algebra.algebraMap_eq_smul_one] at h
  have e : d * d = (d * d - Q.trd d • d + Q.reducedNorm₂ d • (1 : Q.D)) + (Q.trd d • d - Q.reducedNorm₂ d • (1 : Q.D)) := by abel
  rw [e, h, zero_add]

theorem kMul (d : Q.D) (a b a' b' : F) : ∃ p q : F,
    (a • (1 : Q.D) + b • d) * (a' • (1 : Q.D) + b' • d) = p • (1 : Q.D) + q • d := by
  refine ⟨a * a' - b * b' * Q.reducedNorm₂ d, a * b' + b * a' + b * b' * Q.trd d, ?_⟩
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, dSq]
  module

theorem kInv (d : Q.D) (a b : F) (h : a • (1 : Q.D) + b • d ≠ 0) :
    ∃ p q : F, (a • (1 : Q.D) + b • d)⁻¹ = p • (1 : Q.D) + q • d := by
  set k := a • (1 : Q.D) + b • d with hk
  have hn := reducedNorm_ne_zero Q k h
  refine ⟨(Q.reducedNorm₂ k)⁻¹ * (Q.trd k - a), -(Q.reducedNorm₂ k)⁻¹ * b, ?_⟩
  have e : k * ((Q.reducedNorm₂ k)⁻¹ • bar Q k) = 1 := by
    rw [mul_smul_comm, mulBar, Algebra.smul_def, ← map_mul] 
    simp [hn]
  have e2 : (Q.reducedNorm₂ k)⁻¹ • bar Q k = ((Q.reducedNorm₂ k)⁻¹ * (Q.trd k - a)) • (1 : Q.D) + (-(Q.reducedNorm₂ k)⁻¹ * b) • d := by
    rw [bar, Algebra.algebraMap_eq_smul_one]
    conv_lhs => rw [hk]
    generalize Q.trd k = t
    module
  rw [← e2]
  exact (eq_inv_of_mul_eq_one_right e).symm

theorem indep2 (d : Q.D) (h : d ∉ (algebraMap F Q.D).range) (a b : F) (e : a • (1 : Q.D) + b • d = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply h
    refine ⟨-a / b, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    have e1 : d = b⁻¹ • (a • (1 : Q.D) + b • d) - (b⁻¹ * a) • (1 : Q.D) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]; abel
    rw [e, smul_zero, zero_sub] at e1
    rw [e1, ← neg_smul]
    congr 1
    field_simp
  subst hb
  simpa using e

theorem exists_eq_of_commute_noncentral (d : Q.D) (h : d ∉ (algebraMap F Q.D).range) (x : Q.D) (hx : Commute x d) :
    ∃ a b : F, x = algebraMap F _ a + b • d := by
  have := fd Q
  by_contra hn
  have hn' : ∀ p q : F, x ≠ p • (1 : Q.D) + q • d := fun p q e =>
    hn ⟨p, q, by rw [e, Algebra.algebraMap_eq_smul_one]⟩
  have li : LinearIndependent F ![(1 : Q.D), d, x, d * x] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    simp only [Matrix.cons_val] at hc
    have e : (c 0 • (1 : Q.D) + c 1 • d) + (c 2 • (1 : Q.D) + c 3 • d) * x = 0 := by
      rw [← hc, add_mul]; simp only [smul_mul_assoc, one_mul]; abel
    have hk : c 2 • (1 : Q.D) + c 3 • d = 0 := by
      by_contra hk
      obtain ⟨p, q, hpq⟩ := kInv Q d _ _ hk
      have e1 : x = (-(1 : F) • ((c 2 • (1 : Q.D) + c 3 • d)⁻¹)) * (c 0 • (1 : Q.D) + c 1 • d) := by
        have e2 : (c 2 • (1 : Q.D) + c 3 • d) * x = -(c 0 • (1 : Q.D) + c 1 • d) := eq_neg_of_add_eq_zero_right e
        rw [neg_smul, one_smul, neg_mul, ← mul_neg, ← e2, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
      rw [hpq, smul_add, smul_smul, smul_smul] at e1
      obtain ⟨p', q', e3⟩ := kMul Q d (-1 * p) (-1 * q) (c 0) (c 1)
      exact hn' p' q' (e1.trans e3)
    obtain ⟨c2, c3⟩ := indep2 Q d h _ _ hk
    rw [hk, zero_mul, add_zero] at e
    obtain ⟨c0, c1⟩ := indep2 Q d h _ _ e
    intro i
    fin_cases i <;> simp [c0, c1, c2, c3]
  have hs := li.span_eq_top_of_card_eq_finrank' (by simp [Q.dim])
  apply h
  apply central Q
  intro y
  have hy : y ∈ Submodule.span F (Set.range ![(1 : Q.D), d, x, d * x]) := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    have hxd : x * d = d * x := hx
    fin_cases i
    · simp
    · simp
    · simpa using hxd
    · simp [mul_assoc, hxd]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul c a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem sn (d : Q.D) (h : d ∉ (algebraMap F Q.D).range) (d' : Q.D) (ht : Q.trd d' = Q.trd d)
    (hn : Q.reducedNorm₂ d' = Q.reducedNorm₂ d) : ∃ x : Q.Dˣ, d' = x * d * x⁻¹.val := by
  set t := Q.trd d with htd
  set n := Q.reducedNorm₂ d with hnd
  have h1 : d * d = t • d - n • (1 : Q.D) := dSq Q d
  have h2 : d' * d' = t • d' - n • (1 : Q.D) := by rw [dSq Q d', ht, hn]
  have key : ∀ y : Q.D, d' * (y * d - (t • (1 : Q.D) - d') * y) = (y * d - (t • (1 : Q.D) - d') * y) * d := by
    intro y
    have e1 : d' * (y * d - (t • (1 : Q.D) - d') * y) = d' * (y * d) - t • (d' * y) + (d' * d') * y := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]; abel
    have e2 : (y * d - (t • (1 : Q.D) - d') * y) * d = y * (d * d) - t • (y * d) + d' * (y * d) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]; abel
    rw [e1, e2, h1, h2]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  by_cases h0 : ∀ y : Q.D, y * d - (t • (1 : Q.D) - d') * y = 0
  · exfalso
    have e1 : d = t • (1 : Q.D) - d' := by simpa [sub_eq_zero] using h0 1
    apply h
    apply central Q
    intro y
    have := h0 y
    rw [← e1] at this
    exact sub_eq_zero.1 this
  · obtain ⟨y, hy⟩ := not_forall.1 h0
    refine ⟨Units.mk0 _ hy, ?_⟩
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← key y, mul_assoc, mul_inv_cancel₀ hy, mul_one]

end QuaternionJacquetLanglands.UAlg

namespace QuaternionJacquetLanglands

theorem alg : Alg := by
  intro F _ _ _ Q
  refine ⟨UAlg.fd Q, fun d => ⟨UAlg.trι Q d, UAlg.detι Q d, UAlg.quad Q d, UAlg.adjι Q d,
    fun w => UAlg.φData Q w d, fun h w => UAlg.disc Q w d h, fun v => UAlg.evZero Q v d⟩,
    fun a b => ⟨UAlg.reducedNorm_mul Q a b, UAlg.reducedTrace_add Q a b⟩, fun a => ⟨UAlg.reducedTrace_algebraMap Q a, UAlg.reducedNorm_algebraMap Q a⟩,
    fun b => ⟨UAlg.exBasis Q b, UAlg.exBasisR Q b⟩, fun d h => ⟨fun x => ⟨UAlg.exists_eq_of_commute_noncentral Q d h x, ?_⟩, UAlg.sn Q d h⟩⟩
  rintro ⟨a, b, rfl⟩
  exact (show Commute _ _ from Algebra.commutes a d).add_left ((Commute.refl d).smul_left b)

end QuaternionJacquetLanglands
