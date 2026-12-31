import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.HomogeneousEigenvectors

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {R S F I J : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] [Fintype I] {h : ℕ}
theorem sq_mv (f : F) (T : Matrix J I R) (v : I → R) : f ∘ (T *ᵥ v) = T.map f *ᵥ (f ∘ v) := funext fun a => by simp [mulVec, dotProduct]
theorem sq_mu (f : F) (ξ z : Fin h ⊕ Fin h → R) : f (mu ξ z) = mu (f ∘ ξ) (f ∘ z) := by simp [mu]
theorem mu_sub_smul_self (ξ z : Fin h ⊕ Fin h → R) (c : R) : mu ξ (z - c • ξ) = mu ξ z := by
  simp only [mu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem mu_mulVec_eq_zero_of_columns {ξ : Fin h ⊕ Fin h → R} {p : Matrix (Fin h ⊕ Fin h) I R} (H : ∀ b, mu ξ (p · b) = 0) (y : I → R) : mu ξ (p *ᵥ y) = 0 := by
  rw [mu_eq_dotProduct, dotProduct_mulVec, show mv ξ ᵥ* p = 0 from funext fun b => (mu_eq_dotProduct ξ (p · b)).symm.trans (H b), zero_dotProduct]
end
theorem sq_hp {k I : Type} [Field k] [Fintype I] [DecidableEq k] (μ : I → k) (m : k) (T : Matrix I I k⟦X⟧) (H : ∀ a b i, coeff i (T a b) ≠ 0 → μ a = μ b + 1 + i) (y : I → k⟦X⟧) (e : T *ᵥ y = 0) :
    T *ᵥ (fun b => mk fun i : ℕ => if μ b = m + i then coeff i (y b) else 0) = 0 := funext fun a => PowerSeries.ext fun t => by
  have key := congrArg (coeff t) (congrFun e a)
  simp only [mulVec, dotProduct, map_sum, coeff_mul, coeff_mk, Pi.zero_apply, map_zero] at key ⊢
  have c : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal t, (t : k) = x.1 + x.2 := fun x hx => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]; push_cast; rfl
  by_cases o : μ a = m + 1 + t
  · rw [← key]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x hx => ?_
    by_cases g : coeff x.1 (T a b) = 0
    · simp [g]
    · rw [if_pos (by linear_combination o - H a b _ g + c x hx)]
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x hx => ?_
    by_cases g : coeff x.1 (T a b) = 0
    · simp [g]
    · rw [if_neg fun q => o (by linear_combination H a b _ g + q - c x hx), mul_zero]
variable {k : Type} [Field k] {h r : ℕ} {Q : GeneratorValueData k h} {n : ℕ} {μ : Fin r → k} {p : Matrix (Fin h ⊕ Fin h) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {q : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)}
def sqe (k : Type) [Field k] : PolynomialPowerSeries k⟦X⟧ →+* k := (constantCoeff (R := k)).comp (e0 k⟦X⟧)
theorem sq_c0 : (cf 0 0 0 : PolynomialPowerSeries k⟦X⟧ → k) = sqe k := funext fun f => by simp [cf, sqe, e0, Polynomial.coeff_zero_eq_eval_zero]
theorem coeff_eval_origin_eq_coeff (i : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : coeff i (e0 _ f) = cf i 0 0 f := by simp [cf, e0, Polynomial.coeff_zero_eq_eval_zero]
theorem sq_x0 : e0 k⟦X⟧ X = 0 ∧ sqe k X = 0 := by simp [sqe, e0]
variable {S : Type} [CommRing S] (f : PolynomialPowerSeries k⟦X⟧ →+* S)
theorem sq_k (ok : Q.IsCocycleOperatorPair 0 n) (g0 : cf 0 0 0 ∘ Q.ξ ≠ 0) (gq : Q.IsGradedCohomologyBasis 0 n μ p q B) {z : Fin h ⊕ Fin h → S} (o : mu (f ∘ Q.ξ) z = 0) : ∃ g : S, z = p.map f *ᵥ (q.map f *ᵥ z) + g • (f ∘ Q.ξ) := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 g0
  let N : Submodule S (Fin h ⊕ Fin h → S) := ⟨⟨⟨{z | ∃ g : S, z = p.map f *ᵥ (q.map f *ᵥ z) + g • (f ∘ Q.ξ)}, fun {x y} ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', by rw [mulVec_add, mulVec_add, add_smul, add_add_add_comm, ← a, ← b]⟩⟩, 0, by simp⟩,
    fun t x ⟨g, a⟩ => ⟨t * g, by rw [mulVec_smul, mulVec_smul, mul_smul, ← smul_add, ← a]⟩⟩
  exact mem_of_mu_map_eq_zero_of_isUnit f ((isUnit_of_cf_ne_zero_of_cf_succ_eq_zero a fun i' m => (ok.1 i i i' m).2.2).map f) N (fun y e => by
    obtain ⟨g, w⟩ := gq.2.2.2.1 y e
    refine ⟨f g, ?_⟩
    rw [← sq_mv, ← sq_mv]
    conv_lhs => rw [w]
    exact funext fun a => by simp) o
theorem map_comp_derivation_eq_neg_mulVec (hf : f X = 0) (z) : f ∘ Q.de 0 z = -(Q.B.map f *ᵥ (f ∘ z)) := by
  rw [← sq_mv]
  exact funext fun a => by simp [GeneratorValueData.de, hf]
theorem map_mul_map_mul_map_eq_neg_map (hf : f X = 0) (gq : Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B) : q.map f * Q.B.map f * p.map f = -B.map f := Matrix.ext fun a b => by
  have := map_dvd f ((gq.2.2.2.2.2 b).2.2 a)
  rw [map_pow, hf, zero_pow n.succ_ne_zero, zero_dvd_iff, map_sub, sub_eq_zero] at this
  have e := congrFun (sq_mv f q (Q.de 0 (p · b))) a
  rw [map_comp_derivation_eq_neg_mulVec f hf, mulVec_neg] at e
  rw [Matrix.mul_assoc, neg_apply, map_apply, ← this]
  exact neg_eq_iff_eq_neg.1 e.symm |>.symm ▸ rfl
theorem map_mulVec_mulVec_column_eq_neg (hf : f X = 0) (gq : Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B) (b) : q.map f *ᵥ (Q.B.map f *ᵥ (f ∘ (p · b))) = fun a => -f (B a b) :=
  funext fun a => (show _ = (q.map f * (Q.B.map f * p.map f)) a b from rfl).trans (by rw [← Matrix.mul_assoc, map_mul_map_mul_map_eq_neg_map f hf gq]; rfl)
theorem sq_xi (ok : Q.IsCocycleOperatorPair 0 n) (gq : Q.IsGradedCohomologyBasis 0 n μ p q B) (hf : f X = 0) : Q.B.map f *ᵥ (f ∘ Q.ξ) = 0 ∧ q.map f *ᵥ (f ∘ Q.ξ) = 0 :=
  ⟨by simpa [ok.2.2.1] using map_comp_derivation_eq_neg_mulVec (Q := Q) f hf Q.ξ, by rw [← sq_mv, gq.2.2.1]; exact funext fun _ => map_zero f⟩
end ProPGrothendieck.SO.F
