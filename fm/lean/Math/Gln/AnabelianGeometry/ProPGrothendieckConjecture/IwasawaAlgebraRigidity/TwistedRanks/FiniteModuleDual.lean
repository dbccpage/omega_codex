import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.LinearIndependenceBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.GroupElementsOneVariable

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Module Polynomial IsLocalRing
theorem exists_monic_with_semilinear_eigenfunctionals {R K F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [AddCommGroup K] [Module R K] [Module.Finite R K] [Field F] (J : End R K) : ∃ Q : R[X], Q.Monic ∧ (∀ (g : Dual R K) x, g (aeval J Q x) = 0) ∧
    ∀ (e : R →+* F) z, Q.eval₂ e z = 0 → ∃ f : K →ₛₗ[e] F, f ≠ 0 ∧ ∀ x, f (J x) = z * f x := by
  let : Module R[X] K := compHom K (aeval J).toRingHom
  have sm (P : R[X]) (x : K) : P • x = aeval J P x := rfl
  have : IsScalarTower R R[X] K := ⟨fun a b c => by simp [sm]⟩
  have : Module.Finite R[X] K := .of_restrictScalars_finite R _ _
  let N : Submodule R[X] K := ⟨⟨⟨{x | ∀ g : Dual R K, g x = 0}, fun a b g => by rw [map_add, a g, b g, add_zero]⟩, fun g => g.map_zero⟩, fun P x a g => a (g ∘ₗ aeval J P)⟩
  have an P : P ∈ annihilator R[X] (K ⧸ N) ↔ ∀ x (g : Dual R K), g (aeval J P x) = 0 := by
    rw [mem_annihilator, N.mkQ_surjective.forall]
    exact forall_congr' fun x => by rw [← map_smul]; exact Submodule.Quotient.mk_eq_zero _
  obtain ⟨P, m, h⟩ := LinearMap.exists_monic_and_aeval_eq_zero R J
  obtain ⟨Q, a, b, c⟩ := exists_monic_generator_of_saturated_ideal (annihilator R[X] (K ⧸ N)) (fun c c0 P h => (an _).2 fun x g => by simpa [c0] using (an _).1 h x g) m ((an _).2 (by simp [h]))
  refine ⟨Q, b, fun g x => (an _).1 a x g, fun e z hz => ?_⟩
  obtain ⟨f, hf⟩ := exists_semilinear_ne_zero_of_annihilator_le_ker (eval₂RingHom e z) fun P h => (c P h).elim fun T q => by simp [q, hz]
  have k P x : f (N.mkQ (aeval J P x)) = P.eval₂ e z * f (N.mkQ x) := by rw [← sm, map_smul, map_smulₛₗ]; rfl
  refine ⟨⟨⟨fun x => f (N.mkQ x), by simp⟩, fun a x => by simpa using k (C a) x⟩, fun q => hf (LinearMap.ext (N.mkQ_surjective.forall.2 (LinearMap.congr_fun q))), fun x => by simpa using k X x⟩
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ} {K : Type} [AddCommGroup K]
theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt₅ {z : ℂ_[p]} {n : ℕ} (d : ¬ p ∣ n) (h : ‖z - 1‖ < 1) (e : z ^ n = 1) : z = 1 := by
  by_contra q
  have s := (mul_eq_zero.1 ((geom_sum_mul z n).trans (sub_eq_zero.2 e))).resolve_right (sub_ne_zero.2 q)
  have k m : ‖z ^ m - 1‖ < 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show z ^ (m + 1) - 1 = z * (z ^ m - 1) + (z - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, IR.norm_eq_one_of_norm_sub_one_lt_one h, one_mul]) h)
  have l m : ‖∑ i ∈ Finset.range m, z ^ i - m‖ < 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (k m))
  have := l n
  rw [s, zero_sub, norm_neg, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff] at this
  exact d this
theorem exists_pow_prime_pow_eq_one_of_norm_sub_one_lt {n : ℕ} (n0 : 0 < n) : ∃ k, ∀ z : ℂ_[p], ‖z - 1‖ < 1 → z ^ n = 1 → z ^ p ^ k = 1 := by
  obtain ⟨k, m, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.out.ne_one
  refine ⟨k, fun z h e => eq_one_of_pow_eq_one_of_norm_sub_one_lt₅ d ?_ (by rwa [← pow_mul])⟩
  induction p ^ k with
  | zero => simp
  | succ m ih =>
    rw [show z ^ (m + 1) - 1 = z * (z ^ m - 1) + (z - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, IR.norm_eq_one_of_norm_sub_one_lt_one h, one_mul]) h)
section
variable [Module (IwasawaAlgebra₂ p r) K] [Module.Finite (IwasawaAlgebra₂ p r) K]
theorem exists_pow_sub_mem_maximalIdeal_smul_top (J : End (IwasawaAlgebra₂ p r) K) (s : Function.Surjective J) : ∃ n > 0, ∀ x, (J ^ n) x - x ∈ (maximalIdeal (IwasawaAlgebra₂ p r) • ⊤ : Submodule (IwasawaAlgebra₂ p r) K) := by
  set N : Submodule (IwasawaAlgebra₂ p r) K := maximalIdeal (IwasawaAlgebra₂ p r) • ⊤
  have : Finite (IwasawaAlgebra₂ p r ⧸ maximalIdeal (IwasawaAlgebra₂ p r)) := Finite.of_surjective (fun i : Fin p => ((i : ℕ) : IwasawaAlgebra₂ p r ⧸ maximalIdeal (IwasawaAlgebra₂ p r))) (Ideal.Quotient.mk_surjective.forall.2 fun a =>
    ⟨⟨_, (MvPowerSeries.constantCoeff a).zmodRepr_lt_p⟩, (Ideal.Quotient.eq.2 (mem_maximalIdeal_iff_norm_constantCoeff_lt_one.2 (by
      rw [map_sub, map_natCast]; exact PadicInt.mem_nonunits.1 (PadicInt.sub_zmodRepr_mem _)))).symm⟩)
  have : Module.Finite (IwasawaAlgebra₂ p r ⧸ maximalIdeal (IwasawaAlgebra₂ p r)) (K ⧸ N) := .of_restrictScalars_finite (IwasawaAlgebra₂ p r) _ _
  have : Finite (K ⧸ N) := Module.finite_of_finite (IwasawaAlgebra₂ p r ⧸ maximalIdeal (IwasawaAlgebra₂ p r))
  have st : N ≤ N.comap J := Submodule.smul_le.2 fun a b x _ => by rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul b trivial
  have k n x : (N.mapQ N J st)^[n] (N.mkQ x) = N.mkQ ((J ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  have b : Function.Bijective (N.mapQ N J st) := Function.Surjective.bijective_of_finite (N.mkQ_surjective.forall.2 (s.forall.2 fun x => ⟨N.mkQ x, rfl⟩))
  obtain ⟨n, n0, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (Equiv.ofBijective _ b : Equiv.Perm _))
  refine ⟨n, n0, fun x => (Submodule.Quotient.eq _).1 ((k n x).symm.trans ?_)⟩
  have := DFunLike.congr_fun h (N.mkQ x)
  rwa [Equiv.Perm.coe_pow] at this
theorem norm_lt_one_of_mem_maximalIdeal_smul_top {e : IwasawaAlgebra₂ p r →+* ℂ_[p]} {t : ℝ} (t1 : t < 1) (ht : ∀ a ∈ maximalIdeal (IwasawaAlgebra₂ p r), ‖e a‖ ≤ t) (f : K →ₛₗ[e] ℂ_[p]) (f0 : f ≠ 0) {y : ℂ_[p]}
    (h : ∀ x, ∃ x' ∈ (maximalIdeal (IwasawaAlgebra₂ p r) • ⊤ : Submodule (IwasawaAlgebra₂ p r) K), f x' = y * f x) : ‖y‖ < 1 := by
  by_contra! q
  have t0 : 0 ≤ t := (norm_nonneg _).trans (ht 0 (zero_mem _))
  have st B (b : ∀ x, ‖f x‖ ≤ B) x : ‖f x‖ ≤ t * B := by
    obtain ⟨x', a, c⟩ := h x
    refine ((le_mul_of_one_le_left (norm_nonneg _) q).trans_eq (by rw [c, norm_mul])).trans (Submodule.smul_induction_on (p := fun x => ‖f x‖ ≤ t * B) a (fun a l x _ => ?_) fun x y a b => ?_)
    · rw [map_smulₛₗ, smul_eq_mul, norm_mul]
      exact mul_le_mul (ht a l) (b x) (norm_nonneg _) t0
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := IwasawaAlgebra₂ p r) (M := K)
  have p0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have b x : ‖f x‖ ≤ ∑ i, t / ‖(p : ℂ_[p])‖ * ‖f (s i)‖ := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge trivial : x ∈ _)
    rw [map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smulₛₗ, smul_eq_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ p0).2 ?_) (norm_nonneg _)
    rw [← norm_mul, ← map_natCast e, ← map_mul]
    exact ht _ (Ideal.mul_mem_left _ _ (mem_maximalIdeal_iff_norm_constantCoeff_lt_one.2 (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt))))
  generalize ∑ i, t / ‖(p : ℂ_[p])‖ * ‖f (s i)‖ = B at b
  have c m : ∀ x, ‖f x‖ ≤ t ^ m * B := by
    induction m with
    | zero => simpa using b
    | succ m ih => rw [pow_succ', mul_assoc]; exact st _ ih
  refine f0 (LinearMap.ext fun x => norm_le_zero_iff.1 (ge_of_tendsto' (x := Filter.atTop) ?_ fun m => c m x))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).mul_const B
end
theorem dual_induction_on_binomial_eigenvalues (td : FiniteOrderPointsDense₄) (tr : EigenvaluesFromTraces) [Module (IwasawaAlgebra₂ p 1) K] [Module.Finite (IwasawaAlgebra₂ p 1) K] (J : End (IwasawaAlgebra₂ p 1) K) (s : Function.Surjective J) {v : Fin 1 → ℤ_[p]} (v0 : v ≠ 0) (w0 : bn v - 1 ≠ 0)
    (h : ∀ e ∈ FiniteOrderPoints₂ p 1, e (bn v - 1) ≠ 0 → ∃ n > 0, ∀ (f : K →ₛₗ[e] ℂ_[p]) x, f ((J ^ n) x) = f x) : ∃ N > 0, ∀ (v₀ : Fin 1 → ℤ_[p]) (P : Dual (IwasawaAlgebra₂ p 1) K → Prop), P 0 →
      (∀ g v, v ≠ v₀ → P (g ∘ₗ (J ^ N) - bn v • g) → P g) → ∀ g, P (g ∘ₗ (J ^ N) - bn v₀ • g) := by
  classical
  have := iwasawaAlgebra_uniqueFactorizationMonoid (p := p)
  have : IsIntegrallyClosed (IwasawaAlgebra₂ p 1) := inferInstance
  obtain ⟨n, n0, hn⟩ := exists_pow_sub_mem_maximalIdeal_smul_top J s
  replace h : ∀ e ∈ FiniteOrderPoints₂ p 1, e (bn v - 1) ≠ 0 → ∃ m > 0, ∀ (f : K →ₛₗ[e] ℂ_[p]) x, f (((J ^ n) ^ m) x) = f x := fun e a b => (h e a b).imp fun m c => ⟨c.1, fun f x => by
    rw [← pow_mul, mul_comm, pow_mul]
    clear n0 hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', End.mul_apply, c.2, ih]⟩
  obtain ⟨Q, m, a, b⟩ := exists_monic_with_semilinear_eigenfunctionals (F := ℂ_[p]) (J ^ n)
  obtain ⟨k, T, c, hc⟩ := tr p 1 Q _ m (.inr ⟨v, v0, rfl⟩) fun e t w => by
    obtain ⟨l, l0, hl⟩ := h e t w
    obtain ⟨u, u1, hu⟩ := (td p 1).2.2.1 e t
    refine (exists_pow_prime_pow_eq_one_of_norm_sub_one_lt (p := p) l0).imp fun k hk z hz => ?_
    obtain ⟨f, f0, hf⟩ := b e z hz
    refine hk z (norm_lt_one_of_mem_maximalIdeal_smul_top u1 hu f f0 fun x => ⟨_, hn x, by rw [map_sub, hf, sub_mul, one_mul]⟩) ?_
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 f0
    refine mul_right_cancel₀ hx (Eq.trans ?_ ((hl f x).trans (one_mul _).symm))
    clear l0 hl hk
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', pow_succ', End.mul_apply, hf, ← ih, mul_assoc]
  generalize Q.natDegree = D at hc
  have z (g : Dual (IwasawaAlgebra₂ p 1) K) x : g (aeval (J ^ n) (∏ v ∈ T, (X ^ p ^ k - C (bn v))) x) = 0 := by
    refine (mul_eq_zero.1 (((td p 1).2.2.2 ((bn v - 1) * _)).1 fun e t => ?_)).resolve_left w0
    rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
    intro w
    obtain ⟨l, l0, hl⟩ := h e t w
    let U : End ℂ_[p] (K →ₛₗ[e] ℂ_[p]) := ⟨⟨fun f => f.comp (J ^ n), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have k P : ∀ f x, aeval U (P.map e) f x = f (aeval (J ^ n) P x) := by
      induction P using Polynomial.induction_on with
      | C a => simp
      | add P P' a b => simp [a, b]
      | monomial i a ih =>
        intro f x
        rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, End.mul_apply, ih, mul_comm (_ * _), map_mul (aeval (J ^ n)) X]
        simp [U]
    let f : K →ₛₗ[e] ℂ_[p] := e.toSemilinearMap.comp g
    refine (k _ f x).symm.trans (LinearMap.congr_fun (aeval_eq_zero_of_aeval_pow_eq_zero_of_periodic U f (D := D) l0 (LinearMap.ext fun x => ?_) _ (LinearMap.ext fun x => ?_)) x)
    · simpa [hl] using k (X ^ l) f x
    · rw [← Polynomial.map_pow, k, hc, map_mul]
      exact (congrArg e (a g _)).trans (map_zero _)
  refine ⟨n * p ^ k, mul_pos n0 (pow_pos hp.out.pos _), fun v₀ P P0 hP g => ?_⟩
  have e (g : Dual (IwasawaAlgebra₂ p 1) K) (v : Fin 1 → ℤ_[p]) : g ∘ₗ (J ^ (n * p ^ k)) - bn v • g = g ∘ₗ aeval (J ^ n) (X ^ p ^ k - C (bn v)) := LinearMap.ext fun x => by simp [pow_mul]
  have i (S : Finset (Fin 1 → ℤ_[p])) (hS : v₀ ∉ S) : ∀ g, P (g ∘ₗ aeval (J ^ n) (∏ v ∈ S, (X ^ p ^ k - C (bn v)))) → P g := by
    induction S using Finset.induction_on with
    | empty => exact fun g => by simp [End.one_eq_id]
    | insert w S a ih =>
      rw [Finset.mem_insert, not_or] at hS
      exact fun g q => hP g w (Ne.symm hS.1) (ih hS.2 _ (by rwa [e, LinearMap.comp_assoc, ← End.mul_eq_comp, ← map_mul, ← Finset.prod_insert (f := fun v => X ^ p ^ k - C (bn v)) a]))
  refine i (T.erase v₀) (by simp) _ ?_
  obtain ⟨y, hy⟩ := Finset.prod_dvd_prod_of_subset T _ (fun v => X ^ p ^ k - C (bn v)) (Finset.subset_insert_iff.2 (subset_rfl (a := T.erase v₀)))
  rw [e, LinearMap.comp_assoc, ← End.mul_eq_comp, ← map_mul, ← Finset.prod_insert (f := fun v => X ^ p ^ k - C (bn v)) (by simp), hy, map_mul]
  convert P0
  exact LinearMap.ext fun x => z g _
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
