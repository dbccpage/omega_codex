import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.QuasiPeriodicity
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.Polynomials.HomogeneousPowerSeries

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem reg_lift (h : Φ.Fam l) (hK : K₀ ≤ K) (c : Φ.Reg) : ∃ c' : RegK Φ K, ∀ τ : Φ.T, at' Φ K τ c' = c.1 τ := by
  have hb : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.toBase.b_dvd.2.1
  let res : Fn n →+* BaseFunction Φ := Pi.ringHom fun τ : Φ.T => Pi.evalRingHom (fun _ : Fin n → ℂ => ℂ) τ.1
  have hPol : ∀ f ∈ Pol Φ K, f ∈ RegK Φ K := fun f hf => Subring.subset_closure (Or.inl hf)
  have hconst : IntegersAwayFrom₂ K₀ Φ.b ≤ (RegK Φ K).comap (Pi.constRingHom (↥Φ.T) ℂ) := by
    show Subring.closure _ ≤ _
    rw [Subring.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subring.mem_comap]
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq] at hx
    rcases hx with rfl | ⟨hxK, hxi⟩
    · exact Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · refine hPol _ (Subring.subset_closure (Or.inl ⟨x, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨hK hxK, hxi⟩), rfl⟩))
  have hs : Φ.Reg.toSubring ≤ (RegK Φ K).comap res := by
    show (Algebra.adjoin _ _).toSubring ≤ _
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    intro f hf
    rcases hf with ⟨r, rfl⟩ | hf
    · exact hconst r.2
    · simp only [Set.mem_insert_iff, Set.mem_range] at hf
      rw [SetLike.mem_coe, Subring.mem_comap]
      rcases hf with rfl | rfl | ⟨i, rfl⟩
      · exact Subring.subset_closure (Or.inr (Set.mem_insert _ _))
      · have e : res (fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) = ((Φ.b : BaseFunction Φ) ^ cc Φ) * (bd Φ)⁻¹ := by
          funext τ
          show (MvPolynomial.aeval (Φ.y τ.1) Φ.d)⁻¹ = (Φ.b : ℂ) ^ cc Φ * (bd Φ τ)⁻¹
          simp only [bd]
          push_cast
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb), one_mul]
        rw [e]
        exact mul_mem (pow_mem (natCast_mem _ _) _)
          (Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · exact hPol _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  exact ⟨⟨res c.1, hs ((Subalgebra.mem_toSubring).2 c.2)⟩, fun τ => rfl⟩

theorem partialDeriv_eq_of_hasFDerivAt {f : (Fin g → ℂ) → ℂ} {f' : (Fin g → ℂ) →L[ℂ] ℂ} {z} (hf : HasFDerivAt f f' z) (k : Fin g) :
    pd k f z = f' (Pi.single k 1) := by
  unfold pd; rw [hf.fderiv]

theorem partialDeriv_exp_neg_dotProduct_mul {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (lam hh w : Fin g → ℂ) (k : Fin g) (z : Fin g → ℂ) :
    pd k (fun z => exp (-(lam ⬝ᵥ (hh + z))) * f (w + z)) z =
      exp (-(lam ⬝ᵥ (hh + z))) * (-(lam k) * f (w + z) + pd k f (w + z)) := by
  have hl : HasFDerivAt (fun z : Fin g → ℂ => lam ⬝ᵥ (hh + z))
      (∑ j, lam j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j) z := by
    have e : (fun z : Fin g → ℂ => lam ⬝ᵥ (hh + z)) = fun z => ∑ j, lam j * (hh j + z j) := by
      funext z; simp [dotProduct]
    rw [e]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin g)), HasFDerivAt (fun z : Fin g → ℂ => lam j * (hh j + z j))
        (lam j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j) z :=
      fun j _ => ((hasFDerivAt_apply j z).const_add (hh j)).const_mul (lam j)
    exact HasFDerivAt.fun_sum hj
  have h2 : HasFDerivAt (fun z => f (w + z)) (fderiv ℂ f (w + z)) z := by
    have h0 : HasFDerivAt (fun z : Fin g → ℂ => w + z) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) z :=
      (hasFDerivAt_id z).const_add w
    have := (hf (w + z)).hasFDerivAt.comp z h0
    rwa [ContinuousLinearMap.comp_id] at this
  have h3 : HasFDerivAt (fun z => exp (-(lam ⬝ᵥ (hh + z))) * f (w + z)) _ z := (hl.neg.cexp).mul h2
  rw [partialDeriv_eq_of_hasFDerivAt h3 k]
  unfold pd
  simp [ContinuousLinearMap.sum_apply, Pi.single_apply]
  ring

theorem differentiable_theta_and_partialDeriv (h : Φ.Fam l) (i : Φ.ι) {y} (hy : y ∈ Φ.T) :
    Differentiable ℂ (Φ.θ i y) ∧ ∀ k, Differentiable ℂ (pd k (Φ.θ i y)) := by
  have ha : ∀ u, AnalyticAt ℂ (Φ.θ i y) u := by
    intro u
    have hf : AnalyticAt ℂ (fun v : Fin g → ℂ => ((y, v) : (Fin n → ℂ) × (Fin g → ℂ))) u :=
      analyticAt_const.prod analyticAt_id
    exact (h.an.2.2 i (y, u) ⟨hy, Set.mem_univ _⟩).comp hf
  exact ⟨fun u => (ha u).differentiableAt, fun k u => (partialDeriv_analyticAt (ha u) k).differentiableAt⟩

theorem partialDeriv_twistedTheta (h : Φ.Fam l) (i : Φ.ι) (k : Fin g) (x : Fl g) {y} (hy : y ∈ Φ.T) (z : Fin g → ℂ) :
    pd k (Φ.Ψ i x y) z = exp (-((Φ.η y *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P y *ᵥ x + z))) *
      (-((Φ.η y *ᵥ x) k) * Φ.θ i y (Φ.P y *ᵥ x + z) + pd k (Φ.θ i y) (Φ.P y *ᵥ x + z)) :=
  partialDeriv_exp_neg_dotProduct_mul (differentiable_theta_and_partialDeriv h i hy).1 (Φ.η y *ᵥ x) ((1 / 2 : ℂ) • Φ.P y *ᵥ x) (Φ.P y *ᵥ x) k z

theorem wronskian_exp_factor_identity {ι' : Type} (E ti tO dti dto lam : ℂ) (s : Finset ι') (c u v : ι' → ℂ)
    (hrel : dti * tO - ti * dto = ∑ p ∈ s, c p * (u p * v p)) :
    E * (-lam * ti + dti) * (E * tO) - E * ti * (E * (-lam * tO + dto)) = ∑ p ∈ s, c p * (E * u p * (E * v p)) := by
  have e : E * (-lam * ti + dti) * (E * tO) - E * ti * (E * (-lam * tO + dto)) = E * E * (dti * tO - ti * dto) := by ring
  rw [e, hrel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem logHessian_exp_factor_identity {ι' : Type} (E t tk tk' tkk lk lk' : ℂ) (s : Finset ι') (c u v : ι' → ℂ)
    (hrel : t * tkk - tk * tk' = ∑ p ∈ s, c p * (u p * v p)) :
    E * t * (E * (-lk * (-lk' * t + tk') + (-lk' * tk + tkk))) - E * (-lk * t + tk) * (E * (-lk' * t + tk')) =
      ∑ p ∈ s, c p * (E * u p * (E * v p)) := by
  have e : E * t * (E * (-lk * (-lk' * t + tk') + (-lk' * tk + tkk))) - E * (-lk * t + tk) * (E * (-lk' * t + tk')) =
      E * E * (t * tkk - tk * tk') := by ring
  rw [e, hrel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem exists_wronskian_twistedTheta_eq_sum (h : Φ.Fam l) (hK : K₀ ≤ K) (k : Fin g) (i : Φ.ι) : ∃ c : Φ.ι × Φ.ι → RegK Φ K, ∀ (τ : Φ.T) x z,
    pd k (Φ.Ψ i x τ) z * Φ.Ψ Φ.o x τ z - Φ.Ψ i x τ z * pd k (Φ.Ψ Φ.o x τ) z =
      ∑ p, at' Φ K τ (c p) * (Φ.Ψ p.1 x τ z * Φ.Ψ p.2 x τ z) := by
  obtain ⟨c, hc⟩ := h.wr k i Φ.o
  choose c' hc' using fun p => reg_lift h hK (c p)
  refine ⟨c', fun τ x z => ?_⟩
  rw [partialDeriv_twistedTheta h i k x τ.2, partialDeriv_twistedTheta h Φ.o k x τ.2]
  simp only [hc', Raw.Ψ]
  exact wronskian_exp_factor_identity _ _ _ _ _ _ _ _ _ _ (hc τ τ.2 (Φ.P τ *ᵥ x + z))

theorem theta_second_log_deriv_eq_sum_products (h : Φ.Fam l) (hK : K₀ ≤ K) (k k' : Fin g) : ∃ c : Φ.ι × Φ.ι → RegK Φ K, ∀ (τ : Φ.T) x z,
    Φ.Ψ Φ.o x τ z * pd k (pd k' (Φ.Ψ Φ.o x τ)) z - pd k (Φ.Ψ Φ.o x τ) z * pd k' (Φ.Ψ Φ.o x τ) z =
      ∑ p, at' Φ K τ (c p) * (Φ.Ψ p.1 x τ z * Φ.Ψ p.2 x τ z) := by
  obtain ⟨c, hc⟩ := h.hs k k' Φ.o
  choose c' hc' using fun p => reg_lift h hK (c p)
  refine ⟨c', fun τ x z => ?_⟩
  have hd := differentiable_theta_and_partialDeriv h Φ.o τ.2
  have hf' : Differentiable ℂ (fun u => -((Φ.η τ *ᵥ x) k') * Φ.θ Φ.o τ u + pd k' (Φ.θ Φ.o τ) u) :=
    fun u => ((hd.1 u).const_mul _).add (hd.2 k' u)
  have e1 : pd k' (Φ.Ψ Φ.o x τ) = fun z => exp (-((Φ.η τ *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ x + z))) *
      (-((Φ.η τ *ᵥ x) k') * Φ.θ Φ.o τ (Φ.P τ *ᵥ x + z) + pd k' (Φ.θ Φ.o τ) (Φ.P τ *ᵥ x + z)) :=
    funext fun z => partialDeriv_twistedTheta h Φ.o k' x τ.2 z
  have e3 := partialDeriv_exp_neg_dotProduct_mul hf' (Φ.η τ *ᵥ x) ((1 / 2 : ℂ) • Φ.P τ *ᵥ x) (Φ.P τ *ᵥ x) k z
  have e2 : pd k (fun u => -((Φ.η τ *ᵥ x) k') * Φ.θ Φ.o τ u + pd k' (Φ.θ Φ.o τ) u) (Φ.P τ *ᵥ x + z) =
      -((Φ.η τ *ᵥ x) k') * pd k (Φ.θ Φ.o τ) (Φ.P τ *ᵥ x + z) + pd k (pd k' (Φ.θ Φ.o τ)) (Φ.P τ *ᵥ x + z) := by
    have : HasFDerivAt (fun u => -((Φ.η τ *ᵥ x) k') * Φ.θ Φ.o τ u + pd k' (Φ.θ Φ.o τ) u) _ (Φ.P τ *ᵥ x + z) :=
      ((hd.1 (Φ.P τ *ᵥ x + z)).hasFDerivAt.const_mul (-((Φ.η τ *ᵥ x) k'))).add (hd.2 k' (Φ.P τ *ᵥ x + z)).hasFDerivAt
    rw [partialDeriv_eq_of_hasFDerivAt this k]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  rw [e1, e3, e2, partialDeriv_twistedTheta h Φ.o k x τ.2]
  simp only [hc', Raw.Ψ]
  exact logHessian_exp_factor_identity _ _ _ _ _ _ _ _ _ _ _ (hc τ τ.2 (Φ.P τ *ᵥ x + z))

theorem analyticAt_theta_fiber (h : Φ.Fam l) (i : Φ.ι) (x : Fl g) {y} (hy : y ∈ Φ.T) (z : Fin g → ℂ) : AnalyticAt ℂ (Φ.Ψ i x y) z := by
  have hf : AnalyticAt ℂ (fun u : Fin g → ℂ => ((y, x, u) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have e : Φ.Ψ i x y = (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2) ∘
      (fun u : Fin g → ℂ => ((y, x, u) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) := by
    funext u; rfl
  rw [e]
  exact (analyticOnNhd_theta_jointly h i (y, x, z) ⟨hy, Set.mem_univ _⟩).comp_of_eq hf rfl

def thetaQuotientRatios (F : Raw K₀ n g) (x : Fl g) (y : Fin n → ℂ) (s : F.ι ⊕ Fin g) (z : Fin g → ℂ) : ℂ :=
  Sum.elim (fun i => F.Ψ i x y z) (fun k => pd k (F.Ψ F.o x y) z) s / F.Ψ F.o x y z

def thetaQuotientPolynomialEval (F : Raw K₀ n g) (L : IntermediateField ℚ ℂ) (τ : F.T) (x : Fl g) (z : Fin g → ℂ)
    (P : MvPolynomial (F.ι ⊕ Fin g) (RegK F L)) : ℂ :=
  P.eval₂ (at' F L τ) fun s => thetaQuotientRatios F x τ s z

theorem differentiableAt_quotient_of_ne_zero {N D : (Fin g → ℂ) → ℂ} {z} (hN : DifferentiableAt ℂ N z) (hD : DifferentiableAt ℂ D z)
    (hz : D z ≠ 0) : DifferentiableAt ℂ (fun u => N u / D u) z := by
  have : DifferentiableAt ℂ (fun u => N u * (D u)⁻¹) z := hN.mul (hD.inv hz)
  simpa [div_eq_mul_inv] using this

theorem partialDeriv_quotient_mul_mul {N D : (Fin g → ℂ) → ℂ} {z} (hN : DifferentiableAt ℂ N z) (hD : DifferentiableAt ℂ D z)
    (hz : D z ≠ 0) (k : Fin g) :
    pd k (fun u => N u / D u) z * D z * D z = pd k N z * D z - N z * pd k D z := by
  have hq : DifferentiableAt ℂ (fun u => N u / D u) z := differentiableAt_quotient_of_ne_zero hN hD hz
  have hev : (fun u => N u / D u * D u) =ᶠ[nhds z] N := by
    filter_upwards [hD.continuousAt.eventually_ne hz] with u hu
    exact div_mul_cancel₀ _ hu
  have e : pd k (fun u => N u / D u * D u) z = pd k N z := by unfold pd; rw [hev.fderiv_eq]
  have hm : HasFDerivAt (fun u => N u / D u * D u) _ z := hq.hasFDerivAt.mul hD.hasFDerivAt
  rw [← e, partialDeriv_eq_of_hasFDerivAt hm k, partialDeriv_eq_of_hasFDerivAt hq.hasFDerivAt k, partialDeriv_eq_of_hasFDerivAt hD.hasFDerivAt k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem partialDeriv_thetaQuotientRatios_eq_sum (h : Φ.Fam l) (x : Fl g) {y} (hy : y ∈ Φ.T) {z} (hz : Φ.Ψ Φ.o x y z ≠ 0) (k : Fin g)
    (s : Φ.ι ⊕ Fin g) {ι' : Type} (t : Finset ι') (c : ι' → ℂ) (u v : ι' → Φ.ι)
    (hrel : pd k (fun w => Sum.elim (fun i => Φ.Ψ i x y w) (fun k' => pd k' (Φ.Ψ Φ.o x y) w) s) z * Φ.Ψ Φ.o x y z -
      Sum.elim (fun i => Φ.Ψ i x y z) (fun k' => pd k' (Φ.Ψ Φ.o x y) z) s * pd k (Φ.Ψ Φ.o x y) z =
      ∑ p ∈ t, c p * (Φ.Ψ (u p) x y z * Φ.Ψ (v p) x y z)) :
    pd k (thetaQuotientRatios Φ x y s) z = ∑ p ∈ t, c p * (thetaQuotientRatios Φ x y (.inl (u p)) z * thetaQuotientRatios Φ x y (.inl (v p)) z) := by
  have hN : DifferentiableAt ℂ (fun w => Sum.elim (fun i => Φ.Ψ i x y w) (fun k' => pd k' (Φ.Ψ Φ.o x y) w) s) z := by
    cases s with
    | inl i => exact (analyticAt_theta_fiber h i x hy z).differentiableAt
    | inr k' => exact (partialDeriv_analyticAt (analyticAt_theta_fiber h Φ.o x hy z) k').differentiableAt
  have hD := (analyticAt_theta_fiber h Φ.o x hy z).differentiableAt
  have e : pd k (thetaQuotientRatios Φ x y s) z * Φ.Ψ Φ.o x y z * Φ.Ψ Φ.o x y z = _ := partialDeriv_quotient_mul_mul hN hD hz k
  rw [hrel] at e
  have key : pd k (thetaQuotientRatios Φ x y s) z = (∑ p ∈ t, c p * (Φ.Ψ (u p) x y z * Φ.Ψ (v p) x y z)) / (Φ.Ψ Φ.o x y z * Φ.Ψ Φ.o x y z) := by
    rw [eq_div_iff (mul_ne_zero hz hz), ← mul_assoc]; exact e
  rw [key, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [thetaQuotientRatios, Sum.elim_inl]
  field_simp

theorem differentiableAt_thetaQuotientRatios (h : Φ.Fam l) (x : Fl g) {y} (hy : y ∈ Φ.T) {z} (hz : Φ.Ψ Φ.o x y z ≠ 0) (s : Φ.ι ⊕ Fin g) :
    DifferentiableAt ℂ (thetaQuotientRatios Φ x y s) z := by
  have hD := (analyticAt_theta_fiber h Φ.o x hy z).differentiableAt
  cases s with
  | inl i => exact differentiableAt_quotient_of_ne_zero (analyticAt_theta_fiber h i x hy z).differentiableAt hD hz
  | inr k => exact differentiableAt_quotient_of_ne_zero (partialDeriv_analyticAt (analyticAt_theta_fiber h Φ.o x hy z) k).differentiableAt hD hz

theorem partialDeriv_thetaQuotientPolynomialEval (h : Φ.Fam l) (τ : Φ.T) (x : Fl g) {z} (hz : Φ.Ψ Φ.o x τ z ≠ 0) (k : Fin g)
    (R : Φ.ι ⊕ Fin g → MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K))
    (hR : ∀ s, pd k (thetaQuotientRatios Φ x τ s) z = thetaQuotientPolynomialEval Φ K τ x z (R s)) (P : MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K)) :
    DifferentiableAt ℂ (fun w => thetaQuotientPolynomialEval Φ K τ x w P) z ∧
      pd k (fun w => thetaQuotientPolynomialEval Φ K τ x w P) z = thetaQuotientPolynomialEval Φ K τ x z (MvPolynomial.mkDerivation (RegK Φ K) R P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have ef : (fun w => thetaQuotientPolynomialEval Φ K τ x w (MvPolynomial.C a)) = fun _ => at' Φ K τ a :=
      funext fun w => by simp [thetaQuotientPolynomialEval]
    rw [ef, MvPolynomial.derivation_C]
    refine ⟨differentiableAt_const _, ?_⟩
    unfold pd
    simp [thetaQuotientPolynomialEval]
  | add p q hp hq =>
    have ef : (fun w => thetaQuotientPolynomialEval Φ K τ x w (p + q)) = fun w => thetaQuotientPolynomialEval Φ K τ x w p + thetaQuotientPolynomialEval Φ K τ x w q :=
      funext fun w => by simp [thetaQuotientPolynomialEval]
    rw [ef, map_add]
    refine ⟨hp.1.add hq.1, ?_⟩
    have : HasFDerivAt (fun w => thetaQuotientPolynomialEval Φ K τ x w p + thetaQuotientPolynomialEval Φ K τ x w q) _ z := hp.1.hasFDerivAt.add hq.1.hasFDerivAt
    rw [partialDeriv_eq_of_hasFDerivAt this k]
    have e1 := partialDeriv_eq_of_hasFDerivAt hp.1.hasFDerivAt k
    have e2 := partialDeriv_eq_of_hasFDerivAt hq.1.hasFDerivAt k
    simp only [ContinuousLinearMap.add_apply]
    rw [← e1, ← e2, hp.2, hq.2]
    simp [thetaQuotientPolynomialEval]
  | mul_X p s hp =>
    have ef : (fun w => thetaQuotientPolynomialEval Φ K τ x w (p * MvPolynomial.X s)) = fun w => thetaQuotientPolynomialEval Φ K τ x w p * thetaQuotientRatios Φ x τ s w :=
      funext fun w => by simp [thetaQuotientPolynomialEval]
    have hQ := differentiableAt_thetaQuotientRatios h x τ.2 hz s
    rw [ef, Derivation.leibniz, MvPolynomial.mkDerivation_X]
    refine ⟨hp.1.mul hQ, ?_⟩
    have : HasFDerivAt (fun w => thetaQuotientPolynomialEval Φ K τ x w p * thetaQuotientRatios Φ x τ s w) _ z := hp.1.hasFDerivAt.mul hQ.hasFDerivAt
    rw [partialDeriv_eq_of_hasFDerivAt this k]
    have e1 := partialDeriv_eq_of_hasFDerivAt hp.1.hasFDerivAt k
    have e2 := partialDeriv_eq_of_hasFDerivAt hQ.hasFDerivAt k
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← e1, ← e2, hp.2, hR s]
    simp only [thetaQuotientPolynomialEval, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

theorem totalDegree_X_le_one₂ {σ' A : Type} [CommRing A] (s : σ') : (MvPolynomial.X s : MvPolynomial σ' A).totalDegree ≤ 1 := by
  classical
  unfold MvPolynomial.X
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

theorem totalDegree_mkDerivation_le_add_one {σ' A : Type} [CommRing A] (R : σ' → MvPolynomial σ' A) (hR : ∀ s, (R s).totalDegree ≤ 2)
    (P : MvPolynomial σ' A) : (MvPolynomial.mkDerivation A R P).totalDegree ≤ P.totalDegree + 1 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.mkDerivation_monomial]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := MvPolynomial.totalDegree_monomial_le (m - Finsupp.single i 1) ((m i : ℕ) : A)
  have h2 := MvPolynomial.le_totalDegree hm
  have h3 : ((m - Finsupp.single i 1).sum fun _ => id) + 1 = m.sum fun _ e => e := by
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    show Finsupp.degree (m - Finsupp.single i 1) + 1 = Finsupp.degree m
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [map_add, Finsupp.degree_single]
  have h4 := hR i
  omega

theorem exists_periodic_polynomial_in_theta_quotients (h : Φ.Fam l) (hK : K₀ ≤ K) (α : Fin g →₀ ℕ) : ∃ P : MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K), P.totalDegree ≤ α.degree ∧
    ∀ (τ : Φ.T) x, Φ.Ψ Φ.o x τ 0 ≠ 0 → (∏ i, (α i).factorial : ℕ) * MvPowerSeries.coeff α (tc (Φ.Ψ Φ.o x τ)) =
      Φ.Ψ Φ.o x τ 0 * P.eval₂ (at' Φ K τ) (fun s => thetaQuotientCoordinate Φ s x τ) ∧ ∀ a : Fin (g + g) → ℤ,
      P.eval₂ (at' Φ K τ) (fun s => thetaQuotientCoordinate Φ s (x + zc a) τ) = P.eval₂ (at' Φ K τ) fun s => thetaQuotientCoordinate Φ s x τ := by
  classical
  choose cW hW using fun k i => exists_wronskian_twistedTheta_eq_sum h hK k i
  choose cH hH using fun k k' => theta_second_log_deriv_eq_sum_products h hK k k'
  let R : Fin g → Φ.ι ⊕ Fin g → MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K) := fun k =>
    Sum.elim (fun i => ∑ p, MvPolynomial.C (cW k i p) * (MvPolynomial.X (.inl p.1) * MvPolynomial.X (.inl p.2)))
      (fun k' => ∑ p, MvPolynomial.C (cH k k' p) * (MvPolynomial.X (.inl p.1) * MvPolynomial.X (.inl p.2)))
  have hRdeg : ∀ k s, (R k s).totalDegree ≤ 2 := by
    intro k s
    have hq : ∀ c : RegK Φ K, ∀ p : Φ.ι × Φ.ι,
        (MvPolynomial.C c * (MvPolynomial.X (.inl p.1) * MvPolynomial.X (.inl p.2)) :
          MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K)).totalDegree ≤ 2 := by
      intro c p
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C]
      have := (MvPolynomial.totalDegree_mul (MvPolynomial.X (.inl p.1) : MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K))
        (MvPolynomial.X (.inl p.2))).trans (add_le_add (totalDegree_X_le_one₂ _) (totalDegree_X_le_one₂ _))
      omega
    cases s with
    | inl i => exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => hq _ p)
    | inr k' => exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => hq _ p)
  have hR : ∀ (τ : Φ.T) x z, Φ.Ψ Φ.o x τ z ≠ 0 → ∀ k s,
      pd k (thetaQuotientRatios Φ x τ s) z = thetaQuotientPolynomialEval Φ K τ x z (R k s) := by
    intro τ x z hz k s
    cases s with
    | inl i =>
      rw [partialDeriv_thetaQuotientRatios_eq_sum h x τ.2 hz k (.inl i) Finset.univ (fun p => at' Φ K τ (cW k i p)) Prod.fst Prod.snd
        (by simp only [Sum.elim_inl]; exact hW k i τ x z)]
      simp [R, thetaQuotientPolynomialEval, mul_assoc]
    | inr k' =>
      rw [partialDeriv_thetaQuotientRatios_eq_sum h x τ.2 hz k (.inr k') Finset.univ (fun p => at' Φ K τ (cH k k' p)) Prod.fst Prod.snd
        (by simp only [Sum.elim_inr]; rw [← hH k k' τ x z]; ring)]
      simp [R, thetaQuotientPolynomialEval, mul_assoc]
  let D : Fin g → MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K) → MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K) :=
    fun k P => MvPolynomial.X (.inr k) * P + MvPolynomial.mkDerivation (RegK Φ K) (R k) P
  let PL : List (Fin g) → MvPolynomial (Φ.ι ⊕ Fin g) (RegK Φ K) := fun L => L.foldr D 1
  have hL : ∀ L : List (Fin g), (PL L).totalDegree ≤ L.length ∧ ∀ (τ : Φ.T) x z, Φ.Ψ Φ.o x τ z ≠ 0 →
      L.foldr partialDerivAt (Φ.Ψ Φ.o x τ) z = Φ.Ψ Φ.o x τ z * thetaQuotientPolynomialEval Φ K τ x z (PL L) := by
    intro L
    induction L with
    | nil =>
      refine ⟨by simp [PL], fun τ x z _ => ?_⟩
      simp [PL, thetaQuotientPolynomialEval]
    | cons k L ih =>
      have hPL : PL (k :: L) = D k (PL L) := rfl
      refine ⟨?_, fun τ x z hz => ?_⟩
      · rw [hPL]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have := totalDegree_X_le_one₂ (A := RegK Φ K) (Sum.inr k : Φ.ι ⊕ Fin g)
          have := ih.1
          simp only [List.length_cons]
          omega
        · refine (totalDegree_mkDerivation_le_add_one (R k) (hRdeg k) _).trans ?_
          have := ih.1
          simp only [List.length_cons]
          omega
      · have hc : Continuous (Φ.Ψ Φ.o x τ) :=
          continuous_iff_continuousAt.2 fun w => (analyticAt_theta_fiber h Φ.o x τ.2 w).continuousAt
        have hU : IsOpen {w | Φ.Ψ Φ.o x τ w ≠ 0} := isOpen_ne_fun hc continuous_const
        have heq : Set.EqOn (L.foldr partialDerivAt (Φ.Ψ Φ.o x τ)) (fun w => Φ.Ψ Φ.o x τ w * thetaQuotientPolynomialEval Φ K τ x w (PL L))
            {w | Φ.Ψ Φ.o x τ w ≠ 0} := fun w hw => ih.2 τ x w hw
        rw [List.foldr_cons, partialDeriv_eqOn_of_isOpen hU heq k hz]
        have hE := partialDeriv_thetaQuotientPolynomialEval h τ x hz k (R k) (hR τ x z hz k) (PL L)
        have hD := (analyticAt_theta_fiber h Φ.o x τ.2 z).differentiableAt
        have : HasFDerivAt (fun w => Φ.Ψ Φ.o x τ w * thetaQuotientPolynomialEval Φ K τ x w (PL L)) _ z := hD.hasFDerivAt.mul hE.1.hasFDerivAt
        change pd k _ z = _
        rw [partialDeriv_eq_of_hasFDerivAt this k]
        have e1 := partialDeriv_eq_of_hasFDerivAt hD.hasFDerivAt k
        have e2 := partialDeriv_eq_of_hasFDerivAt hE.1.hasFDerivAt k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [← e1, ← e2, hE.2, hPL]
        have hq : thetaQuotientRatios Φ x τ (.inr k) z * Φ.Ψ Φ.o x τ z = pd k (Φ.Ψ Φ.o x τ) z := by
          simp only [thetaQuotientRatios, Sum.elim_inr]; field_simp
        simp only [D, thetaQuotientPolynomialEval, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] at hq ⊢
        rw [← hq]
        ring
  refine ⟨PL α.toMultiset.toList, ?_, fun τ x hx => ?_⟩
  · refine (hL _).1.trans (le_of_eq ?_)
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
    rfl
  · have hfc : ∀ F : (Fin g → ℂ) → ℂ, ((∏ i, (α i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff α (tc F) =
        α.toMultiset.toList.foldr partialDerivAt F 0 := by
      intro F
      rw [coeff_taylorSeries_apply, Nat.cast_prod, mul_div_cancel₀ _ (prod_factorial_cast_ne_zero α)]
    refine ⟨?_, fun a => ?_⟩
    · rw [hfc]
      exact (hL _).2 τ x 0 hx
    · obtain ⟨ε, hε8, -, hε⟩ := theta_quasiperiodic_eighth_root_of_unity h Φ.o a
      have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε8
      have hc0 : ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc a)) ≠ 0 := mul_ne_zero hε0 (exp_ne_zero _)
      have hfun : Φ.Ψ Φ.o (x + zc a) τ = fun b => ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc a)) * Φ.Ψ Φ.o x τ b :=
        funext fun b => hε τ τ.2 x b
      have h0' : Φ.Ψ Φ.o (x + zc a) τ 0 ≠ 0 := by rw [hfun]; exact mul_ne_zero hc0 hx
      have e1 := (hL α.toMultiset.toList).2 τ (x + zc a) 0 h0'
      have e2 := (hL α.toMultiset.toList).2 τ x 0 hx
      rw [hfun, foldr_partialDeriv_const_mul] at e1
      beta_reduce at e1
      rw [e2] at e1
      show thetaQuotientPolynomialEval Φ K τ (x + zc a) 0 _ = thetaQuotientPolynomialEval Φ K τ x 0 _
      have e3 : (ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc a)) * Φ.Ψ Φ.o x τ 0) * thetaQuotientPolynomialEval Φ K τ (x + zc a) 0 (PL α.toMultiset.toList) =
          (ε * exp (Real.pi * I * IntMatrixBilinearForm Φ.E x (zc a)) * Φ.Ψ Φ.o x τ 0) * thetaQuotientPolynomialEval Φ K τ x 0 (PL α.toMultiset.toList) := by
        rw [← e1]; ring
      exact mul_left_cancel₀ (mul_ne_zero hc0 hx) e3

end MumfordTateTateForms.LG
