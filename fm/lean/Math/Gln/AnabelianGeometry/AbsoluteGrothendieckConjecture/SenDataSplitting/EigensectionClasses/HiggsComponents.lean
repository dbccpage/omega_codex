import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.HiggsHolomorphic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.DerivationsLinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g R : ℕ} {G : GaussField₂ p g}

theorem kappa_conj_eq_cyclotomicChar_mul (hε : isCompatibleRootsOfUnity p (eps p)) {σ : RingAut G.CC} {u : padicAbsGaloisGroup p} (hσ : G.IsIsometricAutomorphismOver σ u) {δ δ' : G.De}
    (e : ∀ a, δ'.1 (σ a) = σ (δ.1 a)) (k : Fin g) : G.κ k δ' = (padicCyclotomicChar u : ℤ_[p]ˣ) * G.κ k δ := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hp.ne'⟩
  have hpr : IsPrimitiveRoot (G.io (eps p n)) (p ^ n) := (isCompatibleRootsOfUnity_isPrimitiveRoot hε n).map_of_injective G.io.injective
  have r0 := isCompatiblePowRoots_ne_zero (G.kum k).1 (gaussField_theta_ne_zero₂ k) n
  obtain ⟨m, -, hm⟩ := hpr.eq_pow_of_pow_eq_one (ξ := σ (G.rt k n) / G.rt k n) (by
    rw [div_pow, ← map_pow, compatiblePowRoots_pow_prime_pow (G.kum k).1, hσ.2.2, div_self (gaussField_theta_ne_zero₂ k)])
  have h1 : σ (G.rt k n) = G.io (eps p n) ^ m * G.rt k n := by rw [hm, div_mul_cancel₀ _ r0]
  have h2 := e (G.rt k n)
  rw [(G.kum k).2 δ n, map_mul, map_pow, hσ.2.1, padicCyclotomicChar_cyc n (eps p n) (isCompatibleRootsOfUnity_pow_eq_one hε n) u, map_pow, h1,
    map_mul, map_pow, δ'.2.2 _ (pointMap_io_mem_FF G _), (G.kum k).2 δ' n, ← pow_mul] at h2
  have h3 : G.io (eps p n) ^ (PadicInt.toZModPow n (G.κ k δ')).val = G.io (eps p n) ^
      ((PadicInt.toZModPow n (padicCyclotomicChar u : ℤ_[p])).val * (PadicInt.toZModPow n (G.κ k δ)).val) := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero m (hpr.ne_zero hp.ne')) r0) ?_
    linear_combination h2
  have h4 := (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, hp, hpr.pow_eq_one⟩).pow_eq_pow_iff_modEq.1 h3
  rw [← hpr.eq_orderOf] at h4
  have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h4
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h5
  rw [map_mul, h5]

theorem eventually_exists_conj₂ {σ : RingAut G.CC} {u : padicAbsGaloisGroup p} (hσ : G.IsIsometricAutomorphismOver σ u) {Q : G.De → Prop} (hQ : G.HoldsOnOpenGaussSubgroup Q) :
    G.HoldsOnOpenGaussSubgroup fun δ' => ∃ δ : G.De, (∀ a, δ'.1 (σ a) = σ (δ.1 a)) ∧ Q δ := by
  classical
  have hF : ∀ a ∈ G.FF, σ a ∈ G.FF := GaussFamilies.map_mem_FF_of_isometry G G (σ : G.CC →+* G.CC) hσ.1 (fun b => ⟨_, hσ.2.1 b⟩)
    fun k => (hσ.2.2 k).symm ▸ theta_mem_baseField G k
  obtain ⟨T, hT, e⟩ := hQ
  refine ⟨T.image σ, fun s hs => ?_, fun δ' hδ => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, q0, q1, q2⟩ := hT t ht
    refine ⟨q.map (σ : G.CC →+* G.CC), (Polynomial.map_ne_zero_iff σ.injective).mpr q0, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hF _ (q1 n)
    · rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply (σ : G.CC →+* G.CC) t).trans (by rw [q2, map_zero])
  · refine ⟨⟨σ⁻¹ * δ'.1 * σ, fun a => ?_, fun a ha => ?_⟩, fun a => (σ.apply_symm_apply _).symm, e _ fun s hs => ?_⟩
    · exact ((ov_inv_of_ov hσ).1 _).trans ((δ'.2.1 _).trans (hσ.1 a))
    · change σ.symm (δ'.1 (σ a)) = a
      rw [δ'.2.2 _ (hF a ha), RingEquiv.symm_apply_apply]
    · change σ.symm (δ'.1 (σ s)) = s
      rw [hδ _ (Finset.mem_image_of_mem _ hs), RingEquiv.symm_apply_apply]

theorem gaussField_eventually_forall_finset {ι : Type} (s : Finset ι) {Q : ι → G.De → Prop} (h1 : ∀ i ∈ s, G.HoldsOnOpenGaussSubgroup (Q i)) :
    G.HoldsOnOpenGaussSubgroup fun σ => ∀ i ∈ s, Q i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ hs => absurd hs (Finset.notMem_empty _), fun _ _ _ hi => absurd hi (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    exact gaussField_eventually_mono (gaussField_eventually_and (h1 a (Finset.mem_insert_self a s)) (ih fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      fun σ hσ i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ hσ.1) (hσ.2 i)

abbrev mapSeriesCoeffs (δ : G.De) : PowerSeries G.CC →+* PowerSeries G.CC := PowerSeries.map (δ.1 : G.CC →+* G.CC)

def hasHiggsComponents (B : G.De → Fin R → PowerSeries G.CC) (N : Fin g → Fin R → PowerSeries G.CC) : Prop :=
  ∃ Y : Fin R → PowerSeries G.CC, ∀ n : ℕ, G.HoldsOnOpenGaussSubgroup fun δ => ∀ r, (∀ j, X ^ n ∣ mapSeriesCoeffs δ (N j r) - N j r) ∧
    X ^ n ∣ B δ r - ∑ j, N j r * C (G.zp (G.κ j δ)) - (mapSeriesCoeffs δ (Y r) - Y r)

theorem hasHiggsComponents_of_coeff {B : G.De → Fin R → PowerSeries G.CC} {N : Fin g → Fin R → PowerSeries G.CC}
    (h1 : ∀ r n, ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun σ => (∀ j, σ.1 (coeff n (N j r)) = coeff n (N j r)) ∧
      coeff n (B σ r) - ∑ j, coeff n (N j r) * G.zp (G.κ j σ) = σ.1 u - u) : hasHiggsComponents B N := by
  choose u hu using h1
  refine ⟨fun r => PowerSeries.mk (u r), fun n => gaussField_eventually_mono (gaussField_eventually_forall_finset (Finset.univ ×ˢ Finset.range n)
    fun q _ => hu q.1 q.2) fun δ hδ r => ⟨fun j => X_pow_dvd_iff.mpr fun m hm => ?_, X_pow_dvd_iff.mpr fun m hm => ?_⟩⟩
  · rw [map_sub, coeff_map]
    exact sub_eq_zero.mpr ((hδ (r, m) (by simpa using hm)).1 j)
  · simp only [map_sub, map_sum, coeff_mul_C, coeff_map, coeff_mk]
    exact sub_eq_zero.mpr (hδ (r, m) (by simpa using hm)).2

theorem HS_uniq (hH : EtaExistsUnique p) {B : G.De → Fin R → PowerSeries G.CC} {N N' : Fin g → Fin R → PowerSeries G.CC}
    (h1 : hasHiggsComponents B N) (h2 : hasHiggsComponents B N') : N = N' := by
  have key : ∀ {N : Fin g → Fin R → PowerSeries G.CC}, hasHiggsComponents B N → ∀ r n, ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun σ =>
      (∀ j, σ.1 (coeff n (N j r)) = coeff n (N j r)) ∧
      coeff n (B σ r) - ∑ j, coeff n (N j r) * G.zp (G.κ j σ) = σ.1 u - u := fun ⟨Y, hY⟩ r n =>
    ⟨coeff n (Y r), gaussField_eventually_mono (hY (n + 1)) fun δ hδ => ⟨fun j => by
      have := X_pow_dvd_iff.mp ((hδ r).1 j) n (lt_add_one n)
      rw [map_sub, coeff_map] at this
      exact sub_eq_zero.mp this, by
      have := X_pow_dvd_iff.mp (hδ r).2 n (lt_add_one n)
      simp only [map_sub, map_sum, coeff_mul_C, coeff_map] at this
      exact sub_eq_zero.mp this⟩⟩
  funext j r
  ext n
  obtain ⟨u, hu⟩ := key h1 r n
  obtain ⟨u', hu'⟩ := key h2 r n
  exact congrFun (kummer_coefficients_unique hH hu hu') j

theorem HS_lin {R' : ℕ} {B : G.De → Fin R → PowerSeries G.CC} {N : Fin g → Fin R → PowerSeries G.CC}
    (h1 : hasHiggsComponents B N) (Φ : Matrix (Fin R') (Fin R) (PowerSeries G.CC)) (hΦ : ∀ (δ : G.De) i k, mapSeriesCoeffs δ (Φ i k) = Φ i k) :
    hasHiggsComponents (fun δ => Φ *ᵥ B δ) fun j => Φ *ᵥ N j := by
  obtain ⟨Y, hY⟩ := h1
  refine ⟨Φ *ᵥ Y, fun n => gaussField_eventually_mono (hY n) fun δ hδ r => ⟨fun j => ?_, ?_⟩⟩
  · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hΦ, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.dvd_sum fun l _ => ((hδ l).1 j).mul_left _
  · have : (Φ *ᵥ B δ) r - ∑ j, (Φ *ᵥ N j) r * C (G.zp (G.κ j δ)) - (mapSeriesCoeffs δ ((Φ *ᵥ Y) r) - (Φ *ᵥ Y) r) =
        ∑ l, Φ r l * (B δ l - ∑ j, N j l * C (G.zp (G.κ j δ)) - (mapSeriesCoeffs δ (Y l) - Y l)) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hΦ, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [this]
    exact Finset.dvd_sum fun l _ => (hδ l).2.mul_left _

theorem HS_eqv (hε : isCompatibleRootsOfUnity p (eps p)) (hH : EtaExistsUnique p) {B : G.De → Fin R → PowerSeries G.CC}
    {N : Fin g → Fin R → PowerSeries G.CC} (h1 : hasHiggsComponents B N) {σ : RingAut G.CC} {u : padicAbsGaloisGroup p} (hσ : G.IsIsometricAutomorphismOver σ u)
    (U : Matrix (Fin R) (Fin R) (PowerSeries G.CC)) (hU : ∀ (δ : G.De) i k, mapSeriesCoeffs δ (U i k) = U i k)
    (m : Fin R → PowerSeries G.CC) (h2 : G.HoldsOnOpenGaussSubgroup fun δ => ∀ δ' : G.De, (∀ a, δ'.1 (σ a) = σ (δ.1 a)) → ∀ r,
      B δ' r = (U *ᵥ fun l => rescaleMapHom σ (G.io (chi p u)) (B δ l)) r - (mapSeriesCoeffs δ' (m r) - m r)) (j : Fin g) :
    (U *ᵥ fun l => rescaleMapHom σ (G.io (chi p u)) (N j l)) = (C (G.io (chi p u)) : PowerSeries G.CC) • N j := by
  set χ := G.io (chi p u) with hχ
  let A := rescaleMapHom (σ : G.CC →+* G.CC) χ
  have χ0 : χ ≠ 0 := norm_pos_iff.mp (by rw [hχ, G.io_norm, norm_chi_eq_one]; exact one_pos)
  have e0 : (C χ : PowerSeries G.CC) * C χ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ χ0, map_one]
  have hA : ∀ {n f}, (X : PowerSeries G.CC) ^ n ∣ f → X ^ n ∣ A f := fun {n f} hf => X_pow_dvd_iff.mpr fun k hk => by
    rw [A_coeff, X_pow_dvd_iff.mp hf k hk, map_zero, mul_zero]
  have h3 : hasHiggsComponents B fun j => (C χ⁻¹ : PowerSeries G.CC) • (U *ᵥ fun l => A (N j l)) := by
    obtain ⟨Y, hY⟩ := h1
    refine ⟨(U *ᵥ fun l => A (Y l)) - m, fun n => gaussField_eventually_mono (eventually_exists_conj₂ hσ (gaussField_eventually_and (hY n) h2)) ?_⟩
    rintro δ' ⟨δ, e, h4, h5⟩ r
    have c1 : ∀ f, mapSeriesCoeffs δ' (A f) = A (mapSeriesCoeffs δ f) := fun f => PowerSeries.ext fun k => by
      rw [coeff_map, A_coeff, A_coeff, coeff_map, map_mul, map_pow]
      exact congrArg₂ (· * ·) (congrArg (· ^ k) (δ'.2.2 _ (pointMap_io_mem_FF G _))) (e _)
    have c2 : mapSeriesCoeffs δ' (C χ⁻¹) = C χ⁻¹ := by
      rw [map_C]
      exact congrArg C (δ'.2.2 _ (G.FF.inv_mem (pointMap_io_mem_FF G _)))
    have c3 : ∀ k, (C (G.zp (G.κ k δ')) : PowerSeries G.CC) = C χ * A (C (G.zp (G.κ k δ))) := fun k => by
      rw [rescaleMapHom_C, ← map_mul, kappa_conj_eq_cyclotomicChar_mul hε hσ e k, map_mul]
      refine congrArg (fun t => C (χ * t)) ?_
      refine ((hσ.2.1 _).trans (congrArg G.io ?_)).symm
      rw [← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
      exact congrFun (PadicInt.denseRange_natCast.equalizer (g := fun a => galoisExtendCompletion u ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι a))
        ((galoisExtendCompletion_continuous u).comp (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont) (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
        (funext fun n => by simp)) _
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_mul, map_sum, c1, c2, hU, ← mul_sub,
        ← Finset.sum_sub_distrib, ← map_sub]
      exact (Finset.dvd_sum fun l _ => (hA ((h4 l).1 k)).mul_left _).mul_left _
    · have : B δ' r - ∑ k, ((C χ⁻¹ : PowerSeries G.CC) • (U *ᵥ fun l => A (N k l))) r * C (G.zp (G.κ k δ')) -
          (mapSeriesCoeffs δ' (((U *ᵥ fun l => A (Y l)) - m) r) - ((U *ᵥ fun l => A (Y l)) - m) r) =
          ∑ l, U r l * A (B δ l - ∑ k, N k l * C (G.zp (G.κ k δ)) - (mapSeriesCoeffs δ (Y l) - Y l)) := by
        have c4 : ∀ k, ((C χ⁻¹ : PowerSeries G.CC) • (U *ᵥ fun l => A (N k l))) r * C (G.zp (G.κ k δ')) =
            ∑ l, U r l * (A (N k l) * A (C (G.zp (G.κ k δ)))) := fun k => by
          simp only [c3, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]
          linear_combination ((∑ l, U r l * A (N k l)) * A (C (G.zp (G.κ k δ)))) * e0
        rw [h5 δ' e r, Finset.sum_congr rfl fun k _ => c4 k, Finset.sum_comm]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, map_sub, map_sum, map_mul, c1, hU, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum, A]
        ring
      rw [this]
      exact Finset.dvd_sum fun l _ => (hA (h4 l).2).mul_left _
  have h6 := congrArg (fun v => (C χ : PowerSeries G.CC) • v) (congrFun (HS_uniq hH h1 h3) j)
  simp only [smul_smul, e0, one_smul] at h6
  exact h6.symm

end
end AbsoluteGrothendieck.W71.Ch
