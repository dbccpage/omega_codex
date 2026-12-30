import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.SubstitutionNorm

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {σ R S : Type} [CommRing R] [CommRing S]

def ee (q n : ℕ) : ℕ := q ^ n - 1 - n
theorem ghostExponent_add_succ_eq_pow (n : ℕ) : ee q n + n + 1 = q ^ n := by
  have : n < q ^ n := Nat.lt_pow_self hq.out.one_lt
  unfold ee; omega
theorem ghostExponent_sub_add {i j : ℕ} (h : j < i) : ee q (i - j) + (ee q j + j) * q ^ (i - j) = ee q i + j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have a := ghostExponent_add_succ_eq_pow (q := q) n
  have b := ghostExponent_add_succ_eq_pow (q := q) j
  have c := ghostExponent_add_succ_eq_pow (q := q) (j + n)
  rw [pow_add, ← b, Nat.succ_mul] at c
  rw [Nat.add_sub_cancel_left]
  omega
def scaledWittComponent (q : ℕ) (u : ℕ → R) : ℕ → R
  | i => (q : R) ^ ee q i * u i - ∑ j : Fin i, (q : R) ^ ee q (i - j) * scaledWittComponent q u j ^ q ^ (i - j)
omit hq in
theorem scaledWittComponent_eq (u : ℕ → R) (i : ℕ) :
    scaledWittComponent q u i = (q : R) ^ ee q i * u i - ∑ j ∈ Finset.range i, (q : R) ^ ee q (i - j) * scaledWittComponent q u j ^ q ^ (i - j) := by
  rw [scaledWittComponent, Finset.sum_range]
theorem map_ghostInverse_eq_pow_mul_coeff (f : R →+* S) (u : ℕ → R) (x : WittVector q S) (h : ∀ l < w, f (u l) = ghostComponent l x) (i : ℕ) :
    i < w → f (scaledWittComponent q u i) = (q : S) ^ (ee q i + i) * x.coeff i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [scaledWittComponent_eq, map_sub, map_mul, h i hi, gh_eq, map_sum, map_pow, map_natCast, mul_add, Finset.mul_sum, pow_add, mul_assoc,
      sub_eq_iff_eq_add']
    refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    rw [map_mul, map_pow, map_pow, map_natCast, ih j hj (hj.trans hi), mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ghostExponent_sub_add hj]
theorem ghostComponent_mk_ghostInverse (u : ℕ → R) (l : ℕ) : ghostComponent l (WittVector.mk q fun i => q * scaledWittComponent q u i) = (q : R) ^ q ^ l * u l := by
  rw [gh_eq, coeff_mk, scaledWittComponent_eq u l, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, add_sub_left_comm, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero, ← ghostExponent_add_succ_eq_pow l]
  · ring
  · intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hj).le
    rw [Nat.add_sub_cancel_left, mul_pow]
    nth_rw 1 [← ghostExponent_add_succ_eq_pow n]
    ring
omit hq in
theorem ghostInverse_mem_filtration {D : ℕ → AddSubgroup R} (hD : Fil D) (u : ℕ → R) (h : ∀ l < w, u l ∈ D (1 * q ^ l)) (i : ℕ) :
    i < w → scaledWittComponent q u i ∈ D (1 * q ^ i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [scaledWittComponent_eq]
    refine sub_mem (hD.nat (h i hi) _ _) (sum_mem fun j hj => hD.nat ?_ _ _)
    have hj := Finset.mem_range.1 hj
    have := hD.pow (ih j hj (hj.trans hi)) (q ^ (i - j))
    rwa [mul_left_comm, ← pow_add, Nat.sub_add_cancel hj.le] at this
theorem seminorm_scaledWittComponent_le (N : RingSeminorm R) (h1 : N 1 ≤ 1) (u : ℕ → R) (h : ∀ l, N (u l) ≤ 1) (i : ℕ) : N (scaledWittComponent q u i) ≤ q ^ (ee q i + i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have a := coeffNorm_mul_le₂ N (coeffNorm_pow_le₂ N h1 (seminorm_natCast_le N h1 q) (ee q i)) (h i)
    have b : N (∑ j ∈ Finset.range i, (q : R) ^ ee q (i - j) * scaledWittComponent q u j ^ q ^ (i - j)) ≤ q ^ ee q i * ∑ j ∈ Finset.range i, (q : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine (coeffNorm_sum_le₂ N _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      rw [← pow_add, ← ghostExponent_sub_add hj, pow_add, pow_mul]
      exact coeffNorm_mul_le₂ N (coeffNorm_pow_le₂ N h1 (seminorm_natCast_le N h1 q) _) (coeffNorm_pow_le₂ N h1 (ih j hj) _)
    have c := mul_le_mul_of_nonneg_left (geo (q := q) i) (by positivity : (0 : ℝ) ≤ q ^ ee q i)
    rw [scaledWittComponent_eq, pow_add]
    exact (coeffNorm_sub_le N _ _).trans (by linarith)

variable (q w σ R) in
def ghostSubstitutionHom : Pu w σ R →ₐ[R] Pu w σ R := aeval fun x => q * scaledWittComponent q (UU q w R x.1).coeff x.2
variable (q w σ R) in
def scale₃ : Pu w σ R →ₐ[R] Pu w σ R := aeval fun x => (q : Pu w σ R) ^ wt q w x * X x
omit hq in
theorem weightScale_monomial (m) (a : R) : scale₃ q w σ R (monomial m a) = monomial m ((q : R) ^ Finsupp.weight (wt q w) m * a) := by
  rw [scale₃, aeval_monomial, monomial_eq, algebraMap_eq, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, Finsupp.prod, map_mul, map_pow,
    map_natCast, ← Finset.prod_pow_eq_pow_sum, mul_comm _ (C a), mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (m i)]
omit hq in
theorem coeff_weightScale (p : Pu w σ R) (m) : (scale₃ q w σ R p).coeff m = (q : R) ^ Finsupp.weight (wt q w) m * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m' a =>
    rw [weightScale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p p' h h' => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, h, h', mul_add]
theorem gamma_comp_zeta_eq_weightScale : (gam q w σ R).comp (ghostSubstitutionHom q w σ R) = scale₃ q w σ R := by
  refine algHom_ext fun x => ?_
  have := map_ghostInverse_eq_pow_mul_coeff (w := w) (gam q w σ R : Pu w σ R →+* Pu w σ R) (UU q w R x.1).coeff (UU q w R x.1)
    (fun l hl => by rw [universalWitt_coeff _ hl]; exact aeval_X _ _) x.2 x.2.2
  rw [universalWitt_coeff _ x.2.2, RingHom.coe_coe] at this
  rw [AlgHom.comp_apply, ghostSubstitutionHom, aeval_X, scale₃, aeval_X, map_mul, map_natCast, this, wt, ← ghostExponent_add_succ_eq_pow, pow_succ', mul_assoc]
theorem zeta_comp_gamma_eq_weightScale : (ghostSubstitutionHom q w σ R).comp (gam q w σ R) = scale₃ q w σ R := by
  refine algHom_ext fun x => ?_
  have := gh_congr (x := WittVector.map (ghostSubstitutionHom q w σ R : Pu w σ R →+* Pu w σ R) (UU q w R x.1))
    (y := WittVector.mk q fun i => q * scaledWittComponent q (UU q w R x.1).coeff i)
    (sub_mem_verschiebungIdeal_iff.2 fun i hi => by rw [map_coeff, universalWitt_coeff _ hi]; exact aeval_X _ _) x.2.2
  rw [gh_map, ghostComponent_mk_ghostInverse, universalWitt_coeff _ x.2.2, RingHom.coe_coe] at this
  rw [AlgHom.comp_apply, gam, aeval_X, scale₃, aeval_X, this]
  rfl

theorem ghostStatement_holds : GhostStmt q w := by
  intro σ R _ _ _
  refine ⟨weightedTotalDegree_aeval_le (wt q w) (fun x => ghostComponent x.2 (UU q w R x.1)) fun x => FD.gh (isFiltration_weightedDegreeSubgroup _) (filtered_weightedDegree_universalWitt x.1) x.2.2, fun h => (injective_iff_map_eq_zero _).2 fun p hp => ?_,
    fun S _ f p => ?_, fun m => ⟨ghostSubstitutionHom q w σ R (monomial m 1), ?_, ?_, fun N h1 => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun m => eq_zero_of_pow_mul_of_torsionFree h (Finsupp.weight (wt q w) m) _ ?_
    rw [← coeff_weightScale, ← zeta_comp_gamma_eq_weightScale, AlgHom.comp_apply, hp, map_zero]
    rfl
  · induction p using MvPolynomial.induction_on with
    | C a => rw [map_C, algHom_C, algHom_C, algebraMap_eq, algebraMap_eq, map_C]
    | add p p' h1 h2 => simp only [map_add, h1, h2]
    | mul_X p x h1 => rw [map_mul, map_mul, map_mul, map_mul, h1, map_X, gam, gam, aeval_X, aeval_X, ← gh_map, map_universalWitt]
  · refine (weightedTotalDegree_aeval_le (wt q w) (fun x : σ × Fin w => (q : Pu w σ R) * scaledWittComponent q (UU q w R x.1).coeff x.2) (fun x => ?_) _).trans (mem_weightedDegreeSubgroup.1 (monomial_mem_weightedDegreeSubgroup _ m 1))
    have := (isFiltration_weightedDegreeSubgroup _).nat (ghostInverse_mem_filtration (isFiltration_weightedDegreeSubgroup _) _ (filtered_weightedDegree_universalWitt (q := q) (R := R) x.1) x.2 x.2.2) q 1
    rwa [pow_one] at this
  · rw [← AlgHom.comp_apply, gamma_comp_zeta_eq_weightScale, weightScale_monomial, mul_one]
  · have h1' : coeffL1Seminorm (σ × Fin w) N 1 ≤ 1 := by rwa [coeffL1Seminorm_one]
    rw [ghostSubstitutionHom, gam, aeval_monomial, aeval_monomial, map_one, one_mul, one_mul]
    refine ⟨sn_mono (coeffL1Seminorm _ N) h1' _ (wt q w) _ (fun x => ?_) m, sn_mono (coeffL1Seminorm _ N) h1' _ (wt q w) _ (fun x => coeffL1Seminorm_ghost_universalWitt_le N h1 _ _) m⟩
    rw [wt, ← ghostExponent_add_succ_eq_pow, pow_succ']
    refine coeffNorm_mul_le₂ _ (seminorm_natCast_le _ h1' q) (seminorm_scaledWittComponent_le _ h1' _ (fun j => ?_) _)
    rw [UU, coeff_mk]
    split_ifs
    · rwa [coeffL1Seminorm_X]
    · rw [map_zero]; exact zero_le_one
end MumfordTateTateForms.AW
