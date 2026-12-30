import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FactorRegularityProof
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base}

theorem two_le_norm_of_ax (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : 2 ≤ nm p :=
  le_trans (hB.1 (pl p)) (Nat.le_self_pow p.1.2.2.pos.ne' _)

theorem fin_len (hB : B.toPlaces.HasBoundedNormMultiplicity) (N : ℕ) : {μ : B.P →₀ ℕ | len μ ≤ N}.Finite := by
  obtain ⟨M, hM⟩ := hB.2
  have hS : {p : B.P | nm p ≤ N}.Finite := by
    have e : {p : B.P | nm p ≤ N} ⊆ ⋃ m ∈ Finset.range (N + 1), {p : B.P | nm p = m} := by
      intro p hp
      simp only [Set.mem_iUnion]
      exact ⟨nm p, Finset.mem_range.2 (Nat.lt_succ_of_le hp), rfl⟩
    exact ((Finset.range (N + 1)).finite_toSet.biUnion fun m _ => (hM m).1).subset e
  refine (hS.toFinset.finsupp fun _ => Finset.range (N + 1)).finite_toSet.subset ?_
  intro μ hμ
  have key : ∀ p ∈ μ.support, nm p ^ μ p ≤ N := fun p hp =>
    le_trans (Finset.single_le_prod' (f := fun p => nm p ^ μ p)
      (fun q _ => Nat.one_le_pow _ _ (by have := two_le_norm_of_ax hB q; omega)) hp) hμ
  refine Finset.mem_finsupp_iff.2 ⟨?_, ?_⟩
  · intro p hp
    refine hS.mem_toFinset.2 ((Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _).trans (key p hp))
  · intro p _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_cases hp : p ∈ μ.support
    · exact ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (two_le_norm_of_ax hB p) _)).trans (key p hp)
    · simp [Finsupp.notMem_support_iff.1 hp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem diff_mono {l : E → B.P → ℂ} (hl : ∀ p, Differentiable ℂ fun v => l v p) (μ : B.P →₀ ℕ) :
    Differentiable ℂ fun v => mono (l v) μ := by
  simp only [mono, Finsupp.prod]
  induction μ.support using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    simp only [Finset.prod_insert hq]
    exact ((hl q).fun_pow (μ q)).fun_mul ih

theorem differentiable_cutE (hB : B.toPlaces.HasBoundedNormMultiplicity) {Y : ℝ} (hY : 0 < Y) {l : E → B.P → ℂ}
    (hl : ∀ p, Differentiable ℂ fun v => l v p) : Differentiable ℂ fun v => lengthTruncatedExponential (l v) Y := by
  have hf := fin_len hB ⌈Real.exp 1 * Y⌉₊
  have e : ∀ v, lengthTruncatedExponential (l v) Y =
      ∑ μ ∈ hf.toFinset, (η₀ (Real.log (len μ / Y)) : ℂ) * mono (l v) μ / fact μ := by
    intro v
    refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hc
    refine hμ ?_
    have h1 : Real.exp 1 * Y < len μ := by
      refine (Nat.le_ceil _).trans_lt ?_
      exact_mod_cast not_le.1 hc
    have h2 : 1 ≤ Real.log (len μ / Y) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hY).2 h1.le)
    have h3 : η₀ (Real.log (len μ / Y)) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h3]
  simp only [e]
  simp only [div_eq_mul_inv]
  exact Differentiable.fun_sum fun μ _ => ((diff_mono hl μ).const_mul _).mul_const _

theorem mono_smul (t : ℂ) (l : B.P → ℂ) (μ : B.P →₀ ℕ) :
    mono (t • l) μ = t ^ (μ.sum fun _ k => k) * mono l μ := by
  simp only [mono, Finsupp.prod, Finsupp.sum, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem diff_sReg (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) {l : E → B.P → ℂ}
    (hl : ∀ p, Differentiable ℂ fun v => l v p) (T : Finset B.P) (hT : ∀ v, ∀ p ∉ T, l v p = 0) :
    Differentiable ℂ fun v => sReg (l v) Y := by
  have hf : {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite :=
    (fin_len hB ⌈Y⌉₊).subset fun μ hμ => by
      have : (len μ : ℝ) ≤ ⌈Y⌉₊ := hμ.trans (Nat.le_ceil Y)
      exact_mod_cast this
  let s := hf.toFinset
  let dg : (B.P →₀ ℕ) → ℕ := fun μ => μ.sum fun _ k => k
  let c : E → (B.P →₀ ℕ) → ℂ := fun v μ => mono (l v) μ / fact μ
  have e : ∀ v t, eT (l v) Y t = ∑ μ ∈ s, t ^ dg μ * c v μ := by
    intro v t
    simp only [eT, finsum_eq_if]
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [if_pos (show (len μ : ℝ) ≤ Y from hf.mem_toFinset.1 hμ), mono_smul, mul_div_assoc]
    · intro μ hμ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_contra hc
      exact hμ (if_neg hc)
  have g : ∀ v t, gT (l v) Y t =
      ∑ μ ∈ s, ((∑ p ∈ T, l v p) * c v μ * t ^ dg μ - c v μ * dg μ * t ^ (dg μ - 1)) := by
    intro v t
    have hd : HasDerivAt (eT (l v) Y) (∑ μ ∈ s, dg μ * t ^ (dg μ - 1) * c v μ) t := by
      rw [show eT (l v) Y = fun t => ∑ μ ∈ s, t ^ dg μ * c v μ from funext (e v)]
      exact HasDerivAt.fun_sum fun μ _ => (hasDerivAt_pow (dg μ) t).mul_const _
    rw [gT, hd.deriv, e, tsum_eq_sum (hT v), Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  let J : ℕ → ℕ → ℂ := fun a b => ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) ^ a * (t : ℂ) ^ b
  have q : ∀ v, sReg (l v) Y = (∑ μ ∈ s, c v μ) + ∑ ν ∈ s, ∑ μ ∈ s,
      (c v ν * (∑ p ∈ T, l v p) * c v μ * J (dg ν) (dg μ) -
        c v ν * c v μ * dg μ * J (dg ν) (dg μ - 1)) := by
    intro v
    simp only [sReg, e, g, one_pow, one_mul]
    congr 1
    simp only [J, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => ∑ ν ∈ s, ∑ μ ∈ s,
      (c v ν * (∑ p ∈ T, l v p) * c v μ * ((1 - (t : ℂ)) ^ dg ν * (t : ℂ) ^ dg μ) -
        c v ν * c v μ * dg μ * ((1 - (t : ℂ)) ^ dg ν * (t : ℂ) ^ (dg μ - 1))))]
    · rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun ν _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun μ _ => ?_
          rw [intervalIntegral.integral_sub] <;> exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · exact fun μ _ => (by fun_prop : Continuous _).intervalIntegrable _ _
      · exact fun ν _ => (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro t _
      beta_reduce
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      ring
  have hc : ∀ μ, Differentiable ℂ fun v => c v μ := fun μ => by
    simp only [c, div_eq_mul_inv]
    exact (diff_mono hl μ).mul_const _
  have hS : Differentiable ℂ fun v => ∑ p ∈ T, l v p := Differentiable.fun_sum fun p _ => hl p
  simp only [q]
  exact (Differentiable.fun_sum fun μ _ => hc μ).add (Differentiable.fun_sum fun ν _ =>
    Differentiable.fun_sum fun μ _ => ((((hc ν).mul hS).mul (hc μ)).mul_const _).sub
      ((((hc ν).mul (hc μ)).mul_const _).mul_const _))

theorem diff_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) {a : E → B.P → ℂ} {u : E → ℂ}
    (ha : ∀ p, Differentiable ℂ fun v => a v p) (hu : Differentiable ℂ u) (p : B.P) :
    Differentiable ℂ fun v => sh (a v) (u v) p :=
  (ha p).mul (hu.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 (by have := two_le_norm_of_ax hB p; omega))))

theorem differentiable_pw {a b : E → B.P → ℂ} (ha : ∀ p, Differentiable ℂ fun v => a v p)
    (hb : ∀ p, Differentiable ℂ fun v => b v p) (p : B.P) :
    Differentiable ℂ fun v => pw (a v) (b v) p := (ha p).mul (hb (bar p))

variable (W : TowerWithFamilies B)

theorem differentiable_hv_mems (hB : B.toPlaces.HasBoundedNormMultiplicity) (κ : Kind B) {u : E → ℂ} (hu : Differentiable ℂ u) (p : B.P) :
    Differentiable ℂ fun v => hv W (kindPointMembers (κ, u v)) p := by
  rcases κ with π | ⟨π, π', z⟩
  · simpa [hv, kindPointMembers] using diff_sh hB (fun p => differentiable_const (W.dat π p)) hu p
  · simpa [hv, kindPointMembers] using (diff_sh hB (fun p => differentiable_const (W.dat π p)) hu p).fun_add
      (diff_sh hB (fun p => differentiable_const (W.dat π' p)) (hu.sub_const z) p)

theorem differentiable_hv_hmL (hB : B.toPlaces.HasBoundedNormMultiplicity) (κ : Kind B) {u : E → ℂ} (hu : Differentiable ℂ u) (p : B.P) :
    Differentiable ℂ fun v => hv W (hmL (κ, u v)) p := by
  rcases κ with π | ⟨π, π', z⟩
  · simpa [hv, hmL, kindPointMembers] using diff_sh hB (fun p => differentiable_const (W.dat (B.star π) p)) hu.neg p
  · simpa [hv, hmL, kindPointMembers] using
      (diff_sh hB (fun p => differentiable_const (W.dat (B.star π) p)) hu.neg p).fun_add
      (diff_sh hB (fun p => differentiable_const (W.dat (B.star π') p)) (hu.sub_const z).neg p)

theorem differentiable_chG (hB : B.toPlaces.HasBoundedNormMultiplicity) (κ : Kind B) {u : E → ℂ} (hu : Differentiable ℂ u) (p : B.P) :
    Differentiable ℂ fun v => chG W (κ, u v) p := by
  have h : ∀ (π : B.Form) {w : E → ℂ}, Differentiable ℂ w → Differentiable ℂ fun v => W.chg (π, w v) p :=
    fun π w hw => (diff_sh hB (fun p => differentiable_const (W.dat (B.star π) p)) hw.neg p).sub
      (diff_sh hB (fun p => differentiable_const (W.dat π p)) hw p)
  rcases κ with π | ⟨π, π', z⟩
  · simpa [chG, TowerWithFamilies.J, kindPointMembers] using h π hu
  · simpa [chG, TowerWithFamilies.J, kindPointMembers] using (h π hu).fun_add (h π' (hu.sub_const z))

theorem differentiable_pairing_of_finite_support {a b : E → B.P → ℂ} (ha : ∀ p, Differentiable ℂ fun v => a v p)
    (hb : ∀ p, Differentiable ℂ fun v => b v p) (T : Finset B.P) (hT : ∀ v, ∀ p ∉ T, a v p = 0) :
    Differentiable ℂ fun v => pr (a v) (b v) := by
  have e : ∀ v, pr (a v) (b v) = ∑ p ∈ T, a v p * b v (bar p) :=
    fun v => tsum_eq_sum fun p hp => by simp [hT v p hp]
  simp only [e]
  exact Differentiable.fun_sum fun p _ => (ha p).mul (hb (bar p))

theorem factorRegularity_holds : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire := by
  intro _ B W hB Y κ κ₁ hY
  refine ⟨?_, fun a ha => ?_⟩
  · have hα : Differentiable ℂ fun v : ℂ × ℂ × ℂ => v.1 := differentiable_fst
    have hs : Differentiable ℂ fun v : ℂ × ℂ × ℂ => v.2.1 := differentiable_fst.comp differentiable_snd
    have hs₁ : Differentiable ℂ fun v : ℂ × ℂ × ℂ => v.2.2 := differentiable_snd.comp differentiable_snd
    have m := diff_sh hB (differentiable_hv_mems W hB κ hs) hα
    have n := diff_sh hB (differentiable_hv_hmL W hB κ hs) hα
    have m₁ := differentiable_hv_mems W hB κ₁ hs₁
    have n₁ := differentiable_hv_hmL W hB κ₁ hs₁
    have hd : ∀ {a b : ℂ × ℂ × ℂ → B.P → ℂ}, (∀ p, Differentiable ℂ fun v => a v p) →
        (∀ p, Differentiable ℂ fun v => b v p) → Differentiable ℂ fun v => denReg (a v) (b v) Y :=
      fun {a b} ha hb => by
        have h1 := differentiable_cutE hB hY (l := fun v => -pw (a v) (b v)) fun p => (differentiable_pw ha hb p).neg
        exact h1.mul ((h1.mul (differentiable_cutE hB hY (differentiable_pw ha hb))).const_sub 2)
    exact (((differentiable_cutE hB hY (differentiable_pw n n₁)).mul (differentiable_cutE hB hY (differentiable_pw m m₁))).mul
      (hd m n₁)).mul (hd n m₁)
  · have hα : Differentiable ℂ fun v : ℂ × ℂ => v.1 := differentiable_fst
    have hs : Differentiable ℂ fun v : ℂ × ℂ => v.2 := differentiable_snd
    have hac : ∀ p, Differentiable ℂ fun _ : ℂ × ℂ => a p := fun p => differentiable_const _
    have hA := diff_sh hB hac hα
    have hC := differentiable_chG W hB κ hs
    have hz : ∀ p ∉ ha.toFinset, a p = 0 := fun p hp => by simpa using hp
    refine ⟨?_, ?_, differentiable_pairing_of_finite_support hac (diff_sh hB hC hα) ha.toFinset fun _ => hz⟩
    · exact (diff_sReg hB Y (differentiable_pw hA (differentiable_hv_hmL W hB κ hs)) ha.toFinset
        fun v p hp => by simp [pw, sh, hz p hp]).mul
        (diff_sReg hB Y (l := fun v : ℂ × ℂ => -pw (sh a v.1) (hv W (kindPointMembers (κ, v.2))))
          (fun p => (differentiable_pw hA (differentiable_hv_mems W hB κ hs) p).neg) ha.toFinset
          fun v p hp => by simp [pw, sh, hz p hp])
    · exact (differentiable_pairing_of_finite_support hA hC ha.toFinset fun v p hp => by simp [sh, hz p hp]).cexp

end ArtinGaloisProofs.FactorRegularityProof
