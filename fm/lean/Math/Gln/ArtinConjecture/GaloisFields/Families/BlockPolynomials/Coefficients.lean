import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.OperatorScalars
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B} (c : Coef B) [CanP] {H : Type}

theorem absNorm_eq_of_liesOver_auxiliary {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : PlaceLiesAbove w (D.q i n)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (D.q i n).asIdeal := by
  have := w.isMaximal
  have := (D.q i n).isMaximal
  haveI : w.asIdeal.LiesOver (D.q i n).asIdeal := ⟨by rw [← under_q h]; rfl⟩
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (D.q i n).asIdeal (D.q i n).isPrime (D.q i n).ne_bot,
    Ideal.inertiaDeg'_algebraMap, ← Ideal.inertiaDeg_eq_of_isMaximal (D.q i n).asIdeal w.asIdeal, inert_one h, pow_one]

theorem norm_p : ‖(B.p : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_p

theorem tendsto_qw_one (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) :
    Tendsto (fun n => (qw (w n) : Ql B.p)) NatHyperfilter₂ (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : Tendsto (fun n : ℕ => ((B.p : ℝ)⁻¹) ^ n) NatHyperfilter₂ (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)))).mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hp
  filter_upwards [hw] with n hn
  have h1 : (((Ideal.absNorm (w n).asIdeal : ℤ) - 1 : ℤ) : ZMod (B.p ^ n)) = 0 := by
    rw [absNorm_eq_of_liesOver_auxiliary hn]; push_cast; rw [D.qnorm i n, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : (qw (w n) : Ql B.p) - 1 = (B.p : Ql B.p) ^ n * (k : Ql B.p) := by
    rw [qw]
    have := congrArg (fun z : ℤ => (z : Ql B.p)) hk
    push_cast at this
    exact this
  rw [h2, norm_mul, norm_pow, norm_p]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ k)

theorem tendsto_blockNormalizingCoeff (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) (pl : Bool) (j : ℕ) :
    Tendsto (fun n => cf (w n) pl j) NatHyperfilter₂ (𝓝 ((-1) ^ j : Ql B.p)) := by
  conv => arg 3; rw [← mul_one ((-1 : Ql B.p) ^ j)]
  refine Tendsto.const_mul _ ?_
  cases pl
  · simpa using (tendsto_qw_one i w hw).pow (j * (j + 1) / 2)
  · simpa using (tendsto_qw_one i w hw).zpow₀ (((j * (j - 1) / 2 : ℕ) : ℤ) - (j * B.b : ℕ)) (Or.inl one_ne_zero)

theorem natDeg_one_sub {R : Type} [CommRing R] (a : R) : (1 - C a * X).natDegree ≤ 1 := by compute_degree

theorem reflect_prod_one_sub_C_mul_X {K ι : Type} [Field K] (a : ι → K) :
    ∀ s : Finset ι, (∀ j ∈ s, a j ≠ 0) →
      (∏ j ∈ s, (1 - C (a j) * X)).natDegree ≤ s.card ∧
      (∏ j ∈ s, (1 - C (a j) * X)).reflect s.card = C (∏ j ∈ s, -a j) * ∏ j ∈ s, (1 - C (a j)⁻¹ * X) := by
  intro s
  induction s using Finset.induction with
  | empty => intro _; simp [reflect_one]
  | insert k s hk ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, add_comm s.card 1]
    refine ⟨natDegree_mul_le.trans (add_le_add (natDeg_one_sub _) h1), ?_⟩
    rw [reflect_mul _ _ (natDeg_one_sub _) h1, h2, Finset.prod_insert hk, Finset.prod_insert hk]
    have h3 : (1 - C (a k) * X).reflect 1 = C (-a k) * (1 - C (a k)⁻¹ * X) := by
      rw [reflect_sub, reflect_one, reflect_C_mul, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul,
        mul_inv_cancel₀ (hs k (Finset.mem_insert_self k s)), pow_one]
      simp [reflect]
      ring
    rw [h3, map_mul]
    ring

theorem coeff_prod_inv_mul_coeff_card {K ι : Type} [Field K] (a : ι → K) (s : Finset ι) (ha : ∀ j ∈ s, a j ≠ 0) (j : ℕ) :
    (∏ k ∈ s, (1 - C (a k)⁻¹ * X)).coeff j * (∏ k ∈ s, (1 - C (a k) * X)).coeff s.card =
      if j ≤ s.card then (∏ k ∈ s, (1 - C (a k) * X)).coeff (s.card - j) else 0 := by
  obtain ⟨h1, h2⟩ := reflect_prod_one_sub_C_mul_X a s ha
  have := congrArg (fun P => P.coeff j) h2
  simp only [coeff_C_mul, coeff_reflect] at this
  rw [prod_top, mul_comm, ← this]
  split_ifs with h
  · rw [revAt_le h]
  · rw [show revAt s.card j = j from revAt_eq_self_of_lt (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_hi {R ι : Type} [CommRing R] (a : ι → R) (s : Finset ι) (j : ℕ) (hj : s.card < j) :
    (∏ k ∈ s, (1 - C (a k) * X)).coeff j = 0 := by
  refine coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt (lt_of_le_of_lt ?_ hj))
  simpa using Finset.sum_le_sum fun k (_ : k ∈ s) => natDeg_one_sub (a k)

theorem card_hi : (Finset.univ.filter fun j : Fin D.N => B.b + 1 ≤ j.val).card = B.b := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D.N))) (p := fun j => j.val < B.b + 1)
  rw [card_lo, Finset.card_univ, Fintype.card_fin] at h
  have : (Finset.univ.filter fun j : Fin D.N => B.b + 1 ≤ j.val) = Finset.univ.filter fun j : Fin D.N => ¬ j.val < B.b + 1 :=
    Finset.filter_congr fun j _ => not_lt.symm
  rw [this]
  have := B.hp
  have e : D.N = B.p := rfl
  omega

variable {c}
variable {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0)

theorem at_ev {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hx : 𝓕.Appr χ x Fs) {i : Fin D.r}
    {w : ℕ → RamanujanSelberg.Pl D.K} (hw : OvR D i w) : ∀ᶠ n in NatHyperfilter₂, At χ (Fs n) i n (w n) := by
  obtain ⟨f, hf, -⟩ := hx.2.1
  filter_upwards [hw, hf, hyperfilter_le_cofinite (Filter.eventually_cofinite_ne 0)] with n h1 h2 h3
  exact ⟨h2.1, h3, h1⟩

theorem tendsto_algebraMap_padicComplex_iff {a : ℕ → Ql B.p} {b : Ql B.p} :
    Tendsto (fun n => algebraMap (Ql B.p) ℂ_[B.p] (a n)) NatHyperfilter₂ (𝓝 (algebraMap (Ql B.p) ℂ_[B.p] b)) ↔ Tendsto a NatHyperfilter₂ (𝓝 b) :=
  ((algebraMap_isometry (Ql B.p) ℂ_[B.p]).isEmbedding.tendsto_nhds_iff).symm

theorem vals (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hA : WeightRingProperties) (h0 : UltrapowerFamilyRingProperties) (h1 : ScalarOperatorValueTheorem) (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) :
    ∃ h : Bool → ℕ → 𝓕.TT, ∀ pl j, j ≤ top B.b pl → ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r →
      ∀ (Φ : ∀ n, (LocalCorrespondence.lf (w n)).W) (U : ∀ n, Fin D.N → WD (LocalCorrespondence.lf (w n)) 1),
        (∀ᶠ n in NatHyperfilter₂, IsPi ar i n (w n) (Φ n) ∧ Blocks r (Φ n) (Fs n) (U n)) →
        Tendsto (fun n => zv i n (w n) (Φ n) (U n) pl j) NatHyperfilter₂ (𝓝 (x (h pl j))) := by
  have key : ∀ pl j, ∃ t : 𝓕.TT, j ≤ top B.b pl → 𝓕.Val m (limitPlaceOperator c C w pl j m) (𝓕.toW t) := by
    intro pl j
    by_cases hj : j ≤ top B.b pl
    · obtain ⟨⟨a, ha, -⟩, h3⟩ := h1 B D c C.loci φ0 𝓕 m hm _ (scalar c hC hS hA h9 hm i w hw pl j hj)
      obtain ⟨t, rfl⟩ := h3 (Eventually.of_forall fun n => ⟨_, rfl⟩) a ha
      exact ⟨t, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose h hh using key
  refine ⟨h, fun pl j hj χ x Fs hx ar ε r hL Φ U hU => ?_⟩
  obtain ⟨X, hX, -⟩ := (h0 B D c C.loci φ0 𝓕).2.2.2.2.1 χ x hx.1
  have := hh pl j hj χ x Fs X (fun n => algebraMap (Ql B.p) ℂ_[B.p] (zv i n (w n) (Φ n) (U n) pl j)) hx hX (by
    filter_upwards [at_ev 𝓕 hx hw, hU] with n hn hn'
    exact actsBy_limitPlaceOperator c hC hS hA h9 hm hn hx.1.2.1 hL hn'.1 hn'.2 pl j hj)
  rw [hX.1] at this
  exact tendsto_algebraMap_padicComplex_iff.1 (ArtinSoluble.Ultra.hasLim_const_iff.1 this)

end ArtinGaloisProofs.F8_blocks
