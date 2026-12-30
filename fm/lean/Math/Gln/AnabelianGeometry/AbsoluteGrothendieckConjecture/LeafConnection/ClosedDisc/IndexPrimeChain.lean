import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.InductionInvariant

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
open AbsoluteGrothendieck.UltrametricPolydiscs hiding ex
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  [CompleteSpace CC] [IsAlgClosed CC] {m : ℕ} {r : Fin (m + 1) → ℝ}

theorem exists_nsmul_add_of_mem_sup_zmultiples {V : Type} [AddCommGroup V] {L : AddSubgroup V} {a b : V} (hpa : p • a ∈ L)
    (hb : b ∈ L ⊔ AddSubgroup.zmultiples a) : ∃ l ∈ L, ∃ n : ℕ, b = n • a + l := by
  obtain ⟨l, hl, _, ⟨n, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hb
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨l + (n / p) • (p • a), add_mem hl (zsmul_mem hpa _), (n % p).toNat, ?_⟩
  have h1 : ((n % p).toNat : ℤ) = n % p := Int.toNat_of_nonneg (Int.emod_nonneg n hp0)
  have h2 : n • a = (n % p) • a + (n / p) • (p • a) := by
    rw [← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_ediv_mul]
  rw [← natCast_zsmul, h1]
  simp only [h2]
  abel

theorem expSumsEqTateAlgebra_sup_zmultiples (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : ∀ i, 0 < r i) {M L : AddSubgroup (Fin (m + 1) → CC)}
    (hM : ∀ y ∈ M, y ∉ expConvergencePolydisc p CC (fun i => (hr i).le) → ∃ i, expConvergenceRadius p < r i * ‖y i‖)
    (hT : M ⊓ expConvergencePolydisc p CC (fun i => (hr i).le) ≤ L) (hL : L ≤ M) {a : Fin (m + 1) → CC} (haM : a ∈ M)
    (ha : a ∉ L) (hpa : p • a ∈ L) (htor : ∃ k : ℕ, p ^ k • (p • a) ∈ expConvergencePolydisc p CC fun i => (hr i).le)
    {Z : Fin (m + 1) → PS m CC} (hI : expSumsEqTateAlgebra r L Z) :
    ∃ Z' : Fin (m + 1) → PS m CC, expSumsEqTateAlgebra r (L ⊔ AddSubgroup.zmultiples a) Z' := by
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hP := extendsPadicNorm_of_norm_prime₂ hp
  have hp1 : ‖(p : CC)‖ < 1 := by
    rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨F, hF, hTri⟩ := hI.law
  obtain ⟨c, hc, hsur⟩ := hI.sur
  have hZ : HasSubst Z := hI.coord.hasSubst
  obtain ⟨ps, hps, hps1, eps⟩ := hI.inn _ hpa 1 1 (gaussLe_one₂ r)
  rw [mul_one, expSeries_nsmul] at eps
  obtain ⟨k, hk⟩ := htor
  obtain ⟨θ, hθ, hθ'⟩ := exists_polydiscBound_exp_sub_one_lt_one hP hr0 ((mem_expConvergencePolydisc hr0).1 hk)
  obtain ⟨s, -, hs1, er⟩ := hI.inn 0 (zero_mem _) _ _ hθ'
  have e2 : ps ^ p ^ k - 1 = s := hI.coord.inj (by
    rw [subst_sub hZ, subst_pow hZ, mvPowerSeries_subst_one₂ hZ, ← eps, ← er, expSeries_zero₂, one_mul, expSeries_nsmul,
      expSeries_nsmul])
  have hps2 : gn (ps - 1) < 1 := gaussNorm_sub_one_lt_of_pow_prime_pow hp1 hps hps1 k (by rw [e2]; exact hs1.trans_lt hθ)
  have hno : ∀ y : PS m CC, IsInUnitTateAlgebra y → ex a ≠ subst Z y := fun y hy e =>
    exp_notMem_boundedExpSums hP hr hM hT hL haM ha (e ▸ hsur y hy)
  obtain ⟨Z', F', A, j, β, q', e, hZ', hF', hTri', hA, he, he1, ee, -, hq, hq1, eZ, hdiv⟩ :=
    stepProperties_holds₄ p CC (m + 1) Z F (ex a) ps hp hI.coord hF hTri (constantCoeff_expSeries₃ a) (exp_add_variables a) hps
      hps2 eps hno
  have sZ' : HasSubst Z' := hZ'.hasSubst
  have sA : HasSubst A := hasSubst_of_constantCoeff_zero fun i => (hA i).2.2.1
  have hcomp : ∀ f : PS m CC, subst Z' (subst A f) = subst Z f := fun f => by
    rw [subst_comp_subst_apply sA sZ']
    congr 1
    funext i
    exact (hA i).2.2.2.symm
  have haL : a ∈ L ⊔ AddSubgroup.zmultiples a :=
    AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)
  refine ⟨Z', hZ', ⟨F', hF', hTri'⟩, ?_, fun b hb f K hf => ?_⟩
  · have r0 : (ex a : PS m CC) ∈ boundedExpSums r (L ⊔ AddSubgroup.zmultiples a) 1 := by
      have := exp_mul_mem_boundedExpSums haL (gaussLe_one₂ r)
      rwa [mul_one] at this
    have r1 : ex a * subst Z q' - 1 ∈ boundedExpSums r (L ⊔ AddSubgroup.zmultiples a) (max c 1) := by
      refine sub_mem (boundedExpSums_mono₂ le_rfl ?_ (mul_mem_boundedExpSums₂ hr0 r0 (boundedExpSums_mono₂ le_sup_left le_rfl (hsur q' hq)))) ?_
      · rw [one_mul]
        exact (mul_le_of_le_one_right hc hq1).trans (le_max_left _ _)
      · exact mem_boundedExpSums_of_polydiscBound _ (gaussLe_mono (gaussLe_one₂ r) (le_max_right _ _))
    have r2 : Z' j ∈ boundedExpSums r (L ⊔ AddSubgroup.zmultiples a) (max (‖β⁻¹‖ * max c 1) 1) := by
      rw [eZ]
      exact boundedExpSums_mono₂ le_rfl (le_max_left _ _) (mul_mem_boundedExpSums₂ hr0 (mem_boundedExpSums_of_polydiscBound _ (gaussLe_C _)) r1)
    set d : ℝ := max (‖β⁻¹‖ * max c 1) 1 with hd
    have hd1 : 1 ≤ d := le_max_right _ _
    have hd0 : 0 ≤ d := zero_le_one.trans hd1
    refine ⟨d ^ p * c, mul_nonneg (pow_nonneg hd0 _) hc, fun f hf => ?_⟩
    obtain ⟨h, hh, ef⟩ := hdiv f hf
    have e3 : subst Z' f = ∑ l : Fin p, Z' j ^ (l : ℕ) * subst Z (h l) := by
      rw [ef, ← coe_substAlgHom sZ', map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, coe_substAlgHom, subst_X sZ', hcomp]
    rw [e3]
    refine sum_mem fun l _ => boundedExpSums_mono₂ le_rfl ?_
      (mul_mem_boundedExpSums₂ hr0 (pow_mem_boundedExpSums hr0 r2 l) (boundedExpSums_mono₂ le_sup_left le_rfl (hsur _ (hh l).1)))
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ hd1 l.2.le) (mul_le_mul_of_nonneg_left (hh l).2 hc)
      (mul_nonneg hc (gaussNorm_nonneg₂ _)) (pow_nonneg hd0 _)
  · obtain ⟨l, hl, n, rfl⟩ := exists_nsmul_add_of_mem_sup_zmultiples hpa hb
    obtain ⟨f', hf', hf1, ef⟩ := hI.inn l hl f K hf
    obtain ⟨s1, s2⟩ := isInUnitTateAlgebra_subst_and_gaussNorm_le (fun i => (hA i).2.2.1) (fun i => (hA i).1) (fun i => (hA i).2.1) hf'
    refine ⟨e ^ n * subst A f', (he.pow n).mul s1, ?_, ?_⟩
    · rw [gaussNorm_mul₂ (he.pow n) s1, gaussNorm_pow₂ he]
      exact (mul_le_of_le_one_left (gaussNorm_nonneg₂ _) (pow_le_one₀ (gaussNorm_nonneg₂ _) he1)).trans
        (s2.trans hf1)
    · rw [expSeries_add, expSeries_nsmul, mul_assoc, ef, subst_mul sZ', subst_pow sZ', hcomp, ← ee]

theorem expSumsEqTateAlgebra_adjoin (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : ∀ i, 0 < r i) {M : AddSubgroup (Fin (m + 1) → CC)}
    (hM : ∀ y ∈ M, y ∉ expConvergencePolydisc p CC (fun i => (hr i).le) → ∃ i, expConvergenceRadius p < r i * ‖y i‖)
    (htor : ∀ y ∈ M, ∃ k : ℕ, p ^ k • y ∈ expConvergencePolydisc p CC fun i => (hr i).le) (k : ℕ) :
    ∀ {L : AddSubgroup (Fin (m + 1) → CC)}, M ⊓ expConvergencePolydisc p CC (fun i => (hr i).le) ≤ L → L ≤ M →
    ∀ {a : Fin (m + 1) → CC}, a ∈ M → p ^ k • a ∈ L → ∀ {Z : Fin (m + 1) → PS m CC}, expSumsEqTateAlgebra r L Z →
    ∃ (L' : AddSubgroup (Fin (m + 1) → CC)) (Z' : Fin (m + 1) → PS m CC),
      L ≤ L' ∧ a ∈ L' ∧ L' ≤ M ∧ expSumsEqTateAlgebra r L' Z' := by
  induction k with
  | zero =>
    intro L _ hL a _ hk Z hI
    exact ⟨L, Z, le_rfl, by simpa using hk, hL, hI⟩
  | succ k ih =>
    intro L hT hL a han hk Z hI
    have hpn : p • a ∈ M := nsmul_mem han p
    obtain ⟨L1, Z1, h1, hp1, hL1, hI1⟩ := ih hT hL hpn (by rwa [smul_smul, ← pow_succ]) hI
    by_cases ha : a ∈ L1
    · exact ⟨L1, Z1, h1, ha, hL1, hI1⟩
    · obtain ⟨Z2, hI2⟩ := expSumsEqTateAlgebra_sup_zmultiples hp hr hM (hT.trans h1) hL1 han ha hp1 (htor _ hpn) hI1
      exact ⟨_, Z2, h1.trans le_sup_left,
        AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a),
        sup_le hL1 ((AddSubgroup.zmultiples_le_of_mem han)), hI2⟩

theorem expSumsEqTateAlgebra_adjoin_finset (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : ∀ i, 0 < r i) {v : Fin (m + 1) → CC}
    (hv : ∀ i, ‖v i‖ = r i) {M : AddSubgroup (Fin (m + 1) → CC)}
    (hM : ∀ y ∈ M, y ∉ expConvergencePolydisc p CC (fun i => (hr i).le) → ∃ i, expConvergenceRadius p < r i * ‖y i‖)
    (htor : ∀ y ∈ M, ∃ k : ℕ, p ^ k • y ∈ expConvergencePolydisc p CC fun i => (hr i).le) {ι : Type} (b : ι → Fin (m + 1) → CC)
    (hb : ∀ l, b l ∈ M) (s : Finset ι) : ∃ (L : AddSubgroup (Fin (m + 1) → CC)) (Z : Fin (m + 1) → PS m CC),
      M ⊓ expConvergencePolydisc p CC (fun i => (hr i).le) ≤ L ∧ (∀ l ∈ s, b l ∈ L) ∧ L ≤ M ∧ expSumsEqTateAlgebra r L Z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, le_rfl, by simp, inf_le_left, expSumsEqTateAlgebra_rescaledCoordinates (extendsPadicNorm_of_norm_prime₂ hp) hr hv inf_le_right⟩
  | insert a s _ ih =>
    obtain ⟨L, Z, h1, h2, h3, hI⟩ := ih
    obtain ⟨k, hk⟩ := htor _ (hb a)
    obtain ⟨L', Z', e1, e2, e3, hI'⟩ := expSumsEqTateAlgebra_adjoin hp hr hM htor k h1 h3 (hb a)
      (h1 ⟨nsmul_mem (hb a) _, hk⟩) hI
    refine ⟨L', Z', h1.trans e1, fun l hl => ?_, e3, hI'⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact e2
    · exact e1 (h2 l hl)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
