import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.InductionInvariant

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem gaussNorm_sub_one_lt_of_pow_prime_pow {σ : Type} {ps : MvPowerSeries σ Cp} (hp : ‖(p : Cp)‖ < 1) (hr : IsInUnitTateAlgebra ps)
    (h1 : gn ps ≤ 1) (k : ℕ) (hk : gn (ps ^ p ^ k - 1) < 1) : gn (ps - 1) < 1 := by
  obtain ⟨r⟩ := exists_red (p := p) hp
  obtain ⟨P, hP⟩ := exists_isRed r hr ((hasIntegralCoeffs_iff_gaussNorm_le_one hr).2 h1)
  have h2 : P ^ p ^ k - 1 = 0 := ((hP.pow _).sub isRed_one).unique
    ((isRed_zero_iff ((hr.pow _).sub isInUnitTateAlgebra_one)).2 hk)
  have h3 : (P - 1) ^ p ^ k = 0 := by rw [sub_pow_char_pow, one_pow, h2]
  have h4 : P - 1 = 0 := pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero) |>.1 h3
  have h5 := hP.sub isRed_one
  rw [h4] at h5
  exact (isRed_zero_iff (hr.sub isInUnitTateAlgebra_one)).1 h5

include S in
theorem norm_prime_lt_one₂ : ‖(p : Cp)‖ < 1 := by
  rw [S.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

variable {S}

theorem isBoundedExpSum_C (L : AddSubgroup (padicRationalSpace p S.h)) (c : Cp) : isBoundedExpSum S L ‖c‖ (C c) := by
  have h : S.gauss (C c) ≤ ‖c‖ := by
    rw [← mul_one (C c : S.PS), gauss_C_mul₂]
    exact mul_le_of_le_one_right (norm_nonneg _) (gauss_one_le S)
  have := isBoundedExpSum_expCharacter_mul (zero_mem L) (C_mem_restricted_top S c) h
  rwa [expCharacter_zero, one_mul] at this

theorem isBoundedExpSum_expCharacter {L : AddSubgroup (padicRationalSpace p S.h)} {a : padicRationalSpace p S.h} (ha : a ∈ L) :
    isBoundedExpSum S L 1 (expCharacter S a) := by
  have := isBoundedExpSum_expCharacter_mul ha (one_mem _) (gauss_one_le S)
  rwa [mul_one] at this

theorem exists_eq_nsmul_add_of_mem_sup_zmultiples {L : AddSubgroup (padicRationalSpace p S.h)} {a b : padicRationalSpace p S.h} (hpa : p • a ∈ L)
    (hb : b ∈ L ⊔ AddSubgroup.zmultiples a) : ∃ l ∈ L, ∃ m : ℕ, b = m • a + l := by
  obtain ⟨l, hl, _, ⟨m, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hb
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨l + (m / p) • (p • a), add_mem hl (zsmul_mem hpa _), (m % p).toNat, ?_⟩
  have h1 : ((m % p).toNat : ℤ) = m % p := Int.toNat_of_nonneg (Int.emod_nonneg m hp0)
  have h2 : m • a = (m % p) • a + (m / p) • (p • a) := by
    rw [← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_ediv_mul]
  rw [← natCast_zsmul, h1]
  simp only [h2]
  abel

theorem exists_triangularChartInvariant_sup_zmultiples (hS : StepProperties p) (hW : W4Norm S) {n : ℕ} {L : AddSubgroup (padicRationalSpace p S.h)}
    (hT : S.T ⊆ (L : Set (padicRationalSpace p S.h))) (hL : L ≤ S.lat n) {a : padicRationalSpace p S.h}
    (han : a ∈ S.lat n) (ha : a ∉ L) (hpa : p • a ∈ L) (htor : ∃ k : ℕ, p ^ k • (p • a) ∈ S.T)
    {Z : Fin S.g → S.PS} (hI : triangularChartInvariant S L Z) :
    ∃ Z' : Fin S.g → S.PS, triangularChartInvariant S (L ⊔ AddSubgroup.zmultiples a) Z' := by
  obtain ⟨F, hF, hTri⟩ := hI.law
  obtain ⟨c, hc, hsur⟩ := hI.sur
  have hZ : HasSubst Z := hI.coord.hasSubst
  obtain ⟨ps, hps, hps1, eps⟩ := hI.inn _ hpa 1 (one_mem _)
  rw [mul_one, expCharacter_nsmul] at eps
  obtain ⟨k, hk⟩ := htor
  obtain ⟨r, -, hr1, er⟩ := hI.inn 0 (zero_mem _) _ (sub_mem (expCharacter_mem_OP S hk) (one_mem _))
  have e2 : ps ^ p ^ k - 1 = r := hI.coord.inj (by
    rw [subst_sub hZ, subst_pow hZ, subst_one_of_hasSubst₂ hZ, ← eps, ← er, expCharacter_zero, one_mul, expCharacter_nsmul,
      expCharacter_nsmul])
  have hps2 : gn (ps - 1) < 1 := gaussNorm_sub_one_lt_of_pow_prime_pow (norm_prime_lt_one₂ S) hps
    (hps1.trans (gauss_one_le S)) k (by rw [e2]; exact hr1.trans_lt (e_sub_one S hk))
  have hno : ∀ y : S.PS, IsInUnitTateAlgebra y → expCharacter S a ≠ subst Z y := fun y hy e =>
    not_rep hW hT hL han ha (e ▸ hsur y hy)
  obtain ⟨Z', F', A, j, β, q', e, hZ', hF', hTri', hA, he, he1, ee, -, hq, hq1, eZ, hdiv⟩ :=
    hS Cp S.g Z F (expCharacter S a) ps S.norm_p hI.coord hF hTri (constantCoeff_expCharacter S a) (e_addV S a) hps
      hps2 eps hno
  have sZ' : HasSubst Z' := hZ'.hasSubst
  have sA : HasSubst A := hasSubst_of_constantCoeff_zero fun i => (hA i).2.2.1
  have hcomp : ∀ f : S.PS, subst Z' (subst A f) = subst Z f := fun f => by
    rw [subst_comp_subst_apply sA sZ']
    congr 1
    funext i
    exact (hA i).2.2.2.symm
  have haL : a ∈ L ⊔ AddSubgroup.zmultiples a :=
    AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)
  refine ⟨Z', hZ', ⟨F', hF', hTri'⟩, ?_, fun b hb f hf => ?_⟩
  · have r1 : isBoundedExpSum S (L ⊔ AddSubgroup.zmultiples a) (max c 1) (expCharacter S a * subst Z q' - 1) := by
      refine isBoundedExpSum_sub (isBoundedExpSum_mono le_rfl ?_ (isBoundedExpSum_mul zero_le_one (isBoundedExpSum_expCharacter haL)
        (isBoundedExpSum_mono le_sup_left le_rfl (hsur q' hq)))) ?_
      · rw [one_mul]
        exact (mul_le_of_le_one_right hc hq1).trans (le_max_left _ _)
      · have := isBoundedExpSum_expCharacter (zero_mem (L ⊔ AddSubgroup.zmultiples a))
        rw [expCharacter_zero] at this
        exact isBoundedExpSum_mono le_rfl (le_max_right _ _) this
    have r2 : isBoundedExpSum S (L ⊔ AddSubgroup.zmultiples a) (max (‖β⁻¹‖ * max c 1) 1) (Z' j) := by
      rw [eZ]
      exact isBoundedExpSum_mono le_rfl (le_max_left _ _) (isBoundedExpSum_mul (norm_nonneg _) (isBoundedExpSum_C _ _) r1)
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
    refine isBoundedExpSum_sum _ fun l _ => isBoundedExpSum_mono le_rfl ?_
      (isBoundedExpSum_mul (pow_nonneg hd0 _) (isBoundedExpSum_pow hd0 r2 l)
        (isBoundedExpSum_mono le_sup_left le_rfl (hsur _ (hh l).1)))
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ hd1 l.2.le) (mul_le_mul_of_nonneg_left (hh l).2 hc)
      (mul_nonneg hc (gaussNorm_nonneg₂ _)) (pow_nonneg hd0 _)
  · obtain ⟨l, hl, m, rfl⟩ := exists_eq_nsmul_add_of_mem_sup_zmultiples hpa hb
    obtain ⟨f', hf', hf1, ef⟩ := hI.inn l hl f hf
    obtain ⟨s1, s2⟩ := isInUnitTateAlgebra_subst_and_gaussNorm_le (fun i => (hA i).2.2.1) (fun i => (hA i).1) (fun i => (hA i).2.1) hf'
    refine ⟨e ^ m * subst A f', (he.pow m).mul s1, ?_, ?_⟩
    · rw [gaussNorm_mul₂ (he.pow m) s1, gaussNorm_pow₂ he]
      exact (mul_le_of_le_one_left (gaussNorm_nonneg₂ _) (pow_le_one₀ (gaussNorm_nonneg₂ _) he1)).trans
        (s2.trans hf1)
    · rw [expCharacter_add, expCharacter_nsmul, mul_assoc, ef, subst_mul sZ', subst_pow sZ', hcomp, ← ee]

end

end AbsoluteGrothendieck.UltrametricPolydiscs
