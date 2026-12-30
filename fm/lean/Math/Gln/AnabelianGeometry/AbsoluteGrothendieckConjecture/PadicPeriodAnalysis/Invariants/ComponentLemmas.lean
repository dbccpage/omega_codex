import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FixedFieldFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormalisedTrace

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm Finset Filter
  Topology

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem lin_mem_baseField (t : padicRationalSpace p S.h) (i : Fin S.g) : S.lin t i ∈ S.F' := by
  induction i using Fin.cases with
  | zero =>
    show S.be t ∈ S.F'
    exact sum_mem fun j _ => mul_mem (S.C_le_F' (S.c_mem j t)) (S.H'_le_F' (S.pointCoordMem j))
  | succ l =>
    show S.up l t ∈ S.F'
    exact S.C_le_F' (S.up_mem l t)

theorem prod_rad_pow_nonneg (J : Fin S.g →₀ ℕ) : 0 ≤ J.prod (S.rad · ^ ·) :=
  Finset.prod_nonneg fun i _ => pow_nonneg (aedeca_rad_pos S i).le _

theorem exp_weight_factor_le_pow (t : padicRationalSpace p S.h) (i : Fin S.g) (k : ℕ) :
    ‖S.lin t i ^ k / (k.factorial : Cp)‖ * S.rad i ^ k ≤
      (S.rad i * ‖S.lin t i‖ / expConvergenceRadius p) ^ k := by
  have hf : (0 : ℝ) < ‖((k.factorial : ℕ) : Cp)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hom : 0 < expConvergenceRadius p ^ k := pow_pos componentDecomposition_lemma1 k
  rw [norm_div, norm_pow, div_pow, div_mul_eq_mul_div, ← mul_pow, mul_comm ‖S.lin t i‖]
  exact div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg (aedeca_rad_pos S i).le
    (norm_nonneg _)) _) hom (componentDecomposition_lemma2 S.norm_p k)

theorem exp_weight_le {t : padicRationalSpace p S.h} (ht : t ∈ aedeca_small S)
    (J : Fin S.g →₀ ℕ) (i : Fin S.g) :
    ‖coeff J (S.expLin (S.lin t))‖ * J.prod (S.rad · ^ ·) ≤
      (S.rad i * ‖S.lin t i‖ / expConvergenceRadius p) ^ (J i) := by
  rw [aedeca_mem_small] at ht
  have hq : ∀ j, (S.rad j * ‖S.lin t j‖ / expConvergenceRadius p) ^ (J j) ≤ 1 := fun j =>
    pow_le_one₀ (div_nonneg (mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _))
      componentDecomposition_lemma1.le) ((div_le_one componentDecomposition_lemma1).2 (ht j).le)
  rw [aedeca_coeff_expLin, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have h0 : ∀ j, 0 ≤ ‖S.lin t j ^ J j / ((J j).factorial : Cp)‖ * S.rad j ^ J j := fun j =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (aedeca_rad_pos S j).le _)
  have hrest : ∏ j ∈ univ.erase i, ‖S.lin t j ^ J j / ((J j).factorial : Cp)‖ * S.rad j ^ J j
      ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => h0 j) fun j _ => (exp_weight_factor_le_pow S t j (J j)).trans (hq j)
  calc _ ≤ (‖S.lin t i ^ J i / ((J i).factorial : Cp)‖ * S.rad i ^ J i) * 1 :=
        mul_le_mul_of_nonneg_left hrest (h0 i)
    _ ≤ _ := by rw [mul_one]; exact exp_weight_factor_le_pow S t i (J i)

theorem exp_restricted {t : padicRationalSpace p S.h} (ht : t ∈ aedeca_small S) :
    MvPowerSeries.IsRestricted S.rad (S.expLin (S.lin t)) := by
  have ht' := ht
  rw [aedeca_mem_small] at ht'
  set q : Fin S.g → ℝ := fun i => S.rad i * ‖S.lin t i‖ / expConvergenceRadius p with hqdef
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    div_nonneg (mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _)) componentDecomposition_lemma1.le
  have hq1 : ∀ i, q i < 1 := fun i => (div_lt_one componentDecomposition_lemma1).2 (ht' i)
  unfold MvPowerSeries.IsRestricted
  rw [Metric.tendsto_nhds]
  intro ε hε
  choose N hN using fun i => exists_pow_lt_of_lt_one hε (hq1 i)
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (0 : Fin S.g →₀ ℕ) (Finsupp.equivFunOnFinite.symm N)).subset ?_
  intro J hJ
  simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero] at hJ
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (prod_rad_pow_nonneg S J))] at hJ
  refine ⟨zero_le, ?_⟩
  rw [Finsupp.le_def]
  intro i
  rw [Finsupp.coe_equivFunOnFinite_symm]
  by_contra h
  push Not at h
  have h1 := exp_weight_le S ht J i
  have h2 : q i ^ J i ≤ q i ^ N i := pow_le_pow_of_le_one (hq0 i) (hq1 i).le h.le
  have h3 := hN i
  simp only [hqdef] at h2 h3
  linarith

theorem expLin_lin_mem_restricted {F : Subfield Cp} (hF : S.F' ≤ F) {t : padicRationalSpace p S.h}
    (ht : t ∈ aedeca_small S) : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra F := by
  refine Subring.mem_inf.2 ⟨exp_restricted S ht, ?_⟩
  show ∀ I, coeff I (S.expLin (S.lin t)) ∈ F
  intro I
  rw [aedeca_coeff_expLin]
  exact prod_mem fun i _ => div_mem (pow_mem (hF (lin_mem_baseField S t i)) _) (natCast_mem F _)

theorem gauss_expLin_lin_le_one {t : padicRationalSpace p S.h} (ht : t ∈ aedeca_small S) :
    S.gauss (S.expLin (S.lin t)) ≤ 1 := by
  rw [W4Base.gauss, MvPowerSeries.gaussNorm]
  exact Real.iSup_le (fun J => aedeca_exp_term_le S ht J) zero_le_one

theorem gaussNormMulExpEq_thm : gaussNormMulExpEq S := by
  intro _ t ht f hf
  have ht' := aedeca_closure_le S ht
  have hnt' := aedeca_closure_le S (neg_mem ht)
  have he : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ := expLin_lin_mem_restricted S le_top ht'
  have he' : S.expLin (S.lin (-t)) ∈ S.PolydiscTateAlgebra ⊤ := expLin_lin_mem_restricted S le_top hnt'
  have hfe : f * S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ := mul_mem hf he
  have h1 : f * S.expLin (S.lin t) * S.expLin (S.lin (-t)) = f := by
    rw [mul_assoc, ← aedeca_expLin_add, ← aedeca_lin_add, add_neg_cancel, aedeca_lin_zero,
      aedeca_expLin_zero, mul_one]
  apply le_antisymm
  · calc S.gauss (f * S.expLin (S.lin t)) ≤ S.gauss f * S.gauss (S.expLin (S.lin t)) :=
          gauss_mul_le₂ S hf he
      _ ≤ S.gauss f * 1 :=
          mul_le_mul_of_nonneg_left (gauss_expLin_lin_le_one S ht') (gauss_nonneg₂ S f)
      _ = S.gauss f := mul_one _
  · calc S.gauss f = S.gauss (f * S.expLin (S.lin t) * S.expLin (S.lin (-t))) := by rw [h1]
      _ ≤ S.gauss (f * S.expLin (S.lin t)) * S.gauss (S.expLin (S.lin (-t))) :=
          gauss_mul_le₂ S hfe he'
      _ ≤ S.gauss (f * S.expLin (S.lin t)) * 1 :=
          mul_le_mul_of_nonneg_left (gauss_expLin_lin_le_one S hnt') (gauss_nonneg₂ S _)
      _ = S.gauss (f * S.expLin (S.lin t)) := mul_one _

theorem nf_sum {F : Subfield Cp} (hF : S.F' ≤ F) (n : ℕ) (f : padicRationalSpace p S.h → S.PS) :
    ∀ s : Finset (padicRationalSpace p S.h), (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) →
    ∃ (s' : Finset (padicRationalSpace p S.h)) (u : padicRationalSpace p S.h → S.PS),
      (∀ b ∈ s', b ∈ S.lat n ∧ u b ∈ S.PolydiscTateAlgebra F) ∧
      (∀ a ∈ s', ∀ b ∈ s', a - b ∈ AddSubgroup.closure S.T → a = b) ∧
      ∑ a ∈ s, S.mono a (f a) = ∑ b ∈ s', S.mono b (u b) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    intro hs
    obtain ⟨s', u, hu, hd, heq⟩ := ih (fun c hc => hs c (mem_insert_of_mem hc))
    have ha' := hs a (mem_insert_self a s)
    rw [sum_insert ha, heq]
    by_cases hex : ∃ b ∈ s', a - b ∈ AddSubgroup.closure S.T
    · obtain ⟨b, hb, hab⟩ := hex
      set w := f a * S.expLin (S.lin (a - b)) with hw
      refine ⟨s', Function.update u b (u b + w), ?_, hd, ?_⟩
      · intro c hc
        refine ⟨(hu c hc).1, ?_⟩
        by_cases hcb : c = b
        · rw [hcb, Function.update_self]
          exact add_mem (hu b hb).2 (mul_mem ha'.2 (expLin_lin_mem_restricted S hF (aedeca_closure_le S hab)))
        · rw [Function.update_of_ne hcb]
          exact (hu c hc).2
      · have hm : S.mono a (f a) = S.mono b w := by
          have := mono_add_T S ((mem_closure_T S).1 hab) b (f a)
          rwa [add_sub_cancel] at this
        have hrest : ∑ c ∈ s'.erase b, S.mono c (Function.update u b (u b + w) c) =
            ∑ c ∈ s'.erase b, S.mono c (u c) :=
          sum_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
        rw [hm, ← Finset.add_sum_erase s' (fun c => S.mono c (u c)) hb,
          ← Finset.add_sum_erase s' (fun c => S.mono c (Function.update u b (u b + w) c)) hb,
          Function.update_self, mono_add₂, hrest]
        abel
    · push Not at hex
      have has' : a ∉ s' := fun h => hex a h (by simp)
      refine ⟨insert a s', Function.update u a (f a), ?_, ?_, ?_⟩
      · intro c hc
        rcases mem_insert.1 hc with hc | hc
        · rw [hc, Function.update_self]
          exact ha'
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hc has')]
          exact hu c hc
      · intro x hx y hy hxy
        rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
        · rw [hx, hy]
        · rw [hx] at hxy
          exact absurd hxy (hex y hy)
        · rw [hy] at hxy
          exact absurd ((neg_sub x a) ▸ neg_mem hxy) (hex x hx)
        · exact hd x hx y hy hxy
      · rw [sum_insert has', Function.update_self]
        congr 1
        exact (sum_congr rfl fun c hc => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hc has')]).symm

theorem componentNormalForm_thm : componentNormalForm S := by
  intro _ F _ hF n _ x hx
  obtain ⟨s, f, hs, hf, rfl⟩ := exists_eq_sum_finset_mono S n F hx
  exact nf_sum S hF n f s (fun a ha => ⟨hs a ha, hf a⟩)

theorem galoisPreservesSmallSubgroup_thm : galoisPreservesSmallSubgroup S := by
  intro σ t ht
  rw [mem_closure_T] at ht ⊢
  exact act_mem_small S σ ht

theorem iota_mem_of_isClosed {F : Subfield Cp} (hF : IsClosed (F : Set Cp)) (x : ℤ_[p]) :
    S.ι x ∈ F := by
  refine PadicInt.denseRange_natCast.induction_on x (hF.preimage S.ι_cont) (fun n => ?_)
  show S.ι n ∈ F
  rw [map_natCast]
  exact natCast_mem F n

theorem semilinearActPowerSeries_mem_of_isClosed {F : Subfield Cp} (hF : IsClosed (F : Set Cp)) (σ : G)
    (hσ : ∀ x ∈ F, σ • x ∈ F) {k : S.PS} (hk : k ∈ S.PolydiscTateAlgebra F) : S.semilinearActPowerSeries σ k ∈ S.PolydiscTateAlgebra F := by
  have hk1 : MvPowerSeries.IsRestricted S.rad k := (Subring.mem_inf.1 hk).1
  have hk2 : ∀ I, coeff I k ∈ F := (Subring.mem_inf.1 hk).2
  have htop : k ∈ S.PolydiscTateAlgebra ⊤ := Subring.mem_inf.2 ⟨hk1, fun _ => Subfield.mem_top _⟩
  refine Subring.mem_inf.2 ⟨(Subring.mem_inf.1 (semilinearActPowerSeries_mem_restricted_top S σ htop)).1, ?_⟩
  show ∀ I, coeff I (S.semilinearActPowerSeries σ k) ∈ F
  intro I
  rw [coeff_semilinearActPowerSeries₂]
  exact mul_mem (pow_mem (iota_mem_of_isClosed S hF _) _) (hσ _ (hk2 I))

theorem actionPreservesGaussNorm_thm : actionPreservesGaussNorm S :=
  ⟨fun σ k _ => gauss_semilinearActPowerSeries S σ k,
    fun σ _ hF hσ _ hk => semilinearActPowerSeries_mem_of_isClosed S hF σ hσ hk⟩

theorem subgroupPreservesFixedAlgebra_thm (D : LeafData S) : subgroupPreservesFixedAlgebra D := by
  intro H σ hσ n x hx
  have hle : S.A n (S.fix H) ≤ (S.A n (S.fix H)).comap (D.actA σ).toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro y ⟨a, ha, f, hf, rfl⟩
    show D.actA σ (S.mono a f) ∈ S.A n (S.fix H)
    rw [D.actA_mono]
    exact Subring.subset_closure ⟨S.act σ a, act_mem_lat S σ ha, S.semilinearActPowerSeries σ f,
      semilinearActPowerSeries_mem_of_isClosed S (isClosed_fix S H) σ (fun z hz => smul_mem_fix S H σ hσ z hz)
        hf, rfl⟩
  exact hle hx

theorem lin_nsmul (m : ℕ) (a : padicRationalSpace p S.h) : S.lin (m • a) = m • S.lin a := by
  induction m with
  | zero => rw [zero_smul, zero_smul, aedeca_lin_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, aedeca_lin_add, ih]

theorem gnorm_nonneg₂ (a : padicRationalSpace p S.h) : 0 ≤ S.gnorm a :=
  (mul_nonneg (aedeca_rad_pos S 0).le (norm_nonneg _)).trans (gnorm_term_le S a 0)

theorem gnorm_pow_smul (M : ℕ) (a : padicRationalSpace p S.h) :
    S.gnorm ((p : ℚ_[p]) ^ M • a) ≤ ((p : ℝ)⁻¹) ^ M * S.gnorm a := by
  have hcast : (p : ℚ_[p]) ^ M • a = (p ^ M : ℕ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
  rw [hcast]
  refine gnorm_le_of_forall_le S fun i => ?_
  rw [lin_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, S.norm_p,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gnorm_term_le S a i)
    (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) M)

theorem prime_pow_smul_mem_small {b : padicRationalSpace p S.h} (hb : b ∈ S.T) (k : ℕ) :
    (p : ℚ_[p]) ^ k • b ∈ S.T := by
  have hcast : (p : ℚ_[p]) ^ k • b = (p ^ k : ℕ) • b := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
  rw [hcast]
  exact (mem_closure_T S).1 (nsmul_mem ((mem_closure_T S).2 hb) _)

theorem prime_pow_smul_mem_small_of_le (a : padicRationalSpace p S.h) {M N : ℕ} (hMN : M ≤ N)
    (hM : (p : ℚ_[p]) ^ M • a ∈ S.T) : (p : ℚ_[p]) ^ N • a ∈ S.T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [pow_add, mul_comm, mul_smul]
  exact prime_pow_smul_mem_small S hM k

theorem T_exists (a : padicRationalSpace p S.h) : ∃ M : ℕ, (p : ℚ_[p]) ^ M • a ∈ S.T := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpos : 0 < expConvergenceRadius p / (S.gnorm a + 1) :=
    div_pos componentDecomposition_lemma1 (by linarith [gnorm_nonneg₂ S a])
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos hp1
  refine ⟨M, ?_⟩
  show S.gnorm _ < expConvergenceRadius p
  have h1 := gnorm_pow_smul S M a
  have h0 := gnorm_nonneg₂ S a
  have hq0 : 0 ≤ ((p : ℝ)⁻¹) ^ M := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) M
  rw [lt_div_iff₀ (by linarith)] at hM
  nlinarith

theorem orderModSmallSubgroup_thm : orderModSmallSubgroup S := by
  classical
  intro _ a ν0 hν0
  have hex := T_exists S a
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    push Not at h
    exact hν0 (prime_pow_smul_mem_small_of_le S a (by omega) (Nat.find_spec hex))
  · intro h
    by_cases h0 : Nat.find hex = 0
    · rw [h0] at h
      exact hν0 (prime_pow_smul_mem_small_of_le S a (Nat.zero_le _) h)
    · exact Nat.find_min hex (by omega) h

theorem lowOrderMemLattice_thm : lowOrderMemLattice S := by
  intro n0 ν0 a hT ha i
  have hp : (0 : ℝ) < (p : ℝ) ^ (ν0 - 1) :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h : ‖((p : ℚ_[p]) ^ (ν0 - 1) • a) i‖ ≤ (p : ℝ) ^ n0 := hT ha i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ hp] at h
  refine h.trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)

theorem fixedFieldFinite_thm : fixedFieldFinite S := by
  intro H hH
  obtain ⟨h1, h2, _, h4⟩ := fixedFieldClosedFinite_thm S H hH
  exact ⟨h1, h2, h4⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
