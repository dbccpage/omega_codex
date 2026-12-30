import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.MultiplicationIterates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FrobeniusPowerSeries

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt Filter Topology

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Tools

variable {S : W4Base p Cp G} (D : LeafData S)

theorem algebraMap_eq_mono_zero_C (c : Cp) : algebraMap Cp S.Ainf c = S.mono 0 (C c) := rfl

theorem const_mem_restricted_top (c : Cp) : (C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => trivial⟩

theorem mono_zero_mem_levelAlgebra (n : ℕ) {k : S.PS} (hk : k ∈ S.PolydiscTateAlgebra ⊤) : S.mono 0 k ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨0, zero_mem _, k, hk, rfl⟩

theorem algebraMap_mem_levelAlgebra (n : ℕ) (c : Cp) : algebraMap Cp S.Ainf c ∈ S.A n ⊤ :=
  mono_zero_mem_levelAlgebra n (const_mem_restricted_top c)

theorem small_subset_lat {n : ℕ} (hn : D.n0 ≤ n) : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) :=
  fun _ ha => S.lat_mono hn (D.n0_T ha)

theorem snorm_nonneg_of_mem {n : ℕ} (hn : D.n0 ≤ n) {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    0 ≤ S.snorm x :=
  (norm_nonneg _).trans (D.ev_le n hn x hx)

theorem snorm_algebraMap_mul (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) {x : S.Ainf}
    (hx : x ∈ S.A n ⊤) (c : Cp) :
    S.snorm (algebraMap Cp S.Ainf c * x) = ‖c‖ * S.snorm x :=
  (hS hN n hn).2.2.1 x hx c

theorem snorm_zero_eq_zero (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) :
    S.snorm 0 = 0 := by
  have := snorm_algebraMap_mul D hN hS hn (zero_mem (S.A n ⊤)) 0
  rwa [mul_zero, norm_zero, zero_mul] at this

theorem snorm_neg_of_mem (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) {x : S.Ainf}
    (hx : x ∈ S.A n ⊤) : S.snorm (-x) = S.snorm x := by
  have := snorm_algebraMap_mul D hN hS hn hx (-1)
  rwa [map_neg, map_one, neg_one_mul, norm_neg, norm_one, one_mul] at this

theorem snorm_add_le_max (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) {x y : S.Ainf}
    (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) : S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y) :=
  (hS hN n hn).1 x hx y hy

theorem snorm_sub_le_max (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) {x y : S.Ainf}
    (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) : S.snorm (x - y) ≤ max (S.snorm x) (S.snorm y) := by
  rw [sub_eq_add_neg]
  have := snorm_add_le_max D hN hS hn hx (neg_mem hy)
  rwa [snorm_neg_of_mem D hN hS hn hy] at this

theorem snorm_sum_le_of_forall_le (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) {ι : Type*}
    (s : Finset ι) (f : ι → S.Ainf) (hf : ∀ i ∈ s, f i ∈ S.A n ⊤) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, S.snorm (f i) ≤ M) : S.snorm (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, snorm_zero_eq_zero D hN hS hn]; exact hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : ∑ i ∈ s, f i ∈ S.A n ⊤ := sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (snorm_add_le_max D hN hS hn (hf a (Finset.mem_insert_self a s)) hs).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem snorm_finsum_le_of_forall_le (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) {α : Type*}
    (f : α → S.Ainf) (hf : ∀ a, f a ∈ S.A n ⊤) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, S.snorm (f a) ≤ M) : S.snorm (finsum f) ≤ M := by
  by_cases hfin : (Function.support f).Finite
  · rw [finsum_eq_sum f hfin]
    exact snorm_sum_le_of_forall_le D hN hS hn _ f (fun a _ => hf a) hM (fun a _ => h a)
  · rw [finsum_of_infinite_support hfin, snorm_zero_eq_zero D hN hS hn]
    exact hM

theorem snorm_mul_of_supNormMultiplicative (hN : W4Norm S) (hK : KummerSupNormMultiplicative S) {n : ℕ} (hn : D.n0 ≤ n) {x y : S.Ainf}
    (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) : S.snorm (x * y) = S.snorm x * S.snorm y :=
  (hK hN ⊤ (by simp) le_top n (small_subset_lat D hn)).1 x hx y hy

theorem snorm_mono_zero_eq_gauss₂ (hN : W4Norm S) (hK : KummerSupNormMultiplicative S) {n : ℕ} (hn : D.n0 ≤ n) {k : S.PS}
    (hk : k ∈ S.PolydiscTateAlgebra ⊤) : S.snorm (S.mono 0 k) = S.gauss k :=
  (hK hN ⊤ (by simp) le_top n (small_subset_lat D hn)).2.1 k hk

theorem forall_rad_pos (S : W4Base p Cp G) : ∀ i, 0 < S.rad i := by
  intro i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [W4Base.rad, S.baseElementNeZero]
  · simp [W4Base.rad, S.vr'_ne l]

theorem gauss_pos_of_ne_zero {S : W4Base p Cp G} {k : S.PS} (hk : k ∈ S.PolydiscTateAlgebra ⊤) (hk0 : k ≠ 0) :
    0 < S.gauss k := by
  have hr : MvPowerSeries.IsRestricted S.rad k := (Subring.mem_inf.1 hk).1
  obtain ⟨t₀, ht₀⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero k).mp hk0
  have hbd : MvPowerSeries.HasGaussNorm (fun a : Cp => ‖a‖) S.rad k :=
    hr.bddAbove_range_of_cofinite
  have hle := MvPowerSeries.le_gaussNorm (v := fun a : Cp => ‖a‖) (c := S.rad) (f := k) hbd t₀
  refine lt_of_lt_of_le ?_ hle
  apply mul_pos (norm_pos_iff.mpr ht₀)
  rw [Finsupp.prod]
  exact Finset.prod_pos fun i _ => pow_pos (forall_rad_pos S i) _

theorem zpow_sub_mul_eq_pow_mul_inv_pow {x : ℝ} (hx : 0 < x) (a b c : ℕ) :
    x ^ ((a : ℤ) - (b : ℤ) * (c : ℤ)) = x ^ a * ((x ^ c)⁻¹) ^ b := by
  rw [show (a : ℤ) - (b : ℤ) * (c : ℤ) = (a : ℤ) + (-((c * b : ℕ) : ℤ)) by push_cast; ring,
    zpow_add₀ hx.ne', zpow_neg, zpow_natCast, zpow_natCast, pow_mul, inv_pow]

end Tools

section Taylor

variable {S : W4Base p Cp G} (D : LeafData S)

def taylorSmallFactor (m2 n dJ : ℕ) : ℝ := (p : ℝ) ^ dJ * ((D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹)

def taylorCoeffBound (CF E : ℝ) (m2 n dJ : ℕ) : ℝ :=
  max (max (max CF 0 * taylorSmallFactor D m2 n dJ) (max 1 (D.r n)⁻¹ ^ dJ * E))
    (taylorSmallFactor D m2 n dJ * max 1 (D.r n)⁻¹ ^ dJ)

theorem taylor_coeff_le_snorm_mul_taylorSmallFactor (hN : W4Norm S) (hS : supNormProperties D) {m2 n : ℕ} (hm : D.n0 ≤ m2)
    (hn : D.n0 ≤ n) (hmn' : m2 ≤ n) (hmn : m2 + 1 ≤ n)
    (hρ : (D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹ ≤ 1) (y : S.A m2 ⊤) {J : Fin S.g →₀ ℕ}
    (hJ : J ≠ 0) :
    S.snorm (coeff J (D.tau n hn ⟨y, S.A_mono hmn' ⊤ y.2⟩)) ≤
      S.snorm y * taylorSmallFactor D m2 n J.degree := by
  classical
  have hpr : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hm1 : 1 ≤ n - m2 := by omega
  have hr0 : 0 < D.r m2 := D.r_pos m2
  have hρ0 : 0 ≤ (D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹ := by positivity
  have hy0 : 0 ≤ S.snorm y := snorm_nonneg_of_mem D hm y.2
  rw [D.tau_i m2 n hm hn hmn' y]
  have ha : HasSubst (fun i => MvPowerSeries.map (algebraMap Cp S.Ainf)
      (S.powerSeriesFamilyIterate D.pp (n - m2) i)) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, constantCoeff_powerSeriesFamilyIterate D (n - m2) i, map_zero]
  rw [coeff_subst ha]
  have hprod : ∀ d : Fin S.g →₀ ℕ, (d.prod fun s e => (MvPowerSeries.map (algebraMap Cp S.Ainf)
      (S.powerSeriesFamilyIterate D.pp (n - m2) s)) ^ e) = MvPowerSeries.map (algebraMap Cp S.Ainf)
        (d.prod fun s e => S.powerSeriesFamilyIterate D.pp (n - m2) s ^ e) := by
    intro d
    simp only [Finsupp.prod, map_prod, map_pow]
  have hterm : ∀ d : Fin S.g →₀ ℕ, coeff d (D.tau m2 hm y) • coeff J (d.prod fun s e =>
      (MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate D.pp (n - m2) s)) ^ e) =
      algebraMap Cp S.Ainf (coeff J (d.prod fun s e => S.powerSeriesFamilyIterate D.pp (n - m2) s ^ e)) *
        coeff d (D.tau m2 hm y) := by
    intro d
    rw [hprod, coeff_map, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  have hmemd : ∀ d : Fin S.g →₀ ℕ, coeff d (D.tau m2 hm y) ∈ S.A n ⊤ :=
    fun d => S.A_mono hmn' ⊤ (D.tau_mem m2 hm y d)
  refine snorm_finsum_le_of_forall_le D hN hS hn _ (fun d => mul_mem (algebraMap_mem_levelAlgebra n _) (hmemd d))
    (by unfold taylorSmallFactor; positivity) (fun d => ?_)
  rw [snorm_algebraMap_mul D hN hS hn (hmemd d)]
  by_cases hd0 : d = 0
  · rw [hd0, Finsupp.prod_zero_index, coeff_one, if_neg hJ, norm_zero, zero_mul]
    unfold taylorSmallFactor
    positivity
  have hdd : 1 ≤ d.degree := by
    rcases Nat.eq_zero_or_pos d.degree with h | h
    · exact absurd ((Finsupp.degree_eq_zero_iff d).mp h) hd0
    · exact h
  have hWB := hasWeightedCoeffBound_prod₂ hpr.one_lt (S.powerSeriesFamilyIterate D.pp (n - m2))
    (fun s => iterate_mul_p_weighted_coeff_bound D (n - m2) hm1 s) d J
  have htb := D.tau_bound m2 hm y d
  rw [multiIndexTotalDegree_eq_degree₄] at htb
  have hsd0 : 0 ≤ S.snorm (coeff d (D.tau m2 hm y)) := snorm_nonneg_of_mem D hm (D.tau_mem m2 hm y d)
  calc ‖coeff J (d.prod fun s e => S.powerSeriesFamilyIterate D.pp (n - m2) s ^ e)‖ *
        S.snorm (coeff d (D.tau m2 hm y))
      ≤ (p : ℝ) ^ ((J.degree : ℤ) - (d.degree : ℤ) * ((n - m2 : ℕ) : ℤ)) *
        ((D.r m2)⁻¹ ^ d.degree * S.snorm y) := mul_le_mul hWB htb hsd0 (by positivity)
    _ = S.snorm y * ((p : ℝ) ^ J.degree * ((D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹) ^ d.degree) := by
        rw [zpow_sub_mul_eq_pow_mul_inv_pow hp0, mul_pow]
        ring
    _ ≤ S.snorm y * ((p : ℝ) ^ J.degree * ((D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹)) := by
        gcongr
        exact pow_le_of_le_one hρ0 hρ (by omega)
    _ = S.snorm y * taylorSmallFactor D m2 n J.degree := rfl

theorem norm_coeff_tau_le_taylorCoeffBound (hN : W4Norm S) (hK : KummerSupNormMultiplicative S) (hS : supNormProperties D) {m2 n : ℕ}
    (hm : D.n0 ≤ m2) (hn : D.n0 ≤ n) (hmn' : m2 ≤ n) (hmn : m2 + 1 ≤ n)
    (hρ : (D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹ ≤ 1) (x : S.A n ⊤) (hx : S.snorm x ≤ 1)
    {k : S.PS} (hk : k ∈ S.PolydiscTateAlgebra ⊤) (hk0 : k ≠ 0) {u3 : S.Ainf} (hu3 : u3 ∈ S.A m2 ⊤) {E CF : ℝ}
    (herr : S.snorm (S.mono 0 k * x - u3) ≤ E * S.gauss k) (hu : S.snorm u3 ≤ CF * S.gauss k)
    {J : Fin S.g →₀ ℕ} (hJ : J ≠ 0) :
    S.snorm (coeff J (D.tau n hn x)) ≤ taylorCoeffBound D CF E m2 n J.degree := by
  classical
  have hpr : p.Prime := Fact.out
  have hgk : 0 < S.gauss k := gauss_pos_of_ne_zero hk hk0
  have hr0 : 0 < D.r n := D.r_pos n
  have hrm : 0 < D.r m2 := D.r_pos m2
  have hρ0 : 0 ≤ (D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹ := by positivity
  have hW0 : 0 ≤ taylorSmallFactor D m2 n J.degree := by unfold taylorSmallFactor; positivity
  have hRn1 : (1 : ℝ) ≤ max 1 (D.r n)⁻¹ := le_max_left _ _
  have hRpow : ∀ b : ℕ, b ≤ J.degree → (D.r n)⁻¹ ^ b ≤ max 1 (D.r n)⁻¹ ^ J.degree := fun b hb =>
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) b).trans (pow_le_pow_right₀ hRn1 hb)
  have hRpos : 0 ≤ max 1 (D.r n)⁻¹ ^ J.degree := pow_nonneg (zero_le_one.trans hRn1) _
  have hkmem : S.mono 0 k ∈ S.A n ⊤ := mono_zero_mem_levelAlgebra n hk
  have hkmem2 : S.mono 0 k ∈ S.A m2 ⊤ := mono_zero_mem_levelAlgebra m2 hk
  let K : S.A n ⊤ := ⟨S.mono 0 k, hkmem⟩
  let U : S.A n ⊤ := ⟨u3, S.A_mono hmn' ⊤ hu3⟩
  have hrel : D.tau n hn K * D.tau n hn x = D.tau n hn U + D.tau n hn (K * x - U) := by
    rw [← map_mul, ← map_add]; congr 1; ring
  have hc := congrArg (coeff J) hrel
  rw [coeff_mul, map_add] at hc
  have hmem0 : ((0 : Fin S.g →₀ ℕ), J) ∈ Finset.HasAntidiagonal.antidiagonal J := by simp
  rw [← Finset.add_sum_erase _ _ hmem0, coeff_zero_eq_constantCoeff_apply,
    D.tau_const] at hc
  have hQmem : ∀ I, coeff I (D.tau n hn x) ∈ S.A n ⊤ := fun I => D.tau_mem n hn x I
  have hPmem : ∀ I, coeff I (D.tau n hn K) ∈ S.A n ⊤ := fun I => D.tau_mem n hn K I
  have hmain : S.mono 0 k * coeff J (D.tau n hn x) =
      (coeff J (D.tau n hn U) + coeff J (D.tau n hn (K * x - U))) -
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal J).erase ((0 : Fin S.g →₀ ℕ), J),
          coeff a.1 (D.tau n hn K) * coeff a.2 (D.tau n hn x) := by
    rw [← hc]
    change S.mono 0 k * _ = S.mono 0 k * _ + _ - _
    ring
  have hUJ : S.snorm (coeff J (D.tau n hn U)) ≤
      S.gauss k * (max CF 0 * taylorSmallFactor D m2 n J.degree) := by
    have := taylor_coeff_le_snorm_mul_taylorSmallFactor D hN hS hm hn hmn' hmn hρ ⟨u3, hu3⟩ hJ
    refine this.trans ?_
    calc S.snorm u3 * taylorSmallFactor D m2 n J.degree
        ≤ (CF * S.gauss k) * taylorSmallFactor D m2 n J.degree := mul_le_mul_of_nonneg_right hu hW0
      _ ≤ (max CF 0 * S.gauss k) * taylorSmallFactor D m2 n J.degree := by
          gcongr
          exact le_max_left _ _
      _ = S.gauss k * (max CF 0 * taylorSmallFactor D m2 n J.degree) := by ring
  have hEJ : S.snorm (coeff J (D.tau n hn (K * x - U))) ≤
      S.gauss k * (max 1 (D.r n)⁻¹ ^ J.degree * E) := by
    have h1 := D.tau_bound n hn (K * x - U) J
    rw [multiIndexTotalDegree_eq_degree₄] at h1
    have h2 : S.snorm ((K * x - U : S.A n ⊤) : S.Ainf) ≤ E * S.gauss k := herr
    have h3 : 0 ≤ S.snorm ((K * x - U : S.A n ⊤) : S.Ainf) :=
      snorm_nonneg_of_mem D hn (K * x - U).2
    calc _ ≤ (D.r n)⁻¹ ^ J.degree * S.snorm ((K * x - U : S.A n ⊤) : S.Ainf) := h1
      _ ≤ max 1 (D.r n)⁻¹ ^ J.degree * (E * S.gauss k) :=
          mul_le_mul (hRpow _ le_rfl) h2 h3 hRpos
      _ = S.gauss k * (max 1 (D.r n)⁻¹ ^ J.degree * E) := by ring
  have hrest : S.snorm (∑ a ∈ (Finset.HasAntidiagonal.antidiagonal J).erase ((0 : Fin S.g →₀ ℕ), J),
      coeff a.1 (D.tau n hn K) * coeff a.2 (D.tau n hn x)) ≤
      S.gauss k * (taylorSmallFactor D m2 n J.degree * max 1 (D.r n)⁻¹ ^ J.degree) := by
    refine snorm_sum_le_of_forall_le D hN hS hn _ _ (fun a _ => mul_mem (hPmem _) (hQmem _))
      (by positivity) (fun a ha => ?_)
    rw [Finset.mem_erase] at ha
    obtain ⟨ha2, ha1⟩ := ha
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha1
    have ha0 : a.1 ≠ 0 := by
      intro h
      apply ha2
      refine Prod.ext h ?_
      rw [← ha1, h, zero_add]
    have hdeg : a.1.degree + a.2.degree = J.degree := by rw [← map_add, ha1]
    rw [snorm_mul_of_supNormMultiplicative D hN hK hn (hPmem _) (hQmem _)]
    have hWle : taylorSmallFactor D m2 n a.1.degree ≤ taylorSmallFactor D m2 n J.degree := by
      unfold taylorSmallFactor
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast hpr.one_lt.le) (by omega)) hρ0
    have hP : S.snorm (coeff a.1 (D.tau n hn K)) ≤ S.gauss k * taylorSmallFactor D m2 n J.degree := by
      have := taylor_coeff_le_snorm_mul_taylorSmallFactor D hN hS hm hn hmn' hmn hρ ⟨S.mono 0 k, hkmem2⟩ ha0
      calc _ ≤ S.snorm (S.mono 0 k) * taylorSmallFactor D m2 n a.1.degree := this
        _ = S.gauss k * taylorSmallFactor D m2 n a.1.degree := by rw [snorm_mono_zero_eq_gauss₂ D hN hK hm hk]
        _ ≤ S.gauss k * taylorSmallFactor D m2 n J.degree := mul_le_mul_of_nonneg_left hWle hgk.le
    have hQ : S.snorm (coeff a.2 (D.tau n hn x)) ≤ max 1 (D.r n)⁻¹ ^ J.degree := by
      have h1 := D.tau_bound n hn x a.2
      rw [multiIndexTotalDegree_eq_degree₄] at h1
      calc _ ≤ (D.r n)⁻¹ ^ a.2.degree * S.snorm x := h1
        _ ≤ max 1 (D.r n)⁻¹ ^ J.degree * 1 :=
            mul_le_mul (hRpow _ (by omega)) hx (snorm_nonneg_of_mem D hn x.2) hRpos
        _ = _ := mul_one _
    calc _ ≤ (S.gauss k * taylorSmallFactor D m2 n J.degree) * max 1 (D.r n)⁻¹ ^ J.degree :=
          mul_le_mul hP hQ (snorm_nonneg_of_mem D hn (hQmem _)) (by positivity)
      _ = _ := by ring
  have hLHS : S.snorm (S.mono 0 k * coeff J (D.tau n hn x)) =
      S.gauss k * S.snorm (coeff J (D.tau n hn x)) := by
    rw [snorm_mul_of_supNormMultiplicative D hN hK hn hkmem (hQmem J), snorm_mono_zero_eq_gauss₂ D hN hK hn hk]
  have hRHS : S.snorm ((coeff J (D.tau n hn U) + coeff J (D.tau n hn (K * x - U))) -
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal J).erase ((0 : Fin S.g →₀ ℕ), J),
        coeff a.1 (D.tau n hn K) * coeff a.2 (D.tau n hn x)) ≤
      S.gauss k * taylorCoeffBound D CF E m2 n J.degree := by
    have hsum_mem : coeff J (D.tau n hn U) + coeff J (D.tau n hn (K * x - U)) ∈ S.A n ⊤ :=
      add_mem (D.tau_mem n hn U J) (D.tau_mem n hn _ J)
    have hrest_mem : (∑ a ∈ (Finset.HasAntidiagonal.antidiagonal J).erase ((0 : Fin S.g →₀ ℕ), J),
        coeff a.1 (D.tau n hn K) * coeff a.2 (D.tau n hn x)) ∈ S.A n ⊤ :=
      sum_mem fun a _ => mul_mem (hPmem _) (hQmem _)
    refine (snorm_sub_le_max D hN hS hn hsum_mem hrest_mem).trans ?_
    unfold taylorCoeffBound
    rw [mul_max_of_nonneg _ _ hgk.le, mul_max_of_nonneg _ _ hgk.le]
    refine max_le_max ((snorm_add_le_max D hN hS hn (D.tau_mem n hn U J)
      (D.tau_mem n hn _ J)).trans (max_le_max hUJ hEJ)) hrest
  have h := hRHS
  rw [← hmain, hLHS] at h
  exact le_of_mul_le_mul_left h hgk

theorem norm_pow_prime_pow_le_max_frobenius (hN : W4Norm S) (hS : supNormProperties D) {n : ℕ} (hn : D.n0 ≤ n) (e : ℕ)
    {c : Cp} (hc1 : (p : ℝ)⁻¹ < ‖c‖) (hc2 : ‖c‖ ≤ 1) (f0 g : S.integralPowerSeries)
    (hg : (g : MvPowerSeries (Fin S.g) Cp) = C c * (f0 : MvPowerSeries (Fin S.g) Cp) ^ (p ^ e))
    (I : Fin S.g →₀ ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hQ : S.snorm (coeff (p ^ e • I) (D.tau n hn (D.j n hn g))) ≤ B) :
    ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ ^ (p ^ e) ≤ max ((p : ℝ) * B) (p : ℝ)⁻¹ := by
  classical
  have hpr : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hnp : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := S.norm_p
  set q := p ^ e with hq
  rw [D.tau_j n hn g, coeff_map] at hQ
  have hg' : (g : MvPowerSeries (Fin S.g) Cp) =
      C c * ((f0 ^ q : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) := by
    rw [hg]; push_cast; rfl
  have hDe := D.TaylorExpansion_linear c (f0 ^ q) g hc2 hg' (q • I)
  have hjl := D.j_lin n hn c (coeff (q • I) (D.De (f0 ^ q))) (coeff (q • I) (D.De g)) hc2 hDe
  have hQ' : ‖c‖ * S.snorm (D.j n hn (coeff (q • I) (D.De (f0 ^ q))) : S.Ainf) ≤ B := by
    have : ((S.A n ⊤).subtype.comp (D.j n hn)) (coeff (q • I) (D.De g)) =
        S.mono 0 (C c) * (D.j n hn (coeff (q • I) (D.De (f0 ^ q))) : S.Ainf) := hjl
    rw [this, ← algebraMap_eq_mono_zero_C, snorm_algebraMap_mul D hN hS hn (SetLike.coe_mem _)] at hQ
    exact hQ
  have hcpos : 0 < ‖c‖ := lt_trans (by positivity) hc1
  have hs1 : S.snorm (D.j n hn (coeff (q • I) (D.De (f0 ^ q))) : S.Ainf) ≤ (p : ℝ) * B := by
    have h1 : S.snorm (D.j n hn (coeff (q • I) (D.De (f0 ^ q))) : S.Ainf) ≤ B / ‖c‖ := by
      rw [le_div_iff₀ hcpos, mul_comm]; exact hQ'
    refine h1.trans ?_
    rw [div_le_iff₀ hcpos]
    calc B = (p : ℝ) * B * (p : ℝ)⁻¹ := by field_simp
      _ ≤ (p : ℝ) * B * ‖c‖ := by gcongr
  obtain ⟨r, hr⟩ := (frobenius_coeff_pow_prime_pow_mod_p p hpr e (D.De f0)).1 I
  have hpow : D.De (f0 ^ q) = (D.De f0) ^ q := map_pow _ _ _
  have hyq : (D.j n hn (coeff I (D.De f0)) : S.Ainf) ^ q =
      (D.j n hn (coeff (q • I) (D.De (f0 ^ q))) : S.Ainf) -
        algebraMap Cp S.Ainf (p : Cp) * (D.j n hn r : S.Ainf) := by
    rw [hpow, hr, map_add, map_pow, map_mul, map_natCast]
    simp only [map_natCast]
    push_cast
    ring
  have hjr : S.snorm (algebraMap Cp S.Ainf (p : Cp) * (D.j n hn r : S.Ainf)) ≤ (p : ℝ)⁻¹ := by
    rw [snorm_algebraMap_mul D hN hS hn (SetLike.coe_mem _), hnp]
    calc (p : ℝ)⁻¹ * S.snorm (D.j n hn r : S.Ainf) ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (D.j_norm n hn r) (by positivity)
      _ = _ := mul_one _
  have hymem : (D.j n hn (coeff I (D.De f0)) : S.Ainf) ∈ S.A n ⊤ := SetLike.coe_mem _
  have hsq : S.snorm ((D.j n hn (coeff I (D.De f0)) : S.Ainf) ^ q) ≤
      max ((p : ℝ) * B) (p : ℝ)⁻¹ := by
    rw [hyq]
    exact (snorm_sub_le_max D hN hS hn (SetLike.coe_mem _)
      (mul_mem (algebraMap_mem_levelAlgebra n _) (SetLike.coe_mem _))).trans (max_le_max hs1 hjr)
  rw [(hS hN n hn).2.1 _ hymem q] at hsq
  have hev : ‖coeff I (f0 : MvPowerSeries (Fin S.g) Cp)‖ ≤
      S.snorm (D.j n hn (coeff I (D.De f0)) : S.Ainf) := by
    have h1 := D.ev_le n hn _ hymem
    rw [D.j_ev n hn, D.TaylorExpansion_coeff] at h1
    exact h1
  exact (pow_le_pow_left₀ (norm_nonneg _) hev q).trans hsq

end Taylor

theorem taylorSeriesLimitBound_thm {S : W4Base p Cp G} (D : LeafData S) : taylorSeriesLimitBound D := by
  classical
  intro hN hK hS e c hc1 hc2 f0 g hg m2 hm2 CF N1 hyp I hI
  have hpr : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : p ^ e ≠ 0 := pow_ne_zero _ hpr.ne_zero
  have hJ0 : p ^ e • I ≠ 0 := by
    intro h
    apply hI
    ext i
    have := congrArg (fun K : Fin S.g →₀ ℕ => K i) h
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    exact (mul_eq_zero.mp this).resolve_left hq0
  set dJ := (p ^ e • I).degree with hdJ
  set P2 : ℝ := (p : ℝ) ^ (-2 : ℝ) with hyp245
  have hP2 : 0 < P2 := Real.rpow_pos_of_pos hp0 _
  have hρ : Tendsto (fun n : ℕ => (D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ (n - m2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).comp
        (tendsto_sub_atTop_nat m2)
    have := h1.const_mul (D.r m2)⁻¹
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [inv_pow]
  have hW : Tendsto (fun n => taylorSmallFactor D m2 n dJ) atTop (𝓝 0) := by
    have := hρ.const_mul ((p : ℝ) ^ dJ)
    rw [mul_zero] at this
    exact this
  have hR : Tendsto (fun n => max 1 (D.r n)⁻¹ ^ dJ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (D.r n)⁻¹) atTop (𝓝 1) := by
      have := D.r_tend.inv₀ one_ne_zero
      rwa [inv_one] at this
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).max h1
    rw [max_self] at h2
    have h3 := h2.pow dJ
    rwa [one_pow] at h3
  have hB : Tendsto (fun n => taylorCoeffBound D CF P2 m2 n dJ) atTop (𝓝 P2) := by
    have := ((hW.const_mul (max CF 0)).max (hR.mul_const P2)).max (hW.mul hR)
    rw [mul_zero, one_mul, zero_mul, max_eq_right hP2.le, max_eq_left hP2.le] at this
    exact this
  have hΦ : Tendsto (fun n => max ((p : ℝ) * taylorCoeffBound D CF P2 m2 n dJ) (p : ℝ)⁻¹) atTop
      (𝓝 (p : ℝ)⁻¹) := by
    have := (hB.const_mul (p : ℝ)).max (tendsto_const_nhds (x := (p : ℝ)⁻¹))
    have hpP2 : (p : ℝ) * P2 = (p : ℝ)⁻¹ := by
      rw [hyp245, show (p : ℝ) * (p : ℝ) ^ (-2 : ℝ) = (p : ℝ) ^ ((1 : ℝ) + (-2)) by
        rw [Real.rpow_add hp0, Real.rpow_one], show (1 : ℝ) + (-2) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [hpP2, max_self] at this
    exact this
  refine ge_of_tendsto hΦ ?_
  have hρ1 : ∀ᶠ n in atTop, (D.r m2)⁻¹ * ((p : ℝ) ^ (n - m2))⁻¹ ≤ 1 :=
    hρ.eventually (ge_mem_nhds one_pos)
  filter_upwards [hρ1, eventually_ge_atTop (max (max D.n0 N1) (m2 + 1))] with n hρn hn
  have hn0 : D.n0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnm : m2 + 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨k, hk, hk0, u3, hu3, herr, hu⟩ := hyp n hn0 hnN
  have hQ := norm_coeff_tau_le_taylorCoeffBound D hN hK hS hm2 hn0 (by omega) hnm hρn (D.j n hn0 g) (D.j_norm n hn0 g)
    hk hk0 hu3 herr hu hJ0
  have hB0 : 0 ≤ taylorCoeffBound D CF P2 m2 n dJ :=
    le_trans (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hP2.le)
      ((le_max_right _ _).trans (le_max_left _ _))
  exact norm_pow_prime_pow_le_max_frobenius D hN hS hn0 e hc1 hc2 f0 g hg I hB0 hQ

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
