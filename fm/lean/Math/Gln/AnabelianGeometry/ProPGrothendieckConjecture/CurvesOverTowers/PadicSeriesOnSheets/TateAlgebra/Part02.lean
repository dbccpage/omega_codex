import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.TateAlgebra.Basic

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {π : ℂ_[p]}
theorem tateSeries_n (h : π ^ (p - 1) = -p) : (∀ n : ℕ, ‖π ^ n / n.factorial‖ ≤ 1) ∧ ∀ n j : ℕ, ‖π ^ (n * p ^ j) / (n * p ^ j).factorial‖ = ‖π ^ n / n.factorial‖ := by
  have e : ‖π‖ ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← norm_pow, h, norm_neg, padicComplex_norm_prime₄]
  have f (n : ℕ) : ‖π ^ n / n.factorial‖ = ‖π‖ ^ n * p ^ padicValNat p n.factorial := by
    rw [div_eq_mul_inv, norm_mul, norm_pow, ← ex_fac, ← norm_algebraMap' ℂ_[p] (_ : ℚ_[p]), map_inv₀, map_natCast]
  have p0 : (p : ℝ) ≠ 0 := NeZero.ne _
  refine ⟨fun n => ?_, fun n j => j.rec (by simp) fun j i => ?_⟩
  · rw [f]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).1 (e.trans_le l2_q1.le))
      ((sub_one_mul_padicValNat_factorial (p := p) n).trans_le (Nat.sub_le _ _))) (by positivity)).trans_eq ?_
    rw [pow_mul, e, ← mul_pow, inv_mul_cancel₀ p0, one_pow]
  · rw [← i, pow_succ', mul_left_comm, f, f, padicValNat_factorial_mul, pow_mul, ← pow_sub_one_mul (NeZero.ne p), e, mul_pow, pow_add, inv_pow]; field_simp
theorem tendsto_normalized_coeff_mul_nhds_coeff (h : π ^ (p - 1) = -p) {W H : ℂ_[p]⟦X⟧} (w : IsSumOfExpSquareSeries π W) (t : H ∈ TateSubalgebra p) {d : ℕ} (d0 : d ≠ 0) (ν : ℕ) :
    (∃ M, HasCoeffNormBound W M) ∧ Tendsto (fun j => (π ^ ((p - 1) * d * p ^ j) / ((p - 1) * d * p ^ j).factorial)⁻¹ * coeff (ν + 2 * ((p - 1) * d * p ^ j)) (H * W)) atTop (𝓝 (coeff ν (H * W))) := by
  obtain ⟨g, tg, rfl⟩ := w
  have hp : p.Prime := Fact.out
  have π0 : π ≠ 0 := fun z => by simp [z, Nat.sub_ne_zero_of_lt hp.one_lt, hp.ne_zero] at h
  have b (i n : ℕ) : ‖if Even n then (i * π) ^ (n / 2) / (n / 2).factorial else 0‖ ≤ 1 := by
    split_ifs
    · rw [mul_pow, mul_div_assoc, norm_mul, norm_pow]; exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ i)) (norm_nonneg _) ((tateSeries_n h).1 _)
    · simp
  have tg' i : mk (g i) ∈ TateSubalgebra p := by simpa [TateSubalgebra] using tg i
  refine ⟨Finset.sum_induction _ (fun f => ∃ M, HasCoeffNormBound f M) (fun _ _ ⟨_, a⟩ ⟨_, c⟩ => ⟨_, (a.mo (le_max_left _ _)).add (c.mo (le_max_right _ _))⟩) ⟨0, fun _ => by simp⟩ fun i _ => (exists_Nb_of_mem_Ta (tg' i)).elim fun M m => ⟨_, m.2.mul fun n => by simpa using b i n⟩, ?_⟩
  simp only [Finset.mul_sum, map_sum, ← mul_assoc H]
  refine tendsto_finsetSum _ fun i m => ?_
  have t := mul_mem t (tg' i)
  generalize H * mk (g i) = H at t
  set n : ℕ → ℕ := fun j => (p - 1) * d * p ^ j with hn
  have nt : Tendsto n atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).const_mul_atTop' (Nat.pos_of_ne_zero (mul_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt) d0))
  have n0 : Tendsto (fun j => (n j : ℂ_[p])) atTop (𝓝 0) := by simpa [hn] using tendsto_prime_pow_zero.const_mul (((p - 1) * d : ℕ) : ℂ_[p])
  have i0 : (i : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff i p).1 (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.1 m).1 (Finset.mem_Ico.1 m).2)
  have i1 : (i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun z => i0 (by simp [z])
  have f0 (k : ℕ) : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have up (s : ℕ) : Tendsto (fun j => (π ^ n j / (n j).factorial)⁻¹ * ((i * π) ^ (n j + s) / (n j + s).factorial)) atTop (𝓝 ((i * π) ^ s / s.factorial)) := by
    induction s with
    | zero =>
      have : ‖(i : ℂ_[p]) ^ ((p - 1) * d) - 1‖ < 1 := by
        have := Padic.norm_intCast_lt_one_iff.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ((i : ℤ) ^ ((p - 1) * d) - 1) p).1 (by simp [pow_mul, ZMod.pow_card_sub_one_eq_one i0]))
        rw [← norm_algebraMap' ℂ_[p]] at this; simpa using this
      convert tendsto_pow_prime_pow_one_of_norm_sub_one_lt_one this using 2 with j
      · rw [← pow_mul, add_zero, mul_pow]; have := f0 (n j); field_simp; rfl
      · simp
    | succ s ih =>
      convert ih.mul (tendsto_const_nhds (x := i * π).div (n0.add_const ((s + 1 : ℕ) : ℂ_[p])) (by rw [zero_add]; exact Nat.cast_ne_zero.2 s.succ_ne_zero)) using 2 with j
      · rw [← add_assoc, Nat.factorial_succ, pow_succ, Pi.div_apply, mul_assoc _ (_ / _), div_mul_div_comm]; push_cast; ring_nf
      · rw [Nat.factorial_succ, pow_succ, div_mul_div_comm]; push_cast; ring_nf
  have dn (s : ℕ) : Tendsto (fun j => (π ^ n j / (n j).factorial)⁻¹ * ((i * π) ^ (n j - s) / (n j - s).factorial)) atTop (𝓝 (if s = 0 then 1 else 0)) := by
    induction s with
    | zero => simpa using up 0
    | succ s ih =>
      have := ih.mul ((n0.sub_const s).div_const (i * π))
      rw [show _ * ((0 - s : ℂ_[p]) / _) = 0 by split_ifs with q <;> simp [q]] at this
      refine this.congr' ((nt.eventually_ge_atTop (s + 1)).mono fun j l => ?_)
      obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le l
      have : (k + 1 : ℂ_[p]) ≠ 0 := Nat.cast_add_one_ne_zero k
      beta_reduce
      rw [show n j - s = k + 1 by omega, show n j - (s + 1) = k by omega, mul_assoc, show (n j : ℂ_[p]) - s = k + 1 by rw [e]; push_cast; ring, Nat.factorial_succ, pow_succ]; congr 1; push_cast; field_simp
  set E : ℕ → ℂ_[p] := fun n => if Even n then (i * π) ^ (n / 2) / (n / 2).factorial else 0 with hE
  have hs N : HasSum (fun l => coeff l H * if l ≤ N then E (N - l) else 0) (coeff N (H * mk E)) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => coeff a H * coeff b (mk E), Finset.sum_congr rfl fun l m => by rw [coeff_mk, ← if_pos (t := E _) (e := 0) (Finset.mem_range_succ_iff.1 m)]]
    exact hasSum_sum_of_ne_finset_zero fun l m => by rw [if_neg (mt Finset.mem_range_succ_iff.2 m), mul_zero]
  have pt l : Tendsto (fun j => (π ^ n j / (n j).factorial)⁻¹ * if l ≤ ν + 2 * n j then E (ν + 2 * n j - l) else 0) atTop (𝓝 (if l ≤ ν then E (ν - l) else 0)) := by
    by_cases e : Even (ν + l)
    · obtain ⟨c, e⟩ := e
      split_ifs with q
      · convert up (c - l) using 2 with j
        · rw [if_pos (by omega), show ν + 2 * n j - l = 2 * (n j + (c - l)) by omega]; simp [hE]
        · rw [show ν - l = 2 * (c - l) by omega]; simp [hE]
      · refine (if_neg (show l - c ≠ 0 by omega) ▸ dn (l - c) :).congr' ((nt.eventually_ge_atTop l).mono fun j k => ?_)
        beta_reduce
        rw [if_pos (by omega), show ν + 2 * n j - l = 2 * (n j - (l - c)) by omega]; simp [hE]
    · have z N : (if l ≤ ν + 2 * N then E (ν + 2 * N - l) else 0) = 0 := ite_eq_right_iff.2 fun q => if_neg (by rw [Nat.even_iff] at e ⊢; omega)
      simpa [z, show (if l ≤ ν then E (ν - l) else 0) = 0 from z 0] using tendsto_const_nhds
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  set c := ‖π ^ ((p - 1) * d) / ((p - 1) * d).factorial‖⁻¹ + 1 with hc
  obtain ⟨N, k⟩ := eventually_atTop.1 (NormedAddGroup.tendsto_nhds_zero.1 t (ε / 2 / c) (by positivity))
  filter_upwards [(Finset.range N).eventually_all.2 fun l _ => Metric.tendsto_nhds.1 ((pt l).const_mul (coeff l H)) _ (half_pos e)] with j q
  rw [dist_eq_norm, ← (((hs _).mul_left _).sub (hs ν)).tsum_eq]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun l => ?_).trans_lt (half_lt_self e)
  rw [mul_left_comm]
  by_cases u : l < N
  · exact (dist_eq_norm _ _).symm.trans_le (q l (Finset.mem_range.2 u)).le
  have B N : ‖if l ≤ N then E (N - l) else 0‖ ≤ 1 := by split_ifs; exacts [b i _, by simp]
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul (k l (not_lt.1 u)).le ((norm_sub_le _ _).trans (add_le_add ?_ (B ν)) : _ ≤ c) (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  rw [norm_mul, norm_inv, (tateSeries_n h).2]; exact mul_le_of_le_one_right (by positivity) (B _)
theorem exists_Nb_lt_one_of_dominant_constant_coeff {f : ℂ_[p]⟦X⟧} (t : f ∈ TateSubalgebra p) (h : ∀ j ≠ 0, ‖coeff j f‖ < ‖coeff 0 f‖) : coeff 0 f ≠ 0 ∧ ∃ δ < 1, HasCoeffNormBound (C (coeff 0 f)⁻¹ * f - 1) δ := by
  have n := (norm_nonneg _).trans_lt (h 1 one_ne_zero)
  refine ⟨norm_pos_iff.1 n, exists_lt_coeffNormBound_of_mem_tateAlgebra (sub_mem (mul_mem ((TateSubalgebra p).algebraMap_mem _) t) (one_mem _)) fun j => ?_⟩
  rw [map_sub, coeff_C_mul, coeff_one]
  split_ifs with q
  · rw [q, inv_mul_cancel₀ (norm_pos_iff.1 n)]; simp
  · rw [sub_zero, norm_mul, norm_inv, inv_mul_lt_one₀ n]; exact h j q
theorem smallTowerLimit_holds : SmallTowerLimit := by
  intro p _ p2 ζ ζ' g k y y' π W W' n P b ν θ z z' hπ w w' t H ho dm lt bd W0 v hv
  have hp : p.Prime := Fact.out
  obtain ⟨L, c, m, -⟩ := kl_L p2 z z' (fixes_rootsOfUnity_of_kummerExponentsMatch z z' (H 0 fun _ => b)).1 (fixes_rootsOfUnity_of_kummerExponentsMatch z z' (H 0 fun _ => b)).2
  refine kl_0 z z' ((m _ _).1 (mem_closed_submodule_of_list_prod_mem (L.comap ((LinearMap.inr _ _ _ ∘ₗ LinearMap.inl _ _ _) ∘ₗ LinearMap.mulLeft ℚ_[p] (coeff ν W * coeff 0 (y b) ^ (ν + 1)))) (c.preimage (f := fun v => (0, coeff ν W * coeff 0 (y b) ^ (ν + 1) * v, 0)) (by fun_prop)) (fun s => ?_) v hv))
  let u : Fin k → ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧ := fun i => (y i, y' i)
  let V := Submodule.span ℚ_[p] (Set.range u)
  have vu i : u i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have vm {a b i j} (h : a ∈ V ^ i) (k : b ∈ V ^ j) : a * b ∈ V ^ (i + j) := pow_add V i j ▸ Submodule.mul_mem_mul h k
  have vp {a i} (h : a ∈ V ^ i) (j) : a ^ j ∈ V ^ (i * j) := pow_mul V i j ▸ Submodule.pow_mem_pow _ h j
  have v1 : 1 ∈ V ^ 0 := Submodule.pow_mem_pow V (vu b) 0
  have vL {a i} (h : a ∈ V ^ (i + 1)) : (0, coeff i (a.1 * W), coeff i (a.2 * W')) ∈ L := by
    rw [Submodule.span_pow] at h
    induction h using Submodule.span_induction with
    | mem a h =>
      obtain ⟨f, rfl⟩ := Set.mem_pow.1 h
      choose ι e using fun j => (f j).2
      simpa [← e, List.prod_ofFn, -List.ofFn_succ, Prod.fst_prod, Prod.snd_prod, u] using (m _ _).2 (H i ι)
    | zero => simpa using show (0, 0, 0) ∈ L from L.zero_mem
    | add a b _ _ h k => simpa [add_mul] using L.add_mem h k
    | smul q a _ h => simpa using L.smul_mem q h
  have vt {a i} (h : a ∈ V ^ i) : a.1 ∈ TateSubalgebra p ∧ a.2 ∈ TateSubalgebra p := by
    have l : V ≤ ((TateSubalgebra p).prod (TateSubalgebra p)).toSubmodule.restrictScalars ℚ_[p] := Submodule.span_le.2 (Set.range_subset_iff.2 t)
    exact Submodule.pow_induction_on_left V (C := (· ∈ ((TateSubalgebra p).prod (TateSubalgebra p)).restrictScalars ℚ_[p])) (Subalgebra.algebraMap_mem _) (fun _ _ => add_mem) (fun _ k _ => mul_mem (l k)) h
  have vP : MvPolynomial.aeval u P ∈ V ^ n := by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d k => ?_
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, ho.degree_eq_sum_deg_support k, Finsupp.prod]
    exact Submodule.smul_mem _ _ (Finset.cons_induction v1 (fun i s n h => by rw [Finset.prod_cons, Finset.sum_cons]; exact vm (Submodule.pow_mem_pow V (vu i) _) h) d.support)
  have vs : (s.map u).prod ∈ V ^ s.length ∧ coeff 0 (s.map u).prod.1 / coeff 0 (y b) ^ s.length = (s.map fun i => coeff 0 (y i) / coeff 0 (y b)).prod := s.rec ⟨v1, by simp⟩ fun i s h =>
    ⟨(pow_succ' V _).ge (Submodule.mul_mem_mul (vu i) h.1), by rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← h.2, List.length_cons, pow_succ', div_mul_div_comm]; simp [u]⟩
  rw [← show (MvPolynomial.aeval u P).1 = MvPolynomial.aeval y P from MvPolynomial.comp_aeval_apply u (AlgHom.fst ℚ_[p] _ _) P] at dm lt
  rw [← show (MvPolynomial.aeval u P).2 = MvPolynomial.aeval y' P from MvPolynomial.comp_aeval_apply u (AlgHom.snd ℚ_[p] _ _) P] at bd
  generalize MvPolynomial.aeval u P = P at *
  generalize (s.map u).prod = Q at vs
  obtain ⟨P0, δ, d1, hP⟩ := exists_Nb_lt_one_of_dominant_constant_coeff (vt vP).1 fun j q => (dm j q).1
  obtain ⟨b0, ε, e1, hb⟩ := exists_Nb_lt_one_of_dominant_constant_coeff (t b).1 fun j q => (dm j q).2
  obtain ⟨M, M0, hM⟩ := exists_Nb_of_mem_Ta (t b).2
  have θ0 := HasCoeffNormBound.z bd
  obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.2 b0) M0) ((div_lt_one (norm_pos_iff.2 P0)).2 lt)
  rw [div_pow, div_lt_div_iff₀ (by positivity) M0, mul_comm ‖_‖, ← norm_pow, ← norm_mul] at hA
  obtain ⟨a, q, a0, hq⟩ := exists_norm_smul_pow_sub_one_lt (mul_ne_zero (pow_ne_zero A P0) b0)
  replace hq : ‖(q : ℂ_[p]) * (coeff 0 P.1 ^ A * coeff 0 (y b)) ^ a - 1‖ < 1 := by rwa [Algebra.smul_def, eq_ratCast] at hq
  have sq (f : ℂ_[p]⟦X⟧) : (q : ℚ_[p]) • f = C (q : ℂ_[p]) * f := by ext; simp [Algebra.smul_def (A := ℂ_[p])]
  set Y := ((q : ℚ_[p]) • (P ^ A * u b) ^ a) ^ (2 * (p - 1)) with hY
  obtain ⟨γ, g1, gp, h1⟩ : ∃ γ < 1, (p : ℝ)⁻¹ ≤ γ ∧ HasCoeffNormBound (Y.1 - 1) γ := by
    have l := max_lt (max_lt d1 e1) (max_lt hq (l2_q1 (p := p)))
    refine ⟨_, l, by simp, coeffNormBound_pow_sub_one ?_ l.le _⟩
    have := coeffNormBound_C ((q : ℂ_[p]) * (coeff 0 P.1 ^ A * coeff 0 (y b)) ^ a - 1)
    rw [map_sub, map_one] at this
    convert Nb_mul_sub_one (this.mo (le_max_of_le_right (le_max_left _ _))) (coeffNormBound_pow_sub_one (Nb_mul_sub_one (coeffNormBound_pow_sub_one (hP.mo (by simp)) l.le A) (hb.mo (by simp)) l.le) l.le a) l.le using 2
    rw [Prod.smul_fst, sq, mul_pow (C _), mul_mul_mul_comm, mul_pow (_ * C _), ← mul_assoc, ← map_pow C, ← map_mul C, ← map_pow C, ← map_mul C, mul_assoc, ← mul_pow, inv_pow, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero A P0) b0), one_pow, mul_one]; rfl
  obtain ⟨β, b1, h2⟩ : ∃ β < 1, HasCoeffNormBound Y.2 β := by
    have := (coeffNormBound_C (q : ℂ_[p])).mul (((HasCoeffNormBound.pow bd A).mul hM).pow a)
    refine ⟨_, pow_lt_one₀ this.z ?_ (mul_ne_zero two_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt)), (sq _ ▸ this :).pow _⟩
    refine (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hA (by positivity) a0) (norm_pos_iff.2 fun e => by simp [e] at hq)).trans_le ?_
    rw [← norm_pow, ← norm_mul]; simpa using (IsUltrametricDist.norm_add_le_max _ 1).trans (max_le hq.le norm_one.le)
  obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero a0 (mul_ne_zero two_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt)))
  set G := (q : ℚ_[p]) ^ (2 * (p - 1)) • ((P ^ A * u b) ^ D * P ^ A) with hG
  have eY : Y = G * u b := by rw [hY, smul_pow, ← pow_mul, hD, pow_succ, hG, smul_mul_assoc, mul_assoc]
  have vb := (pow_one V).symm ▸ vu b
  have vG : G ∈ V ^ _ := Submodule.smul_mem _ _ (vm (vp (vm (vp vP A) vb) D) (vp vP A))
  have vY := eY ▸ vm vG vb
  have vQ := vm (vp vG s.length) (vm vs.1 (vp vb (ν + 1)))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z * Y.1 = 1 := ⟨_, PowerSeries.inv_mul_cancel _ fun e => by simpa [e, g1.not_ge] using h1 0⟩
  have tH := mul_mem (pow_mem (mem_tateAlgebra_of_mul_eq_one (vt vY).1 h1 g1 hZ) s.length) (vt vQ).1
  obtain ⟨⟨N, hN⟩, T⟩ := tendsto_normalized_coeff_mul_nhds_coeff hπ w tH (d := (n * A + 1) * a) (by positivity) ν
  obtain ⟨⟨N', hN'⟩, -⟩ := tendsto_normalized_coeff_mul_nhds_coeff hπ w' tH one_ne_zero 0
  obtain ⟨K, -, hK⟩ := exists_Nb_of_mem_Ta tH
  obtain ⟨K', -, hK'⟩ := exists_Nb_of_mem_Ta (vt vQ).2
  have e0 : coeff ν (Z ^ s.length * (G ^ s.length * (Q * u b ^ (ν + 1))).1 * W) = coeff ν W * coeff 0 (y b) ^ (ν + 1) * (coeff 0 Q.1 / coeff 0 (y b) ^ s.length) := by
    have := congrArg (constantCoeff · ^ s.length) (eY ▸ hZ :)
    rw [coeff_mul, Finset.sum_eq_single_of_mem (0, ν) (by simp) fun x k ne => by rw [W0 x.2 (by simp [Prod.ext_iff] at k ne; omega), mul_zero], mul_div_assoc', eq_div_iff (pow_ne_zero _ b0)]
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_one, Prod.fst_mul, Prod.pow_fst, u] at this ⊢
    linear_combination (constantCoeff Q.1 * constantCoeff (y b) ^ (ν + 1) * coeff ν W) * this
  rw [e0, vs.2] at T
  generalize G ^ s.length * (Q * u b ^ (ν + 1)) = R at *
  have sz {f : ℕ → ℂ_[p]⟦X⟧} {e : ℕ → ℝ} (h : ∀ j, HasCoeffNormBound (f j) (e j)) (t : Tendsto e atTop (𝓝 0)) (n : ℕ) (i : ℕ → ℕ) : Tendsto (fun j => (π ^ (n * p ^ j) / (n * p ^ j).factorial)⁻¹ * coeff (i j) (f j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [norm_mul, norm_inv, (tateSeries_n hπ).2]; exact mul_le_mul_of_nonneg_left (h j _) (by positivity)) (mul_zero (‖π ^ n / n.factorial‖⁻¹) ▸ t.const_mul _)
  have tp := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  refine c.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ((add_zero (_ : ℂ_[p]) ▸ T.add (sz (fun j => (Nb_pow_pow_sub_one h1 g1.le gp j).mul (hK.mul hN)) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1.z g1).mul_const _) ((p - 1) * ((n * A + 1) * a)) fun j => ν + 2 * ((p - 1) * ((n * A + 1) * a) * p ^ j)) :).prodMk_nhds
    (sz (fun j => ((h2.pow (p ^ j - s.length)).mul hK').mul hN') (by simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one h2.z b1).comp ((tendsto_sub_atTop_nat s.length).comp tp)).mul_const _).mul_const _) ((p - 1) * ((n * A + 1) * a)) fun j => ν + 2 * ((p - 1) * ((n * A + 1) * a) * p ^ j))))
    ((tp.eventually_ge_atTop s.length).mono fun j l => ?_)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le l
  have := L.smul_mem ((-p) ^ ((n * A + 1) * a * p ^ j) / ((p - 1) * ((n * A + 1) * a) * p ^ j).factorial)⁻¹ (vL (i := ν + 2 * ((p - 1) * ((n * A + 1) * a) * p ^ j)) (by
    convert vm (vp vY r) vQ using 2
    rw [hr]; zify at hD ⊢; linear_combination (n * A + 1) * (s.length + r) * hD))
  have e1 : Y.1 ^ p ^ j * (Z ^ s.length * R.1 * W) = Y.1 ^ r * R.1 * W := by rw [hr]; linear_combination (Y.1 ^ r * R.1 * W) * congrArg (· ^ s.length) hZ
  rw [← mul_add, ← map_add, sub_one_mul, add_sub_cancel, e1, show p ^ j - s.length = r by omega, show π ^ _ = _ from by rw [mul_assoc, pow_mul, hπ]]
  simpa [Algebra.smul_def (A := ℂ_[p])] using this
end ProPGrothendieck.CurvesOverTowers
