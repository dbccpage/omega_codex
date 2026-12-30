import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology ComplexConjugate
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGaloisProofs.e_adj

theorem analytic_conj {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f (conj x)) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) x := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 x) (𝓝 (conj x)) := Complex.continuous_conj.tendsto x
  filter_upwards [hc.eventually h] with z hz
  have := hz.conj_conj
  simpa [Function.comp_def] using this

theorem mero_conj {f : ℂ → ℂ} {x : ℂ} (h : MeromorphicAt f (conj x)) :
    MeromorphicAt (fun z => conj (f (conj z))) x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, (analytic_conj hn).congr (Filter.Eventually.of_forall fun z => ?_)⟩
  simp [map_mul, map_pow, map_sub, smul_eq_mul]

section one
variable {F : Type} [Field F] [NumberField F]

theorem conj_ofReal_cpow₂ {x : ℝ} (hx : 0 ≤ x) (w : ℂ) : conj ((x : ℂ) ^ w) = (x : ℂ) ^ (conj w) := by
  by_cases h0 : x = 0
  · subst h0
    by_cases hw : w = 0
    · subst hw; simp
    · rw [Complex.ofReal_zero, Complex.zero_cpow hw, Complex.zero_cpow (by simpa using hw), map_zero]
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_pos.ne
  have h := Complex.conj_cpow (x : ℂ) (conj w) harg
  rw [Complex.conj_ofReal, Complex.conj_conj] at h
  exact h.symm

theorem term_swap (a b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term b a z p = conj (term a b (conj z) p) := by
  unfold term
  have hq := qpos p.1
  rw [map_div₀, map_mul, map_mul]
  congr 1
  · simp [mul_comm]
  · congr 1
    · simp
    · rw [conj_ofReal_cpow₂ hq.le]
      congr 1
      simp

theorem Z_swap {a b : Dat F} (z : ℂ) : Z b a z = conj (Z a b (conj z)) := by
  unfold Z
  rw [Complex.conj_tsum]
  exact tsum_congr fun p => term_swap a b z p

theorem term_expand (a : Dat F) {r : ℕ} (b : Fin r → Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term (a - fun v m => ∑ i, b i v m) (a - fun v m => ∑ i, b i v m) z p =
      term a a z p - ∑ j, term a (b j) z p - ∑ i, term (b i) a z p + ∑ i, ∑ j, term (b j) (b i) z p := by
  simp only [term, Pi.sub_apply, star_sub, star_sum, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    sub_div, Finset.sum_div, Finset.sum_sub_distrib]
  ring

theorem Z_expand (a : Dat F) {r : ℕ} (b : Fin r → Dat F) (ha : Conv a) (hb : ∀ i, Conv (b i)) {z : ℂ}
    (hz : 0 < z.re) :
    Z (a - fun v m => ∑ i, b i v m) (a - fun v m => ∑ i, b i v m) z =
      Z a a z - ∑ j, Z a (b j) z - ∑ i, Z (b i) a z + ∑ i, ∑ j, Z (b j) (b i) z := by
  unfold Z
  simp_rw [term_expand]
  have s1 := summable_term ha ha hz
  have s2 : ∀ j, Summable (term a (b j) z) := fun j => summable_term ha (hb j) hz
  have s3 : ∀ i, Summable (term (b i) a z) := fun i => summable_term (hb i) ha hz
  have s4 : ∀ i j, Summable (term (b j) (b i) z) := fun i j => summable_term (hb j) (hb i) hz
  have t2 : Summable fun p => ∑ j, term a (b j) z p := summable_sum fun j _ => s2 j
  have t3 : Summable fun p => ∑ i, term (b i) a z p := summable_sum fun i _ => s3 i
  have t4 : Summable fun p => ∑ i, ∑ j, term (b j) (b i) z p :=
    summable_sum fun i _ => summable_sum fun j _ => s4 i j
  rw [Summable.tsum_add ((s1.sub t2).sub t3) t4, Summable.tsum_sub (s1.sub t2) t3, Summable.tsum_sub s1 t2,
    Summable.tsum_finsetSum fun j _ => s2 j, Summable.tsum_finsetSum fun i _ => s3 i,
    Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => s4 i j]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum fun j _ => s4 i j

end one

section two
variable {F : Type} [Field F] [NumberField F]

theorem cont_delta (a : Dat F) {r : ℕ} (b : Fin r → Dat F) (ha : Conv a) (hb : ∀ i, Conv (b i))
    (haa : ∃ G, Cont a a G) (hab : ∀ j, ∃ G, Cont a (b j) G) (hbb : ∀ i j, ∃ G, Cont (b j) (b i) G) :
    ∃ G, Cont (a - fun v m => ∑ i, b i v m) (a - fun v m => ∑ i, b i v m) G := by
  obtain ⟨G0, ⟨U0, hU0, hs0, hm0⟩, he0⟩ := haa
  choose G1 hU1 he1 using hab
  choose U1 hU1o hs1 hm1 using hU1
  choose G2 hU2 he2 using hbb
  choose U2 hU2o hs2 hm2 using hU2
  set U : Set ℂ := U0 ∩ (⋂ j, U1 j) ∩ (⋂ i, (fun z => conj z) ⁻¹' U1 i) ∩ ⋂ i, ⋂ j, U2 i j with hU
  have hUo : IsOpen U := by
    refine ((hU0.inter (isOpen_iInter_of_finite hU1o)).inter (isOpen_iInter_of_finite fun i =>
      (hU1o i).preimage Complex.continuous_conj)).inter (isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j => hU2o i j)
  have hUs : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    refine ⟨⟨⟨hs0 hz, Set.mem_iInter.2 fun j => hs1 j hz⟩, Set.mem_iInter.2 fun i => hs1 i ?_⟩,
      Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => hs2 i j hz⟩
    simpa using hz
  refine ⟨fun z => G0 z * (∏ i, ∏ j, G2 i j z) / ((∏ j, G1 j z) * ∏ i, conj (G1 i (conj z))),
    ⟨U, hUo, hUs, ?_⟩, ?_⟩
  · have h0 : MeromorphicOn G0 U := hm0.mono_set fun z hz => hz.1.1.1
    have h1 : ∀ j, MeromorphicOn (G1 j) U := fun j => (hm1 j).mono_set fun z hz =>
      Set.mem_iInter.1 hz.1.1.2 j
    have h2 : ∀ i j, MeromorphicOn (G2 i j) U := fun i j => (hm2 i j).mono_set fun z hz =>
      Set.mem_iInter.1 (Set.mem_iInter.1 hz.2 i) j
    have h3 : ∀ i, MeromorphicOn (fun z => conj (G1 i (conj z))) U := fun i z hz =>
      mero_conj (hm1 i _ (Set.mem_iInter.1 hz.1.2 i))
    exact (h0.fun_mul (MeromorphicOn.fun_prod fun i _ => MeromorphicOn.fun_prod fun j _ => h2 i j)).fun_div
      ((MeromorphicOn.fun_prod fun j _ => h1 j).fun_mul (MeromorphicOn.fun_prod fun i _ => h3 i))
  · intro z hz
    rw [Z_expand a b ha hb hz]
    have hz' : 0 < (conj z).re := by simpa using hz
    simp only [Complex.exp_add, Complex.exp_sub, Complex.exp_sum]
    rw [he0 z hz]
    have e2 : ∏ i, ∏ j, G2 i j z = ∏ i, ∏ j, Complex.exp (Z (b j) (b i) z) :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => he2 i j z hz
    have e1 : ∏ j, G1 j z = ∏ j, Complex.exp (Z a (b j) z) := Finset.prod_congr rfl fun j _ => he1 j z hz
    have e3 : ∏ i, conj (G1 i (conj z)) = ∏ i, Complex.exp (Z (b i) a z) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Z_swap, Complex.exp_conj, he1 i _ hz']
    rw [e1, e2, e3]
    ring
end two

theorem landau_step {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hOrth : Orth) (hAdj : Adj) (hLandau : Landau) (hOrders : Orders)
    (B : RamanujanSelberg.Form K) (hB : ArtinGalois.Aut.Sph B.φ) (hA : InducedPairContinuation F B) (S : RamanujanSelberg.RealIsobaricSum F) (hS : IsSum S)
    (hP : Pair (ind F (cuspFormDatum B) - isobaricSumDatum S) (ind F (cuspFormDatum B) - isobaricSumDatum S) 0) :
    ∃ β : ℝ, 0 < β ∧
      Summable fun p => ‖term (ind F (cuspFormDatum B) - isobaricSumDatum S) (ind F (cuspFormDatum B) - isobaricSumDatum S) (-(8 * β : ℝ)) p‖ := by
  have hConvπ : ∀ i, Conv (cuspFormDatum (S.f i)) := fun i => (hOrth F (S.f i) (S.f i) (hS.2 i) (hS.2 i)).2.1
  have hLocalConvolutionProperties : Conv (cuspFormDatum B) := (hOrth K B B hB hB).2.1
  have hConvφ : Conv (ind F (cuspFormDatum B)) := ((hAdj F K).2.1 (cuspFormDatum B) 1 hLocalConvolutionProperties one_pos).1
  have hPi' : isobaricSumDatum S = fun v m => ∑ i, cuspFormDatum (S.f i) v m := by
    funext v m; simp [isobaricSumDatum, hS.1 _]
  obtain ⟨G, hG⟩ := cont_delta (ind F (cuspFormDatum B)) (fun i => cuspFormDatum (S.f i)) hConvφ hConvπ hA.1
    (fun j => hA.2.1 (S.f j) (hS.2 j)) (fun i j => (hOrth F _ _ (hS.2 j) (hS.2 i)).1)
  rw [← hPi'] at hG
  obtain ⟨n, hord, hpair⟩ := hOrders F _ _ G hP.1 hP.1 hG
  have hn : n = 0 := by
    have := tendsto_nhds_unique hpair.2.2 hP.2.2
    exact_mod_cast this
  subst hn
  exact hLandau F _ G hP.1 hG (by simpa using hord)

end ArtinGaloisProofs.TowerRankinSelbergBounds
