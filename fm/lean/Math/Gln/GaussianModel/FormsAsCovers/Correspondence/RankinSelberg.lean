import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.Poles

noncomputable section
namespace FormsAsCovers.Close
open Filter Topology ComplexConjugate Automorphic Automorphic.Primes
open Complex (I)
open AutomorphicGLn.Statement (Forms ResidueFieldSize powerSums tensor)
variable {k : Type} [Field k] [NumberField k]

def Tempered (α : Place k → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ z ∈ α v, ‖z‖ = 1

theorem norm_powerSum_le {s : Multiset ℂ} {r : ℝ} (h : ∀ z ∈ s, ‖z‖ ≤ r) (j : ℕ) : ‖(s.map (· ^ j)).sum‖ ≤ s.card * r ^ j := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (r ^ j) ?_).trans (by simp))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  exact fun z m => by grw [h z m]

open SteinbergRankThree.Analysis.Covers in
theorem euler_of_tempered {β : Place k → Multiset ℂ} {g : Place k → ℂ} {d : ℕ} {θ : ℝ} (card : ∀ v, (β v).card = d) (lt : θ < 1)
    (bound : ∀ v, ∀ z ∈ β v, ‖z‖ ≤ (pnorm v : ℝ) ^ θ) (large : ∀ᶠ v in cofinite, (β v).sum = g v ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) :
    Euler g (AutomorphicGLn.Statement.euler (powerSums β)) := by
  classical
  have S (σ : ℝ) (l : 1 < σ) : Summable fun v => ‖onPrimes g v‖ / (pnorm v : ℝ) ^ σ := by
    refine (((summable_ideals k l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left (d : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [large] with v ⟨e, le⟩
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold onPrimes; split_ifs
    · simpa [e, card] using norm_powerSum_le le 1
    · simp
  obtain ⟨σ, l, one⟩ := exists_between (max_lt lt one_half_lt_one)
  rw [max_lt_iff] at l
  let c (x : Place k × ℕ+) := powerSums β x / (x.2 : ℕ) - if x.2 = 1 then onPrimes g x.1 else 0
  have fin := eventually_cofinite.1 large
  have rest : Summable fun x => ‖c x‖ / (GaussianFoundations.HeckeCharacters₂.size x : ℝ) ^ σ := by
    refine ((((Primes.higher (F := k) (σ := σ) (by linarith)).comp_injective (Function.injective_id.prodMap PNat.natPred_injective)).add
      (summable_major fin.toFinset (sub_pos.2 l.1))).mul_left (d : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [(fin.prod (Set.finite_singleton (1 : ℕ+))).eventually_cofinite_notMem] with ⟨v, j⟩ n
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Function.comp, Prod.map, id, PNat.natPred_add_one, show j.natPred = 0 ↔ j = 1 from PNat.natPred_inj (n := 1), major, Set.Finite.mem_toFinset]
    by_cases e : j = 1 ∧ (pnorm v).Prime
    · have := (not_not.1 (not_and'.1 n e.1)).1
      rw [show c (v, j) = 0 by simp [c, onPrimes, e, powerSums, this], norm_zero, zero_div]
      positivity
    have le : ‖c (v, j)‖ ≤ ‖powerSums β (v, j)‖ := by
      simpa [c, onPrimes, ← ite_and, e] using div_le_self (norm_nonneg (powerSums β (v, j))) (Nat.one_le_cast.2 j.pos)
    have p := pnorm_pos v
    grw [le, ite_eq_right e, powerSums]
    split_ifs with bad
    · grw [norm_powerSum_le (bound v), card, mul_div_assoc]
      gcongr
      refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
      simp only [GaussianFoundations.HeckeCharacters₂.size, Nat.cast_pow]
      rw [Real.rpow_sub (by positivity), Real.rpow_pow_comm p.le, one_div_div]
    · grw [norm_powerSum_le (not_not.1 bad).2]
      simp [card, GaussianFoundations.HeckeCharacters₂.size, div_eq_mul_inv]
  refine ⟨S, fun s => Complex.exp (∑' x, c x / GaussianFoundations.HeckeCharacters₂.size x ^ s), fun s r =>
    ⟨(dirichlet_deriv rest (by linarith) (by linarith)).1.cexp, Complex.exp_ne_zero _⟩, fun s r => ?_⟩
  have a : HasSum (fun x : Place k × ℕ+ => (if x.2 = 1 then onPrimes g x.1 else 0) / GaussianFoundations.HeckeCharacters₂.size x ^ s) (primeSeries g s) :=
    ((Prod.mk_left_injective (1 : ℕ+)).hasSum_iff (by simp +contextual [eq_comm])).1
      (((S _ r).of_norm_bounded fun v => (norm_div_cpow (s := s) (by linarith) (onPrimes g v) (pnorm v)).le).hasSum.congr_fun (by simp [GaussianFoundations.HeckeCharacters₂.size]))
  have b : Summable fun x => c x / GaussianFoundations.HeckeCharacters₂.size x ^ s := rest.of_norm_bounded fun x =>
    (norm_div_cpow (by linarith) _ _).trans_le (div_rpow_le (norm_nonneg _) (by linarith) (by linarith) _)
  rw [← Complex.exp_add, ← (b.hasSum.add a).tsum_eq]
  simp only [c, sub_div, sub_add_cancel, div_div]; rfl

theorem sum_tensor (s t : Multiset ℂ) : (tensor s t).sum = s.sum * t.sum := by
  have e (z : ℂ) : (t.map (z * ·)).sum = z * t.sum := (map_multiset_sum (AddMonoidHom.mulLeft z) t).symm
  induction s using Multiset.induction <;> simp_all [tensor, add_mul]

variable {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) {σ τ : F.Form}
include P

open Classical in
theorem mean_normalised (a : Tempered (F.α σ)) (b : Tempered (F.α τ)) (m : F.IsNormalised σ) (n : F.IsNormalised τ) :
    Mean (fun v => (F.α σ v).sum * conj (F.α τ v).sum) (if σ = τ then 1 else 0) := fun t => by
  obtain ⟨β, h⟩ := P.rankinSelberg σ τ m n
  have half (σ) : P.θ σ < 1 / 2 := (P.θ_le σ).trans_lt (sub_lt_self _ (by positivity))
  have e := euler_of_tempered (g := fun v => (F.α σ v).sum * conj (F.α τ v).sum) h.card (by linarith [half σ, half τ]) h.bound <| by
    filter_upwards [a, b, (Ideal.finite_factors (P.cond_ne τ)).eventually_cofinite_notMem] with v a b u
    rw [h.unramified v u, sum_tensor, map_multiset_sum]
    simp only [tensor, Multiset.forall_mem_map_iff, true_and, Prod.forall, Multiset.mem_product]
    rintro x y ⟨p, q⟩
    obtain ⟨y, r, rfl⟩ := Multiset.mem_map.1 q
    simp [a x p, b y r]
  by_cases pole : σ = τ ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := pole
    have order := h.pole rfl
    obtain ⟨g, an, ne, eq⟩ := (meromorphicOrderAt_eq_int_iff (meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [order]; decide))).1 order
    let G := Function.update (fun s => (s - 1) * P.L σ σ s) 1 (g 1)
    have an : AnalyticAt ℂ G 1 := an.congr <| (eventually_nhdsWithin_iff.1 eq).mono fun s e => by
      obtain rfl | ne := eq_or_ne s 1
      · simp [G]
      · simp [G, ne, e ne, sub_ne_zero.2 ne]
    have := e.residue (t := 0) (A := (· - 1)) (G := G) (by fun_prop) (by simp) (by simpa) fun s l => by
      simp [G, show s ≠ 1 by rintro rfl; simp at l, h.eq s l]
    simpa [analyticOrderNatAt, an.analyticOrderAt_eq_zero.2 (by simpa [G])] using this
  have away : σ ≠ τ ∨ 1 + t * I ≠ 1 := by simpa using not_and_or.1 pole
  obtain ⟨c, free⟩ := P.zeroFree (F.rank σ + F.rank τ)
  obtain ⟨Y, free, p, q, r⟩ := (free.and <| (eventually_ge_atTop (F.conductor σ)).and <| (eventually_ge_atTop (F.conductor τ)).and (eventually_ge_atTop |t|)).exists
  have ne := free σ ⟨m, by simp, p⟩ τ ⟨n, by simp, q⟩ (1 + t * I) (by simpa using Real.rpow_nonneg ((abs_nonneg t).trans r) _) (by simpa) away
  have := e.residue (t := t) (A := fun _ => 1) analyticAt_const (by simp [analyticOrderAt_eq_zero.2]) (h.analytic _ away) fun s l => by simp [h.eq s l]
  simpa [analyticOrderNatAt, analyticOrderAt_eq_zero.2, ne, ← ite_and, and_comm.not.1 pole] using this

theorem exists_normalised (σ) : ∃ τ t, F.IsNormalised τ ∧ ∀ v, F.α σ v = (F.α τ v).map (· * osc t v) := by
  have m : (0 : ℝ) < F.rank σ := mod_cast P.rank_pos σ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ((F.arch σ).map Prod.snd).sum = -(F.rank σ * (2 * t * I)) :=
    ⟨-((F.arch σ).map Prod.snd).sum.im / (2 * F.rank σ), Complex.ext (by simp [P.unitary, -Complex.ofReal_div]) (by simp [-Complex.ofReal_div]; field_simp)⟩
  obtain ⟨τ, -, e, arch⟩ := P.twist σ t
  refine ⟨τ, t, by simp [Forms.IsNormalised, arch, ht, P.card_arch], fun v => ?_⟩
  have : (ResidueFieldSize v : ℂ) ^ (-(t * I)) * osc t v = 1 := by
    rw [Complex.cpow_neg]; exact inv_mul_cancel₀ (a := osc t v) (norm_ne_zero_iff.1 (by rw [norm_osc_eq_one]; simp))
  simp [e, mul_assoc, this]

theorem rankin (a : Tempered (F.α σ)) (b : Tempered (F.α τ)) : Mean (fun v => (F.α σ v).sum * conj (F.α τ v).sum) 0 ∨
    ∃ t, ∀ v, F.α σ v = (F.α τ v).map (· * osc t v) := by
  obtain ⟨σ', s, m, e⟩ := exists_normalised P σ
  obtain ⟨τ', t, n, f⟩ := exists_normalised P τ
  obtain rfl | ne := eq_or_ne σ' τ'
  · exact .inr ⟨s - t, fun v => by simp only [e, f, Multiset.map_map, Function.comp, mul_assoc, osc_eq_exp_log_pnorm_mul_I, ← Complex.exp_add]; simp only [← mul_assoc, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]⟩
  have := mean_normalised P (a.mono fun v => by simp [e]) (b.mono fun v => by simp [f]) m n
  refine .inl fun u => residue_congr (residue_shift s (residue_shift (-t) (this _))) (.of_forall fun v => ?_) (by simp [ne])
  simp [e, f, Multiset.sum_map_mul_right, oscillation_neg₂]; ring

theorem mean_square (a : Tempered (F.α σ)) : Mean (fun v => (F.α σ v).sum * conj (F.α σ v).sum) 1 := by
  obtain ⟨σ', s, m, e⟩ := exists_normalised P σ
  have b : Tempered (F.α σ') := a.mono fun v => by simp [e]
  exact (mean_normalised P b b m m).congr (fun v _ => by simp only [Complex.mul_conj']; simp [e, Multiset.sum_map_mul_right]) (by simp)

theorem exists_residue (a : Tempered (F.α σ)) (b : Tempered (F.α τ)) (t : ℝ) : ∃ m : ℕ, m ≤ 1 ∧
    Residue (fun v => (F.α σ v).sum * conj (F.α τ v).sum) t m ∧ (m = 1 → ∀ v, F.α σ v = (F.α τ v).map (· * (ResidueFieldSize v : ℂ) ^ (t * I))) ∧
      (σ = τ → t = 0 → m = 1) := by
  by_cases same : σ = τ ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := same
    exact ⟨1, le_rfl, by simpa using mean_square P a 0, by simp, by simp⟩
  obtain h | ⟨s, e⟩ := rankin P a b
  · exact ⟨0, by simp, by simpa using h t, by simp, by simpa using same⟩
  have h := (residue_shift (τ := t) s (mean_square P b _)).congr (h := fun v => (F.α σ v).sum * conj (F.α τ v).sum) fun v _ => by
    simp [e, Multiset.sum_map_mul_right]; ring
  obtain rfl | ne := eq_or_ne t s
  · exact ⟨1, le_rfl, by simpa using h, fun _ => e, by simp⟩
  · exact ⟨0, by simp, by simpa [sub_eq_zero, ne] using h, by simp, by simpa using same⟩

end FormsAsCovers.Close
