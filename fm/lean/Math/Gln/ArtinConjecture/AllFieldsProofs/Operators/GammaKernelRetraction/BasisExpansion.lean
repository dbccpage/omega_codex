import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.NullFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Filter Topology

namespace ArtinAllFieldsProofs.WittBasisExpansion
open ArtinSoluble.Z (WittSubring)

variable {p : ℕ} [hp : Fact p.Prime] {I Λ : Type} (E : I → Λ → WittSubring p)

theorem expand_unique
    (hind : LinearIndependent (IsLocalRing.ResidueField (WittSubring p)) fun i l => IsLocalRing.residue (WittSubring p) (E i l))
    {a : I → WittSubring p} (ha : Tendsto (fun i => (a i : ℂ_[p])) cofinite (𝓝 0))
    (hs : ∀ l, ∑' i, (a i : ℂ_[p]) * E i l = 0) : a = 0 := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hj' : (a j : ℂ_[p]) ≠ 0 := fun h => hj (Subtype.ext h)
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ (fun i => ‖(a i : ℂ_[p])‖)
    (null_iff.1 ha _ (norm_pos_iff.2 hj')) ⟨j, by simp only [Set.mem_ofPred_eq]; exact le_rfl⟩
  simp only [Set.mem_ofPred_eq] at hm hmax
  have hall : ∀ i, ‖(a i : ℂ_[p])‖ ≤ ‖(a m : ℂ_[p])‖ := fun i =>
    (le_total ‖(a i : ℂ_[p])‖ ‖(a j : ℂ_[p])‖).elim (fun h => h.trans hm) (fun h => hmax i h)
  have ham : a m ≠ 0 := by
    intro h
    have : ‖(a m : ℂ_[p])‖ = 0 := by rw [h]; simp
    exact hj' (norm_eq_zero.1 (le_antisymm (hm.trans this.le) (norm_nonneg _)))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ham ArtinSoluble.Z.WittSubring.irreducible
  have hnm : ‖(a m : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ n := by
    rw [hu, Subring.coe_mul, Subring.coe_pow, coe_p, norm_mul, norm_unit, norm_pow, one_mul]
  choose b hb using fun i => pow_dvd_of_norm n (a i) ((hall i).trans hnm.le)
  have hpn : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hbu : IsUnit (b m) := by
    have h1 : (p : WittSubring p) ^ n * b m = (p : WittSubring p) ^ n * u := by rw [← hb m, hu, mul_comm]
    rw [mul_left_cancel₀ (pow_ne_zero n ArtinSoluble.Z.WittSubring.irreducible.ne_zero) h1]
    exact u.isUnit
  have hab : ∀ i, (a i : ℂ_[p]) = (p : ℂ_[p]) ^ n * b i := fun i => by
    rw [hb i, Subring.coe_mul, Subring.coe_pow, coe_p]
  have hb0 : Tendsto (fun i => (b i : ℂ_[p])) cofinite (𝓝 0) := by
    have := ha.const_mul ((p : ℂ_[p]) ^ n)⁻¹
    rw [mul_zero] at this
    exact this.congr fun i => by rw [hab i, inv_mul_cancel_left₀ hpn]
  have hbs : ∀ l, ∑' i, (b i : ℂ_[p]) * E i l = 0 := fun l => by
    have := hs l
    simp only [hab, mul_assoc] at this
    rw [tsum_mul_left] at this
    exact (mul_eq_zero.1 this).resolve_left hpn
  have hfin := null_iff.1 hb0 1 one_pos
  set S := hfin.toFinset with hSdef
  have hS : ∀ i ∉ S, ‖(b i : ℂ_[p])‖ < 1 := fun i hi => by
    rw [hSdef, Set.Finite.mem_toFinset] at hi
    simpa using hi
  have hmS : m ∈ S := by
    rw [hSdef, Set.Finite.mem_toFinset]
    simp [(isUnit_iff_norm _).1 hbu]
  have hred : ∀ l, ∑ i ∈ S, IsLocalRing.residue (WittSubring p) (b i) * IsLocalRing.residue (WittSubring p) (E i l) = 0 := fun l => by
    obtain ⟨r, hr, e⟩ := tsum_sub_sum_small (f := fun i => b i * E i l)
      (summable_of_null (null_of_le hb0 fun i => by
        rw [Subring.coe_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _))) S
      (fun i hi => by
        rw [Subring.coe_mul, norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)) (hS i hi))
    simp only [Subring.coe_mul] at e
    rw [hbs l] at e
    have e2 : (∑ i ∈ S, b i * E i l : WittSubring p) = -r := by
      apply Subtype.ext
      rw [Subring.coe_neg]
      linear_combination -e
    have : IsLocalRing.residue (WittSubring p) (∑ i ∈ S, b i * E i l) = 0 := by
      rw [residue_eq_zero_iff_norm, e2, Subring.coe_neg, norm_neg]
      exact hr
    simpa [map_sum, map_mul] using this
  let c : I →₀ IsLocalRing.ResidueField (WittSubring p) :=
    Finsupp.onFinset S (fun i => if i ∈ S then IsLocalRing.residue (WittSubring p) (b i) else 0) fun i h => by
      by_contra hi; exact h (if_neg hi)
  have hc : Finsupp.linearCombination (IsLocalRing.ResidueField (WittSubring p))
      (fun i l => IsLocalRing.residue (WittSubring p) (E i l)) c = 0 := by
    funext l
    rw [Finsupp.linearCombination_apply]
    simp only [c]
    rw [Finsupp.onFinset_sum]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hred l]
      exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
    · intro i; exact zero_smul _ _
  have := congrArg (fun c : I →₀ IsLocalRing.ResidueField (WittSubring p) => c m) (linearIndependent_iff.1 hind c hc)
  simp only [c, Finsupp.onFinset_apply, if_pos hmS, Finsupp.coe_zero, Pi.zero_apply] at this
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hbu this

theorem expand_step
    (hspan : ∀ y : Λ → IsLocalRing.ResidueField (WittSubring p), ∃ c : I →₀ IsLocalRing.ResidueField (WittSubring p),
      ∀ l, y l = c.sum fun i z => z * IsLocalRing.residue (WittSubring p) (E i l))
    (y : Λ → WittSubring p) : ∃ c : I →₀ WittSubring p, ∃ y' : Λ → WittSubring p,
      ∀ l, (y l : ℂ_[p]) = ∑' i, (c i : ℂ_[p]) * E i l + p * y' l := by
  classical
  obtain ⟨c₀, hc₀⟩ := hspan fun l => IsLocalRing.residue (WittSubring p) (y l)
  have hc₀' : ∀ l, IsLocalRing.residue (WittSubring p) (y l) = c₀.sum fun i z => z * IsLocalRing.residue (WittSubring p) (E i l) := hc₀
  choose Lf hLf using (IsLocalRing.residue_surjective : Function.Surjective (IsLocalRing.residue (WittSubring p)))
  obtain ⟨L, hL0, hL⟩ : ∃ L : IsLocalRing.ResidueField (WittSubring p) → WittSubring p, L 0 = 0 ∧ ∀ z, IsLocalRing.residue (WittSubring p) (L z) = z := by
    refine ⟨fun z => if z = 0 then 0 else Lf z, by simp, fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, hLf]
  let c : I →₀ WittSubring p := c₀.mapRange L hL0
  have hc : ∀ i, c i = L (c₀ i) := fun i => Finsupp.mapRange_apply ..
  have hdiv : ∀ l, ∃ y' : WittSubring p, y l - ∑ i ∈ c₀.support, c i * E i l = p * y' := fun l => by
    apply ArtinSoluble.Z.WittSubring.dvd_iff.2
    rw [← residue_eq_zero_iff_norm, map_sub, map_sum, hc₀' l, Finsupp.sum]
    simp [hc, hL]
  choose y' hy' using hdiv
  refine ⟨c, y', fun l => ?_⟩
  rw [tsum_eq_sum (s := c₀.support) fun i hi => by rw [hc, Finsupp.notMem_support_iff.1 hi, hL0]; simp]
  have := congrArg (fun x : WittSubring p => (x : ℂ_[p])) (hy' l)
  simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, coe_p] at this
  push_cast at this
  linear_combination this

theorem expand_exists
    (hspan : ∀ y : Λ → IsLocalRing.ResidueField (WittSubring p), ∃ c : I →₀ IsLocalRing.ResidueField (WittSubring p),
      ∀ l, y l = c.sum fun i z => z * IsLocalRing.residue (WittSubring p) (E i l))
    (x : Λ → WittSubring p) : ∃ a : I → WittSubring p, Tendsto (fun i => (a i : ℂ_[p])) cofinite (𝓝 0) ∧
      ∀ l, (x l : ℂ_[p]) = ∑' i, (a i : ℂ_[p]) * E i l := by
  classical
  choose C Y hCY using expand_step E hspan
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → Λ → WittSubring p, s 0 = x ∧ ∀ n, s (n + 1) = Y (s n) :=
    ⟨fun n => Y^[n] x, rfl, fun n => Function.iterate_succ_apply' Y n x⟩
  have hq := ArtinSoluble.Z.WittSubring.norm_p (p := p)
  obtain ⟨f, hf⟩ : ∃ f : I → ℕ → ℂ_[p], ∀ i n, f i n = (p : ℂ_[p]) ^ n * C (s n) i := ⟨_, fun _ _ => rfl⟩
  have hf_le : ∀ i n, ‖f i n‖ ≤ ‖(p : ℂ_[p])‖ ^ n := fun i n => by
    rw [hf, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
  have hf_mem : ∀ i n, f i n ∈ WittSubring p := fun i n => by
    rw [hf]; exact mul_mem (pow_mem (natCast_mem _ p) n) (C (s n) i).2
  have hf_sum : ∀ i, Summable (f i) := fun i =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hq) (hf_le i)
  obtain ⟨a, ha⟩ : ∃ a : I → WittSubring p, ∀ i, (a i : ℂ_[p]) = ∑' n, f i n :=
    ⟨fun i => ⟨∑' n, f i n, tsum_mem_wittSubring (hf_mem i)⟩, fun _ => rfl⟩
  have htail : ∀ N i, ‖(a i : ℂ_[p]) - ∑ n ∈ Finset.range N, f i n‖ ≤ ‖(p : ℂ_[p])‖ ^ N := fun N i => by
    have e := (hf_sum i).sum_add_tsum_nat_add N
    have : (a i : ℂ_[p]) - ∑ n ∈ Finset.range N, f i n = ∑' n, f i (n + N) := by
      rw [ha, ← e]; ring
    rw [this]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => (hf_le i _).trans ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_add_left N n)
  have ha0 : Tendsto (fun i => (a i : ℂ_[p])) cofinite (𝓝 0) := by
    refine null_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq
    refine ((Finset.range N).finite_toSet.biUnion fun n _ => (C (s n)).support.finite_toSet).subset fun i hi => ?_
    by_contra hn
    have hz : ∀ n < N, C (s n) i = 0 := fun n hnN => by
      by_contra h
      exact hn (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hnN)) (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h)))
    have h0 : ∑ n ∈ Finset.range N, f i n = 0 :=
      Finset.sum_eq_zero fun n hn' => by rw [hf, hz n (Finset.mem_range.1 hn')]; simp
    have := htail N i
    rw [h0, sub_zero] at this
    simp only [Set.mem_ofPred_eq] at hi
    linarith
  refine ⟨a, ha0, fun l => ?_⟩
  have hid : ∀ N, (x l : ℂ_[p]) = ∑ n ∈ Finset.range N, (p : ℂ_[p]) ^ n * ∑' i, (C (s n) i : ℂ_[p]) * E i l +
      (p : ℂ_[p]) ^ N * s N l := by
    intro N
    induction N with
    | zero => simp [hs0]
    | succ N ih =>
      rw [ih, Finset.sum_range_succ, hCY (s N) l, hs N]
      ring
  have hsumm : ∀ n, Summable fun i => (C (s n) i : ℂ_[p]) * E i l := fun n =>
    summable_of_ne_finset_zero (s := (C (s n)).support) fun i hi => by simp [Finsupp.notMem_support_iff.1 hi]
  have haE : Summable fun i => (a i : ℂ_[p]) * E i l := summable_of_null (null_of_le ha0 fun i => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _))
  have key : ∀ N, ‖(x l : ℂ_[p]) - ∑' i, (a i : ℂ_[p]) * E i l‖ ≤ ‖(p : ℂ_[p])‖ ^ N := fun N => by
    obtain ⟨A, hA⟩ : ∃ A : I → ℂ_[p], ∀ i, A i = ∑ n ∈ Finset.range N, f i n := ⟨_, fun _ => rfl⟩
    have hterm : ∀ i, A i * E i l = ∑ n ∈ Finset.range N, (p : ℂ_[p]) ^ n * ((C (s n) i : ℂ_[p]) * E i l) := fun i => by
      rw [hA, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by rw [hf]; ring
    have hAE : ∑' i, A i * E i l = ∑ n ∈ Finset.range N, (p : ℂ_[p]) ^ n * ∑' i, (C (s n) i : ℂ_[p]) * E i l := by
      rw [tsum_congr hterm, Summable.tsum_finsetSum fun n _ => (hsumm n).mul_left _]
      exact Finset.sum_congr rfl fun n _ => tsum_mul_left
    have hAs : Summable fun i => A i * E i l := by
      rw [funext hterm]; exact summable_sum fun n _ => (hsumm n).mul_left _
    have e : (x l : ℂ_[p]) - ∑' i, (a i : ℂ_[p]) * E i l =
        (p : ℂ_[p]) ^ N * s N l - ∑' i, ((a i : ℂ_[p]) - A i) * E i l := by
      rw [show (fun i => ((a i : ℂ_[p]) - A i) * E i l) = fun i => (a i : ℂ_[p]) * E i l - A i * E i l from
        funext fun i => by ring, haE.tsum_sub hAs, hAE]
      conv_lhs => rw [hid N]
      ring
    rw [e]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    · rw [norm_neg]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun i => ?_
      rw [norm_mul, hA]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)).trans (htail N i)
  have : ‖(x l : ℂ_[p]) - ∑' i, (a i : ℂ_[p]) * E i l‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq) key
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end ArtinAllFieldsProofs.WittBasisExpansion
