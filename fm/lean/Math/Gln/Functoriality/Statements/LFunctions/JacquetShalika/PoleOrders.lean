import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
section
open Filter Complex
noncomputable section
namespace TransferCuspidality.JacquetShalikaCriterion

theorem order_unique {L M : ℂ → ℂ} (hL : Meromorphic L) (hM : Meromorphic M) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → L s = M s) (z : ℂ) : meromorphicOrderAt L z = meromorphicOrderAt M z := by
  have hD : Meromorphic (L - M) := fun x => (hL x).sub (hM x)
  have htop : ∀ u, meromorphicOrderAt (L - M) u = ⊤ := by
    by_contra hne
    push Not at hne
    have hall := (hD.exists_meromorphicOrderAt_ne_top_iff_forall).1 hne ((c + 1 : ℝ) : ℂ)
    apply hall
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : ((c + 1 : ℝ) : ℂ) ∈ {s : ℂ | c < s.re} := by simp
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem)] with s hs
    simp [h s hs]
  have h2 := meromorphicOrderAt_eq_top_iff.1 (htop z)
  apply meromorphicOrderAt_congr
  filter_upwards [h2] with s hs
  exact sub_eq_zero.1 hs

theorem order_zero_of {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x ≠ 0) :
    meromorphicOrderAt f x = 0 := by
  have := (meromorphicOrderAt_eq_int_iff (n := 0) hf.meromorphicAt).2
    ⟨f, hf, h0, Eventually.of_forall (fun z => by simp)⟩
  simpa using this

theorem analyticAt_shift (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (c : ℝ) (x : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => φ (s + c)) x :=
  (hφ.comp (differentiable_id.add_const _)).analyticAt x

theorem factor_mero (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (e : ℕ) (t c : ℝ) :
    Meromorphic (fun s : ℂ => φ (s + c) / (s + c - 1 - t * I) ^ e) := by
  intro x
  have h2 : AnalyticAt ℂ (fun s : ℂ => (s + c - 1 - t * I) ^ e) x := by fun_prop
  exact (analyticAt_shift φ hφ c x).meromorphicAt.div h2.meromorphicAt

theorem factor_pole (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (hnz : ∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0)
    (c w : ℝ) (hw : w + c = 1) :
    meromorphicOrderAt (fun s : ℂ => φ (s + c) / (s + c - 1 - ((0 : ℝ) : ℂ) * I) ^ 1) (w : ℂ) =
      ((-1 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (factor_mero φ hφ 1 0 c _)]
  refine ⟨fun s => φ (s + c), analyticAt_shift φ hφ c _, ?_, ?_⟩
  · apply hnz
    have : ((w : ℂ) + c).re = w + c := by simp
    rw [this, hw]
  · have hc : (c : ℂ) = 1 - w := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hw
      push_cast at this
      linear_combination this
    refine Eventually.of_forall (fun s => ?_)
    have : s + c - 1 - ((0 : ℝ) : ℂ) * I = s - w := by rw [hc]; push_cast; ring
    simp only [this, zpow_neg_one, smul_eq_mul, pow_one, div_eq_inv_mul]

theorem factor_le (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (hnz : ∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0)
    (e : ℕ) (he : e ≤ 1) (t c w : ℝ) (hw : 1 ≤ w + c) :
    meromorphicOrderAt (fun s : ℂ => φ (s + c) / (s + c - 1 - t * I) ^ e) (w : ℂ) ≤ 0 := by
  have hφw : φ ((w : ℂ) + c) ≠ 0 := by
    apply hnz
    have : ((w : ℂ) + c).re = w + c := by simp
    rw [this]; exact hw
  by_cases hD : ((w : ℂ) + c - 1 - t * I) ^ e = 0
  · have he1 : e = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with h | h
      · subst h; simp at hD
      · exact h
    subst he1
    rw [pow_one] at hD
    have hre := congrArg Complex.re hD
    have him := congrArg Complex.im hD
    simp at hre him
    subst him
    rw [factor_pole φ hφ hnz c w (by linarith)]
    exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
  · have han : AnalyticAt ℂ (fun s : ℂ => φ (s + c) / (s + c - 1 - t * I) ^ e) (w : ℂ) :=
      (analyticAt_shift φ hφ c _).div (by fun_prop) hD
    rw [order_zero_of han (div_ne_zero hφw hD)]

end TransferCuspidality.JacquetShalikaCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaCriterion

section multisets

theorem multiset_map_finset_sum₈ {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, M i).map g = ∑ i ∈ s, (M i).map g := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Multiset.map_add, ih]

theorem multiset_prod_finset_sum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) :
    (∑ i ∈ s, M i).prod = ∏ i ∈ s, (M i).prod := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, Multiset.prod_add, ih]

theorem detF_finset_sum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) (X : ℂ) :
    inverseEulerFactor (∑ i ∈ s, M i) X = ∏ i ∈ s, inverseEulerFactor (M i) X := by
  unfold inverseEulerFactor; rw [multiset_map_finset_sum₈, multiset_prod_finset_sum]

theorem eulerPolynomial_map_mul (M : Multiset ℂ) (c X : ℂ) : inverseEulerFactor (M.map (· * c)) X = inverseEulerFactor M (c * X) := by
  unfold inverseEulerFactor; rw [Multiset.map_map]; congr 1; apply Multiset.map_congr rfl; intro z _
  simp only [Function.comp]; ring

theorem pairs_finset_sum_left {ι : Type} (op : ℂ → ℂ → ℂ) (s : Finset ι) (A : ι → Multiset ℂ) (B : Multiset ℂ) :
    pairs op (∑ i ∈ s, A i) B = ∑ i ∈ s, pairs op (A i) B := by
  induction s using Finset.induction with
  | empty => simp [pairs]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]; simp [pairs, Multiset.add_bind]

theorem pairs_finset_sum_right {ι : Type} (op : ℂ → ℂ → ℂ) (s : Finset ι) (A : Multiset ℂ) (B : ι → Multiset ℂ) :
    pairs op A (∑ i ∈ s, B i) = ∑ i ∈ s, pairs op A (B i) := by
  induction s using Finset.induction with
  | empty => simp [pairs]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]; simp [pairs, Multiset.bind_add]

theorem pairs_div_map (A B : Multiset ℂ) (c c' : ℂ) :
    pairs (· / ·) (A.map (· * c)) (B.map (· * c')) = (pairs (· / ·) A B).map (· * (c / c')) := by
  unfold pairs
  rw [Multiset.bind_map, Multiset.map_bind]
  congr 1; funext x
  rw [Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl; intro y _
  simp only [Function.comp]; rw [mul_div_mul_comm]

end multisets

variable {F : Type} [Field F] [NumberField F]

theorem q_gt (v : Pl F) : 1 < q v := by
  unfold q
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)

def cq (v : Pl F) (x : ℝ) : ℂ := ((q v ^ (-x) : ℝ) : ℂ)

theorem cq_mul_cq_mul_cpow_neg (v : Pl F) (x y : ℝ) (s : ℂ) :
    cq v x * cq v y * (q v : ℂ) ^ (-s) = (q v : ℂ) ^ (-(s + ((x + y : ℝ) : ℂ))) := by
  have hq : 0 < q v := lt_trans zero_lt_one (q_gt v)
  have hq0 : (q v : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold cq
  rw [ofReal_cpow hq.le, ofReal_cpow hq.le, ← cpow_add _ _ hq0, ← cpow_add _ _ hq0]
  congr 1; push_cast; ring

def mem (P : RealIsobaricSum F) (i : Fin P.r) : Fam F := fun v =>
  if h : ∃ b, Sat v (P.f i).φ b then h.choose else 0

theorem mem_sat (P : RealIsobaricSum F) (a : Fam F) (v : Pl F) (h : P.HasIsobaricSatakeParameters v (a v)) (i : Fin P.r) :
    Sat v (P.f i).φ (mem P i v) := by
  obtain ⟨b, hb, -⟩ := h
  have ex : ∃ b, Sat v (P.f i).φ b := ⟨b i, hb i⟩
  simp only [mem, dif_pos ex]; exact ex.choose_spec

theorem mem_par (P : RealIsobaricSum F) (a : Fam F) (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v)) (i : Fin P.r) :
    Par (P.f i) (mem P i) := hs.mono fun v h => mem_sat P a v h i

theorem mem_cusp (P : RealIsobaricSum F) (a : Fam F) (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v)) (i : Fin P.r) :
    IsCuspidalFamily (mem P i) := ⟨P.f i, mem_par P a hs i⟩

theorem a_eq (hO : FamilyOperations) (P : RealIsobaricSum F) (a : Fam F) (v : Pl F) (h : P.HasIsobaricSatakeParameters v (a v)) :
    a v = ∑ i, (mem P i v).map (· * cq v (P.x i)) := by
  obtain ⟨b, hb, hab⟩ := h
  rw [hab]
  apply Finset.sum_congr rfl; intro i _
  rw [(hO F).2.1 (P.f i) v (b i) (mem P i v) (hb i) (mem_sat P a v ⟨b, hb, hab⟩ i)]
  rfl

end TransferCuspidality.JacquetShalikaCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaCriterion

theorem count_one (n : ℕ) (R : Fin n → Fin n → Prop) (hR : ∀ i, R i i) :
    (∑ i, ∑ j, if R i j then 1 else 0 : ℕ) = 1 ↔ n = 1 := by
  have lo : n ≤ ∑ i, ∑ j, (if R i j then 1 else 0 : ℕ) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        calc (1 : ℕ) = if R i i then 1 else 0 := by simp [hR i]
          _ ≤ _ := Finset.single_le_sum (f := fun j => if R i j then 1 else 0) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
  have hi : (∑ i, ∑ j, (if R i j then 1 else 0 : ℕ)) ≤ n * n := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 1 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      _ = n * n := by simp
  constructor
  · intro h
    rcases n with _ | _ | n
    · simp at h
    · rfl
    · rw [h] at lo; omega
  · intro h; subst h
    rw [one_mul] at hi; omega

variable {F : Type} [Field F] [NumberField F]

theorem aut_finset_sum (hD : DecompositionFacts F) {ι : Type} (s : Finset ι) (d : ι → Fam F) (hd : ∀ i, Aut (d i)) :
    Aut (∑ i ∈ s, d i) := by
  induction s using Finset.induction with
  | empty => simpa using hD.zero
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact hD.add _ _ (hd k) ih

theorem homPoleOrder_finset_sum_left (hD : DecompositionFacts F) (hP : Pairing F) {ι : Type} (s : Finset ι) (d : ι → Fam F)
    (hd : ∀ i, Aut (d i)) (b : Fam F) (hb : Aut b) : homPoleOrder (∑ i ∈ s, d i) b = ∑ i ∈ s, homPoleOrder (d i) b := by
  induction s using Finset.induction with
  | empty => simpa using hP.zeroL b
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, hP.addL _ _ _ (hd k) (aut_finset_sum hD s d hd) hb, ih]

theorem homPoleOrder_finset_sum_right (hD : DecompositionFacts F) (hP : Pairing F) {ι : Type} (s : Finset ι) (d : ι → Fam F)
    (hd : ∀ i, Aut (d i)) (b : Fam F) (hb : Aut b) : homPoleOrder b (∑ i ∈ s, d i) = ∑ i ∈ s, homPoleOrder b (d i) := by
  induction s using Finset.induction with
  | empty => simpa using hP.zeroR b
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, hP.addR _ _ _ hb (hd k) (aut_finset_sum hD s d hd), ih]

theorem cuspidal_iff_simple_pole_of_unitary (hO : FamilyOperations) (hL : SatakeFamilyIdentities₂ F) (hD : DecompositionFacts F) (hP : Pairing F) (P : RealIsobaricSum F) (a : Fam F)
    (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v)) (hu : P.Unitary) :
    (IsCuspidalFamily a ↔ P.r = 1) ∧ (IsCuspidalFamily a ↔ Pole (hom a a) 1) := by
  have hA : Aut a := ⟨P, hu, hs⟩
  refine ⟨?_, hP.critP a hA⟩
  rw [hP.crit a hA]
  have hiso : Iso a (∑ i, mem P i) := by
    filter_upwards [hs] with v hv
    rw [a_eq hO P a v hv, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro i _
    simp [cq, hu i]
  have hdC := mem_cusp P a hs
  have hdA : ∀ i, Aut (mem P i) := fun i => hD.ofCusp _ (hdC i)
  have hS := aut_finset_sum hD Finset.univ (mem P) hdA
  rw [hP.iso a a _ _ hiso hiso, homPoleOrder_finset_sum_left hD hP _ _ hdA _ hS]
  rw [Finset.sum_congr rfl fun i _ => homPoleOrder_finset_sum_right hD hP Finset.univ (mem P) hdA _ (hdA i)]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hP.cusp _ _ (hdC i) (hdC j)]
  exact count_one P.r (fun i j => Iso (mem P i) (mem P j)) fun i => hL.refl _

theorem sum_rank_mul_exponent_eq_zero (hO : FamilyOperations) (hL : SatakeFamilyIdentities₂ F) (hD : DecompositionFacts F) (P : RealIsobaricSum F) (a : Fam F)
    (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v))
    (hc : ∀ᶠ v in cofinite, (a v).map star = (a v).map (·⁻¹)) :
    ∑ i, ((P.f i).n : ℝ) * P.x i = 0 := by
  have hdA : ∀ i, Aut (mem P i) := fun i => hD.ofCusp _ (mem_cusp P a hs i)
  have hG : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v) ∧ (a v).map star = (a v).map (·⁻¹) ∧
      ∀ i, (mem P i v).card = (P.f i).n ∧ ‖(mem P i v).prod‖ = 1 := by
    refine hs.and (hc.and (Filter.eventually_all.2 fun i => ?_))
    filter_upwards [hD.rankP _ _ (mem_par P a hs i), hD.nz _ (hdA i)] with v h1 h2
    exact ⟨h1, h2.2.2⟩
  obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v, P.HasIsobaricSatakeParameters v (a v) ∧ (a v).map star = (a v).map (·⁻¹) ∧
      ∀ i, (mem P i v).card = (P.f i).n ∧ ‖(mem P i v).prod‖ = 1 := by
    by_contra hno
    exact hL.inf (hG.mono fun v hv => hno ⟨v, hv⟩)
  have hq := q_gt v
  have hq0 : 0 < q v := lt_trans zero_lt_one hq
  set p := (a v).prod with hpdef
  have hnorm : ‖p‖ = ∏ i, (q v ^ (-P.x i)) ^ (P.f i).n := by
    rw [hpdef, a_eq hO P a v hv1, multiset_prod_finset_sum, norm_prod]
    apply Finset.prod_congr rfl; intro i _
    rw [Multiset.prod_map_mul, norm_mul, Multiset.map_id', (hv3 i).2, one_mul, Multiset.map_const',
      Multiset.prod_replicate, norm_pow, (hv3 i).1, cq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
  have hpos : 0 < ‖p‖ := by
    rw [hnorm]; exact Finset.prod_pos fun i _ => pow_pos (Real.rpow_pos_of_pos hq0 _) _
  have hinv : ‖p‖ = ‖p‖⁻¹ := by
    have h1 : star p = p⁻¹ := by
      rw [hpdef, ← Multiset.prod_map_inv', ← hv2]
      exact (map_multiset_prod (starRingEnd ℂ) (a v)).trans rfl
    rw [← norm_inv, ← h1, norm_star]
  have h1 : ‖p‖ = 1 := by
    have : ‖p‖ * ‖p‖ = 1 := by
      calc ‖p‖ * ‖p‖ = ‖p‖ * ‖p‖⁻¹ := by rw [← hinv]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith
  rw [h1] at hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_one, Real.log_prod (fun i _ => pow_ne_zero _ (Real.rpow_pos_of_pos hq0 _).ne')] at hlog
  simp only [Real.log_pow, Real.log_rpow hq0] at hlog
  have hl : 0 < Real.log (q v) := Real.log_pos hq
  have : (∑ i, ((P.f i).n : ℝ) * P.x i) * Real.log (q v) = 0 := by
    rw [Finset.sum_mul]
    have h2 : ∑ i, ((P.f i).n : ℝ) * P.x i * Real.log (q v) = -∑ i, ((P.f i).n : ℝ) * (-P.x i * Real.log (q v)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h2, ← hlog, neg_zero]
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h hl.ne'

end TransferCuspidality.JacquetShalikaCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

theorem inv_rep (hO : FamilyOperations) (P : RealIsobaricSum F) (a : Fam F) (v : Pl F) (hv : P.HasIsobaricSatakeParameters v (a v))
    (hcv : (a v).map star = (a v).map (·⁻¹))
    (hdc : ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹)) :
    a v = ∑ j, (mem P j v).map (· * (cq v (P.x j))⁻¹) := by
  have h1 : (a v).map (·⁻¹) = ∑ j, (mem P j v).map (fun z => z⁻¹ * cq v (P.x j)) := by
    rw [← hcv, a_eq hO P a v hv, multiset_map_finset_sum₈]
    apply Finset.sum_congr rfl; intro j _
    have : (mem P j v).map (fun z => z⁻¹ * cq v (P.x j)) =
        ((mem P j v).map (·⁻¹)).map (· * cq v (P.x j)) := by rw [Multiset.map_map]; rfl
    rw [this, ← hdc j, Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl; intro z _
    simp [cq]
  calc a v = ((a v).map (·⁻¹)).map (·⁻¹) := by rw [Multiset.map_map]; simp
    _ = _ := by
      rw [h1, multiset_map_finset_sum₈]; apply Finset.sum_congr rfl; intro j _
      rw [Multiset.map_map]; apply Multiset.map_congr rfl; intro z _
      simp [mul_comm]

theorem hom_eq (hO : FamilyOperations) (P : RealIsobaricSum F) (a : Fam F) (v : Pl F) (hv : P.HasIsobaricSatakeParameters v (a v))
    (hcv : (a v).map star = (a v).map (·⁻¹))
    (hdc : ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹)) :
    hom a a v = ∑ p : Fin P.r × Fin P.r,
      (hom (mem P p.1) (mem P p.2) v).map (· * (cq v (P.x p.1) * cq v (P.x p.2))) := by
  have e1 := a_eq hO P a v hv
  have e2 := inv_rep hO P a v hv hcv hdc
  calc hom a a v = pairs (· / ·) (∑ i, (mem P i v).map (· * cq v (P.x i)))
        (∑ j, (mem P j v).map (· * (cq v (P.x j))⁻¹)) := by rw [← e1, ← e2]; rfl
    _ = _ := by
      rw [pairs_finset_sum_left, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [pairs_finset_sum_right]
      apply Finset.sum_congr rfl; intro j _
      rw [pairs_div_map, div_inv_eq_mul]; rfl

theorem euler_eq (hO : FamilyOperations) (P : RealIsobaricSum F) (a : Fam F) (v : Pl F) (hv : P.HasIsobaricSatakeParameters v (a v))
    (hcv : (a v).map star = (a v).map (·⁻¹))
    (hdc : ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹)) (s : ℂ) :
    (inverseEulerFactor (hom a a v) ((q v : ℂ) ^ (-s)))⁻¹ = ∏ p : Fin P.r × Fin P.r,
      (inverseEulerFactor (hom (mem P p.1) (mem P p.2) v) ((q v : ℂ) ^ (-(s + ((P.x p.1 + P.x p.2 : ℝ) : ℂ)))))⁻¹ := by
  rw [hom_eq hO P a v hv hcv hdc, detF_finset_sum, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro p _
  rw [eulerPolynomial_map_mul, cq_mul_cq_mul_cpow_neg]

end TransferCuspidality.JacquetShalikaCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

theorem exponent_nonneg_of_pole (hO : FamilyOperations) (hL : SatakeFamilyIdentities₂ F) (hR : RankinSelbergFacts) (P : RealIsobaricSum F) (a : Fam F)
    (hs : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v))
    (hc : ∀ᶠ v in cofinite, (a v).map star = (a v).map (·⁻¹)) (m : ℕ) (hp : Pole (hom a a) m) :
    ∀ i, 0 ≤ P.x i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨k, hk⟩ := hneg
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ P.x ⟨k, Finset.mem_univ k⟩
  have hx0 : P.x i0 < 0 := lt_of_le_of_lt (hi0 k (Finset.mem_univ k)) hk
  have hdc : ∀ j, ∀ᶠ v in cofinite, (mem P j v).map star = (mem P j v).map (·⁻¹) := fun j =>
    ((hO F).2.2 _ (mem_cusp P a hs j)).2.2.2.mono fun v h => h.2
  have hG : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v) ∧ (a v).map star = (a v).map (·⁻¹) ∧
      ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹) :=
    hs.and (hc.and (Filter.eventually_all.2 hdc))
  obtain ⟨S0, hS0⟩ := Filter.eventually_atTop.1 hp
  set B := (Filter.eventually_cofinite.1 hG).toFinset with hB
  obtain ⟨L, ⟨hLm, xL, hLe⟩, -, hLs⟩ := hS0 (S0 ∪ B) Finset.subset_union_left
  have hgood : ∀ v, v ∉ S0 ∪ B → P.HasIsobaricSatakeParameters v (a v) ∧ (a v).map star = (a v).map (·⁻¹) ∧
      ∀ j, (mem P j v).map star = (mem P j v).map (·⁻¹) := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_right _ (by simpa [hB] using h))
  have hrs : ∀ p : Fin P.r × Fin P.r, ∃ (φ : ℂ → ℂ) (e : ℕ) (t : ℝ), Differentiable ℂ φ ∧
      (∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0) ∧ e ≤ 1 ∧
      Euler (fun v => inverseEulerFactor (hom (mem P p.1) (mem P p.2) v)) (S0 ∪ B) 1 (fun s => φ s / (s - 1 - t * I) ^ e) ∧
      (e = 1 ∧ t = 0 ↔ Iso (mem P p.1) (mem P p.2)) := fun p =>
    hR F (P.f p.1) (P.f p.2) (S0 ∪ B) _ _ fun v hv =>
      ⟨mem_sat P a v (hgood v hv).1 _, mem_sat P a v (hgood v hv).1 _⟩
  choose φ e t hφ hnz he hE hI using hrs
  set c : Fin P.r × Fin P.r → ℝ := fun p => P.x p.1 + P.x p.2 with hcdef
  set M : ℂ → ℂ := fun s => ∏ p, φ p (s + (c p : ℂ)) / (s + (c p : ℂ) - 1 - t p * I) ^ e p with hMdef
  have hMm : Meromorphic M := fun x =>
    MeromorphicAt.fun_prod fun p _ => factor_mero (φ p) (hφ p) (e p) (t p) (c p) x
  set C : ℝ := max xL (1 + ∑ p, |c p|) with hC
  have hagree : ∀ s : ℂ, C < s.re → L s = M s := by
    intro s hsC
    have h1 : xL < s.re := lt_of_le_of_lt (le_max_left _ _) hsC
    have h2 : 1 + ∑ p, |c p| < s.re := lt_of_le_of_lt (le_max_right _ _) hsC
    have hb : ∀ p, 1 < (s + (c p : ℂ)).re := fun p => by
      have : |c p| ≤ ∑ p, |c p| := Finset.single_le_sum (f := fun p => |c p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)
      have := neg_abs_le (c p)
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
    have hM' : HasProd (fun v : {v // v ∉ S0 ∪ B} => (inverseEulerFactor (hom a a v.1) ((q v.1 : ℂ) ^ (-s)))⁻¹) (M s) := by
      have := hasProd_prod (s := Finset.univ) (fun p _ => hE p (s + (c p : ℂ)) (hb p))
      convert this using 1
      funext v
      have hv := hgood v.1 v.2
      rw [euler_eq hO P a v.1 hv.1 hv.2.1 hv.2.2 s]
    exact (hLe s h1).unique hM'
  have hord := order_unique hLm hMm C hagree
  set s0 : ℝ := 1 - 2 * P.x i0 with hs0
  have overlap_one_tmul_smul : 1 < s0 := by linarith
  have hL0 := hLs s0 overlap_one_tmul_smul
  rw [hord, hMdef, meromorphicOrderAt_fun_prod (f := fun p s => φ p (s + (c p : ℂ)) / (s + (c p : ℂ) - 1 - t p * I) ^ e p)
    (fun p _ => factor_mero (φ p) (hφ p) (e p) (t p) (c p) _)] at hL0
  have hle : ∀ p, meromorphicOrderAt (fun s : ℂ => φ p (s + (c p : ℂ)) / (s + (c p : ℂ) - 1 - t p * I) ^ e p)
      (s0 : ℂ) ≤ 0 := fun p =>
    factor_le (φ p) (hφ p) (hnz p) (e p) (he p) (t p) (c p) s0 (by
      have h1 := hi0 p.1 (Finset.mem_univ _)
      have h2 := hi0 p.2 (Finset.mem_univ _)
      simp only [hcdef, hs0]; linarith)
  obtain ⟨he1, ht0⟩ := (hI (i0, i0)).2 (hL.refl _)
  have hpole : meromorphicOrderAt (fun s : ℂ => φ (i0, i0) (s + (c (i0, i0) : ℂ)) /
      (s + (c (i0, i0) : ℂ) - 1 - t (i0, i0) * I) ^ e (i0, i0)) (s0 : ℂ) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [he1, ht0]
    exact factor_pole _ (hφ _) (hnz _) _ _ (by simp only [hcdef, hs0]; ring)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i0, i0))] at hL0
  rw [hpole] at hL0
  have hrest := Finset.sum_nonpos (s := Finset.univ.erase (i0, i0)) fun p _ => hle p
  have hfin : (0 : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := le_trans hL0 (add_le_of_nonpos_right hrest)
  exact absurd hfin (by decide)

end TransferCuspidality.JacquetShalikaCriterion
end
end
