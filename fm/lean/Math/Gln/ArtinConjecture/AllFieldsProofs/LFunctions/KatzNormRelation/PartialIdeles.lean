import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzNormEulerProduct

variable {K : Type} [Field K] [NumberField K]

def part (T : Set (FinitePlaceType K)) (y : (FiniteAdeles₆ K)ˣ) : (FiniteAdeles₆ K)ˣ where
  val := ArtinSoluble.Z.K.idem T * y.val + (1 - ArtinSoluble.Z.K.idem T)
  inv := ArtinSoluble.Z.K.idem T * (y⁻¹).val + (1 - ArtinSoluble.Z.K.idem T)
  val_inv := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    have e : ArtinSoluble.Z.K.Ad.ev w y.val ≠ 0 := (y.isUnit.map _).ne_zero
    by_cases h : w ∈ T <;> simp [map_mul, ArtinSoluble.Z.K.Ad.ev_idem, h, e]
  inv_val := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    have e : ArtinSoluble.Z.K.Ad.ev w y.val ≠ 0 := (y.isUnit.map _).ne_zero
    by_cases h : w ∈ T <;> simp [map_mul, ArtinSoluble.Z.K.Ad.ev_idem, h, e]

theorem part_apply (T : Set (FinitePlaceType K)) (y : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) :
    (part T y).val w = if w ∈ T then y.val w else 1 := by
  show ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.Z.K.idem T * y.val + (1 - ArtinSoluble.Z.K.idem T)) = _
  by_cases h : w ∈ T
  · simp [ArtinSoluble.Z.K.Ad.ev_idem, h]; rfl
  · simp [ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem mul_apply' (a b : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (a * b).val w = a.val w * b.val w := rfl

theorem inv_apply (a : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (a⁻¹).val w = (a.val w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (a := (a⁻¹).val w) (show ArtinSoluble.Z.K.Ad.ev w (a⁻¹).val * ArtinSoluble.Z.K.Ad.ev w a.val = 1 by
    rw [← map_mul, Units.inv_mul, map_one])

theorem apply_ne_zero (a : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : a.val w ≠ 0 :=
  (a.isUnit.map (ArtinSoluble.Z.K.Ad.ev w)).ne_zero

theorem pow_apply' (a : (FiniteAdeles₆ K)ˣ) (n : ℕ) (w : FinitePlaceType K) : (a ^ n).val w = a.val w ^ n := by
  rw [Units.val_pow_eq_pow_val]; exact map_pow (ArtinSoluble.Z.K.Ad.ev w) a.val n

def principalFiniteIdele₂ (a : Kˣ) : (FiniteAdeles₆ K)ˣ := Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom a

theorem principalFiniteIdele_apply (a : Kˣ) (w : FinitePlaceType K) : (principalFiniteIdele₂ a).val w = algebraMap K (w.adicCompletion K) a := rfl

theorem cls_principal_eq_one (S : Set (FinitePlaceType K)) (a : Kˣ) : cls K S (principalFiniteIdele₂ a) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨a, rfl⟩))

theorem cls_congr {S : Set (FinitePlaceType K)} {a b : (FiniteAdeles₆ K)ˣ} (h : ∀ w ∈ S, a.val w = b.val w)
    (h' : ∀ w ∉ S, Valued.v (a.val w) = Valued.v (b.val w)) : cls K S a = cls K S b := by
  refine QuotientGroup.eq.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure fun w => ?_)))
  rw [mul_apply', inv_apply]
  exact ⟨fun m => by rw [h w m, inv_mul_cancel₀ (apply_ne_zero b w)],
    fun m => by rw [map_mul, map_inv₀, h' w m, inv_mul_cancel₀ ((map_ne_zero _).2 (apply_ne_zero b w))]⟩

theorem isUnif_val {w : FinitePlaceType K} {y : (FiniteAdeles₆ K)ˣ} (h : IsUnif K w y) (w' : FinitePlaceType K) :
    Valued.v (y.val w') = if w' = w then ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) else 1 := by
  split_ifs with e
  · subst e; exact h.1
  · rw [h.2 w' e, map_one]

theorem cls_unif {S : Set (FinitePlaceType K)} {w : FinitePlaceType K} (hw : w ∉ S) {y y' : (FiniteAdeles₆ K)ˣ} (h : IsUnif K w y) (h' : IsUnif K w y') :
    cls K S y = cls K S y' :=
  cls_congr (fun v m => by
    have ne : v ≠ w := fun e => hw (e ▸ m)
    rw [h.2 v ne, h'.2 v ne]) fun v _ => by rw [isUnif_val h, isUnif_val h']

theorem exists_unif (w : FinitePlaceType K) : ∃ y, IsUnif K w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have h0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine ⟨part {w} (principalFiniteIdele₂ (Units.mk0 π h0)), ?_, fun w' ne => by simp [part_apply, ne]⟩
  rw [part_apply, if_pos (Set.mem_singleton w), principalFiniteIdele_apply, ArtinSoluble.Z.K.Ad.v_alg]
  exact hπ

variable {p : ℕ} [Fact p.Prime]

theorem frob_eq {S : Set (FinitePlaceType K)} (χ : Gal K S →* ℂ_[p]ˣ) {w : FinitePlaceType K} (hw : w ∉ S) {y : (FiniteAdeles₆ K)ˣ} (hy : IsUnif K w y) :
    frob S χ w = (χ (cls K S y) : ℂ_[p]) := by
  have e : ∃ a : ℂ_[p], ∀ y', IsUnif K w y' → (χ (cls K S y') : ℂ_[p]) = a :=
    ⟨_, fun y' h' => by rw [cls_unif hw h' hy]⟩
  exact (Classical.epsilon_spec e y hy).symm

theorem v_pow_sub_one {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) {y : F}
    (h : v (y - 1) ≤ 1) (i : ℕ) : v (y ^ i - 1) ≤ v (y - 1) := by
  have h1 : v y ≤ 1 := by simpa using v.map_add_le h (v.map_one).le
  induction i with
  | zero => simp
  | succ i ih =>
    have : y ^ (i + 1) - 1 = (y ^ i - 1) * y + (y - 1) := by ring
    rw [this]
    exact v.map_add_le (by rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans ih) le_rfl

theorem v_pow_ell {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) {y : F} (l : ℕ)
    (hl : v (y - 1) ≤ v (l : F)) (l1 : v (l : F) ≤ 1) : v (y ^ l - 1) ≤ v (y - 1) * v (l : F) := by
  rw [← geom_sum_mul, map_mul, mul_comm]
  refine mul_le_mul' le_rfl ?_
  have e : (∑ i ∈ Finset.range l, y ^ i) = (∑ i ∈ Finset.range l, (y ^ i - 1)) + l := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  exact v.map_add_le (v.map_sum_le fun i _ => (v_pow_sub_one v (hl.trans l1) i).trans hl) le_rfl

theorem v_pow_iter {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) {y : F} (l : ℕ)
    (hl : v (y - 1) ≤ v (l : F)) (l1 : v (l : F) ≤ 1) (j : ℕ) : v (y ^ l ^ j - 1) ≤ v (y - 1) * v (l : F) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : v (y ^ l ^ j - 1) ≤ v (l : F) := (v_pow_sub_one v (hl.trans l1) _).trans hl
    rw [pow_succ, pow_mul, pow_succ, ← mul_assoc]
    exact (v_pow_ell v l h l1).trans (mul_le_mul' ih le_rfl)

theorem norm_pow_sub_one {z : ℂ_[p]} (h : ‖z - 1‖ < 1) {N : ℕ} (hN : ¬ p ∣ N) : ‖z ^ N - 1‖ = ‖z - 1‖ := by
  have hz : ‖z‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := (1 : ℂ_[p])) (by simpa using h.ne)
    simpa [h.le] using this
  rw [← geom_sum_mul, norm_mul]
  have hN1 : ‖(N : ℂ_[p])‖ = 1 := by
    have := ArtinSoluble.Z.K.Ad.norm_nat (p := p) (m := N)
    exact (IsUltrametricDist.norm_natCast_le_one ℂ_[p] N).eq_of_not_lt (mt this.1 hN)
  have small : ‖∑ i ∈ Finset.range N, (z ^ i - 1)‖ < 1 := by
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (z - 1)) fun i hi => ?_).trans_lt h
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      have : z ^ (i + 1) - 1 = (z ^ i - 1) * z + (z - 1) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa [hz] using ih) le_rfl)
  have e : (∑ i ∈ Finset.range N, z ^ i) = (∑ i ∈ Finset.range N, (z ^ i - 1)) + N := by
    simp [Finset.sum_sub_distrib]
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hN1]; exact small.ne), hN1, max_eq_right small.le, one_mul]

set_option maxHeartbeats 800000 in
theorem exists_box {U : Set (FiniteAdeles₆ K)ˣ} (hU : U ∈ 𝓝 1) : ∃ m : ℕ, m ≠ 0 ∧ ∀ u : (FiniteAdeles₆ K)ˣ,
    (∀ w, Valued.v (u.val w) = 1 ∧ Valued.v (u.val w - 1) ≤ w.valuation K (m : K)) → u ∈ U := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, sub⟩ := hU
  have hc : Continuous fun x : Unit ⊕ Unit → FiniteAdeles₆ K => (x (.inl ()), MulOpposite.op (x (.inr ()))) :=
    (continuous_apply _).prodMk (MulOpposite.continuous_op.comp (continuous_apply _))
  have e1 : Units.embedProduct (FiniteAdeles₆ K) 1 = ((1 : FiniteAdeles₆ K), MulOpposite.op (1 : FiniteAdeles₆ K)) := by
    rw [Units.embedProduct_apply, inv_one, Units.val_one]
  rw [e1] at hV
  have := hc.tendsto' (fun _ => (1 : FiniteAdeles₆ K)) ((1 : FiniteAdeles₆ K), MulOpposite.op (1 : FiniteAdeles₆ K)) rfl hV
  obtain ⟨m, m0, hm⟩ := (ArtinSoluble.Z.K.Ad.hasBasis_box (fun _ : Unit ⊕ Unit => (1 : FiniteAdeles₆ K))).mem_iff.1 this
  refine ⟨m, m0, fun u hu => sub ?_⟩
  have := hm (a := Sum.elim (fun _ => u.val) fun _ => (u⁻¹).val) (by
    rintro (i | i) w -
    · exact (hu w).2
    · show Valued.v ((u⁻¹).val w - 1) ≤ _
      have e : (u⁻¹).val w - 1 = -((u⁻¹).val w * (u.val w - 1)) := by
        rw [inv_apply, mul_sub, inv_mul_cancel₀ (apply_ne_zero u w), mul_one, neg_sub]
      rw [e, Valuation.map_neg, map_mul, inv_apply, map_inv₀, (hu w).1, inv_one, one_mul]
      exact (hu w).2)
  exact this

theorem exists_ell (S : Finset (FinitePlaceType K)) (h : ∀ w ∈ S, (p : 𝓞 K) ∉ w.asIdeal) :
    ∃ l : ℕ, l ≠ 0 ∧ ¬ p ∣ l ∧ ∀ w ∈ S, (l : 𝓞 K) ∈ w.asIdeal := by
  have hp := (Fact.out : p.Prime)
  have one : ∀ w ∈ S, ∃ r : ℕ, r ≠ 0 ∧ ¬ p ∣ r ∧ (r : 𝓞 K) ∈ w.asIdeal := fun w m => by
    have N0 : w.asIdeal.absNorm ≠ 0 := by simp [Ideal.absNorm_eq_zero_iff, w.ne_bot]
    obtain ⟨a, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0 p hp.ne_one
    refine ⟨r, fun r0 => hr (r0 ▸ dvd_zero p), hr, ?_⟩
    have := Ideal.absNorm_mem w.asIdeal
    rw [e, Nat.cast_mul, Nat.cast_pow] at this
    exact (w.isPrime.mem_or_mem this).resolve_left fun q => h w m (w.isPrime.mem_of_pow_mem a q)
  choose! r r0 rp rm using one
  refine ⟨∏ w ∈ S, r w, Finset.prod_ne_zero_iff.2 r0, fun d => ?_, fun w m => ?_⟩
  · obtain ⟨w, m, d⟩ := hp.prime.exists_mem_finset_dvd d
    exact rp w m d
  · rw [Nat.cast_prod]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ m) (rm w m)

theorem exists_key (ι : ℂ →+* ℂ_[p]) {S : Set (FinitePlaceType K)} (hfin : S.Finite)
    (hp : ∀ w : FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S)
    {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ} (hc : Cont χ) (ha : IsAlg ι χ k) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ y : (FiniteAdeles₆ K)ˣ, (∀ w ∈ S, Valued.v (y.val w - 1) ≤ w.valuation K (m : K)) →
      (∀ w ∉ S, Valued.v (y.val w) = 1) →
      (χ (cls K S y) : ℂ_[p]) = ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ y.val ^ k σ := by
  obtain ⟨n, hn⟩ := ha
  have cq : Continuous fun u : (FiniteAdeles₆ K)ˣ => (χ (cls K S u) : ℂ_[p]) := hc.comp continuous_quotient_mk'
  have h0 : {u : (FiniteAdeles₆ K)ˣ | ‖(χ (cls K S u) : ℂ_[p]) - 1‖ < 1} ∈ 𝓝 1 :=
    (isOpen_lt (cq.sub continuous_const).norm continuous_const).mem_nhds (by simp [cls])
  obtain ⟨m₀, m₀0, hm₀⟩ := exists_box h0
  let T : Set (FinitePlaceType K) := {w | w ∈ S ∧ (p : 𝓞 K) ∉ w.asIdeal}
  have hT : T.Finite := hfin.subset fun _ h => h.1
  obtain ⟨l, l0, lp, lm⟩ := exists_ell (p := p) hT.toFinset fun w m => (hT.mem_toFinset.1 m).2
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨p ^ (n + 1) * m₀ * l, by simp [hp0, m₀0, l0], fun y hS hout => ?_⟩
  have le {w : FinitePlaceType K} {a : ℕ} (d : a ∣ p ^ (n + 1) * m₀ * l) :
      w.valuation K ((p ^ (n + 1) * m₀ * l : ℕ) : K) ≤ w.valuation K (a : K) := by
    simpa using ArtinSoluble.Z.K.Ad.v_dvd (w := w) (Nat.cast_dvd_cast (α := 𝓞 K) d)
  have lt {w : FinitePlaceType K} {a : ℕ} (m : (a : 𝓞 K) ∈ w.asIdeal) : w.valuation K (a : K) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (K := K) (a : 𝓞 K)).2 m
  have vnat (w : FinitePlaceType K) (a : ℕ) : Valued.v (a : w.adicCompletion K) = w.valuation K (a : K) := by
    rw [← map_natCast (algebraMap K (w.adicCompletion K)), ArtinSoluble.Z.K.Ad.v_alg]
  have vone {w : FinitePlaceType K} (m : w ∈ S) : Valued.v (y.val w) = 1 := by
    have : Valued.v (y.val w - 1) < 1 := by
      refine (hS w m).trans_lt ?_
      by_cases q : (p : 𝓞 K) ∈ w.asIdeal
      · exact (le ((dvd_pow_self p n.succ_ne_zero).mul_right _ |>.mul_right _)).trans_lt (lt q)
      · exact (le (dvd_mul_left _ _)).trans_lt (lt (lm w (hT.mem_toFinset.2 ⟨m, q⟩)))
    simpa using Valuation.map_one_add_of_lt _ this
  let Sp : Set (FinitePlaceType K) := {w | (p : 𝓞 K) ∈ w.asIdeal}
  let u := part T y
  have e : cls K S y = cls K S (part Sp y * u) := by
    refine cls_congr (fun w m => ?_) fun w m => ?_
    · rw [mul_apply', part_apply, part_apply]
      by_cases q : (p : 𝓞 K) ∈ w.asIdeal <;> simp [Sp, T, q, m]
    · rw [mul_apply', part_apply, part_apply, if_neg (show w ∉ Sp from fun q => m (hp w q)), if_neg (show w ∉ T from fun q => m q.1), hout w m, one_mul, map_one]
  have hu : ∀ j : ℕ, ‖(χ (cls K S (u ^ l ^ j)) : ℂ_[p]) - 1‖ = ‖(χ (cls K S u) : ℂ_[p]) - 1‖ := fun j => by
    have small : ‖(χ (cls K S u) : ℂ_[p]) - 1‖ < 1 := hm₀ u fun w => by
      rw [part_apply]
      split_ifs with q
      · exact ⟨vone q.1, (hS w q.1).trans (le ((dvd_mul_left m₀ _).mul_right l))⟩
      · simp
    have : cls K S (u ^ l ^ j) = cls K S u ^ l ^ j := rfl
    rw [this, map_pow, Units.val_pow_eq_pow_val]
    exact norm_pow_sub_one small fun d => lp ((Fact.out : p.Prime).dvd_of_dvd_pow d)
  have one : (χ (cls K S u) : ℂ_[p]) = 1 := by
    refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)))
    have hε' : {u : (FiniteAdeles₆ K)ˣ | ‖(χ (cls K S u) : ℂ_[p]) - 1‖ < ε} ∈ 𝓝 1 :=
      (isOpen_lt (cq.sub continuous_const).norm continuous_const).mem_nhds (by simpa [cls] using hε)
    obtain ⟨m', m'0, hm'⟩ := exists_box hε'
    have ev : ∀ᶠ j : ℕ in atTop, ∀ w ∈ T, w.valuation K (l : K) ^ j ≤ w.valuation K (m' : K) := by
      refine (eventually_all_finite hT).2 fun w m => ?_
      have l1 := lt (lm w (hT.mem_toFinset.2 m))
      obtain ⟨j, hj⟩ := exists_pow_lt₀ l1 (Units.mk0 (w.valuation K (m' : K)) ((map_ne_zero _).2 (Nat.cast_ne_zero.2 m'0)))
      exact (eventually_ge_atTop j).mono fun i hi => (pow_le_pow_right_of_le_one' l1.le hi).trans hj.le
    obtain ⟨j, hj⟩ := ev.exists
    rw [zero_add, ← hu j]
    refine hm' _ fun w => ?_
    rw [pow_apply', part_apply]
    split_ifs with q
    · refine ⟨by rw [map_pow, vone q.1, one_pow], ?_⟩
      have a := (hS w q.1).trans (le (dvd_mul_left l (p ^ (n + 1) * m₀)))
      rw [← vnat] at a
      have l1 : Valued.v (l : w.adicCompletion K) ≤ 1 := (vnat w l).trans_le (lt (lm w (hT.mem_toFinset.2 q))).le
      refine (v_pow_iter _ l a l1 j).trans ((mul_le_of_le_one_left' (a.trans l1)).trans ?_)
      rw [vnat]; exact hj w q
    · simp
  have hnear : Near (p := p) n (part Sp y) := fun w => ⟨fun q => ?_, fun q => by rw [part_apply, if_neg (show w ∉ Sp from q)]⟩
  · have mul : cls K S (part Sp y * u) = cls K S (part Sp y) * cls K S u := rfl
    rw [e, mul, map_mul, Units.val_mul, one, mul_one, hn _ hnear]
    refine Finset.prod_congr rfl fun σ _ => ?_
    obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces (k := K) ι σ
    obtain ⟨f, -, -, -, hf⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
    rw [hf, hf, part_apply, if_pos (show w ∈ Sp from (ArtinSoluble.Z.K.exists_induces ι w).1 ⟨σ, hw⟩)]
  · rw [part_apply, if_pos (show w ∈ Sp from q), ← Nat.cast_pow, vnat]
    exact (hS w (hp w q)).trans (le (((pow_dvd_pow p n.le_succ).mul_right _).mul_right _))

theorem prime_mem (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ) [Algebra E K]
    {S : Set (FinitePlaceType K)} (hS : IsLevel ι E ιE K S) (w : FinitePlaceType K) (h : (p : 𝓞 K) ∈ w.asIdeal) : w ∈ S := by
  obtain ⟨σ, hσ⟩ := (ArtinSoluble.Z.K.exists_induces ι w).2 h
  by_cases m : σ ∈ Φ E ιE K
  · exact hS.P_sub ⟨σ, m, hσ⟩
  · exact hS.ConjugatePlaces_subset ⟨σ, m, hσ⟩

end ArtinAllFieldsLemmas.KatzNormEulerProduct
