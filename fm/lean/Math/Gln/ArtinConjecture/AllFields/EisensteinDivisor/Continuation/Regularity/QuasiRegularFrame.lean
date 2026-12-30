import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
namespace ArtinAllFields.EisensteinContinuation₃.RegAux
variable {B X ι : Type} [CommRing B] [CommRing X] [Fintype ι] {τ : ι → X} {x y : X} {n : ℕ}

def mon (τ : ι → X) (d : ι → ℕ) : X := ∏ i, τ i ^ d i

def mons (τ : ι → X) (M : Set (ι → ℕ)) : Ideal X := Ideal.span (mon τ '' M)

open Classical in
noncomputable def deg (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := Finset.piAntidiag .univ n

@[simp] theorem mem_deg {d : ι → ℕ} : d ∈ deg ι n ↔ ∑ i, d i = n := by simp [deg]

theorem mon_add (d e : ι → ℕ) : mon τ (d + e) = mon τ d * mon τ e := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_single [DecidableEq ι] (i : ι) (m : ℕ) : mon τ (Pi.single i m) = τ i ^ m := by
  rw [mon, Finset.prod_eq_single i] <;> simp +contextual

theorem map_mon (φ : B →+* X) (τ : ι → B) (d : ι → ℕ) : φ (mon τ d) = mon (φ ∘ τ) d := by
  simp [mon]

omit [Fintype ι] in
theorem map_ideal (φ : B →+* X) (τ : ι → B) : (ideal τ).map φ = ideal (φ ∘ τ) := by
  rw [Ideal.map_span, ← Set.range_comp]

omit [Fintype ι] in
theorem map_mem_pow (φ : B →+* X) {τ : ι → B} {b : B} (h : b ∈ ideal τ ^ n) :
    φ b ∈ ideal (φ ∘ τ) ^ n := by
  rw [← map_ideal, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h

theorem mon_mem {M : Set (ι → ℕ)} {d e : ι → ℕ} (h : e ∈ M) (le : e ≤ d) : mon τ d ∈ mons τ M :=
  Ideal.mem_of_dvd _ (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow (τ i) (le i))
    (Ideal.subset_span ⟨e, h, rfl⟩)

theorem mons_le_of_mon_mem {M : Set (ι → ℕ)} {I : Ideal X} (h : ∀ d ∈ M, mon τ d ∈ I) : mons τ M ≤ I :=
  Ideal.span_le.2 (Set.image_subset_iff.2 h)

theorem mon_mem_pow {d : ι → ℕ} (h : n ≤ ∑ i, d i) : mon τ d ∈ ideal τ ^ n := by
  refine Ideal.pow_le_pow_right h ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem sum_of_coeff {P : MvPolynomial ι X} (h : P.IsHomogeneous n) {d : ι →₀ ℕ}
    (hd : d ∈ P.support) : ∑ i, d i = n := by
  by_contra e
  exact MvPolynomial.mem_support_iff.1 hd (h.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))

theorem exists_form (h : x ∈ ideal τ ^ n) : ∃ c : (ι → ℕ) → X, ∑ d ∈ deg ι n, c d * mon τ d = x := by
  refine (Submodule.mem_span_image_finset_iff_exists_fun' X).1 ?_
  obtain ⟨P, hP, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).1 h
  rw [MvPolynomial.eval_eq']
  exact sum_mem fun d hd => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨d, mem_deg.2 (sum_of_coeff hP hd), rfl⟩)

theorem mul_mon_mem {d : ι → ℕ} (hx : x ∈ ideal τ) (h : d ∈ deg ι n) :
    x * mon τ d ∈ ideal τ ^ (n + 1) := by
  rw [pow_succ']; exact Ideal.mul_mem_mul hx (mon_mem_pow (mem_deg.1 h).ge)

theorem coeff_mem (h : IsFrame τ) {s : Finset (ι → ℕ)} (hs : s ⊆ deg ι n) {c : (ι → ℕ) → X}
    (e : ∑ d ∈ s, c d * mon τ d ∈ ideal τ ^ (n + 1)) {d : ι → ℕ} (hd : d ∈ s) : c d ∈ ideal τ := by
  classical
  have := h.coeff n (∑ d ∈ s, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) (c d))
    (.sum _ _ _ fun d hd => MvPolynomial.isHomogeneous_monomial _ (by
      simpa [Finsupp.degree_eq_sum] using hs hd))
    (by simpa [MvPolynomial.eval_monomial, mon] using e) (Finsupp.equivFunOnFinite.symm d)
  simpa [MvPolynomial.coeff_sum, hd] using this

theorem primary (h : IsFrame τ) (hy : y ∉ ideal τ) (e : y * x ∈ ideal τ ^ n) : x ∈ ideal τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, rfl⟩ := exists_form (ih (Ideal.pow_le_pow_right n.le_succ e))
    simp only [Finset.mul_sum, ← mul_assoc] at e
    exact sum_mem fun d hd =>
      mul_mon_mem ((h.prime.mem_or_mem (coeff_mem h le_rfl e hd)).resolve_left hy) hd

theorem initial (h : IsFrame τ) {U : Set (ι → ℕ)} (up : IsUpperSet U) (hx : x ∈ mons τ U)
    (hn : x ∈ ideal τ ^ n) : ∃ s ⊆ deg ι n, ↑s ⊆ U ∧ ∃ c : (ι → ℕ) → X,
      x - ∑ d ∈ s, c d * mon τ d ∈ mons τ {d | d ∈ U ∧ n + 1 ≤ ∑ i, d i} := by
  classical
  have split (n : ℕ) (hx : x ∈ mons τ {d | d ∈ U ∧ n ≤ ∑ i, d i}) : ∃ s ⊆ deg ι n, ↑s ⊆ U ∧
      ∃ c : (ι → ℕ) → X, x - ∑ d ∈ s, c d * mon τ d ∈ mons τ {d | d ∈ U ∧ n + 1 ≤ ∑ i, d i} := by
    have : x ∈ mons τ ↑((deg ι n).filter (· ∈ U)) ⊔ mons τ {d | d ∈ U ∧ n + 1 ≤ ∑ i, d i} := by
      refine mons_le_of_mon_mem (fun d hd => ?_) hx
      rcases hd.2.eq_or_lt with e | e
      · exact Ideal.mem_sup_left (mon_mem (Finset.mem_filter.2 ⟨mem_deg.2 e.symm, hd.1⟩) le_rfl)
      · exact Ideal.mem_sup_right (mon_mem ⟨hd.1, e⟩ le_rfl)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' X).1 ha
    exact ⟨_, Finset.filter_subset (· ∈ U) _, fun d hd => (Finset.mem_filter.1 hd).2, c,
      by simpa [← e] using hb⟩
  induction n with
  | zero => exact split 0 (by simpa using hx)
  | succ n ih =>
    obtain ⟨s, hs, hU, c, e⟩ := ih (Ideal.pow_le_pow_right n.le_succ hn)
    have e' := (Submodule.sub_mem_iff_right _ hn).1 (mons_le_of_mon_mem (fun d hd => mon_mem_pow hd.2) e)
    refine split _ ((Submodule.sub_mem_iff_left _ (sum_mem fun d hd => ?_)).1 e)
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (coeff_mem h hs e' hd)
    rw [← ha, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [mul_assoc, ← pow_one (τ i), ← mon_single (τ := τ), ← mon_add]
    refine Ideal.mul_mem_left _ _ (mon_mem ⟨up le_add_self (hU hd), ?_⟩ le_rfl)
    simp [Finset.sum_add_distrib, mem_deg.1 (hs hd), add_comm]

theorem colon (h : IsFrame τ) {d : ι → ℕ} (e : x * mon τ d ∈ mons τ {e | ¬ e ≤ d}) : x ∈ ideal τ := by
  classical
  obtain ⟨s, hs, hU, c, e⟩ := initial (n := ∑ i, d i) h (U := {e | ¬ e ≤ d})
    (fun a b ab ha hb => ha (ab.trans hb)) e (Ideal.mul_mem_left _ _ (mon_mem_pow le_rfl))
  have nd : d ∉ s := fun m => hU m le_rfl
  have := coeff_mem h (Finset.insert_subset (mem_deg.2 rfl) hs) (c := fun e => if e = d then x else -c e)
    (by
      convert mons_le_of_mon_mem (I := ideal τ ^ (∑ i, d i + 1)) (fun d hd => mon_mem_pow hd.2) e using 1
      rw [Finset.sum_insert nd, if_pos rfl, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun e he => by
        rw [if_neg (ne_of_mem_of_not_mem he nd), neg_mul])) (Finset.mem_insert_self d s)
  simpa using this

theorem eq_of_le {d e : ι → ℕ} (le : e ≤ d) (h : ∑ i, e i = ∑ i, d i) : e = d :=
  funext fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => le i).1 h i (Finset.mem_univ i)

theorem ideal_pow_le_mons {d : ι → ℕ} (h : ∑ i, d i < n) : ideal τ ^ n ≤ mons τ {e | ¬ e ≤ d} := by
  intro x hx
  obtain ⟨c, rfl⟩ := exists_form hx
  exact sum_mem fun e he => Ideal.mul_mem_left _ _ (mon_mem (e := e)
    (fun le => h.not_ge (mem_deg.1 he ▸ Finset.sum_le_sum fun i _ => le i)) le_rfl)

theorem term_mem {κ : Type} {s : Finset κ} {f : κ → ι → ℕ} (inj : Function.Injective f)
    (hs : ∀ k ∈ s, ∑ i, f k i = n) {c : κ → X} {k : κ} (hk : k ∈ s)
    (e : ∑ k ∈ s, c k * mon τ (f k) ∈ mons τ {e | ¬ e ≤ f k}) :
    c k * mon τ (f k) ∈ mons τ {e | ¬ e ≤ f k} := by
  classical
  rw [← Finset.add_sum_erase _ _ hk] at e
  refine (Submodule.add_mem_iff_left _ (sum_mem fun l hl => ?_)).1 e
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  exact Ideal.mul_mem_left _ _ (mon_mem (e := f l)
    (fun le => ne (inj (eq_of_le le ((hs l hl).trans (hs k hk).symm)))) le_rfl)

theorem cancel (h : IsFrame τ) (e : ι → ℕ) (m : mon τ e * x ∈ ideal τ ^ (n + ∑ i, e i)) :
    x ∈ ideal τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, rfl⟩ := exists_form (ih (Ideal.pow_le_pow_right (by omega) m))
    have hs (d) (hd : d ∈ deg ι n) : ∑ i, (d + e) i = n + ∑ i, e i := by
      simpa [Finset.sum_add_distrib] using hd
    refine sum_mem fun d hd => mul_mon_mem (colon h (term_mem (add_left_injective e) hs hd
      (ideal_pow_le_mons (n := n + 1 + ∑ i, e i) ((hs d hd).trans_lt (by omega)) ?_))) hd
    simpa only [mon_add, mul_comm (mon τ e), Finset.sum_mul, mul_assoc] using m

theorem colon_step {K : Ideal X} {t : X} (h : ∀ x, t * x ∈ K → x ∈ K)
    (e : x * t ^ n ∈ Ideal.span {t ^ (n + 1)} ⊔ K) : x ∈ Ideal.span {t} ⊔ K := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    obtain ⟨a, k, hk, e⟩ := Ideal.mem_span_singleton_sup.1 e
    refine ih (Ideal.mem_span_singleton_sup.2 ⟨a, x * t ^ n - a * t ^ (n + 1), h _ ?_, by ring⟩)
    convert hk using 1; linear_combination -e

theorem regular_step {K : Ideal X} {t u : X} (h : ∀ x, t * x ∈ K → x ∈ K)
    (h' : ∀ x, u * x ∈ Ideal.span {t} ⊔ K → x ∈ Ideal.span {t} ⊔ K)
    (e : u * x ∈ Ideal.span {t ^ n} ⊔ K) : x ∈ Ideal.span {t ^ n} ⊔ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, k, hk, rfl⟩ := Ideal.mem_span_singleton_sup.1 (ih (sup_le_sup_right
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow t n.le_succ)) K e))
    rw [mul_add, Submodule.add_mem_iff_left _ (Ideal.mem_sup_right (K.mul_mem_left _ hk)),
      ← mul_assoc] at e
    obtain ⟨b, l, hl, rfl⟩ := Ideal.mem_span_singleton_sup.1 (h' _ (colon_step h e))
    exact Ideal.mem_span_singleton_sup.2 ⟨b, l * t ^ n + k, add_mem (K.mul_mem_right _ hl) hk, by ring⟩

theorem isFrame_of_regular (prime : (ideal τ).IsPrime)
    (reg : ∀ T : Set ι, ∀ i ∉ T, ∀ x, τ i * x ∈ Ideal.span (τ '' T) → x ∈ Ideal.span (τ '' T)) :
    IsFrame τ := by
  classical
  refine ⟨prime, fun n P hP e d => ?_⟩
  by_cases hd : d ∈ P.support
  swap; · simp [MvPolynomial.notMem_support_iff.1 hd]
  rw [MvPolynomial.eval_eq'] at e
  have m := term_mem (τ := τ) (f := fun d : ι →₀ ℕ => ⇑d) DFunLike.coe_injective
    (fun _ => sum_of_coeff hP) (c := P.coeff) hd (ideal_pow_le_mons ((sum_of_coeff hP hd).trans_lt n.lt_succ_self) e)
  let K (S : Finset ι) (T : Set ι) : Ideal X :=
    Ideal.span ((fun i => τ i ^ (d i + 1)) '' S) ⊔ Ideal.span (τ '' T)
  have KS (j S T) : K (insert j S) T = Ideal.span {τ j ^ (d j + 1)} ⊔ K S T := by
    simp only [K, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_assoc]
  have KT (j S T) : K S (insert j T) = Ideal.span {τ j} ⊔ K S T := by
    simp only [K, Set.image_insert_eq, Ideal.span_insert]; exact sup_left_comm ..
  have key (S : Finset ι) (T : Set ι) (dis : ∀ i ∈ S, i ∉ T) :
      (∀ i ∉ S, i ∉ T → ∀ x, τ i * x ∈ K S T → x ∈ K S T) ∧
      ∀ x, x * ∏ i ∈ S, τ i ^ d i ∈ K S T → x ∈ ideal τ := by
    induction S using Finset.induction_on generalizing T with
    | empty =>
      exact ⟨by simpa [K] using reg T, fun x hx =>
        Ideal.span_mono (Set.image_subset_range τ T) (by simpa [K] using hx)⟩
    | insert j S hj ih =>
      have a := (ih T (by grind)).1 j hj (by grind)
      have b := ih (insert j T) (by grind)
      rw [KT] at b
      rw [KS, Finset.prod_insert hj]
      exact ⟨fun i hS hT x => regular_step a (b.1 i (by grind) (by grind)),
        fun x hx => b.2 x (colon_step (n := d j) a (by convert hx using 1; ring))⟩
  refine (key .univ ∅ (by simp)).2 _ (mons_le_of_mon_mem (fun e (he : ¬ ∀ i, e i ≤ d i) => ?_) m)
  obtain ⟨i, hi⟩ := not_forall.1 he
  exact Ideal.mem_sup_left (Ideal.mem_of_dvd _ ((pow_dvd_pow (τ i) (not_le.1 hi)).trans
    (Finset.dvd_prod_of_mem (fun i => τ i ^ e i) (Finset.mem_univ i))) (Ideal.subset_span ⟨i, by simp, rfl⟩))

end ArtinAllFields.EisensteinContinuation₃.RegAux
