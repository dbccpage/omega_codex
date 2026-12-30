import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.RankinSelbergPole
theorem meromorphic_div_pow_sub {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (e : ℕ) (t : ℝ) :
    Meromorphic fun s : ℂ => φ s / (s - 1 - t * I) ^ e := by
  intro z
  have h1 : MeromorphicAt φ z := (hφ.analyticAt z).meromorphicAt
  have h2 : MeromorphicAt (fun s : ℂ => (s - 1 - t * I) ^ e) z := by fun_prop
  exact h1.div h2
theorem meromorphicOrderAt_div_pow {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hn : ∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0) (e : ℕ) (t : ℝ) {z : ℂ}
    (hz : 1 ≤ z.re) : meromorphicOrderAt (fun s : ℂ => φ s / (s - 1 - t * I) ^ e) z =
      ((if z = 1 + t * I then -(e : ℤ) else 0 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphic_div_pow_sub hφ e t z)]
  split_ifs with h
  · refine ⟨φ, hφ.analyticAt z, hn z hz, Eventually.of_forall fun w => ?_⟩
    have : w - 1 - t * I = w - z := by rw [h]; ring
    simp only [this, zpow_neg, zpow_natCast, smul_eq_mul]
    rw [div_eq_inv_mul]
  · have hne : z - 1 - t * I ≠ 0 := fun h0 => h (by linear_combination h0)
    refine ⟨fun s => φ s / (s - 1 - t * I) ^ e, ?_, ?_, Eventually.of_forall fun w => by simp⟩
    · have h2 : AnalyticAt ℂ (fun s : ℂ => (s - 1 - t * I) ^ e) z := by fun_prop
      exact (hφ.analyticAt z).div h2 (pow_ne_zero _ hne)
    · exact div_ne_zero (hn z hz) (pow_ne_zero _ hne)
theorem coeSum {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∑ i ∈ s, ((f i : ℤ) : WithTop ℤ) = ((∑ i ∈ s, f i : ℤ) : WithTop ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, WithTop.coe_add]
theorem eulerPolynomial_multiset_add (a b : Multiset ℂ) (X : ℂ) : inverseEulerFactor (a + b) X = inverseEulerFactor a X * inverseEulerFactor b X := by simp [inverseEulerFactor]
theorem eulerPolynomial_finset_sum {ι : Type} (s : Finset ι) (A : ι → Multiset ℂ) (X : ℂ) :
    inverseEulerFactor (∑ i ∈ s, A i) X = ∏ i ∈ s, inverseEulerFactor (A i) X := by
  induction s using Finset.induction_on with
  | empty => simp [inverseEulerFactor]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, eulerPolynomial_multiset_add, ih]
theorem pairs_sum_left {ι : Type} (op : ℂ → ℂ → ℂ) (s : Finset ι) (A : ι → Multiset ℂ) (B : Multiset ℂ) :
    pairs op (∑ i ∈ s, A i) B = ∑ i ∈ s, pairs op (A i) B := by
  induction s using Finset.induction_on with
  | empty => simp [pairs]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [pairs]
theorem pairs_sum_right {ι : Type} (op : ℂ → ℂ → ℂ) (s : Finset ι) (A : Multiset ℂ) (B : ι → Multiset ℂ) :
    pairs op A (∑ i ∈ s, B i) = ∑ i ∈ s, pairs op A (B i) := by
  induction s using Finset.induction_on with
  | empty => simp [pairs]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [pairs, Multiset.bind_add]
theorem eulerPolynomial_pairs_sum {ι κ : Type} [Fintype ι] [Fintype κ] (op : ℂ → ℂ → ℂ) (A : ι → Multiset ℂ) (B : κ → Multiset ℂ) (X : ℂ) :
    inverseEulerFactor (pairs op (∑ i, A i) (∑ j, B j)) X = ∏ x : ι × κ, inverseEulerFactor (pairs op (A x.1) (B x.2)) X := by
  rw [pairs_sum_left, eulerPolynomial_finset_sum, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pairs_sum_right, eulerPolynomial_finset_sum]
section
variable {F : Type} [Field F] [NumberField F]
theorem choosePar (P : RealIsobaricSum F) (hP : P.Unitary) (S : Finset (Pl F)) (a : Fam F) (h : ∀ v ∉ S, P.HasIsobaricSatakeParameters v (a v)) :
    ∃ p : Fin P.r → Fam F, ∀ v ∉ S, (∀ i, Sat v (P.f i).φ (p i v)) ∧ a v = ∑ i, p i v := by
  have hp : ∀ v, ∃ pv : Fin P.r → Multiset ℂ, v ∉ S → (∀ i, Sat v (P.f i).φ (pv i)) ∧ a v = ∑ i, pv i := by
    intro v
    by_cases hv : v ∈ S
    · exact ⟨fun _ => 0, fun h' => absurd hv h'⟩
    · obtain ⟨c, hc, ha⟩ := h v hv
      refine ⟨c, fun _ => ⟨hc, ?_⟩⟩
      rw [ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hP i]
  choose pv hpv using hp
  exact ⟨fun i v => pv v i, fun v hv => hpv v hv⟩
theorem isoPar (hU : ∀ (f : Form F) v a a', Sat v f.φ a → Sat v f.φ a' → a = a') (f g : Form F) (S : Finset (Pl F)) (p r : Fam F)
    (h : ∀ v ∉ S, Sat v f.φ (p v) ∧ Sat v g.φ (r v)) : Iso p r ↔ ∃ c, Par f c ∧ Par g c := by
  have hS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  constructor
  · intro hi
    refine ⟨p, hS.mono fun v hv => (h v hv).1, ?_⟩
    filter_upwards [hS, hi] with v hv he
    rw [he]; exact (h v hv).2
  · rintro ⟨c, hf, hg⟩
    filter_upwards [hS, hf, hg] with v hv h1 h2
    rw [hU f v _ _ (h v hv).1 h1, hU g v _ _ (h v hv).2 h2]
end
end TransferCuspidality.RankinSelbergPole
namespace TransferCuspidality
open RankinSelbergPole
theorem cuspidalPairPoleOrder₂ (hR : RankinSelbergFacts) : CuspidalPairPoleOrder := by
  intro F _ _ a b ha hb
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  have hfin : {v | ¬ (Sat v f.φ (a v) ∧ Sat v g.φ (b v))}.Finite := hf.and hg
  have ev : ∀ᶠ S : Finset (Pl F) in atTop, ∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v g.φ (b v) := by
    filter_upwards [eventually_ge_atTop hfin.toFinset] with S hS v hv
    by_contra hc
    exact hv (hS (hfin.mem_toFinset.2 hc))
  have main : ∀ S : Finset (Pl F), (∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v g.φ (b v)) → ∃ L, IsPartialLFunctionOfSatakeFamily (hom a b) S L ∧
      meromorphicOrderAt L 1 = ((if Iso a b then -1 else 0 : ℤ) : WithTop ℤ) ∧
      ∀ s : ℝ, 1 < s → 0 ≤ meromorphicOrderAt L s := by
    intro S hS
    obtain ⟨φ, e, t, h1, h2, h3, h4, h5⟩ := hR F f g S a b hS
    refine ⟨_, ⟨meromorphic_div_pow_sub h1 e t, 1, h4⟩, ?_, fun s hs => ?_⟩
    · rw [meromorphicOrderAt_div_pow h1 h2 e t (by simp)]
      congr 1
      by_cases hi : Iso a b
      · obtain ⟨rfl, rfl⟩ := h5.2 hi
        simp [hi]
      · have hn : ¬ (e = 1 ∧ t = 0) := fun h => hi (h5.1 h)
        by_cases ht : t = 0
        · have : e = 0 := by
            have : e ≠ 1 := fun h => hn ⟨h, ht⟩
            omega
          simp [hi, this]
        · have : (1 : ℂ) ≠ 1 + t * I := by
            intro h
            have := congrArg Complex.im h
            simp at this
            exact ht this.symm
          simp [hi, this]
    · rw [meromorphicOrderAt_div_pow h1 h2 e t (by simpa using hs.le)]
      have : (s : ℂ) ≠ 1 + t * I := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      simp [this]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · filter_upwards [ev] with S hS
    obtain ⟨L, h1, h2, h3⟩ := main S hS
    refine ⟨L, h1, ?_, h3⟩
    rw [h2]; simp [hi]
  · filter_upwards [ev] with S hS
    obtain ⟨L, h1, h2, h3⟩ := main S hS
    refine ⟨L, h1, ?_, h3⟩
    rw [h2]; simp [hi]
theorem js (_ : All SatakeFamilyIdentities₂) (hR : RankinSelbergFacts) (hO : FamilyOperations) : JacquetShalikaPoleOrder := by
  intro F _ _ P Q S a b hP hQ hab
  obtain ⟨p, hp⟩ := choosePar P hP S a fun v hv => (hab v hv).1
  obtain ⟨r, hr⟩ := choosePar Q hQ S b fun v hv => (hab v hv).2
  have hpr : ∀ (x : Fin P.r × Fin Q.r), ∀ v ∉ S, Sat v (P.f x.1).φ (p x.1 v) ∧ Sat v (Q.f x.2).φ (r x.2 v) :=
    fun x v hv => ⟨(hp v hv).1 x.1, (hr v hv).1 x.2⟩
  have R := fun x : Fin P.r × Fin Q.r => hR F (P.f x.1) (Q.f x.2) S (p x.1) (r x.2) (hpr x)
  choose φ e t h1 h2 h3 h4 h5 using R
  have hM : ∀ x, Meromorphic fun s : ℂ => φ x s / (s - 1 - t x * I) ^ e x := fun x => meromorphic_div_pow_sub (h1 x) _ _
  refine ⟨fun s => ∏ x, φ x s / (s - 1 - t x * I) ^ e x, ?_, ?_, ?_⟩
  · intro z
    exact MeromorphicAt.fun_prod fun x _ => hM x z
  · intro s hs
    have := hasProd_prod (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) => h4 x s hs)
    convert this using 2 with v
    have hv := v.2
    have e1 : hom a b v.1 = pairs (· / ·) (∑ i, p i v.1) (∑ j, r j v.1) := by
      simp only [hom]; rw [(hp v.1 hv).2, (hr v.1 hv).2]
    beta_reduce
    rw [e1, eulerPolynomial_pairs_sum, Finset.prod_inv_distrib]
    rfl
  · rw [meromorphicOrderAt_fun_prod fun x _ => hM x 1]
    have ho : ∀ x, meromorphicOrderAt (fun s : ℂ => φ x s / (s - 1 - t x * I) ^ e x) 1 =
        ((if ∃ c, Par (P.f x.1) c ∧ Par (Q.f x.2) c then -1 else 0 : ℤ) : WithTop ℤ) := by
      intro x
      rw [meromorphicOrderAt_div_pow (h1 x) (h2 x) _ _ (by simp)]
      congr 1
      have hiff := isoPar (hO F).2.1 (P.f x.1) (Q.f x.2) S (p x.1) (r x.2) (hpr x)
      by_cases hi : ∃ c, Par (P.f x.1) c ∧ Par (Q.f x.2) c
      · obtain ⟨he, ht⟩ := (h5 x).2 (hiff.2 hi)
        simp [hi, he, ht]
      · have hn : ¬ (e x = 1 ∧ t x = 0) := fun h => hi (hiff.1 ((h5 x).1 h))
        by_cases ht : t x = 0
        · have : e x = 0 := by
            have h' : e x ≠ 1 := fun h => hn ⟨h, ht⟩
            have := h3 x
            omega
          simp [hi, this]
        · have : (1 : ℂ) ≠ 1 + t x * I := by
            intro h
            have := congrArg Complex.im h
            simp at this
            exact ht this.symm
          simp [hi, this]
    simp only [ho]
    rw [coeSum]
    congr 1
    have hset : {x : Fin P.r × Fin Q.r | ∃ c, Par (P.f x.1) c ∧ Par (Q.f x.2) c} =
        ↑(Finset.univ.filter fun x : Fin P.r × Fin Q.r => ∃ c, Par (P.f x.1) c ∧ Par (Q.f x.2) c) := by
      ext x; simp
    rw [hset, Set.ncard_coe_finset, Finset.sum_ite]
    simp
end TransferCuspidality
