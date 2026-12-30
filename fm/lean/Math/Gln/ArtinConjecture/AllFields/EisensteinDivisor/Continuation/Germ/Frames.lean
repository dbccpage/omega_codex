import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinAllFields.EisensteinContinuation₃.Box
open Matrix
variable {B X X' ι κ : Type} [CommRing B] [CommRing X] [CommRing X'] {τ : ι → X}

theorem mem_ideal (τ : ι → X) (i : ι) : τ i ∈ ideal τ := Ideal.subset_span ⟨i, rfl⟩

theorem ideal_le {I : Ideal X} : ideal τ ≤ I ↔ ∀ i, τ i ∈ I := by
  simp [Ideal.span_le, Set.range_subset_iff]

theorem ideal_cons {n : ℕ} (a : X) (v : Fin n → X) : ideal (vecCons a v) = Ideal.span {a} ⊔ ideal v := by
  rw [ideal, range_cons, Ideal.span_union]

theorem map_ideal (f : X →+* X') (τ : ι → X) : (ideal τ).map f = ideal (f ∘ τ) := by
  rw [Ideal.map_span, ← Set.range_comp]

theorem map_mem (f : X →+* X') {x : X} (h : x ∈ ideal τ) : f x ∈ ideal (f ∘ τ) :=
  map_ideal f τ ▸ Ideal.mem_map_of_mem f h

def box (τ : ι → X) (d : ι → ℕ) : Ideal X := ideal fun i => τ i ^ (d i + 1)

theorem pow_mem_box (τ : ι → X) (d : ι → ℕ) (i : ι) : τ i ^ (d i + 1) ∈ box τ d :=
  Ideal.subset_span ⟨i, rfl⟩

theorem map_box (f : X →+* X') (τ : ι → X) (d : ι → ℕ) : (box τ d).map f = box (f ∘ τ) d := by
  rw [box, map_ideal]; simp [box, Function.comp_def]

theorem box_cons {n : ℕ} (a : X) (v : Fin n → X) (k : ℕ) (d : Fin n → ℕ) :
    box (vecCons a v) (vecCons k d) = Ideal.span {a ^ (k + 1)} ⊔ box v d := by
  rw [box, box, ← ideal_cons]
  congr 1; ext i; cases i using Fin.cases <;> simp

variable [Fintype ι] {d e : ι → ℕ} {n : ℕ}

def mon (τ : ι → X) (d : ι → ℕ) : X := ∏ i, τ i ^ d i

theorem map_mon (f : X →+* X') (τ : ι → X) (d : ι → ℕ) : f (mon τ d) = mon (f ∘ τ) d := by simp [mon]

@[simp] theorem mon_zero : mon τ 0 = 1 := by simp [mon]

theorem mon_add : mon τ (d + e) = mon τ d * mon τ e := by simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_single [DecidableEq ι] (i : ι) (n : ℕ) : mon τ (Pi.single i n) = τ i ^ n := by
  simp [mon, Pi.single_apply]

theorem mon_cons (a : X) (v : Fin n → X) (k : ℕ) (d : Fin n → ℕ) :
    mon (vecCons a v) (vecCons k d) = a ^ k * mon v d := by simp [mon, Fin.prod_univ_succ]

theorem mon_mem_pow (h : n ≤ ∑ i, d i) : mon τ d ∈ ideal τ ^ n := by
  refine Ideal.pow_le_pow_right h ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (mem_ideal τ i) _

theorem mul_mem {x y : X} {I : Ideal X} (hx : x ∈ ideal τ) (h : ∀ i, τ i * y ∈ I) : x * y ∈ I := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  rw [Finset.sum_mul]
  exact I.sum_mem fun i _ => by rw [mul_assoc]; exact I.mul_mem_left _ (h i)

theorem pow_eq (τ : ι → X) (n : ℕ) : ideal τ ^ n = Ideal.span (mon τ '' {d | ∑ i, d i = n}) := by
  classical
  refine le_antisymm ?_ (Ideal.span_le.2 <| by rintro _ ⟨d, h, rfl⟩; exact mon_mem_pow h.ge)
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ n ih =>
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨_, ⟨d, h, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨d + Pi.single i 1, by simpa [Finset.sum_add_distrib] using h, by simp [mon_add, mon_single]⟩

theorem mon_mem_box (h : ¬ e ≤ d) : mon τ e ∈ box τ d := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact Ideal.mem_of_dvd _ ((pow_dvd_pow _ (not_le.1 hi)).trans
    (Finset.dvd_prod_of_mem (fun i => τ i ^ e i) (Finset.mem_univ i))) (pow_mem_box τ d i)

theorem mon_mem_box_of_ne (h : ∑ i, e i = ∑ i, d i) (ne : e ≠ d) : mon τ e ∈ box τ d :=
  mon_mem_box fun le => ne <| funext fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).1 h i (Finset.mem_univ i)

theorem mul_mon_mem_box {x : X} (h : x ∈ ideal τ) : x * mon τ d ∈ box τ d := by
  classical
  refine mul_mem h fun i => ?_
  rw [← pow_one (τ i), ← mon_single, ← mon_add]
  exact mon_mem_box fun h => by simpa using h i

theorem pow_le_box (h : ∑ i, d i < n) : ideal τ ^ n ≤ box τ d := by
  rw [pow_eq, Ideal.span_le]
  rintro _ ⟨e, rfl, rfl⟩
  exact mon_mem_box fun le => h.not_ge (Finset.sum_le_sum fun i _ => le i)

theorem coeff_mem (h : IsFrame τ) (l : (ι → ℕ) →₀ X) (deg : ∀ d ∈ l.support, ∑ i, d i = n)
    (mem : Finsupp.linearCombination X (mon τ) l ∈ ideal τ ^ (n + 1)) (d : ι → ℕ) : l d ∈ ideal τ := by
  classical
  have := h.coeff n (∑ e ∈ l.support, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (l e))
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => MvPolynomial.isHomogeneous_monomial _
      (by simpa [Finsupp.degree_eq_sum] using deg e he))
    (by simpa [MvPolynomial.eval_monomial, Finsupp.linearCombination_apply, Finsupp.sum, mon] using mem)
    (Finsupp.equivFunOnFinite.symm d)
  by_cases z : l d = 0
  · simp [z]
  · simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, z] using this

theorem mem_of_mul_mon (h : IsFrame τ) {f : X} (hf : f * mon τ d ∈ box τ d) : f ∈ ideal τ := by
  classical
  let N (n : ℕ) := Ideal.span (mon τ '' {e | ¬ e ≤ d ∧ n ≤ ∑ i, e i})
  have le (n) : N n ≤ ideal τ ^ n := Ideal.span_le.2 <| by rintro _ ⟨e, h, rfl⟩; exact mon_mem_pow h.2
  have split (n x) (hx : x ∈ N n) : ∃ l : (ι → ℕ) →₀ X, (∀ e ∈ l.support, ¬ e ≤ d ∧ ∑ i, e i = n) ∧
      x - Finsupp.linearCombination X (mon τ) l ∈ N (n + 1) := by
    have : N n ≤ Ideal.span (mon τ '' {e | ¬ e ≤ d ∧ ∑ i, e i = n}) ⊔ N (n + 1) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨e, h, rfl⟩
      rcases h.2.eq_or_lt with k | k
      exacts [Ideal.mem_sup_left (Ideal.subset_span ⟨e, ⟨h.1, k.symm⟩, rfl⟩),
        Ideal.mem_sup_right (Ideal.subset_span ⟨e, ⟨h.1, k⟩, rfl⟩)]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (this hx)
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination X).1 ha
    exact ⟨l, fun e he => hl he, by simpa using hb⟩
  have key (n) (hn : n ≤ ∑ i, d i) : f * mon τ d ∈ N n := by
    induction n with
    | zero =>
      refine (ideal_le.2 fun i => ?_) hf
      exact Ideal.subset_span ⟨Pi.single i (d i + 1), ⟨fun h => by simpa using h i, Nat.zero_le _⟩, mon_single _ _⟩
    | succ n ih =>
      obtain ⟨l, hl, m⟩ := split n _ (ih (by omega))
      have c := coeff_mem h l (fun e he => (hl e he).2)
        ((Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ f (mon_mem_pow hn))).1 (le _ m))
      refine (Submodule.sub_mem_iff_left _ ?_).1 m
      rw [Finsupp.linearCombination_apply]
      refine Ideal.sum_mem _ fun e he => mul_mem (c e) fun i => Ideal.subset_span
        ⟨Pi.single i 1 + e, ⟨fun k => (hl e he).1 (le_add_self.trans k), ?_⟩, by simp [mon_add, mon_single]⟩
      simp [Finset.sum_add_distrib, (hl e he).2, add_comm]
  obtain ⟨l, hl, m⟩ := split _ _ (key _ le_rfl)
  have z : l d = 0 := by_contra fun z => (hl d (by simpa using z)).1 le_rfl
  have := coeff_mem h (Finsupp.single d f - l) (n := ∑ i, d i) (fun e he => by
    rcases Finset.mem_union.1 (Finsupp.support_sub he) with k | k
    · rw [((Finsupp.mem_support_single _ _ _).1 k).1]
    · exact (hl e k).2) (by simpa using le _ m) d
  simpa [z] using this

theorem isFrame_of (prime : (ideal τ).IsPrime) (h : ∀ d f, f * mon τ d ∈ box τ d → f ∈ ideal τ) :
    IsFrame τ := by
  classical
  refine ⟨prime, fun n P hP m d => ?_⟩
  by_cases z : P.coeff d = 0
  · simp [z]
  have deg (e) (he : P.coeff e ≠ 0) : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum]; exact by_contra fun k => he (hP.coeff_eq_zero k)
  have := pow_le_box (d := d) (by rw [deg d z]; omega) m
  rw [MvPolynomial.eval_eq', ← Finset.add_sum_erase _ _ (MvPolynomial.mem_support_iff.2 z)] at this
  refine h d _ ((Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun e he => Ideal.mul_mem_left _ _ ?_)).1 this)
  rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at he
  exact mon_mem_box_of_ne (by rw [deg d z, deg e he.2]) (by simpa using he.1)

theorem frame_quot [Fintype κ] (h : IsFrame τ) {f : κ → ι} (inj : Function.Injective f) (q : X →+* X')
    (onto : Function.Surjective q) (ker : RingHom.ker q = Ideal.span (τ '' (Set.range f)ᶜ)) :
    IsFrame (q ∘ τ ∘ f) := by
  have zero (i) (hi : i ∉ Set.range f) : q (τ i) = 0 := ker.ge (Ideal.subset_span ⟨i, hi, rfl⟩)
  have eq : ideal (q ∘ τ ∘ f) = (ideal τ).map q := by
    rw [map_ideal]
    refine le_antisymm (ideal_le.2 fun i => mem_ideal (q ∘ τ) (f i)) (ideal_le.2 fun i => ?_)
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi; exact mem_ideal (q ∘ τ ∘ f) j
    · simp [zero i hi]
  have := h.prime
  refine isFrame_of (eq ▸ Ideal.map_isPrime_of_surjective onto
    (ker.le.trans (Ideal.span_mono (Set.image_subset_range _ _)))) fun d x hx => ?_
  obtain ⟨x, rfl⟩ := onto x
  let e := Function.extend f d 0
  have e1 (j) : e (f j) = d j := inj.extend_apply _ _ _
  have e0 (i) (hi : i ∉ Set.range f) : e i = 0 := Function.extend_apply' _ _ _ hi
  have : mon (τ ∘ f) d = mon τ e :=
    Fintype.prod_of_injective f inj _ _ (fun i hi => by simp [e0 i hi]) (by simp [e1])
  rw [← map_mon, ← map_mul, ← map_box, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' q onto, this] at hx
  refine eq ▸ Ideal.mem_map_of_mem q (mem_of_mul_mon h (d := e) ((sup_le ?_ ?_ : _ ≤ box τ e) hx))
  · exact ideal_le.2 fun j => by simpa [e1] using pow_mem_box τ e (f j)
  · rw [ker, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simpa [e0 i hi] using pow_mem_box τ e i

theorem frame_loc (h : IsFrame τ) [(ideal τ).IsPrime] :
    IsFrame (algebraMap X (Localization.AtPrime (ideal τ)) ∘ τ) := by
  refine isFrame_of ?_ fun d x hx => ?_
  · rw [← map_ideal, Localization.AtPrime.map_eq_maximalIdeal]; infer_instance
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (ideal τ).primeCompl x
  have := Ideal.mul_mem_right (algebraMap X _ s) _ hx
  rw [mul_right_comm, e, ← map_mon, ← map_mul, ← map_box,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (ideal τ).primeCompl] at this
  obtain ⟨c, hc, m⟩ := this
  rw [← mul_assoc] at m
  rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units _ s), e]
  exact map_mem _ ((h.prime.mem_or_mem (mem_of_mul_mon h m)).resolve_left hc)

theorem mem_of_sum_eq_zero (h : IsFrame τ) {c : ι → X} (e : ∑ i, c i * τ i = 0) (i : ι) : c i ∈ ideal τ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at e
  refine mem_of_mul_mon h (d := Pi.single i 1) ?_
  rw [mon_single, pow_one, e]
  refine neg_mem (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_)
  simpa [Finset.ne_of_mem_erase hj] using pow_mem_box τ (Pi.single i 1) j

open MvPolynomial in
theorem frame_of_eq {σ : ι → X} (h : IsFrame τ) (eq : ideal σ = ideal τ) : IsFrame σ := by
  classical
  have ex {σ τ : ι → X} (le : ideal σ ≤ ideal τ) : ∃ A : Matrix ι ι X, A *ᵥ τ = σ := by
    choose A hA using fun i => Ideal.mem_span_range_iff_exists_fun.1 (ideal_le.1 le i)
    exact ⟨A, funext hA⟩
  obtain ⟨A, hA⟩ := ex eq.le
  obtain ⟨A', hA'⟩ := ex eq.ge
  let q := Ideal.Quotient.mk (ideal τ)
  have one : A.map q * A'.map q = 1 := by
    rw [mul_eq_one_comm, ← Matrix.map_mul, ← Matrix.map_one q q.map_zero q.map_one]
    have : (A' * A - 1) *ᵥ τ = 0 := by rw [sub_mulVec, ← mulVec_mulVec, hA, hA']; simp
    ext i j
    exact Ideal.Quotient.eq.2 (mem_of_sum_eq_zero h (congrFun this i) j)
  refine ⟨eq ▸ h.prime, fun n P hP m d => ?_⟩
  rw [eq] at m ⊢
  have : MvPolynomial.map q (bind₁ A.toMvPolynomial P) = 0 := by
    refine CompatibilityTheory.MvPolynomial.ext _ _ fun e => ?_
    refine (CompatibilityTheory.MvPolynomial.coeff_map q _ e).trans ?_
    refine Ideal.Quotient.eq_zero_iff_mem.2 (h.coeff n _ ?_ ?_ e)
    · simpa using hP.aeval _ (toMvPolynomial_isHomogeneous A)
    · change aeval τ _ ∈ _
      rw [aeval_bind₁]
      simpa [toMvPolynomial_eval_eq_apply, hA] using m
  have := congrArg (bind₁ (A'.map q).toMvPolynomial) this
  simp only [map_bind₁, bind₁_bind₁, ← toMvPolynomial_map, ← toMvPolynomial_mul, one, toMvPolynomial_one] at this
  have : MvPolynomial.map q P = 0 := by simpa using this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← CompatibilityTheory.MvPolynomial.coeff_map, this, CompatibilityTheory.MvPolynomial.coeff_zero]

open MvPolynomial in
theorem frame_domain (h : IsFrame τ) (sep : ⨅ n : ℕ, ideal τ ^ n = ⊥) {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  have := h.prime
  let q := Ideal.Quotient.mk (ideal τ)
  have lead {x : X} (hx : x ≠ 0) : ∃ (n : ℕ) (P : MvPolynomial ι X), P.IsHomogeneous n ∧ eval τ P = x ∧
      MvPolynomial.map q P ≠ 0 := by
    by_contra! k
    refine hx (sep.le (Ideal.mem_iInf.2 fun n => ?_))
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨P, hP, e⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous τ x).1 ih
      rw [← e, CompatibilityTheory.MvPolynomial.eval_eq', pow_succ']
      refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_mul ?_ (mon_mem_pow (Eq.ge ?_))
      · rw [← Ideal.Quotient.eq_zero_iff_mem, ← CompatibilityTheory.MvPolynomial.coeff_map, k n P hP e, CompatibilityTheory.MvPolynomial.coeff_zero]
      · rw [← Finsupp.degree_eq_sum]; exact by_contra fun k => CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd (hP.coeff_eq_zero k)
  obtain ⟨n, P, hP, rfl, zP⟩ := lead hx
  obtain ⟨m, Q, hQ, rfl, zQ⟩ := lead hy
  refine fun e => mul_ne_zero zP zQ ?_
  refine CompatibilityTheory.MvPolynomial.ext _ _ fun d => ?_
  rw [← map_mul]; refine (CompatibilityTheory.MvPolynomial.coeff_map q _ d).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.2 (h.coeff _ _ (hP.mul hQ) (by simp [e]) d)

theorem frame_notMem (h : IsFrame τ) {V : Set ι} {i : ι} (hi : i ∉ V) : τ i ∉ Ideal.span (τ '' V) := by
  classical
  refine fun m => h.prime.one_notMem (mem_of_mul_mon h (d := Pi.single i 1) ?_)
  rw [mon_single, pow_one, one_mul]
  refine Ideal.span_le.2 ?_ m
  rintro _ ⟨j, hj, rfl⟩
  simpa [ne_of_mem_of_not_mem hj hi] using pow_mem_box τ (Pi.single i 1) j

variable [IsNoetherianRing X] [IsLocalRing X]

theorem frame_prime (h : IsFrame τ) (V : Set ι) : (Ideal.span (τ '' V)).IsPrime := by
  classical
  have ne : Ideal.span (τ '' V) ≠ ⊤ :=
    ne_top_of_le_ne_top h.prime.ne_top (Ideal.span_mono (Set.image_subset_range _ _))
  let q := Ideal.Quotient.mk (Ideal.span (τ '' V))
  have fr := frame_quot h (κ := ↥Vᶜ) Subtype.val_injective q Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker, Subtype.range_coe, compl_compl])
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  refine ⟨ne, fun {x y} m => ?_⟩
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_mul] at m ⊢
  by_contra! k
  exact frame_domain fr (Ideal.iInf_pow_eq_bot_of_isLocalRing _ fr.prime.ne_top) k.1 k.2 m

theorem frame_height [Fintype κ] (h : IsFrame τ) {f : κ → ι} (inj : Function.Injective f) (g : B →+* X)
    (y : κ → B) (e : τ ∘ f = g ∘ y) :
    (RingHom.ker g).height + Fintype.card κ ≤ ((ideal (g ∘ y)).comap g).height := by
  classical
  have (V : Finset κ) : (RingHom.ker g).height + V.card ≤ ((Ideal.span (τ '' (f '' V))).comap g).height := by
    induction V using Finset.induction with
    | empty => simp [RingHom.ker]
    | insert i V hi ih =>
      have := frame_prime h
      rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, ← add_assoc]
      refine (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime ?_)
      have ei : g (y i) = τ (f i) := (congrFun e i).symm
      refine SetLike.lt_iff_le_and_exists.2 ⟨Ideal.comap_mono (by gcongr; simp), y i, ?_, ?_⟩
      · rw [Ideal.mem_comap, ei]; exact Ideal.subset_span ⟨_, ⟨i, by simp, rfl⟩, rfl⟩
      · rw [Ideal.mem_comap, ei]; exact frame_notMem h (by rwa [inj.mem_set_image])
  have := this Finset.univ
  rwa [← Set.image_comp, e, Finset.coe_univ, Set.image_univ] at this

theorem frame_prime_comp (h : IsFrame τ) (f : κ → ι) : (ideal (τ ∘ f)).IsPrime := by
  rw [ideal, Set.range_comp]; exact frame_prime h _

theorem frame_isDomain (h : IsFrame τ) : IsDomain X :=
  have : (⊥ : Ideal X).IsPrime := by simpa using frame_prime h ∅
  IsDomain.of_bot_isPrime X

end ArtinAllFields.EisensteinContinuation₃.Box
