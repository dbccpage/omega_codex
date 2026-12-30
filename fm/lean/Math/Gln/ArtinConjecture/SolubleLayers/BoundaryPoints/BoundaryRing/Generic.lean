import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Content
import Gln.ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsUltrametricDist Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {C T σ : Type} [NormedField C] [CommRing T]

theorem exists_extension [IsAlgClosed C] {A : Type} [CommRing A] (f : A →+* T) (hf : f.IsIntegral) (φ : A →+* C)
    (h : RingHom.ker f ≤ RingHom.ker φ) : ∃ x : T →+* C, ∀ a, x (f a) = φ a := by
  algebraize [f]
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal T) h
  have lift {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] (f : R →+* S) (φ : R →+* C) (h : f.IsIntegral)
      (h1 : Function.Injective f) (h2 : Function.Injective φ) : ∃ x : S →+* C, ∀ a, x (f a) = φ a := by
    algebraize [f, φ]
    have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 h1
    have : Module.IsTorsionFree R C := Module.isTorsionFree_iff_algebraMap_injective.2 h2
    have : Algebra.IsAlgebraic R S := Algebra.IsIntegral.isAlgebraic
    exact have x : S →ₐ[R] C := IsAlgClosed.lift; ⟨x, x.commutes⟩
  obtain ⟨x, hx⟩ := lift (Ideal.quotientMap Q f e.ge) φ.kerLift (.tower_top (Ideal.Quotient.mk _) _
    (hf.trans _ _ ((Ideal.Quotient.mk Q).isIntegral_of_surjective Ideal.Quotient.mk_surjective) :))
    (Ideal.quotientMap_injective' e.le) φ.kerLift_injective
  exact ⟨x.comp (Ideal.Quotient.mk Q), fun a => hx (Ideal.Quotient.mk _ a)⟩

theorem norm_coeff_le_of_roots [IsAlgClosed C] [IsUltrametricDist C] {Q : C[X]} (hQ : Q.Monic) {r : ℝ} (r0 : 0 ≤ r)
    (h : ∀ z, Q.eval z = 0 → ‖z‖ ≤ r) {i : ℕ} (hi : i ≤ Q.natDegree) : ‖Q.coeff i‖ ≤ r ^ (Q.natDegree - i) := by
  rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits Q) hi, hQ.leadingCoeff]
  simp only [one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  refine Multiset.sum_induction (‖·‖ ≤ _) _ (fun a b ha hb => (norm_add_le_max a b).trans (max_le ha hb))
    (by rw [norm_zero]; positivity) (Multiset.forall_mem_map_iff.2 fun s hs => ?_)
  obtain ⟨le, e⟩ := Multiset.mem_powersetCard.1 hs
  have H : ∀ z ∈ s, ‖z‖ ≤ r := fun z hz => h z (isRoot_of_mem_roots (Multiset.mem_of_le le hz))
  rw [← e]
  clear hs le e
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at H
    simpa [pow_succ'] using norm_mul_le_of_le H.1 (ih H.2)

variable [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C} [CA.IsCNL T] {O : Over T B} {x : ℕ → O.Pt}

def centre (x : ℕ → O.Pt) : Ideal T where
  carrier := {a | limitNorm x a < 1}
  zero_mem' := (le_of_tendsto' (tendsto_limitNorm x 0) (by simp)).trans_lt one_pos
  add_mem' {a b} ha hb := have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
    (le_of_tendsto_of_tendsto' (tendsto_limitNorm x _) ((tendsto_limitNorm x a).max (tendsto_limitNorm x b))
      fun j => by rw [map_add]; exact norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' a b h := ((limitNorm_mul x a b).trans_le (mul_le_of_le_one_left (limitNorm_nonneg _ _) (limitNorm_le_one _ _))).trans_lt h

theorem notMem_centre {a : T} : a ∉ centre x ↔ limitNorm x a = 1 := not_lt.trans (limitNorm_le_one x a).ge_iff_eq

instance : (centre x).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (notMem_centre.2 (limitNorm_one x)), fun {a b} => by
  contrapose!
  simp +contextual [notMem_centre, limitNorm_mul]⟩

theorem IsGeneric.tendsto_str (h : IsGeneric x) {s : MvPowerSeries (Fin O.e) O.W} {m}
    (hm : ∀ k, ‖O.W.subtype (s.coeff k)‖ ≤ ‖O.W.subtype (s.coeff m)‖) :
    Tendsto (fun j => ‖x j (O.str s)‖) atTop (𝓝 ‖O.W.subtype (s.coeff m)‖) := by
  have := B.complete
  obtain ⟨κ, hκ, e⟩ := h
  obtain ⟨k, h1, h2⟩ := hκ.tendsto_map _ O.norm_le s
  simpa only [e, (h1 m).antisymm (hm k)] using h2

variable (O) in
theorem finite_centres : (centre '' {x : ℕ → O.Pt | IsGeneric x}).Finite := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  rcases Set.eq_empty_or_nonempty {x : ℕ → O.Pt | IsGeneric x} with e | ⟨y, hy⟩
  · simp [e]
  let _ := O.str.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin O.e) O.W) T := O.finite
  refine (Algebra.QuasiFinite.finite_primesOver ((centre y).comap O.str)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨inferInstance, ⟨Ideal.ext fun s => ?_⟩⟩
  obtain ⟨m, hm⟩ := exists_max _ O.norm_le (s.coeff ·)
  have e {x : ℕ → O.Pt} (hx : IsGeneric x) :=
    tendsto_nhds_unique (tendsto_limitNorm x _) ((hx.tendsto_str hm).mono_left Nat.hyperfilter_le_atTop)
  exact (congrArg (· < 1) ((e hy).trans (e hx).symm)).to_iff

def Over.Pt.Lies (x : O.Pt) (j : ℕ) : Prop := ∀ a, x (O.str a) = ev (a.map O.W.subtype) (xi B.toRoots Fin.val j)

theorem isGeneric_of_lies (h : ∀ j, (x j).Lies j) : IsGeneric x := ⟨_, isSteep_xi _ Fin.val_injective, h⟩

theorem exists_pt {x : T →+* C} {j : ℕ} (h : ∀ a, x (O.str a) = ev (a.map O.W.subtype) (xi B.toRoots Fin.val j)) :
    ∃ y : O.Pt, y.Lies j ∧ y.hom = x :=
  ⟨⟨x, by simp [h], fun s => ⟨j * (s + 1) + 1, by
    simpa [h, coord_xi] using congrArg (algebraMap _ C) (isPrimitiveRoot_ζ B.toRoots (j * (s + 1) + 1)).pow_eq_one⟩⟩, h, rfl⟩

variable (O) in
theorem exists_lies (j : ℕ) : ∃ x : O.Pt, x.Lies j := by
  have := B.complete
  have := B.algClosed
  obtain ⟨x, h⟩ := exists_extension O.str O.finite.to_isIntegral (evHom _ O.norm_le (xi B.toRoots Fin.val j))
    (((RingHom.injective_iff_ker_eq_bot _).1 O.injective).trans_le bot_le)
  exact (exists_pt h).imp fun _ h => h.1

variable (O) in
theorem exists_isGeneric : ∃ x : ℕ → O.Pt, IsGeneric x := (Classical.skolem.1 (exists_lies O)).imp fun _ => isGeneric_of_lies

instance : Nonempty O.Pt := (exists_lies O 0).nonempty

theorem Over.Pt.norm_str_le (y : O.Pt) {s : MvPowerSeries (Fin O.e) O.W} {r : ℝ} (h : ∀ m, ‖O.W.subtype (s.coeff m)‖ ≤ r) :
    ‖y (O.str s)‖ ≤ r := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  let I := Ideal.span (Set.range (s.coeff ·))
  obtain ⟨t, ht⟩ : ∃ t : MvPowerSeries (Fin O.e) O.W, ∀ m, s.coeff m = Submodule.IsPrincipal.generator I * t.coeff m :=
    Classical.skolem.1 fun m => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 (Ideal.subset_span ⟨m, rfl⟩)
  rw [show s = .C (Submodule.IsPrincipal.generator I) * t from MvPowerSeries.ext (by simpa using ht), map_mul, map_mul, y.lin,
    ← mul_one r]
  exact norm_mul_le_of_le (norm_le_of_mem_span _ O.norm_le ((norm_nonneg _).trans (h 0)) (Set.forall_mem_range.2 h)
    (Submodule.IsPrincipal.generator_mem I)) (y.norm_le _)

variable [IsDomain T]

theorem max_principle (y : O.Pt) {a : T} {r : ℝ} (h : r < ‖y a‖) : ∀ᶠ j in atTop, ∃ x : O.Pt, x.Lies j ∧ r < ‖x a‖ := by
  have := B.complete
  have := B.algClosed
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  rcases lt_or_ge r 0 with r0 | r0
  · exact .of_forall fun j => (exists_lies O j).imp fun _ h => ⟨h, r0.trans_le (norm_nonneg _)⟩
  obtain ⟨Q, hQ, Q0, dv⟩ : ∃ Q : (MvPowerSeries (Fin O.e) O.W)[X], Q.Monic ∧ Q.eval₂ O.str a = 0 ∧ ∀ R, eval₂ O.str a R = 0 → Q ∣ R :=
    let _ := O.str.toAlgebra
    have int : IsIntegral (MvPowerSeries (Fin O.e) O.W) a := O.finite.to_isIntegral a
    have : Module.IsTorsionFree (MvPowerSeries (Fin O.e) O.W) T := Module.isTorsionFree_iff_algebraMap_injective.2 O.injective
    ⟨_, minpoly.monic int, minpoly.aeval _ a, fun _ => minpoly.isIntegrallyClosed_dvd int⟩
  obtain ⟨i, hi, h1⟩ : ∃ i < Q.natDegree, r ^ (Q.natDegree - i) < ‖y (O.str (Q.coeff i))‖ := by
    contrapose! h
    exact norm_root_le (hQ.map (y.hom.comp O.str)) r0 (by simpa [hQ.natDegree_map] using h)
      (by rw [eval_map, ← hom_eval₂, Q0, map_zero])
  obtain ⟨m, h2, h3⟩ := (isSteep_xi B.toRoots Fin.val_injective).tendsto_map _ O.norm_le (Q.coeff i)
  filter_upwards [h3.eventually_const_lt (h1.trans_le (y.norm_str_le h2))] with j hj
  contrapose! hj
  let κ := evHom _ O.norm_le (xi B.toRoots (Fin.val (n := O.e)) j)
  have := norm_coeff_le_of_roots (hQ.map κ) r0 (i := i) fun z hz => by
    obtain ⟨x, hx⟩ := exists_extension (eval₂RingHom O.str a) (.tower_top Polynomial.C _ (by
      rw [eval₂RingHom_comp_C]; exact O.finite.to_isIntegral)) (eval₂RingHom κ z)
      fun R hR => eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (dv R hR) (by rwa [eval_map] at hz)
    obtain ⟨x, h, rfl⟩ := exists_pt (O := O) (x := x) (j := j) fun s => by simpa [κ] using hx (.C s)
    exact (show x a = z by simpa using hx X) ▸ hj x h
  rw [hQ.natDegree_map, coeff_map] at this
  exact this hi.le

theorem exists_generic_pair (y : ℕ → O.Pt) {a b : T} (ha : 0 < limitNorm y a) (hb : limitNorm y b = 1) :
    ∃ x : ℕ → O.Pt, IsGeneric x ∧ limitNorm x b = 1 ∧ limitNorm y a ≤ limitNorm x a := by
  obtain ⟨r, mono, lt, lim⟩ := exists_seq_strictMono_tendsto (limitNorm y a)
  obtain ⟨K, hK⟩ := Ultra.exists_diag (P := fun k j => ∃ x : O.Pt, x.Lies j ∧ r k < ‖x (a * b ^ k)‖) fun k => by
    obtain ⟨i, hi⟩ := (((tendsto_limitNorm y a).mul ((tendsto_limitNorm y b).pow k)).eventually_const_lt (u := r k) (by simp [hb, lt])).exists
    exact Nat.hyperfilter_le_atTop (max_principle (y i) (by simpa using hi))
  have H (j) : ∃ x : O.Pt, x.Lies j ∧ ((∃ x : O.Pt, x.Lies j ∧ r (K j) < ‖x (a * b ^ K j)‖) → r (K j) < ‖x (a * b ^ K j)‖) :=
    (em _).elim (Exists.imp fun _ (h : _ ∧ _) => ⟨h.1, fun _ => h.2⟩) fun n => (exists_lies O j).imp fun _ h => ⟨h, (absurd · n)⟩
  choose x h1 h2 using H
  have key (n) : r n ≤ limitNorm x a * limitNorm x b ^ n := ge_of_tendsto ((tendsto_limitNorm x a).mul ((tendsto_limitNorm x b).pow n))
    ((hK n).mono fun j h => (mono.monotone h.1).trans ((h2 j h.2).le.trans (by
      simpa using mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) ((x j).norm_le b) h.1) (norm_nonneg (x j a)))))
  have e : limitNorm x b = 1 := (limitNorm_le_one x b).eq_of_not_lt fun h => ha.not_ge (by
    simpa using le_of_tendsto_of_tendsto' lim ((tendsto_pow_atTop_nhds_zero_of_lt_one (limitNorm_nonneg x b) h).const_mul _) key)
  exact ⟨x, isGeneric_of_lies h1, e, le_of_tendsto' lim (by simpa [e] using key)⟩

theorem exists_generic_T (y : ℕ → O.Pt) (a : T) :
    ∃ x : ℕ → O.Pt, IsGeneric x ∧ (∀ a, limitNorm y a = 1 → limitNorm x a = 1) ∧ limitNorm y a ≤ limitNorm x a := by
  wlog ha : 0 < limitNorm y a generalizing a
  · exact (this 1 (by simp [limitNorm_one])).imp fun x h => ⟨h.1, h.2.1, (not_lt.1 ha).trans (limitNorm_nonneg x a)⟩
  have H (Q : Ideal T) : ∃ b ∉ centre y, b ∉ Q → Q ≤ centre y := by
    by_cases h : Q ≤ centre y
    · exact ⟨1, notMem_centre.2 (limitNorm_one y), fun _ => h⟩
    · exact (SetLike.not_le_iff_exists.1 h).imp fun b h => ⟨h.2, absurd h.1⟩
  choose b h1 h2 using H
  obtain ⟨x, hx, e, le⟩ := exists_generic_pair y ha (b := ∏ Q ∈ (finite_centres O).toFinset, b Q)
    (notMem_centre.1 ((centre y).primeCompl.prod_mem fun Q _ => h1 Q))
  have := h2 (centre x) fun h => notMem_centre.2 e (Ideal.prod_mem _ ((Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩) h)
  exact ⟨x, hx, fun c hc => notMem_centre.1 fun h => notMem_centre.2 hc (this h), le⟩

variable (O) in
theorem exists_le_norm {a : T} (ha : a ≠ 0) : ∃ ε > 0, ∀ x : ℕ → O.Pt, IsGeneric x → ∀ᶠ j in atTop, ε ≤ ‖x j a‖ := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨s, s0, c, e⟩ : ∃ s ≠ 0, a ∣ O.str s :=
    let _ := O.str.toAlgebra
    have int : IsIntegral (MvPowerSeries (Fin O.e) O.W) a := O.finite.to_isIntegral a
    int.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  obtain ⟨m, hm⟩ := exists_max _ O.norm_le (s.coeff ·)
  obtain ⟨k, hk⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero s).1 s0
  obtain ⟨ε, h0, h1⟩ := exists_between (lt_of_lt_of_le (a := 0) (by simpa using hk) (hm k))
  refine ⟨ε, h0, fun x hx => ((hx.tendsto_str hm).eventually_const_le h1).mono fun j h => h.trans ?_⟩
  simpa [e] using mul_le_of_le_one_right (norm_nonneg (x j a)) ((x j).norm_le c)

theorem IsGeneric.eventually_ne (h : IsGeneric x) {a : T} (ha : a ≠ 0) : ∀ᶠ j in atTop, x j a ≠ 0 :=
  let ⟨_, h0, k⟩ := exists_le_norm O ha; (k x h).mono fun _ h => norm_pos_iff.1 (h0.trans_le h)

variable [Fintype σ] {f : O.Pt → Chars p σ → B.F}

theorem exists_generic (hf : f ∈ O.ring σ) (y : ℕ → O.Pt) :
    ∃ x : ℕ → O.Pt, IsGeneric x ∧ (∀ a, limitNorm y a = 1 → limitNorm x a = 1) ∧ val y f ≤ val x f := by
  obtain ⟨α, _, a, h⟩ := content hf
  obtain ⟨i, e⟩ := (val_spec h y).2.1
  exact (exists_generic_T y (a i)).imp fun x k => ⟨k.1, k.2.1, e.ge.trans (k.2.2.trans ((val_spec h x).2.2 ⟨i, rfl⟩))⟩

theorem exists_le_val (hf : f ∈ O.ring σ) (h : f ≠ 0) : ∃ ε > 0, ∀ x : ℕ → O.Pt, IsGeneric x → ε ≤ val x f := by
  obtain ⟨y, χ, h⟩ : ∃ y χ, f y χ ≠ 0 := by simpa [funext_iff] using h
  obtain ⟨α, _, a, ha⟩ := content hf
  obtain ⟨i, e⟩ := (ha y).1
  obtain ⟨ε, h0, k⟩ := exists_le_norm O (a := a i) fun z => h (by simpa [z] using (norm_le_gauss hf y χ).trans e.ge)
  exact ⟨ε, h0, fun x hx => (ge_of_tendsto (tendsto_limitNorm x _) (Nat.hyperfilter_le_atTop (k x hx))).trans ((val_spec ha x).2.2 ⟨i, rfl⟩)⟩

theorem IsGeneric.val_eq_zero (hx : IsGeneric x) (hf : f ∈ O.ring σ) : val x f = 0 ↔ f = 0 :=
  ⟨fun e => by_contra fun h => let ⟨_, h0, k⟩ := exists_le_val hf h; (h0.trans_le (k x hx)).ne' e,
    fun e => tendsto_nhds_unique (tendsto_val hf x) (by simp [e, gauss])⟩

instance : IsDomain (O.ring σ) :=
  have : NoZeroDivisors (O.ring σ) := ⟨fun {f g} h => by
    obtain ⟨x, hx⟩ := exists_isGeneric O
    have := (hx.val_eq_zero (mul_mem f.2 g.2)).2 (congrArg Subtype.val h)
    simpa [val_mul f.2 g.2, hx.val_eq_zero] using this⟩
  NoZeroDivisors.to_isDomain _

end ArtinSoluble.D.BoundaryPointRing
