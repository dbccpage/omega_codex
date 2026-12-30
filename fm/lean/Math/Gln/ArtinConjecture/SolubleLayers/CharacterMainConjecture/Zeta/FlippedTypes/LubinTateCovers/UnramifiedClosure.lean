import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
open Filter Topology Function Z.K NumberField Set Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [NumberField k] {ι : ℂ →+* ℂ_[p]} {σ : k →+* ℂ} {w : Z.K.Pl k}

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := Ad.norm_nat.2 dvd_rfl

theorem val_le_p (unr : ¬ (p : ℤ) ∣ NumberField.discr k) (h : (p : 𝓞 k) ∈ w.asIdeal) {x : k} (hx : w.valuation k x < 1) :
    w.valuation k x ≤ w.valuation k p := by
  have u := (not_dvd_discr_iff_forall_mem k (𝓞 k) (Nat.prime_iff_prime_int.1 hp.out)).1 unr w.asIdeal inferInstance (by simpa)
  have : ¬ w.intValuation p ≤ WithZero.exp (-(2 : ℕ) : ℤ) := fun n => not_dvd_differentIdeal_iff.2 u (by
    rw [w.intValuation_le_pow_iff_dvd] at n
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) w.asIdeal 2 (by simp [hp.out.ne_zero])
      (by rwa [Ideal.map_span, image_singleton, map_natCast]))
  rw [← w.valuation_of_algebraMap (K := k)] at this
  replace this : ¬ w.valuation k p ≤ WithZero.exp (-(2 : ℕ) : ℤ) := this
  generalize w.valuation k x = a, w.valuation k p = b at hx this
  cases a using WithZero.expRecOn; · exact zero_le'
  cases b using WithZero.expRecOn; · exact (this zero_le').elim
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp] at *; omega

theorem tendsto_pow {u : ℂ_[p]} (h : ‖u - 1‖ < 1) {q : ℕ} (hq : p ∣ q) : Tendsto (fun n => u ^ q ^ n) atTop (𝓝 1) := by
  have u1 : ‖u‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_one_le_max_norm_one (u - 1)).trans (max_le h.le le_rfl)
  have le : ∀ i, ‖u ^ (i : ℕ) - 1‖ ≤ ‖u - 1‖ := fun i => by
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) u1)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (max_lt h (Ad.norm_nat.2 hq))))
  induction n with
  | zero => simpa using h.le
  | succ n ih =>
    rw [pow_succ, pow_mul, ← geom_sum_mul, norm_mul, pow_succ',
      show ∑ i ∈ .range q, (u ^ q ^ n) ^ i = ∑ i ∈ .range q, (u ^ (q ^ n * i) - 1) + q by simp [pow_mul]]
    exact mul_le_mul ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max_right _
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => le _))) ih (norm_nonneg _) (by positivity)

theorem root_mem {F : Type} [Field F] [Fintype F] (r : 𝓞 k →+* F) (hr : Surjective r) (h : ∀ a, r a = 0 → ‖ι (σ a)‖ < 1)
    (hq : p ∣ Fintype.card F) {ζ : ℂ_[p]} (hζ : ζ ^ (Fintype.card F - 1) = 1) : ζ ∈ closure (range (ι.comp σ)) := by
  have q1 := Fintype.one_lt_card (α := F)
  have n : ‖ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by omega, hζ⟩).norm_eq_one
  have z0 : ζ ≠ 0 := by rintro rfl; simp at n
  replace hζ : ζ ^ Fintype.card F = ζ := by rw [← pow_sub_one_mul Fintype.card_ne_zero, hζ, one_mul]
  choose l hl using hr
  have small : ∀ P : (𝓞 k)[X], P.map r = 0 → ‖eval₂RingHom ((ι.comp σ).comp (algebraMap _ _)) ζ P‖ < 1 := fun P hP => by
    rw [coe_eval₂RingHom, eval₂_eq_sum_range]
    refine (IsUltrametricDist.exists_norm_finset_sum_le _ _).elim fun i hi => hi.2.trans_lt ?_
    simpa [n] using h _ (by simpa using congrArg (·.coeff i) hP)
  have := small (∏ a, (X - Polynomial.C (l a)) - (X ^ Fintype.card F - X)) (by
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := (X ^ Fintype.card F - X : F[X]))
      (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast q1))
      (by rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ q1]; rfl)
    rw [FiniteField.roots_X_pow_card_sub_X] at this
    simpa [Polynomial.map_prod, hl, sub_eq_zero] using this)
  obtain ⟨a, ha⟩ : ∃ a : k, ‖ζ - ι (σ a)‖ < 1 := by
    contrapose! this
    rw [map_sub, map_prod]
    simpa [hζ] using Finset.prod_le_prod₀ (s := .univ) (fun _ _ => zero_le_one) fun a _ => this (l a)
  have t := (tendsto_pow (u := ι (σ a) / ζ) (by rwa [div_sub_one z0, norm_div, n, div_one, norm_sub_rev]) hq).mul_const ζ
  rw [one_mul] at t
  refine mem_closure_of_tendsto t (.of_forall fun n => ⟨a ^ Fintype.card F ^ n, ?_⟩)
  have : ζ ^ Fintype.card F ^ n = ζ := by induction n <;> simp [pow_succ, pow_mul, *]
  simp [div_pow, this, z0]

theorem exists_deg (unr : ¬ (p : ℤ) ∣ NumberField.discr k) (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) : ∃ g ≠ 0, ∃ b : Fin g → ℂ_[p],
    closure (range (ι.comp σ)) ⊆ Submodule.span ℚ_[p] (range b) ∧ ∀ ζ, ζ ^ (p ^ g - 1) = 1 → ζ ∈ closure (range (ι.comp σ)) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  have pw := (exists_induces ι w).1 ⟨σ, h⟩
  obtain ⟨F, _, _, r, hr, ker⟩ : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (r : 𝓞 k →+* F), Surjective r ∧ ∀ a, r a = 0 ↔ a ∈ w.asIdeal :=
    ⟨_, Ideal.Quotient.field w.asIdeal, Fintype.ofFinite _, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using (ker _).2 pw)
  let := ZMod.algebra F p
  let b := Module.finBasis (ZMod p) F
  have card : Fintype.card F = p ^ Module.finrank (ZMod p) F := by rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  choose l hl using fun i => hr (b i)
  have g0 := (Module.finrank_pos (R := ZMod p) (M := F)).ne'
  refine ⟨_, g0, fun i => ι (σ (l i)), ?_, fun ζ hζ =>
    root_mem r hr (fun a ha => (h a).1 ((ker a).1 ha)) (card ▸ dvd_pow_self p g0) (card ▸ hζ)⟩
  set S := Submodule.span ℚ_[p] (range fun i => ι (σ (l i)))
  have : FiniteDimensional ℚ_[p] S := .span_of_finite _ (finite_range _)
  have p0 : (p : ℂ_[p]) ≠ 0 := by simp [hp.out.ne_zero]
  have step : ∀ x, ‖ι (σ x)‖ ≤ 1 → ∃ y, ι (σ y) ∈ S ∧ ‖ι (σ ((x - y) / p))‖ ≤ 1 := fun x hx => by
    obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer ((Ad.norm_le_one h x).1 hx) 1
    refine ⟨algebraMap (𝓞 k) k (∑ i, (b.repr (r a) i).val • l i), ?_, ?_⟩
    · simp only [map_sum, map_nsmul]
      exact sum_mem fun i _ => nsmul_mem (Submodule.subset_span (mem_range_self i)) _
    rw [Ad.norm_le_one h, map_div₀]
    refine div_le_one_of_le₀ (val_le_p unr pw ?_) zero_le'
    rw [← sub_sub_sub_cancel_left _ _ (algebraMap (𝓞 k) k a), ← map_sub]
    refine Valuation.map_sub_lt _ ((w.valuation_lt_one_iff_mem _).2 ((ker _).1 ?_)) ha
    simp only [map_sub, map_sum, map_nsmul, hl]
    simp only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, b.sum_repr, sub_self]
  have iter : ∀ (n : ℕ) x, ‖ι (σ x)‖ ≤ 1 → ∃ y ∈ S, ‖ι (σ x) - y‖ ≤ ‖(p : ℂ_[p])‖ ^ n := fun n => by
    induction n with
    | zero => exact fun x hx => ⟨0, zero_mem _, by simpa⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, h1⟩ := step x hx
      obtain ⟨z, hz, h2⟩ := ih _ h1
      refine ⟨_, add_mem hy (nsmul_mem hz p), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))⟩
      rw [← norm_mul]; congr 1; simp; field_simp; ring
  refine closure_minimal (range_subset_iff.2 fun x => ?_) S.closed_of_finiteDimensional
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p (p := p))).mul_const
    ‖ι (σ x)‖).eventually_le_const (u := 1) (by simp)).exists
  refine (S.smul_mem_iff (s := (p : ℚ_[p]) ^ m) (by simp [hp.out.ne_zero])).1
    (S.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p (p := p))
  obtain ⟨y, hy, le⟩ := iter n (p ^ m * x) (by simpa using hm)
  exact ⟨y, hy, by simpa [dist_eq_norm, Algebra.smul_def] using le.trans_lt hn⟩

theorem padic_ext {A : Type} [NormedField A] (a b : ℚ_[p] →+* A) (ha : Continuous a) (hb : Continuous b) : a = b :=
  DFunLike.ext' ((Padic.denseRange_ratCast p).equalizer ha hb (funext fun _ => by simp))

theorem exists_lift {A K : Type} [CommRing A] [Field K] (a : A →+* ℂ_[p]) (e : K →+* ℂ_[p]) (h : ∀ x, a x ∈ range e) :
    ∃ j : A →+* K, ∀ x, e (j x) = a x :=
  ⟨e.rangeRestrictFieldEquiv.symm.toRingHom.comp (a.codRestrict e.fieldRange h), fun x =>
    congrArg Subtype.val (e.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, h x⟩)⟩

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {Y : CMTypeData k p} {f g : ℕ} (T : FlipDat Y B f)

theorem closedEmb (e : K →ₐ[ℚ_[p]] ℂ_[p]) : IsClosedEmbedding e :=
  LinearMap.isClosedEmbedding_of_injective (f := e.toLinearMap) (LinearMap.ker_eq_bot.2 e.injective)

theorem neZero (hg : g ≠ 0) : NeZero (p ^ g - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hg hp.out.one_lt)⟩

theorem ς_root (hg : g ≠ 0) {ζ : C₀} (h : ζ ^ (p ^ g - 1) = 1) : B.ς ζ = ζ ^ p := by
  have := neZero (p := p) hg
  have : NeZero ((p ^ g - 1 : ℕ) : B.k) := ⟨by simp [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos), hg]⟩
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot B.k (p ^ g - 1)
  have : IsPrimitiveRoot (B.j (WittVector.teichmuller p u)) _ :=
    hu.map_of_injective (f := B.j.toMonoidHom.comp (WittVector.teichmuller p)) fun a b e => by_contra fun n =>
      ((WittVector.isUnit_of_coeff_zero_ne_zero (WittVector.teichmuller p a - WittVector.teichmuller p b)
        (by rw [← WittVector.constantCoeff_apply, map_sub]; exact sub_ne_zero.2 n)).map B.j).ne_zero (by rw [map_sub]; exact sub_eq_zero.2 e)
  obtain ⟨i, -, rfl⟩ := this.eq_pow_of_pow_eq_one h
  rw [map_pow, B.ς_j, pow_right_comm, ← map_pow B.j _ p, ← map_pow _ u p]
  congr 2; ext n; rw [WittVector.coeff_frobenius_charP]
  cases n <;> simp [-map_pow, hp.out.ne_zero]

variable (K g) in
structure Cyc where
  pb : PowerBasis ℚ_[p] K
  root : IsPrimitiveRoot pb.gen (p ^ g - 1)
  e : ℕ → K →ₐ[ℚ_[p]] ℂ_[p]
  norm : ∀ x, ‖e 0 x‖ = ‖x‖
  gen : ∀ n, e n pb.gen = e 0 pb.gen ^ p ^ n
  succ : ∀ n x, T.c (e (n + 1) x) = B.ς (T.c (e n x))
  eq_iff : ∀ n m, e n = e m ↔ n ≡ m [MOD g]

theorem cyc_of (hg : g ≠ 0) (pb : PowerBasis ℚ_[p] K) (root : IsPrimitiveRoot pb.gen (p ^ g - 1)) (a : K →ₐ[ℚ_[p]] ℂ_[p])
    (ha : ∀ x, ‖a x‖ = ‖x‖) : Nonempty (Cyc K g T) := by
  have r := root.map_of_injective (f := a) a.injective
  have k : ∀ n (Q : ℚ_[p][X]), T.c (aeval (a pb.gen ^ p ^ (n + 1)) Q) = B.ς (T.c (aeval (a pb.gen ^ p ^ n) Q)) := fun n Q => by
    have c := (AddMonoidHomClass.isometry_of_norm _ T.norm_c).continuous.comp (continuous_algebraMap ℚ_[p] ℂ_[p])
    rw [← B.ς.coe_toRingHom, aeval_def, aeval_def, hom_eval₂, hom_eval₂, hom_eval₂, pow_succ, pow_mul, map_pow]
    exact congrArg₂ Q.eval₂ (padic_ext _ _ c ((AddMonoidHomClass.isometry_of_norm _ B.norm_ς).continuous.comp c))
      (ς_root hg (by rw [← map_pow, pow_right_comm, r.1]; simp)).symm
  have z : ∀ n, aeval (a pb.gen ^ p ^ n) (minpoly ℚ_[p] pb.gen) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact T.c.injective (by rw [k, ih]; simp)
  have e0 : pb.lift _ (z 0) = a := pb.algHom_ext (by simp)
  refine ⟨pb, root, fun n => pb.lift _ (z n), by rwa [e0], by simp, fun n x => ?_, fun n m => ?_⟩
  · obtain ⟨Q, rfl⟩ := pb.exists_eq_aeval' x
    rw [pb.lift_aeval, pb.lift_aeval, k]
  have md : ∀ n, pb.lift _ (z n) pb.gen = a pb.gen ^ p ^ (n % g) := fun n => by
    have : IsPeriodicPt (· ^ p) g (a pb.gen) := by
      rw [IsPeriodicPt, pow_iterate, IsFixedPt, ← pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero), r.1, one_mul]
    simpa using (this.iterate_mod_apply n).symm
  have lt : ∀ n, p ^ (n % g) < p ^ g - 1 := fun n => by
    have : p ^ (n % g) * 7 ≤ p ^ g := (Nat.mul_le_mul_left _ T.seven).trans (Nat.pow_le_pow_right hp.out.pos (Nat.mod_lt n (by omega)))
    have := pow_pos hp.out.pos (n % g); omega
  exact ⟨fun e => Nat.pow_right_injective hp.out.two_le (r.pow_inj (lt n) (lt m) (by rw [← md, ← md, e])),
    fun e : _ = _ => pb.algHom_ext (by rw [md, md, e])⟩

open IntermediateField in
theorem exists_cyc (hg : g ≠ 0) : ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E), Nonempty (Cyc E g T) := by
  have := neZero (p := p) hg
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ g - 1)
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) t
  have := adjoin.finiteDimensional i
  exact ⟨_, this, cyc_of (K := ℚ_[p]⟮t⟯) T hg (adjoin.powerBasis i) (IsPrimitiveRoot.coe_submonoidClass_iff.1 ht)
    ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp (val _)) fun x => PadicComplex.norm_extends p x.1⟩

theorem τ_eq_iff (u) (n m) : T.τ u n = T.τ u m ↔ n ≡ m [MOD f] := by
  cases u
  · rw [T.conj, T.conj]; exact star_inj.trans (T.eq_iff _ _)
  · exact T.eq_iff _ _

variable {T} (U : Cyc K g T)

theorem Cyc.inj : Injective fun i : Fin g => U.e i := fun i j e => Fin.ext (((U.eq_iff _ _).1 e).eq_of_lt_of_lt i.2 j.2)

theorem Cyc.of_deg (u) (b : Fin g → ℂ_[p]) (h : closure (range (Y.ι.comp (T.τ u 0))) ⊆ Submodule.span ℚ_[p] (range b))
    (h' : ∀ ζ, ζ ^ (p ^ g - 1) = 1 → ζ ∈ closure (range (Y.ι.comp (T.τ u 0)))) :
    Module.finrank ℚ_[p] K = g ∧ ∃ i : k →+* K, DenseRange i ∧ ∀ r x, U.e r (i x) = Y.ι (T.τ u r x) := by
  let A : Subalgebra ℚ_[p] ℂ_[p] := ⟨(Y.ι.comp (T.τ u 0)).rangeS.topologicalClosure, fun c =>
    (Padic.denseRange_ratCast p).induction_on c (isClosed_closure.preimage (continuous_algebraMap _ _))
      fun q => subset_closure ⟨q, by simp⟩⟩
  have le : range (U.e 0) ⊆ closure (range (Y.ι.comp (T.τ u 0))) := range_subset_iff.2 fun x =>
    Algebra.adjoin_singleton_le (S := A.comap (U.e 0)) (h' (U.e 0 U.pb.gen) (by rw [← map_pow, U.root.1, map_one]))
      (U.pb.adjoin_gen_eq_top.ge Algebra.mem_top)
  have := FiniteDimensional.span_of_finite ℚ_[p] (finite_range b)
  have l : LinearMap.range (U.e 0).toLinearMap ≤ Submodule.span ℚ_[p] (range b) := le.trans h
  have h1 := LinearMap.finrank_range_of_inj (f := (U.e 0).toLinearMap) (U.e 0).injective
  have h2 : Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (range b)) ≤ g := (finrank_range_le_card b).trans_eq (Fintype.card_fin g)
  have h3 : g ≤ Module.finrank ℚ_[p] K := by simpa using Fintype.card_le_of_injective _ U.inj
  have h4 := Submodule.finrank_mono l
  obtain ⟨i, hi⟩ := exists_lift (Y.ι.comp (T.τ u 0)) (U.e 0).toRingHom fun x =>
    (Submodule.eq_of_le_of_finrank_le l (by omega)).ge (h (subset_closure ⟨x, rfl⟩))
  refine ⟨by omega, i, (closedEmb (U.e 0)).isInducing.dense_iff.2 fun x => ?_, fun r x => ?_⟩
  · refine closure_mono (range_subset_iff.2 fun y => ?_) (le ⟨x, rfl⟩)
    exact ⟨_, ⟨y, rfl⟩, hi y⟩
  induction r with
  | zero => exact hi x
  | succ r ih => exact T.c.injective (by rw [U.succ, T.succ, ih])

theorem Cyc.completion (U : Cyc K f T) (u) :
    Module.finrank ℚ_[p] K = f ∧ ∃ i : k →+* K, DenseRange i ∧ ∀ r x, U.e r (i x) = Y.ι (T.τ u r x) := by
  obtain ⟨g, hg, b, h, h'⟩ := exists_deg Y.unr Y.ι (T.τ u 0)
  obtain rfl : g = f := by
    obtain ⟨E, _, ⟨V⟩⟩ := exists_cyc T hg
    obtain ⟨-, i, d, hi⟩ := V.of_deg u b h h'
    refine Nat.dvd_right_iff_eq.1 fun n => ?_
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd, ← V.eq_iff, ← τ_eq_iff T u]
    exact ⟨fun e => RingHom.ext fun x => Y.ι.injective (by rw [← hi, ← hi, e]), fun e =>
      DFunLike.ext' (d.equalizer (closedEmb _).continuous (closedEmb _).continuous (funext fun x => by simp only [Function.comp, hi, e]))⟩
  exact U.of_deg u b h h'

theorem Cyc.surj (U : Cyc K f T) : Surjective fun i : Fin f => U.e i :=
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨U.inj, by simp [(U.completion true).1]⟩).2

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
