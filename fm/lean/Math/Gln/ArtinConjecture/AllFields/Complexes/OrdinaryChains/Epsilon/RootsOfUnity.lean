import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.Norm
noncomputable section
open scoped Classical
open NumberField Function Topology IsDedekindDomain
namespace ArtinAllFields.Cx.EpsilonCharacter
open Lc ArtinSoluble.Z.K.Ad
variable {p m : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {v : Pl K}

theorem dvd_absNorm {n : ℕ} (hn : (n : 𝓞 K) ∉ v.asIdeal) {ζ : v.adicCompletion K} (h : IsPrimitiveRoot ζ n) : n ∣ Ideal.absNorm v.asIdeal - 1 := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have hζ : Valued.v ζ ≤ 1 := (pow_le_one_iff n0).1 (by rw [← map_pow, h.1, map_one])
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, Valued.v (algebraMap K _ a - ζ) < 1 := by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    obtain ⟨b, hb⟩ := approx_loc ζ (m := π) ((v.valuation K).ne_zero_iff.1 (by simp [hπ]))
    rw [Valuation.map_sub_swap, hπ] at hb
    have hb := hb.trans_lt (c := 1) (by decide)
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer (x := b) (by simpa only [sub_add_cancel, v_alg] using Valued.v.map_add_le hb.le hζ) 1
    rw [← v_alg, map_sub] at ha
    exact ⟨a, by simpa only [sub_add_sub_cancel] using Valued.v.map_add_lt (g := 1) ha hb⟩
  let _ := Ideal.Quotient.field v.asIdeal
  have : NeZero (n : 𝓞 K ⧸ v.asIdeal) := ⟨mt Ideal.Quotient.eq_zero_iff_mem.1 hn⟩
  have r : IsPrimitiveRoot (Ideal.Quotient.mk v.asIdeal a) n := by
    rw [← Polynomial.isRoot_cyclotomic_iff, Polynomial.IsRoot, Polynomial.cyclotomic.eval_apply, Ideal.Quotient.eq_zero_iff_mem,
      ← v.valuation_lt_one_iff_mem (K := K), ← v_alg]
    let O := (Valued.v (R := v.adicCompletion K)).integer
    let i : 𝓞 K →+* O := ((algebraMap K _).comp (algebraMap _ K)).codRestrict O fun a => (v_alg _).le.trans (v.valuation_le_one a)
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (i a) ⟨ζ, hζ⟩ (Polynomial.cyclotomic n O)
    rw [((IsPrimitiveRoot.of_map_of_injective (f := O.subtype) (ζ := ⟨ζ, hζ⟩) h Subtype.val_injective).isRoot_cyclotomic n0.bot_lt).eq_zero,
      sub_zero, Polynomial.cyclotomic.eval_apply] at hc
    exact (((congrArg (fun z : O => Valued.v z.1) hc).trans (Valued.v.map_mul _ _)).trans_le (mul_le_of_le_one_right' c.2)).trans_lt ha
  have := (Ideal.absNorm_ne_zero_iff _).1 (absNorm_ne v)
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have := r.2 _ (FiniteField.pow_card_sub_one_eq_one _ (r.ne_zero n0))
  rwa [← Nat.card_eq_fintype_card] at this

theorem exists_closure_norm (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (fin : T.Finite) (x : Af K)
    (h : ∀ v, ev v x = 1 ∨ Nonempty (L →ₐ[K] v.adicCompletion K)) :
    ∃ y ∈ closure (Set.range fun b : L => algebraMap K (Af K) (Algebra.norm K b)), ∀ v ∈ T, ev v x = ev v y := by
  obtain ⟨e⟩ : Nonempty (Module.Basis (L ≃ₐ[K] L) K L) := ⟨IsGalois.normalBasis K L⟩
  let F {A : Type} [CommRing A] (f : K →+* A) (y : (L ≃ₐ[K] L) → A) : A := (Matrix.of fun j k => ∑ i, y i * f (Algebra.leftMulMatrix e (e i) j k)).det
  have nat {A B : Type} [CommRing A] [CommRing B] (f : K →+* A) (g : A →+* B) (y) : g (F f y) = F (g.comp f) (g ∘ y) := by
    rw [RingHom.map_det]; exact congrArg _ (Matrix.ext (by simp))
  have rat {A : Type} [CommRing A] (f : K →+* A) (y : _ → K) : F f (f ∘ y) = f (Algebra.norm K (∑ i, y i • e i)) := by
    rw [Algebra.norm_eq_matrix_det e, RingHom.map_det]; exact congrArg Matrix.det (Matrix.ext (by simp [Matrix.sum_apply]))
  have cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (f : K →+* A) : Continuous (F f) :=
    (continuous_matrix fun j k => by simp only [Matrix.of_apply]; fun_prop).matrix_det
  have surj {A : Type} [Field A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Algebra K A] (d : DenseRange (algebraMap K A))
      (τ : L →ₐ[K] A) (x : A) : ∃ y, F (algebraMap K A) y = x := by
    let P := Matrix.of fun σ i : L ≃ₐ[K] L => τ (σ (e i))
    have : IsUnit P := Matrix.linearIndependent_rows_iff_isUnit.1 <|
      ((linearIndependent_toLinearMap K L A).comp (fun σ : L ≃ₐ[K] L => τ.comp σ.toAlgHom)
        fun _ _ h => AlgEquiv.ext fun x => τ.injective (AlgHom.congr_fun h x)).map' (e.constr A).symm.toLinearMap (LinearEquiv.ker _)
    have key (y) : F (algebraMap K A) y = ∏ σ, P.mulVec y σ :=
      (DenseRange.piMap fun _ => d).induction_on y (isClosed_eq (cont _) (by simp only [Matrix.mulVec, dotProduct]; fun_prop)) fun y =>
        (rat _ y).trans (by
          rw [← τ.commutes, Algebra.norm_eq_prod_automorphisms]; simp [Matrix.mulVec, dotProduct, P, Algebra.smul_def, mul_comm])
    exact (Matrix.mulVec_surjective_iff_isUnit.2 this (Pi.mulSingle 1 x)).imp fun y h => by simp [key, h]
  have (v : Pl K) : ∃ y, F (algebraMap K (v.adicCompletion K)) y = ev v x := (h v).elim
    (fun h => ⟨_, (rat _ (e.repr 1)).trans (by rw [e.sum_repr, map_one, map_one, h])⟩) fun ⟨τ⟩ => surj (v.denseRange_algebraMap K) τ _
  choose y hy using this
  obtain ⟨z, hz⟩ : ∃ z : _ → Af K, ∀ v ∈ T, ev v ∘ z = y v :=
    ⟨fun i => ⟨fun v => if v ∈ T then y v i else 0, fin.eventually_cofinite_notMem.mono fun v h => by simp [h]⟩, fun v h => funext fun i => if_pos h⟩
  refine ⟨F (algebraMap K _) z, map_mem_closure (cont _) (DenseRange.piMap (fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap) z) ?_, fun v h => ?_⟩
  · rintro _ ⟨y, rfl⟩; exact ⟨_, (rat _ y).symm⟩
  · rw [nat, hz v h, ← hy]; rfl

variable [hp : Fact p.Prime]

variable (p m) in
def near : Submonoid ℚ_[p] where
  carrier := {r | ∃ (n : ℤ) (u : ℤ_[p]ˣ), (p : ℤ_[p]) ^ m ∣ u - 1 ∧ r = u.val * (p : ℚ_[p]) ^ n}
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n, u, h, rfl⟩ ⟨n', u', h', rfl⟩
    exact ⟨n + n', u * u', by simpa using dvd_mul_sub_mul h h', by rw [zpow_add₀ (NeZero.ne _)]; push_cast; ring⟩

theorem inv_near {r : ℚ_[p]} (h : r ∈ near p m) : r⁻¹ ∈ near p m := by
  obtain ⟨n, u, h, rfl⟩ := h
  refine ⟨-n, u⁻¹, by simpa [mul_sub] using (dvd_sub_comm.1 h).mul_left u⁻¹.val, ?_⟩
  rw [mul_inv, zpow_neg]; exact congrArg (· * _) (map_units_inv PadicInt.Coe.ringHom u).symm

theorem near_of_dvd {z : ℤ_[p]} (h : (p : ℤ_[p]) ^ (m + 1) ∣ z - 1) : (z : ℚ_[p]) ∈ near p (m + 1) :=
  ⟨0, ((IsLocalRing.isUnit_or_isUnit_one_sub_self z).resolve_right fun u =>
    PadicInt.p_nonunit (isUnit_of_dvd_unit ((dvd_pow_self _ m.succ_ne_zero).trans (dvd_sub_comm.1 h)) u)).unit, h, by simp⟩

theorem absv_mem_near_of_isPrimitiveRoot (x : (Af K)ˣ) (h : ∀ v, ev v x.val = 1 ∨ ∃ ζ : v.adicCompletion K, IsPrimitiveRoot ζ (p ^ (m + 1))) :
    (ideleAbsoluteValue x : ℚ_[p]) ∈ near p (m + 1) := by
  rw [cast_absv_eq_finprod_absNorm_zpow]
  refine finprod_induction (· ∈ near p _) (one_mem _) (fun _ _ => mul_mem) fun v => ?_
  obtain h | ⟨ζ, h⟩ := h v
  · simp [val_eq, h]
  have : (Ideal.absNorm v.asIdeal : ℚ_[p]) ∈ near p (m + 1) := by
    by_cases hv : v ∈ wild p K
    · obtain ⟨k, e⟩ := absNorm_wild hv
      exact ⟨k, 1, by simp [e]⟩
    refine near_of_dvd (z := Ideal.absNorm v.asIdeal) ?_
    rw [← Nat.cast_pred (absNorm_ne v).bot_lt, ← Nat.cast_pow]
    exact Nat.cast_dvd_cast (dvd_absNorm (by rw [Nat.cast_pow]; exact mt (v.isPrime.mem_of_pow_mem _) hv) h)
  obtain ⟨n, e | e⟩ := (WithZero.log (val v x.val)).eq_nat_or_neg <;> simp [e, inv_near, pow_mem this]

theorem adelicPadicNorm_mem_near (odd : p ≠ 2) (x : (Af K)ˣ) (h : ∀ v, ev v x.val = 1 ∨ ∃ ζ : v.adicCompletion K, IsPrimitiveRoot ζ (p ^ (m + 1))) :
    nm p x.val ∈ near p (m + 1) := by
  obtain ⟨L, _, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L), NumberField L ∧ IsCyclotomicExtension {p ^ (m + 1)} K L :=
    ⟨CyclotomicField (p ^ (m + 1)) K, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := IsCyclotomicExtension.isGalois {p ^ (m + 1)} K L
  have := IsCyclotomicExtension.isSplittingField_X_pow_sub_one (p ^ (m + 1)) K L
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ (m + 1)) K L
  have := totallyComplex_of hζ ((hp.out.two_le.lt_of_ne' odd).trans_le (Nat.le_self_pow m.succ_ne_zero _))
  obtain ⟨y, hy, e⟩ := exists_closure_norm L (finite_wild p K) x.val fun v => (h v).imp_right fun ⟨ζ, h⟩ =>
    ⟨Polynomial.IsSplittingField.lift L (.X ^ p ^ (m + 1) - 1) (by simpa using Polynomial.X_pow_sub_one_splits h)⟩
  have y0 := (x.isUnit.map (nm p)).ne_zero
  rw [adelicPadicNorm_congr e] at y0 ⊢
  obtain ⟨_, ⟨h0, h1⟩, b, rfl⟩ := mem_closure_iff.1 hy {z | nm p z ≠ 0 ∧ ‖(nm p z / nm p y - 1) / p ^ (m + 1)‖ < 1}
    ((isOpen_ne_fun continuous_adelicPadicNorm continuous_const).and (isOpen_lt (by fun_prop) continuous_const)) (by simp [y0])
  simp only [adelicPadicNorm_algebraMap, Algebra.norm_norm] at h0 h1
  obtain ⟨b, rfl⟩ : IsUnit b := by simpa using h0
  have k := absv_mem_near_of_isPrimitiveRoot (p := p) (m := m) (princ b) fun w => .inr ⟨_, hζ.map_of_injective (algebraMap L _).injective⟩
  rw [absv_princ_eq_inv_abs_norm, abs_of_nonneg (norm_nonneg _), Rat.cast_inv] at k
  generalize ((Algebra.norm ℚ b.val : ℚ) : ℚ_[p]) = r at h0 h1 k
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], z = (r / nm p y - 1) / p ^ (m + 1) := ⟨⟨_, h1.le⟩, rfl⟩
  convert inv_near (mul_mem k (near_of_dvd (z := 1 + (p : ℤ_[p]) ^ (m + 1) * z) (by simp))) using 1
  push_cast
  rw [hz, mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _)), add_sub_cancel]; field_simp

theorem dvd_eps [IsTotallyComplex K] (odd : p ≠ 2) (h : ∀ v ∈ T, ∃ ζ : v.adicCompletion K, IsPrimitiveRoot ζ (p ^ m)) (x) :
    (p : ℤ_[p]) ^ m ∣ eps p T ℤ_[p] x - 1 := by
  obtain _ | m := m
  · simp
  have h (v : Pl K) := (em' (v ∈ T)).imp (fun k => (ev_part T v x).trans (if_neg k)) (h v)
  obtain ⟨n, u, d, e⟩ := mul_mem (adelicPadicNorm_mem_near odd _ h) (absv_mem_near_of_isPrimitiveRoot _ h)
  rw [← eps_eq] at e
  have k := congrArg norm e.symm
  rw [norm_mul, ← PadicInt.norm_def, ← PadicInt.norm_def, PadicInt.norm_units, PadicInt.norm_units, one_mul, norm_zpow,
    zpow_eq_one_iff_right₀ (_root_.norm_nonneg _) Padic.norm_p_lt_one.ne] at k
  rw [k, zpow_zero, mul_one] at e
  rwa [PadicInt.ext e]

theorem dvd_log {ζ : K} (h : IsPrimitiveRoot ζ p) (v : Pl K) : ((p - 1 : ℕ) : ℤ) ∣ WithZero.log (v.valuation K p) := by
  have h := h.toInteger_isPrimitiveRoot
  have le {a b : 𝓞 K} (ha : IsPrimitiveRoot a p) (hb : IsPrimitiveRoot b p) : v.valuation K (1 - b : 𝓞 K) ≤ v.valuation K (1 - a : 𝓞 K) := by
    obtain ⟨i, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.1
    exact v_dvd (one_sub_dvd_one_sub_pow a i)
  rw [← map_natCast (algebraMap (𝓞 K) K), ← Polynomial.eval_one_cyclotomic_prime (R := 𝓞 K) (p := p), Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h]
  simp only [Polynomial.eval_prod, map_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_pow_card fun a ha => have ha := isPrimitiveRoot_of_mem_primitiveRoots ha; (le h ha).antisymm (le ha h),
    h.card_primitiveRoots, Nat.totient_prime hp.out, WithZero.log_pow, nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem padicValRat_absv_eq_finsum (x : (Af K)ˣ) :
    padicValRat p (ideleAbsoluteValue x) = ∑ᶠ v : Pl K, WithZero.log (val v x.val) * padicValNat p (Ideal.absNorm v.asIdeal) := by
  obtain ⟨s, hs⟩ := (finite_log x).exists_finset_coe
  change padicValRat p (finprod _) = _
  rw [finprod_eq_prod_of_mulSupport_subset (s := s), finsum_eq_sum_of_support_subset (s := s)]
  · have ne (v : Pl K) (n : ℤ) : (Ideal.absNorm v.asIdeal : ℚ) ^ n ≠ 0 := zpow_ne_zero _ (mod_cast absNorm_ne v)
    clear hs
    induction s using Finset.induction with
    | empty => simp
    | insert v s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, padicValRat.mul (ne _ _) (Finset.prod_ne_zero_iff.2 fun _ _ => ne _ _), ih,
        ← Padic.valuation_ratCast, Rat.cast_zpow, Padic.valuation_zpow]
      simp
  all_goals rw [hs]; exact fun v => mt fun e => by simp only [] at e; simp [e]

theorem toNat_log (v : Pl K) : ((-WithZero.log (v.valuation K p)).toNat : ℤ) = -WithZero.log (v.valuation K p) :=
  Int.toNat_of_nonneg (neg_nonneg.2 ((WithZero.log_le_iff_le_exp (by simp [hp.out.ne_zero])).2 (valuation_nat_le v p)))

variable (odd : p ≠ 2) {θ : 𝓞 K} {n : ℕ} (hθ : θ ^ 2 = -n) (hn : p ∣ n + 1)

theorem nat_notMem (hv : v ∈ wild p K) {k : ℕ} (h : ¬ p ∣ k) : (k : 𝓞 K) ∉ v.asIdeal :=
  Ideal.IsPrime.notMem_of_isCoprime_of_mem (hp.out.coprime_iff_not_dvd.2 h).cast hv

include odd hθ hn

theorem other_side (hv : v ∈ wild p K) : -θ - 1 ∈ v.asIdeal ↔ θ - 1 ∉ v.asIdeal := by
  refine ⟨fun h h' => nat_notMem hv (mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 odd) ?_, (v.isPrime.mem_or_mem ?_).resolve_left⟩
  · convert neg_mem (add_mem h h') using 1; ring
  · convert Ideal.mem_of_dvd _ (Nat.cast_dvd_cast hn) hv using 1; push_cast; linear_combination -hθ

theorem sum_side [IsTotallyComplex K] (hT : ∀ v ∈ wild p K, v ∈ T ↔ θ - 1 ∈ v.asIdeal) :
    ∑ᶠ v ∈ T, (-WithZero.log (v.valuation K p)).toNat * padicValNat p (Ideal.absNorm v.asIdeal) = deg K := by
  obtain ⟨c, j, k, hc, hk, e⟩ : ∃ c j k : ℕ, c = 1 + p * j ∧ ¬ p ∣ k ∧ c ^ 2 + n = p * k := by
    obtain ⟨k, e⟩ := hn
    by_cases h : p ∣ k
    · refine ⟨_, 1, k + p + 2, rfl, ?_, by nlinarith⟩
      rwa [Nat.dvd_add_right (h.add dvd_rfl), Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two]
    · exact ⟨1, 0, k, rfl, h, by omega⟩
  have k0 : k ≠ 0 := by rintro rfl; simp at hk
  have sq : (θ : K) ^ 2 = -n := by simpa using congrArg (algebraMap _ K) hθ
  have mul : ((θ : K) - c) * (-θ - c) = p * k := by rw [← Nat.cast_mul, ← e]; push_cast; linear_combination -sq
  obtain ⟨a, ha⟩ : IsUnit ((θ : K) - c) := (left_ne_zero_of_mul (mul.trans_ne (by simp [k0, hp.out.ne_zero]))).isUnit
  have nrm : |Algebra.norm ℚ a.val| = ((p * k) ^ deg K : ℕ) := Rat.cast_injective (α := ℝ) (by
    rw [← InfinitePlace.prod_eq_abs_norm, Rat.cast_natCast, Nat.cast_pow]
    refine Finset.prod_eq_pow_card fun w _ => ?_
    rw [IsTotallyComplex.mult_eq, ← w.norm_embedding_eq, ha, Complex.sq_norm, ← e, map_sub, map_natCast]
    have := congrArg w.embedding sq
    rw [map_pow, map_neg, map_natCast] at this
    generalize w.embedding θ = z at this
    simp [Complex.ext_iff, pow_two, Complex.normSq_apply] at this ⊢
    have h0 : z.re = 0 := (mul_eq_zero.1 (show z.re * z.im = 0 by linarith [this.2])).elim id fun h => by
      rw [h] at this; nlinarith [this.1, n.cast_nonneg (α := ℝ)]
    rw [h0] at this ⊢; linarith [this.1])
  have key := padicValRat_absv_eq_finsum (p := p) (princ a)
  rw [absv_princ_eq_inv_abs_norm, nrm, padicValRat.inv, padicValRat.of_nat, padicValNat.pow, padicValNat.mul hp.out.ne_zero k0, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hk, add_zero, mul_one, neg_eq_iff_eq_neg, ← finsum_neg_distrib] at key
  refine Nat.cast_injective (((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).trans (.trans (finsum_congr fun v => ?_) key.symm))
  by_cases hv : v ∈ wild p K
  swap
  · simp [padicValNat.eq_zero_of_not_dvd (absNorm_tame hv)]
  have one {x : 𝓞 K} (h : x ∉ v.asIdeal) : v.valuation K x = 1 := (v.valuation_le_one x).eq_of_not_lt (mt (v.valuation_lt_one_iff_mem x).1 h)
  have one' {x : 𝓞 K} (h : x - 1 ∉ v.asIdeal) : v.valuation K ((x : K) - c) = 1 := one (x := x - c) fun k => h (by
    convert add_mem k (Ideal.mul_mem_right (j : 𝓞 K) _ hv) using 1; rw [hc]; push_cast; ring)
  rw [finsum_eq_if, show (princ a).val = algebraMap K _ a from rfl, val_alg, ha]
  split_ifs with h <;> rw [hT v hv] at h
  · have e := congrArg (v.valuation K) mul
    rw [map_mul, map_mul, valuation_tame (nat_notMem hv hk),
      show v.valuation K (-(θ : K) - c) = 1 from one' (x := -θ) fun k => (other_side odd hθ hn hv).1 k h, mul_one, mul_one] at e
    simp only [e, Nat.coe_castAddMonoidHom, Nat.cast_mul, toNat_log, neg_mul]
  · simp [one' h]

end ArtinAllFields.Cx.EpsilonCharacter
