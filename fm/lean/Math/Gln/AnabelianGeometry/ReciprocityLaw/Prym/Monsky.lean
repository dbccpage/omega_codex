import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Cyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Filter Polynomial

namespace Monsky
variable {p f : ℕ} [hp : Fact p.Prime] {x y : ℂ_[p]}

theorem isCompact_adjoin {A : Type} [NormedCommRing A] [Algebra ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    {a : A} {n : ℕ} [NeZero n] (h : a ^ n = 1) : IsCompact (Algebra.adjoin ℤ_[p] {a} : Set A) :=
  Submodule.isCompact_of_fg (IsIntegral.of_pow (NeZero.pos n) (h ▸ isIntegral_one)).fg_adjoin_singleton

theorem norm_natCast_lt_one_iff {n : ℕ} : ‖(n : ℂ_[p])‖ < 1 ↔ p ∣ n := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff]

theorem norm_sub_one_lt_of_isRoot {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ_[p]}
    {r : ℝ} (hA : ∀ i j, ‖(A - 1) i j‖ < r) (hx : A.charpoly.IsRoot x) : ‖x - 1‖ < r := by
  rw [IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hx
  obtain ⟨v, hv, hx⟩ := hx
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    fun j => (A - 1) i j * v j
  have h : ∑ j, (A - 1) i j * v j = (x - 1) * v i := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hx
    change (A - 1).mulVec v i = _
    simp [Matrix.sub_mulVec, ← hx, sub_mul]
  rw [h, norm_mul, norm_mul] at hj
  exact (le_of_mul_le_mul_right (hj.trans (mul_le_mul_of_nonneg_left (hi j) (norm_nonneg _)))
    ((norm_pos_iff.2 hk).trans_le (hi k))).trans_lt (hA i j)

theorem uniformContinuousConstSMul : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  ⟨fun c => by
    simpa only [algebraMap_smul] using
      uniformContinuous_const_smul (X := PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] c)⟩

variable [UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p)]

theorem norm_algebraMap_le (c : ℤ_[p]) : ‖algebraMap ℤ_[p] ℂ_[p] c‖ ≤ 1 :=
  (PadicComplex.norm_extends' p c).trans_le c.2

theorem norm_aeval_le (hx : ‖x‖ ≤ 1) (P : ℤ_[p][X]) : ‖aeval x P‖ ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP hQ)
  | monomial n c =>
    rw [aeval_monomial, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_algebraMap_le c)).trans
      (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_aeval_sub_le (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (P : ℤ_[p][X]) :
    ‖aeval x P - aeval y P‖ ≤ ‖x - y‖ := by
  induction P using Polynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP hQ)
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ n = P at h
    rw [show aeval x (P * X) - aeval y (P * X) = x * (aeval x P - aeval y P) + aeval y P * (x - y) by
      simp only [map_mul, aeval_X]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    exacts [(mul_le_of_le_one_left (norm_nonneg _) hx).trans h,
      mul_le_of_le_one_left (norm_nonneg _) (norm_aeval_le hy P)]

theorem norm_sub_one_lt {m : ℕ} (hx : x ^ p ^ m = 1) : ‖x - 1‖ < 1 := by
  have hm := pow_pos hp.out.pos m
  obtain ⟨P, hP⟩ := exists_add_pow_prime_pow_eq hp.out (X - 1 : ℤ_[p][X]) 1 m
  have h : (x - 1) ^ p ^ m = p * aeval x ((1 - X) * P) := by
    replace hP := congrArg (aeval x) hP
    simp only [map_add, map_pow, map_sub, map_mul, map_one, map_natCast, aeval_X, sub_add_cancel,
      one_pow] at hP ⊢
    linear_combination hx - hP
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hm.ne', ← norm_pow, h, norm_mul]
  exact (norm_natCast_lt_one_iff.2 dvd_rfl).trans_le' <| mul_le_of_le_one_right (norm_nonneg _)
    (norm_aeval_le (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hm, hx⟩).norm_eq_one.le _)

theorem norm_le_of_dvd_orderOf (hx : IsOfFinOrder x) {q : ℕ} (hq : q.Prime) (h : q ∣ orderOf x) :
    ‖(q : ℂ_[p])‖ ≤ ‖x - 1‖ := by
  obtain ⟨d, hd⟩ := exists_eq_mul_left_of_dvd h
  simpa [((IsPrimitiveRoot.orderOf x).pow hx.orderOf_pos hd).geom_sum_eq_zero hq.one_lt] using
    norm_aeval_sub_le hx.norm_eq_one.le norm_one.le (∑ i ∈ .range q, (X ^ d) ^ i)

theorem eq_of_dvd_orderOf (hx : IsOfFinOrder x) (h : ‖x - 1‖ < 1) {q : ℕ} (hq : q.Prime)
    (hqx : q ∣ orderOf x) : q = p :=
  (hq.dvd_iff_eq hp.out.ne_one).1 <|
    norm_natCast_lt_one_iff.1 ((norm_le_of_dvd_orderOf hx hq hqx).trans_lt h)

theorem exists_exponent [NeZero f] {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ f) :
    ∃ b, 1 < b ∧ ξ ^ b = ξ ∧
      ∀ j : ℕ, ∃ σ : ℂ_[p] →ₐ[ℤ_[p]] ℂ_[p], σ ξ = ξ ∧ ∀ x, x ^ p ^ j = 1 → σ x = x ^ b := by
  have euler {u : ℕ} (hu : u.Coprime f) : ξ ^ u ^ f.totient = ξ :=
    (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hu) hξ.1).trans (pow_one ξ)
  refine ⟨(1 + p * f) ^ f.totient, Nat.one_lt_pow (by simp [NeZero.ne f])
    (by simp [hp.out.pos, NeZero.pos f]), euler (by simp), fun j => ?_⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ j)
  have hirr : Irreducible (cyclotomic (p ^ j) ℚ_[p]) := by
    simpa using Cyclotomic.irreducible_padic hp.out.not_dvd_one (Subsingleton.orderOf_eq _) j
  have hζ' := hζ.pow_of_coprime (1 + p * f) (.pow_right _ (by simp))
  obtain ⟨s, hs : s ζ = _⟩ := (Normal.minpoly_eq_iff_mem_orbit _).1 <|
    (hζ'.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
      (hζ.minpoly_eq_cyclotomic_of_irreducible hirr)
  obtain ⟨t, ht, hts⟩ := Weights.Embedding.exists_continuous_extension s
  let σ : ℂ_[p] →ₐ[ℤ_[p]] ℂ_[p] := ⟨t, fun c => Weights.Embedding.map_algebraMap_of_continuous ht c⟩
  have iterate {x : ℂ_[p]} {u : ℕ} (h : σ x = x ^ u) (n : ℕ) : (σ ^ n) x = x ^ u ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgHom.mul_apply, h, map_pow, ih, pow_succ, pow_mul]
  obtain ⟨u, -, hu, huξ⟩ := hξ.isPrimitiveRoot_iff.1 (hξ.map_of_injective t.injective)
  refine ⟨σ ^ f.totient, (iterate huξ.symm _).trans (euler hu), fun x hx => iterate ?_ _⟩
  obtain ⟨i, -, rfl⟩ :=
    (hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective).eq_pow_of_pow_eq_one hx
  rw [map_pow, pow_right_comm, ← map_pow _ ζ, ← hs]
  exact congrArg (· ^ i) (hts ζ)

def iwasawaAlgebra (w : ℕ → ℂ_[p]) : Subalgebra ℤ_[p] (ℕ → ℂ_[p]) :=
  ⨅ M : ℕ, (Algebra.adjoin ℤ_[p] {fun m : Set.Iic M => w m}).comap
    (AlgHom.pi fun m => Pi.evalAlgHom _ _ m.1)

variable {w F : ℕ → ℂ_[p]}

theorem mem_iwasawaAlgebra :
    F ∈ iwasawaAlgebra w ↔ ∀ M, ∃ P : ℤ_[p][X], ∀ m ≤ M, aeval (w m) P = F m := by
  simp [iwasawaAlgebra, Algebra.mem_iInf, Algebra.adjoin_singleton_eq_range_aeval, funext_iff,
    aeval_pi_apply₂]

theorem inv_one_sub_mem (hf : ¬ p ∣ f) (hF : F ∈ iwasawaAlgebra w)
    (h : ∀ M, ∀ m ≤ M, ∑ i ∈ .range f, (F m ^ p ^ M) ^ i = 0) :
    ∃ F' ∈ iwasawaAlgebra w, ∀ m, F' m * (1 - F m) = 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], c * f = 1 := IsUnit.exists_left_inv <| by
    rwa [← not_not (a := IsUnit _), PadicInt.not_isUnit_iff, PadicInt.norm_natCast_lt_one_iff]
  have key (M : ℕ) : ∃ Q : ℤ_[p][X], ∀ m ≤ M, aeval (w m) Q * (1 - F m) = 1 := by
    obtain ⟨P, hP⟩ := mem_iwasawaAlgebra.1 hF M
    obtain ⟨Q, hQ⟩ : 1 - P ∣ ∑ i ∈ .range f, (1 - (P ^ p ^ M) ^ i) :=
      Finset.dvd_sum fun i _ => (one_sub_dvd_one_sub_pow _ _).trans (one_sub_dvd_one_sub_pow _ _)
    refine ⟨C c * Q, fun m hm => ?_⟩
    have : f = (1 - F m) * aeval (w m) Q := by
      simpa [hP m hm, h M m hm] using congrArg (aeval (w m)) hQ
    rw [map_mul, mul_right_comm, mul_assoc, ← this]
    simpa using congrArg (algebraMap ℤ_[p] ℂ_[p]) hc
  choose Q hQ using key
  exact ⟨fun m => (1 - F m)⁻¹,
    mem_iwasawaAlgebra.2 fun M => ⟨Q M, fun m hm => eq_inv_of_mul_eq_one_left (hQ M m hm)⟩,
    fun m => inv_mul_cancel₀ (right_ne_zero_of_mul_eq_one (hQ m m le_rfl))⟩

theorem continuousSMul : ContinuousSMul ℤ_[p] ℂ_[p] :=
  continuousSMul_of_algebraMap _ _ ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)

variable [NeZero f] (hw : ∀ m, IsPrimitiveRoot (w m) (f * p ^ m))
include hw

theorem isClosed_iwasawaAlgebra : IsClosed (iwasawaAlgebra w : Set (ℕ → ℂ_[p])) := by
  have := continuousSMul (p := p)
  rw [iwasawaAlgebra, Algebra.coe_iInf]
  refine isClosed_iInter fun M => ?_
  have h : (fun m : Set.Iic M => w m) ^ (f * p ^ M) = 1 := funext fun m =>
    ((hw m).pow_eq_one_iff_dvd _).2 (mul_dvd_mul_left _ (pow_dvd_pow _ m.2))
  rw [Subalgebra.coe_comap]
  exact (isCompact_adjoin h).isClosed.preimage (continuous_pi fun m => continuous_apply m.1)

omit [UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p)] in
theorem norm_root_le (m : ℕ) : ‖w m‖ ≤ 1 := ((hw m).isOfFinOrder (NeZero.ne _)).norm_eq_one.le

theorem norm_apply_sub_le (hF : F ∈ iwasawaAlgebra w) (m : ℕ) : ‖F m - F 0‖ ≤ ‖w m - w 0‖ := by
  obtain ⟨P, hP⟩ := mem_iwasawaAlgebra.1 hF m
  rw [← hP m le_rfl, ← hP 0 m.zero_le]
  exact norm_aeval_sub_le (norm_root_le hw m) (norm_root_le hw 0) P

theorem apply_zero_eq_zero (hnear : ∀ m, ‖w m - w 0‖ < 1) (hF : F ∈ iwasawaAlgebra w)
    (h : ∀ᶠ m in atTop, F m = 0) : F 0 = 0 := by
  have := continuousSMul (p := p)
  have : FaithfulSMul ℤ_[p] ℂ_[p] := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  obtain ⟨c, ⟨-, hc⟩, hmax⟩ := ((isCompact_adjoin (p := p) (hw 0).1).inter_right
    (IsUltrametricDist.isClosed_ball 0 1)).exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  have bound (n k : ℕ) (P : ℤ_[p][X]) (hP : ∀ m, k ≤ m → m < k + n → aeval (w m) P = 0) :
      ‖aeval (w 0) P‖ ≤ ‖c‖ ^ n := by
    induction n generalizing k P with
    | zero => exact norm_aeval_le (norm_root_le hw 0) P
    | succ n ih =>
      have hk : IsIntegral ℤ_[p] (w k) := .of_pow (NeZero.pos (f * p ^ k)) ((hw k).1 ▸ isIntegral_one)
      obtain ⟨Q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hk (hP k le_rfl (by omega))
      rw [map_mul, norm_mul, pow_succ']
      refine mul_le_mul (hmax ⟨aeval_mem_adjoin_singleton _ _, ?_⟩) (ih (k + 1) Q fun m hkm hm => ?_)
        (norm_nonneg _) (norm_nonneg _)
      · simpa using (norm_aeval_sub_le (norm_root_le hw k) (norm_root_le hw 0)
          (minpoly ℤ_[p] (w k))).trans_lt (hnear k)
      refine (mul_eq_zero.1 ((map_mul ..).symm.trans (hP m (by omega) (by omega)))).resolve_left
        fun e => (hw m).pow_ne_one_of_pos_of_lt (NeZero.ne (f * p ^ k))
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.out.one_lt hkm) (NeZero.pos f)) ?_
      obtain ⟨R, hR⟩ : minpoly ℤ_[p] (w k) ∣ X ^ (f * p ^ k) - 1 :=
        minpoly.isIntegrallyClosed_dvd hk (by simp [(hw k).1])
      simpa [e, sub_eq_zero] using congrArg (aeval (w m)) hR
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  refine norm_le_zero_iff.1 <| ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) (by simpa using hc)) fun n => ?_
  obtain ⟨P, hP⟩ := mem_iwasawaAlgebra.1 hF (k + n)
  exact hP 0 (Nat.zero_le _) ▸ bound n k P fun m hkm hm => (hP m hm.le).trans (hk m hkm)

def value (m : ℕ) : iwasawaAlgebra w →+* ℂ_[p] :=
  (Pi.evalRingHom (fun _ => ℂ_[p]) m).comp (iwasawaAlgebra w).val.toRingHom

theorem isOfFinOrder_of_isRoot (hnear : ∀ m, ‖w m - w 0‖ < 1)
    (hζ : ∀ m, ∃ ζ, ζ ^ p ^ m = 1 ∧ w m = w 0 * ζ) {Q : (iwasawaAlgebra w)[X]} (hQ : Q.Monic)
    (h : ∀ᶠ m in atTop, ∃ j : ℕ, ∀ y, (Q.map (value m)).IsRoot y → y ^ p ^ j = 1)
    (hx : (Q.map (value 0)).IsRoot x) (hx0 : x ≠ 0) : IsOfFinOrder x := by
  obtain ⟨j, hj⟩ := h.choice
  obtain ⟨b, hb, hwb, hσ⟩ := exists_exponent (hw 0)
  choose σ hσ0 hσ using fun m => hσ (m + j m)
  have hσw (m) : σ m (w m) = w m ^ b := by
    obtain ⟨ζ, hζ, e⟩ := hζ m
    rw [e, map_mul, hσ0, mul_pow, hwb, hσ m ζ (by rw [pow_add, pow_mul, hζ, one_pow])]
  let s : iwasawaAlgebra w →+* iwasawaAlgebra w :=
    (RingHom.pi fun m => (σ m).toRingHom.comp (value m)).codRestrict _ fun F =>
      mem_iwasawaAlgebra.2 fun M => (mem_iwasawaAlgebra.1 F.2 M).elim fun P hP =>
        ⟨expand _ b P, fun m hm => by rw [expand_aeval, ← hσw, aeval_algHom_apply, hP m hm]; rfl⟩
  have hs : (value 0).comp s = value 0 := RingHom.ext fun F => by
    obtain ⟨P, hP⟩ := mem_iwasawaAlgebra.1 F.2 0
    change σ 0 (F.1 0) = F.1 0
    rw [← hP 0 le_rfl, ← aeval_algHom_apply, hσ0]
  have hdvd (m) : (expand _ b (Q.map s) %ₘ Q).map (value m) = 0 ↔
      Q.map (value m) ∣ expand _ b (Q.map ((value m).comp s)) := by
    rw [map_modByMonic _ hQ, modByMonic_eq_zero_iff_dvd (hQ.map _), map_expand, Polynomial.map_map]
  have hrem : ∀ᶠ m in atTop, (expand _ b (Q.map s) %ₘ Q).map (value m) = 0 := hj.mono fun m hm => by
    rw [hdvd, show (value m).comp s = (σ m).toRingHom.comp (value m) from rfl, ← Polynomial.map_map,
      (IsAlgClosed.splits (Q.map (value m))).eq_prod_roots_of_monic (hQ.map _),
      Polynomial.map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun y hy => dvd_iff_isRoot.2 ?_
    simp [hσ m y (by rw [pow_add, pow_mul', hm y (isRoot_of_mem_roots hy), one_pow])]
  have horigin := (hdvd 0).1 <| Polynomial.ext fun n => (coeff_map _ n).trans <|
    apply_zero_eq_zero hw hnear (Subtype.prop _) <| hrem.mono fun m hm =>
      (coeff_map _ n).symm.trans (Polynomial.ext_iff.1 hm n)
  have hroot (n : ℕ) : (Q.map (value 0)).IsRoot (x ^ b ^ n) := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa only [hs, IsRoot, expand_eval, pow_succ, pow_mul] using ih.dvd horigin
  obtain ⟨m, n, hmn, e⟩ :=
    (finite_setOfPred_isRoot (hQ.map (value 0)).ne_zero).exists_lt_map_eq_of_forall_mem hroot
  have hlt := Nat.pow_lt_pow_right hb hmn
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.sub_pos_of_lt hlt, by simp [pow_sub₀ _ hx0 hlt.le, e, hx0]⟩

theorem isNilpotent_sub_one (hζ : ∀ m, ∃ ζ, ζ ^ p ^ m = 1 ∧ w m = w 0 * ζ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {A : ℕ → Matrix ι ι ℂ_[p]} (hA : ∀ i j, (fun m => A m i j) ∈ iwasawaAlgebra w)
    (hfin : ∀ᶠ m in atTop, IsOfFinOrder (A m)) (h : ∀ i j, ‖(A 0 - 1) i j‖ < ‖(p : ℂ_[p])‖) :
    IsNilpotent (A 0 - 1) := by
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := norm_natCast_lt_one_iff.2 dvd_rfl
  have hnear (m) : ‖w m - w 0‖ < 1 := by
    obtain ⟨ζ, hζ, e⟩ := hζ m
    rw [e, ← mul_sub_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_root_le hw 0)).trans_lt (norm_sub_one_lt hζ)
  let B : Matrix ι ι (iwasawaAlgebra w) := .of fun i j => ⟨_, hA i j⟩
  have hB (m) : B.charpoly.map (value m) = (A m).charpoly := (B.charpoly_map (value m)).symm
  have hroots : ∀ᶠ m in atTop, ∃ j : ℕ, ∀ y, (B.charpoly.map (value m)).IsRoot y → y ^ p ^ j = 1 := by
    refine hfin.mono fun m hm => ⟨orderOf (A m), fun y hy => ?_⟩
    rw [hB] at hy
    have hpow : y ^ orderOf (A m) = 1 := by
      have := spectrum.pow_mem_pow _ (orderOf (A m)) (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hy)
      rw [pow_orderOf_eq_one, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_one] at this
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := Fintype.card ι) (by simpa using this))
    have hyfin := isOfFinOrder_iff_pow_eq_one.2 ⟨_, hm.orderOf_pos, hpow⟩
    have hy1 : ‖y - 1‖ < 1 := norm_sub_one_lt_of_isRoot (fun i j => by
      rw [← sub_add_sub_cancel (A m) (A 0)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt ((norm_apply_sub_le hw (hA i j) m).trans_lt (hnear m)) ((h i j).trans hp1))) hy
    obtain ⟨k, hk⟩ : ∃ k, orderOf y = p ^ k :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hyfin.orderOf_pos.ne' (eq_of_dvd_orderOf hyfin hy1)⟩
    rw [← orderOf_dvd_iff_pow_eq_one, hk]
    exact pow_dvd_pow _ ((Nat.lt_pow_self hp.out.one_lt).le.trans
      (hk ▸ orderOf_le_of_pow_eq_one hm.orderOf_pos hpow))
  have hone (x) (hx : x ∈ (A 0).charpoly.roots) : x = 1 := by
    replace hx := isRoot_of_mem_roots hx
    have hxp := norm_sub_one_lt_of_isRoot h hx
    have hxfin := isOfFinOrder_of_isRoot hw hnear hζ B.charpoly_monic hroots (hB 0 ▸ hx)
      fun e => by simpa [e] using hxp.trans hp1
    refine orderOf_eq_one_iff.1 (Nat.eq_one_iff_not_exists_prime_dvd.2 fun q hq hqx => ?_)
    obtain rfl := eq_of_dvd_orderOf hxfin (hxp.trans hp1) hq hqx
    exact hxp.not_ge (norm_le_of_dvd_orderOf hxfin hq hqx)
  have hzero := (A 0).aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (A 0).charpoly_monic,
    Multiset.eq_replicate_of_mem hone] at hzero
  exact ⟨(A 0).charpoly.roots.card, by simpa using hzero⟩

end Monsky

open Monsky in
theorem exists_iwasawaAlgebra {p f : ℕ} [Fact p.Prime] (hf : ¬ p ∣ f) {ζ : ℕ → ℂ_[p]}
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) :
    ∃ Λ : Subring (ℕ → ℂ_[p]), IsClosed (Λ : Set (ℕ → ℂ_[p])) ∧
      (∀ (ξ : ℂ_[p]) (a : ℤ_[p]), ξ ^ f = 1 → (fun m => ξ * ζ m ^ a.appr m) ∈ Λ ∧
        (ξ ≠ 1 → ∃ F ∈ Λ, ∀ m, F m * (1 - ξ * ζ m ^ a.appr m) = 1)) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : ℕ → Matrix ι ι ℂ_[p]),
        (∀ i j, (fun m => A m i j) ∈ Λ) → (∀ᶠ m in atTop, IsOfFinOrder (A m)) →
        (∀ i j, ‖(A 0 - 1) i j‖ < ‖(p : ℂ_[p])‖) → IsNilpotent (A 0 - 1) := by
  have hp : p.Prime := Fact.out
  have := uniformContinuousConstSMul (p := p)
  have : NeZero f := ⟨fun e => hf (e ▸ dvd_zero p)⟩
  have hcop (m : ℕ) : f.Coprime (p ^ m) := hp.coprime_pow_of_not_dvd hf
  have hpow {m M : ℕ} (h : m ≤ M) : ζ m ^ p ^ M = 1 :=
    ((hζ m).pow_eq_one_iff_dvd _).2 (pow_dvd_pow _ h)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] f
  have hw (m) : IsPrimitiveRoot (ω * ζ m) (f * p ^ m) := by
    have := hcop m
    rw [hω.eq_orderOf, (hζ m).eq_orderOf] at this ⊢
    exact IsPrimitiveRoot.iff_orderOf.2 ((Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime this)
  have hζ0 : ζ 0 = 1 := by simpa using hζ 0
  refine ⟨(iwasawaAlgebra fun m => ω * ζ m).toSubring, ?_⟩
  simp only [Subalgebra.mem_toSubring, Subalgebra.coe_toSubring]
  refine ⟨isClosed_iwasawaAlgebra hw, fun ξ a hξ => ?_,
    fun ι _ _ A => isNilpotent_sub_one hw fun m => ⟨ζ m, (hζ m).1, by rw [hζ0, mul_one]⟩⟩
  have hmem : (fun m => ξ * ζ m ^ a.appr m) ∈ iwasawaAlgebra fun m => ω * ζ m := by
    refine mem_iwasawaAlgebra.2 fun M => ?_
    obtain ⟨i, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hξ
    obtain ⟨n, hi, ha⟩ := Nat.chineseRemainder (hcop M) i (a.appr M)
    refine ⟨X ^ n, fun m hm => ?_⟩
    rw [aeval_X_pow, mul_pow, pow_eq_pow_of_modEq hi hω.1, pow_eq_pow_of_modEq ha (hpow hm),
      pow_eq_pow_of_modEq ((Nat.modEq_iff_dvd' (a.appr_mono hm)).2 (a.dvd_appr_sub_appr _ _ hm))
        (hζ m).1]
  refine ⟨hmem, fun hne => inv_one_sub_mem (F := fun m => ξ * ζ m ^ a.appr m) hf hmem
    fun M m hm => ?_⟩
  rw [mul_pow, pow_right_comm, hpow hm, one_pow, mul_one,
    geom_sum_eq fun e => hne ((pow_eq_one_iff_of_coprime (hcop M)).1 ⟨hξ, e⟩), pow_right_comm, hξ]
  simp

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
