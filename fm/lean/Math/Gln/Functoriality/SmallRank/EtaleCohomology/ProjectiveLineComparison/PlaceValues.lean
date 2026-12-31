import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Places
section
noncomputable section
namespace UniformisedCohomology
variable {K : Type} [Field K] [Algebra ℂ K]

theorem PlaceValueArithmetic.val_one (t : Pl K) : t.val 1 = ((1 : ℂ) : OnePoint ℂ) := by
  have := t.2.alg 1; rwa [map_one] at this

theorem place_val_pow₂ (t : Pl K) (a : K) (x : ℂ) (h : t.val a = x) (m : ℕ) : t.val (a ^ m) = ((x ^ m : ℂ) : OnePoint ℂ) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact PlaceValueArithmetic.val_one t
  | succ m ih => rw [pow_succ, pow_succ]; exact t.2.mul _ _ _ _ ih h

theorem place_val_sub_const (t : Pl K) (a : K) (c : ℂ) :
    t.val (a - algebraMap ℂ K c) = (t.val a).elim OnePoint.infty (fun x => ((x - c : ℂ) : OnePoint ℂ)) := by
  have hc : t.val (algebraMap ℂ K (-c)) = ((-c : ℂ) : OnePoint ℂ) := t.2.alg _
  have hc' : t.val (algebraMap ℂ K c) = ((c : ℂ) : OnePoint ℂ) := t.2.alg _
  rcases h : t.val a with _ | x
  ·
    show t.val (a - algebraMap ℂ K c) = OnePoint.infty
    by_contra hne
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have := t.2.add _ _ y c hy.symm hc'
    rw [sub_add_cancel] at this
    exact OnePoint.coe_ne_infty (y + c) (this.symm.trans h)
  · show t.val (a - algebraMap ℂ K c) = ((x - c : ℂ) : OnePoint ℂ)
    rw [sub_eq_add_neg, ← map_neg, sub_eq_add_neg]
    exact t.2.add _ _ x (-c) h hc

def mobiusInversion (z₀ : ℂ) (w : OnePoint ℂ) : OnePoint ℂ := sphereInv (w.elim OnePoint.infty fun x => ((x - z₀ : ℂ) : OnePoint ℂ))

theorem sphereInv_sphereInv (w : OnePoint ℂ) : sphereInv (sphereInv w) = w := by
  rcases w with _ | x
  · show (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = OnePoint.infty
    rw [if_pos rfl]
  · by_cases hx : x = 0
    · subst hx
      show sphereInv (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = _
      rw [if_pos rfl]; rfl
    · show sphereInv (if x = 0 then OnePoint.infty else ((x⁻¹ : ℂ) : OnePoint ℂ)) = _
      rw [if_neg hx]
      show (if x⁻¹ = 0 then OnePoint.infty else ((x⁻¹⁻¹ : ℂ) : OnePoint ℂ)) = _
      rw [if_neg (inv_ne_zero hx), inv_inv]; rfl

theorem mobius_injective (z₀ : ℂ) : Function.Injective (mobiusInversion z₀) := by
  intro v w h
  have h' := congrArg sphereInv h
  simp only [mobiusInversion, sphereInv_sphereInv] at h'
  rcases v with _ | x <;> rcases w with _ | y
  · rfl
  · exact absurd h'.symm (OnePoint.coe_ne_infty _)
  · exact absurd h' (OnePoint.coe_ne_infty _)
  · have := OnePoint.coe_injective h'
    rw [sub_left_inj] at this; rw [this]

theorem place_val_inv_sub_eq_mobius (t : Pl K) (a : K) (z₀ : ℂ) (ha : a - algebraMap ℂ K z₀ ≠ 0) :
    t.val (a - algebraMap ℂ K z₀)⁻¹ = mobiusInversion z₀ (t.val a) := by
  rw [mobiusInversion, ← place_val_sub_const]; exact t.2.inv _ ha
end UniformisedCohomology
end
end
section
open Polynomial
noncomputable section
namespace UniformisedCohomology
namespace PlaceValuationResidue

def fv (z : OnePoint ℂ) : ℂ := z.elim 0 id

theorem finiteValue_coe (x : ℂ) : fv (x : OnePoint ℂ) = x := rfl

theorem coe_fv_of_ne_infty {z : OnePoint ℂ} (h : z ≠ OnePoint.infty) : ((fv z : ℂ) : OnePoint ℂ) = z := by
  obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

section place
variable {K : Type} [Field K] [Algebra ℂ K] {v : K → OnePoint ℂ}

theorem val_one (hv : IsPlace₂ K v) : v 1 = ((1 : ℂ) : OnePoint ℂ) := by
  simpa using hv.alg 1

theorem val_zero (hv : IsPlace₂ K v) : v 0 = ((0 : ℂ) : OnePoint ℂ) := by
  simpa using hv.alg 0

theorem val_add (hv : IsPlace₂ K v) {a b : K} (ha : v a ≠ OnePoint.infty) (hb : v b ≠ OnePoint.infty) :
    v (a + b) = ((fv (v a) + fv (v b) : ℂ) : OnePoint ℂ) :=
  hv.add a b _ _ (coe_fv_of_ne_infty ha).symm (coe_fv_of_ne_infty hb).symm

theorem val_mul (hv : IsPlace₂ K v) {a b : K} (ha : v a ≠ OnePoint.infty) (hb : v b ≠ OnePoint.infty) :
    v (a * b) = ((fv (v a) * fv (v b) : ℂ) : OnePoint ℂ) :=
  hv.mul a b _ _ (coe_fv_of_ne_infty ha).symm (coe_fv_of_ne_infty hb).symm

def ring (hv : IsPlace₂ K v) : ValuationSubring K where
  carrier := {a | v a ≠ OnePoint.infty}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≠ OnePoint.infty
    rw [val_mul hv ha hb]; exact OnePoint.coe_ne_infty _
  one_mem' := by
    show v 1 ≠ OnePoint.infty
    rw [val_one hv]; exact OnePoint.coe_ne_infty _
  add_mem' {a b} ha hb := by
    show v (a + b) ≠ OnePoint.infty
    rw [val_add hv ha hb]; exact OnePoint.coe_ne_infty _
  zero_mem' := by
    show v 0 ≠ OnePoint.infty
    rw [val_zero hv]; exact OnePoint.coe_ne_infty _
  neg_mem' {a} ha := by
    show v (-a) ≠ OnePoint.infty
    have h1 : v (algebraMap ℂ K (-1)) ≠ OnePoint.infty := by
      rw [hv.alg]; exact OnePoint.coe_ne_infty _
    have h2 : -a = algebraMap ℂ K (-1) * a := by simp
    rw [h2, val_mul hv h1 ha]; exact OnePoint.coe_ne_infty _
  mem_or_inv_mem' a := by
    by_cases h0 : a = 0
    · left; subst h0
      show v 0 ≠ OnePoint.infty
      rw [val_zero hv]; exact OnePoint.coe_ne_infty _
    by_cases h : v a = OnePoint.infty
    · right
      show v a⁻¹ ≠ OnePoint.infty
      rw [hv.inv a h0, h]; exact OnePoint.coe_ne_infty _
    · left; exact h

theorem mem_ring (hv : IsPlace₂ K v) (a : K) : a ∈ ring hv ↔ v a ≠ OnePoint.infty := Iff.rfl

def resid (hv : IsPlace₂ K v) : ring hv →+* ℂ where
  toFun x := fv (v x)
  map_one' := by
    show fv (v 1) = 1
    rw [val_one hv]; rfl
  map_mul' x y := by
    show fv (v (x * y : K)) = _
    rw [val_mul hv x.2 y.2]; rfl
  map_zero' := by
    show fv (v 0) = 0
    rw [val_zero hv]; rfl
  map_add' x y := by
    show fv (v (x + y : K)) = _
    rw [val_add hv x.2 y.2]; rfl

theorem coe_resid (hv : IsPlace₂ K v) (x : ring hv) : ((resid hv x : ℂ) : OnePoint ℂ) = v x := coe_fv_of_ne_infty x.2

def cst (hv : IsPlace₂ K v) : ℂ →+* ring hv :=
  (algebraMap ℂ K).codRestrict (ring hv).toSubring fun c => by
    show v (algebraMap ℂ K c) ≠ OnePoint.infty
    rw [hv.alg]; exact OnePoint.coe_ne_infty _

theorem coe_cst (hv : IsPlace₂ K v) (c : ℂ) : (cst hv c : K) = algebraMap ℂ K c := rfl

theorem resid_cst (hv : IsPlace₂ K v) (c : ℂ) : resid hv (cst hv c) = c := by
  show fv (v (algebraMap ℂ K c)) = c
  rw [hv.alg]; rfl

theorem inv_mem_of_resid (hv : IsPlace₂ K v) (x : ring hv) (h : resid hv x ≠ 0) : (x : K)⁻¹ ∈ ring hv := by
  have h0 : (x : K) ≠ 0 := by
    intro e
    apply h
    have : x = 0 := Subtype.ext e
    rw [this, map_zero]
  show v (x : K)⁻¹ ≠ OnePoint.infty
  rw [hv.inv _ h0, ← coe_resid hv x]
  rw [PlaceTopology.sphereInv_coe_of_ne_zero h]
  exact OnePoint.coe_ne_infty _

end place
end PlaceValuationResidue
end UniformisedCohomology
end
end
section
open Polynomial
noncomputable section
namespace UniformisedCohomology
namespace PlaceExtension
open PlaceValuationResidue

section ofval
open scoped Classical
variable {K : Type} [Field K]

def ofVal (A : ValuationSubring K) (ρ : A →+* ℂ) (a : K) : OnePoint ℂ :=
  if h : a ∈ A then ((ρ ⟨a, h⟩ : ℂ) : OnePoint ℂ) else OnePoint.infty

variable (A : ValuationSubring K) (ρ : A →+* ℂ)

theorem ofVal_mem {a : K} (h : a ∈ A) : ofVal A ρ a = ((ρ ⟨a, h⟩ : ℂ) : OnePoint ℂ) := dif_pos h

theorem ofVal_not_mem {a : K} (h : a ∉ A) : ofVal A ρ a = OnePoint.infty := dif_neg h

theorem ofVal_eq_coe {a : K} {x : ℂ} (h : ofVal A ρ a = (x : OnePoint ℂ)) : ∃ m : a ∈ A, ρ ⟨a, m⟩ = x := by
  by_cases m : a ∈ A
  · rw [ofVal_mem A ρ m] at h
    exact ⟨m, OnePoint.coe_injective h⟩
  · rw [ofVal_not_mem A ρ m] at h
    exact absurd h.symm (OnePoint.coe_ne_infty x)

theorem isPlace_ofVal [Algebra ℂ K] (hA : ∀ c : ℂ, algebraMap ℂ K c ∈ A) (hc : ∀ c : ℂ, ρ ⟨_, hA c⟩ = c)
    (hu : ∀ x : A, ρ x ≠ 0 → (x : K)⁻¹ ∈ A) : IsPlace₂ K (ofVal A ρ) where
  alg c := by rw [ofVal_mem A ρ (hA c), hc]
  add a b x y ha hb := by
    obtain ⟨ma, rfl⟩ := ofVal_eq_coe A ρ ha
    obtain ⟨mb, rfl⟩ := ofVal_eq_coe A ρ hb
    rw [ofVal_mem A ρ (add_mem ma mb), ← map_add]
    rfl
  mul a b x y ha hb := by
    obtain ⟨ma, rfl⟩ := ofVal_eq_coe A ρ ha
    obtain ⟨mb, rfl⟩ := ofVal_eq_coe A ρ hb
    rw [ofVal_mem A ρ (mul_mem ma mb), ← map_mul]
    rfl
  inv a h0 := by
    by_cases ma : a ∈ A
    · rw [ofVal_mem A ρ ma]
      by_cases hz : ρ ⟨a, ma⟩ = 0
      · rw [hz, PlaceTopology.sphereInv_coe_zero]
        by_cases mi : a⁻¹ ∈ A
        · exfalso
          have e : (⟨a, ma⟩ : A) * ⟨a⁻¹, mi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
          have e2 := congrArg ρ e
          rw [map_mul, hz, zero_mul, map_one] at e2
          exact zero_ne_one e2
        · exact ofVal_not_mem A ρ mi
      · have mi : a⁻¹ ∈ A := hu ⟨a, ma⟩ hz
        rw [PlaceTopology.sphereInv_coe_of_ne_zero hz, ofVal_mem A ρ mi]
        have e : (⟨a, ma⟩ : A) * ⟨a⁻¹, mi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
        have e2 := congrArg ρ e
        rw [map_mul, map_one] at e2
        rw [eq_inv_of_mul_eq_one_right e2]
    · have mi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left ma
      rw [ofVal_not_mem A ρ ma, ofVal_mem A ρ mi, PlaceTopology.sphereInv_infty]
      by_cases hz : ρ ⟨a⁻¹, mi⟩ = 0
      · rw [hz]
      · exact absurd (by simpa using hu ⟨a⁻¹, mi⟩ hz) ma

end ofval

section scale
variable {K : Type} [Field K]

theorem exists_scaled (O : ValuationSubring K) (p : K[X]) (hp : p ≠ 0) :
    ∃ (P : O[X]) (c : K) (j : ℕ), P.coeff j = 1 ∧ P.map O.subtype = C c * p := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => O.valuation (p.coeff i))
    (Polynomial.support_nonempty.2 hp)
  have hj0 : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hv0 : O.valuation (p.coeff j) ≠ 0 := (Valuation.ne_zero_iff _).2 hj0
  have hl : C (p.coeff j)⁻¹ * p ∈ Polynomial.lifts O.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_C_mul]
    by_cases hn : n ∈ p.support
    · have hm : (p.coeff j)⁻¹ * p.coeff n ∈ O := by
        rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
        exact inv_mul_le_one₀ (zero_lt_iff.2 hv0) |>.2 (hmax n hn)
      exact ⟨⟨_, hm⟩, rfl⟩
    · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]
      exact ⟨0, rfl⟩
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.1 hl
  refine ⟨P, _, j, ?_, hP⟩
  apply Subtype.ext
  have h1 := congrArg (fun q => q.coeff j) hP
  simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h1
  rw [inv_mul_cancel₀ hj0] at h1
  exact h1

end scale

section ext
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

theorem exists_ext [Algebra.IsAlgebraic K K'] (O : ValuationSubring K) (ρ : O →+* ℂ) (cO : ℂ →+* O)
    (hc : ∀ c, ρ (cO c) = c) :
    ∃ (A : ValuationSubring K') (h : ∀ x : O, algebraMap K K' x ∈ A) (ρ' : A →+* ℂ),
      (∀ x : O, ρ' ⟨_, h x⟩ = ρ x) ∧ ∀ y : A, ρ' y ≠ 0 → (y : K')⁻¹ ∈ A := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap K K').comp O.subtype)
  let fA : O →+* A := ((algebraMap K K').comp O.subtype).codRestrict A.toSubring h
  have hloc : IsLocalHom fA := hl
  let res : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  let g : ℂ →+* IsLocalRing.ResidueField A := res.comp (fA.comp cO)
  have hz : ∀ y : O, ρ y = 0 → res (fA y) = 0 := by
    intro y hy
    refine (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 fun hunit => ?_)
    have h1 : IsUnit y := isUnit_of_map_unit fA y hunit
    exact (h1.map ρ).ne_zero hy
  have hkey : ∀ x : O, res (fA x) = g (ρ x) := by
    intro x
    have h1 := hz (x - cO (ρ x)) (by rw [map_sub, hc, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact h1
  have hcomp : g.comp ρ = res.comp fA := RingHom.ext fun x => (hkey x).symm
  have hint : ∀ r : IsLocalRing.ResidueField A, ∃ q : ℂ[X], q ≠ 0 ∧ q.eval₂ g r = 0 := by
    intro r
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨p, hp, hpb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (b : K')
    obtain ⟨P, c, j, hj, hP⟩ := exists_scaled O p hp
    have h0 : P.eval₂ fA b = 0 := by
      apply Subtype.ext
      show A.subtype (P.eval₂ fA b) = 0
      rw [Polynomial.hom_eval₂]
      have e : A.subtype.comp fA = (algebraMap K K').comp O.subtype := rfl
      have e2 : A.subtype b = (b : K') := rfl
      rw [e, e2, ← Polynomial.eval₂_map, hP, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have e3 : p.eval₂ (algebraMap K K') (b : K') = 0 := hpb
      rw [e3, mul_zero]
    refine ⟨P.map ρ, fun hq => ?_, ?_⟩
    · have h1 := congrArg (fun q => q.coeff j) hq
      simp [Polynomial.coeff_map, hj] at h1
    · rw [Polynomial.eval₂_map, hcomp]
      have := Polynomial.hom_eval₂ P fA res b
      rw [h0, map_zero] at this
      exact this.symm
  let _ : Algebra ℂ (IsLocalRing.ResidueField A) := g.toAlgebra
  have : Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A) := by
    refine ⟨fun r => IsAlgebraic.isIntegral ?_⟩
    obtain ⟨q, hq, hqr⟩ := hint r
    exact ⟨q, hq, hqr⟩
  have hbij : Function.Bijective g := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)
  let E := RingEquiv.ofBijective g hbij
  let ρ' : A →+* ℂ := (E.symm : _ →+* ℂ).comp res
  have hE : ∀ y : A, g (ρ' y) = res y := fun y => E.apply_symm_apply (res y)
  refine ⟨A, h, ρ', fun x => hbij.1 ?_, fun y hy => ?_⟩
  · exact (hE _).trans (hkey x)
  · have h1 : res y ≠ 0 := fun e => hy (hbij.1 (by rw [hE, e, map_zero]))
    have h2 : IsUnit y := by
      by_contra hn
      exact h1 ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
    obtain ⟨u, rfl⟩ := h2
    have h3 : ((u : A) : K') * (((u⁻¹ : Aˣ) : A) : K') = 1 := by
      have := congrArg (Subtype.val) u.mul_inv
      exact this
    rw [inv_eq_of_mul_eq_one_right h3]
    exact (((u⁻¹ : Aˣ) : A)).2

end ext
end PlaceExtension
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace PsO
open RationalLocalFactorization RationalPlaceValues

section gen
variable {K : Type} [Field K] [Algebra ℂ K] (t : Pl K)

lemma v_aevalC {y : K} {w : ℂ} (hy : t.1 y = w) (p : ℂ[X]) :
    t.1 (aeval y p) = ((p.eval w : ℂ) : OnePoint ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using v_add t hp hq
  | monomial n a =>
    rw [aeval_monomial, eval_monomial]
    exact v_mul t (v_alg t a) (v_pow t hy n)

end gen

section rat
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  (t : Pl K)

lemma alg_poly (p : ℂ[X]) :
    algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) p) = aeval (zc K) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp [zc]

lemma alg_q (q : RatFunc ℂ) : algebraMap (RatFunc ℂ) K q =
    aeval (zc K) (RatFunc.num q) / aeval (zc K) (RatFunc.denom q) := by
  conv_lhs => rw [← RatFunc.num_div_denom q]
  rw [map_div₀, alg_poly, alg_poly]

lemma num_ne_of {q : RatFunc ℂ} {c : ℂ} (hd : (RatFunc.denom q).eval c = 0) : (RatFunc.num q).eval c ≠ 0 := by
  obtain ⟨a, b, h⟩ := RatFunc.isCoprime_num_denom q
  intro hn
  have := congrArg (eval c) h
  rw [eval_add, eval_mul, eval_mul, hn, hd, eval_one] at this
  simp at this

open scoped Classical in
def vFin (c : ℂ) (q : RatFunc ℂ) : OnePoint ℂ :=
  if (RatFunc.denom q).eval c = 0 then OnePoint.infty
  else ((RatFunc.eval (RingHom.id ℂ) c q : ℂ) : OnePoint ℂ)

lemma v_fin {c : ℂ} (hz : t.z = c) (q : RatFunc ℂ) : t.1 (algebraMap (RatFunc ℂ) K q) = vFin c q := by
  by_cases hd : (RatFunc.denom q).eval c = 0
  · rw [vFin, if_pos hd]
    have hn := num_ne_of hd
    have hq : q ≠ 0 := by rintro rfl; exact hn (by simp)
    have e : q⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) (RatFunc.denom q) / algebraMap ℂ[X] (RatFunc ℂ) (RatFunc.num q) := by
      conv_lhs => rw [← RatFunc.num_div_denom q]
      rw [inv_div]
    have h1 : t.1 (algebraMap (RatFunc ℂ) K q⁻¹) = ((0 : ℂ) : OnePoint ℂ) := by
      have := v_rat t hz ⟨_, div_mem (RatFunc.denom q) (RatFunc.num q) hn⟩
      rw [evAt_div _ _ hn, hd, zero_div] at this
      rw [e]; exact this
    rw [map_inv₀] at h1
    exact v_of_inv t h1 ((_root_.map_ne_zero _).2 hq)
  · rw [vFin, if_neg hd]
    exact v_rat t hz ⟨q, hd⟩

open scoped Classical in
def vInf (q : RatFunc ℂ) : OnePoint ℂ :=
  if 0 < RatFunc.intDegree q then OnePoint.infty
  else if RatFunc.intDegree q = 0 then
    (((RatFunc.num q).leadingCoeff / (RatFunc.denom q).leadingCoeff : ℂ) : OnePoint ℂ)
  else ((0 : ℂ) : OnePoint ℂ)

lemma v_inf (hz : t.z = OnePoint.infty) (q : RatFunc ℂ) :
    t.1 (algebraMap (RatFunc ℂ) K q) = vInf q := by
  have hzc : t.1 (zc K) = OnePoint.infty := hz
  have h0 : zc K ≠ 0 := ne_zero_of_infty t hzc
  have hw : t.1 (zc K)⁻¹ = ((0 : ℂ) : OnePoint ℂ) := v_inv_infty t hzc
  have key : ∀ p : ℂ[X], aeval (zc K) p = aeval (zc K)⁻¹ p.reverse * zc K ^ p.natDegree := by
    intro p; let _ := invertibleOfNonzero h0
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have hv : ∀ p : ℂ[X], t.1 (aeval (zc K)⁻¹ p.reverse) = ((p.leadingCoeff : ℂ) : OnePoint ℂ) := by
    intro p; rw [v_aevalC t hw, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  set A := aeval (zc K)⁻¹ (RatFunc.num q).reverse
  set B := aeval (zc K)⁻¹ (RatFunc.denom q).reverse
  set d1 := (RatFunc.num q).natDegree
  set d2 := (RatFunc.denom q).natDegree
  have hB2 : (RatFunc.denom q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (RatFunc.denom_ne_zero q)
  have hB : B ≠ 0 := ne_zero_of t (hv _) hB2
  have hBi : t.1 B⁻¹ = (((RatFunc.denom q).leadingCoeff⁻¹ : ℂ) : OnePoint ℂ) := v_inv t (hv _) hB2
  have hq : algebraMap (RatFunc ℂ) K q = (A * zc K ^ d1) / (B * zc K ^ d2) := by
    rw [alg_q, key, key]
  have hdeg : RatFunc.intDegree q = (d1 : ℤ) - d2 := rfl
  rw [vInf]
  rcases lt_trichotomy d1 d2 with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, d2 = d1 + (k + 1) := ⟨d2 - d1 - 1, by omega⟩
    rw [if_neg (by omega), if_neg (by omega)]
    have e : algebraMap (RatFunc ℂ) K q = A * B⁻¹ * (zc K)⁻¹ ^ (k + 1) := by
      rw [hq, hk, pow_add, inv_pow]; field_simp
    rw [e]
    simpa using v_mul t (v_mul t (hv _) hBi) (v_pow t hw (k + 1))
  · rw [if_neg (by omega), if_pos (by omega)]
    have e : algebraMap (RatFunc ℂ) K q = A * B⁻¹ := by
      rw [hq, h]; field_simp
    rw [e, div_eq_mul_inv]
    exact v_mul t (hv _) hBi
  · obtain ⟨k, hk⟩ : ∃ k, d1 = d2 + (k + 1) := ⟨d1 - d2 - 1, by omega⟩
    rw [if_pos (by omega)]
    have hn : RatFunc.num q ≠ 0 := by intro h0'; simp [d1, h0'] at h
    have hA2 : (RatFunc.num q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hn
    have hA : A ≠ 0 := ne_zero_of t (hv _) hA2
    have hqi : (algebraMap (RatFunc ℂ) K q)⁻¹ = B * A⁻¹ * (zc K)⁻¹ ^ (k + 1) := by
      rw [hq, hk, pow_add, inv_pow]; field_simp
    have hq0 : algebraMap (RatFunc ℂ) K q ≠ 0 := by
      rw [hq]; exact div_ne_zero (mul_ne_zero hA (pow_ne_zero _ h0)) (mul_ne_zero hB (pow_ne_zero _ h0))
    apply v_of_inv t _ hq0
    rw [hqi]
    simpa using v_mul t (v_mul t (hv _) (v_inv t (hv _) hA2)) (v_pow t hw (k + 1))

theorem val_eq {s s' : Pl K} (h : s.z = s'.z) (q : RatFunc ℂ) :
    s.1 (algebraMap (RatFunc ℂ) K q) = s'.1 (algebraMap (RatFunc ℂ) K q) := by
  rcases hs : s.z with _ | c
  · rw [v_inf s hs, v_inf s' (h ▸ hs)]
  · rw [v_fin s hs, v_fin s' (h ▸ hs)]

lemma fin_inf (hz : t.z = OnePoint.infty) {q : RatFunc ℂ} (hq : RatFunc.intDegree q ≤ 0) :
    ∃ x : ℂ, t.1 (algebraMap (RatFunc ℂ) K q) = x := by
  rw [v_inf t hz, vInf, if_neg (by omega)]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end rat
end PsO
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace PsO
open RationalLocalFactorization RationalPlaceValues

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

theorem card_inf (s : Finset (Pl K)) (hs : ∀ t ∈ s, t.z = OnePoint.infty) :
    s.card ≤ Module.finrank (RatFunc ℂ) K := by
  classical
  choose! e he using fun t (ht : t ∈ s) => PlaceFibreCardinality.exists_dual s ht
  have hli : LinearIndependent (RatFunc ℂ) (fun i : s => e i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i1, hi1⟩ := hne
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => g i ≠ 0)
      (fun i => RatFunc.intDegree (g i)) ⟨i1, by simp [hi1]⟩
    have hg0 : g i0 ≠ 0 := (Finset.mem_filter.1 hi0).2
    have hfin : ∀ i, ∃ x : ℂ, i0.1.1 (algebraMap (RatFunc ℂ) K ((g i0)⁻¹ * g i)) = x := by
      intro i
      by_cases hgi : g i = 0
      · exact ⟨0, by rw [hgi, mul_zero, map_zero]; exact v_zero _⟩
      · apply fin_inf _ (hs _ i0.2)
        rw [RatFunc.intDegree_mul (inv_ne_zero hg0) hgi, RatFunc.intDegree_inv]
        have := hmax i (by simp [hgi]); omega
    choose x hx using hfin
    have hsum : i0.1.1 (∑ i, algebraMap (RatFunc ℂ) K ((g i0)⁻¹ * g i) * e i.1) =
        ((∑ i, x i * (if i = i0 then 1 else 0) : ℂ) : OnePoint ℂ) := by
      refine v_sum _ _ _ _ (fun i _ => v_mul _ (hx i) ?_)
      rw [he i.1 i.2 i0.1 i0.2]
      by_cases hi : i = i0
      · rw [if_pos (congrArg Subtype.val hi).symm, if_pos hi]
      · rw [if_neg (fun h => hi (Subtype.ext h.symm)), if_neg hi]
    have h0 : ∑ i, algebraMap (RatFunc ℂ) K ((g i0)⁻¹ * g i) * e i.1 = 0 := by
      have : ∑ i, algebraMap (RatFunc ℂ) K ((g i0)⁻¹ * g i) * e i.1 =
          algebraMap (RatFunc ℂ) K (g i0)⁻¹ * ∑ i, g i • e i.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, mul_assoc]
      rw [this, hg, mul_zero]
    have h1 : x i0 = 1 := by
      have := hx i0
      rw [inv_mul_cancel₀ hg0, map_one, v_one] at this
      exact (OnePoint.coe_injective this).symm
    rw [h0, v_zero] at hsum
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, h1] at hsum
    exact one_ne_zero (OnePoint.coe_injective hsum).symm
  simpa using hli.fintype_card_le_finrank

theorem fib_finite (r : OnePoint ℂ) : {t : Pl K | t.z = r}.Finite := by
  by_contra h
  obtain ⟨s, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq h (Module.finrank (RatFunc ℂ) K + 1)
  have : s.card ≤ Module.finrank (RatFunc ℂ) K := by
    rcases r with _ | c
    · exact card_inf s fun t ht => hsub ht
    · exact PlaceFibreCardinality.stFibreCard K c s fun t ht => hsub ht
  omega

end PsO
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace CharpolyEvaluation
open RationalLocalFactorization

namespace ConjugateOfIntertwiner

lemma conj_of_intertwine {n : Type} [Fintype n] [DecidableEq n] (W A : Matrix n n ℂ) (d : n → ℂ)
    (hW : IsUnit W.det) (h : W * A = Matrix.diagonal d * W) :
    ∃ u : (Matrix n n ℂ)ˣ, A = (u⁻¹).val * Matrix.diagonal d * u.val := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det W).2 hW
  refine ⟨u, ?_⟩
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end ConjugateOfIntertwiner

theorem stCharEval : AlgebraicFunctionAnalysis.StCharEval := by
  intro n _ _ c M hM W d hW h
  obtain ⟨u, hu⟩ := ConjugateOfIntertwiner.conj_of_intertwine W _ d hW h
  set N : Matrix n n (locAt c) := Matrix.of (fun i j => ⟨M i j, hM i j⟩) with hN
  have hNev : N.map (evAt c) = (u⁻¹).val * Matrix.diagonal d * u.val := hu
  have hMN : M = N.map (locAt c).subtype := by ext i j; rfl
  have hcp : M.charpoly = N.charpoly.map (locAt c).subtype := by
    rw [hMN, Matrix.charpoly_map]
  have hev : N.charpoly.map (evAt c) = ∏ i, (X - C (d i)) := by
    rw [← Matrix.charpoly_map, hNev, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul, Matrix.charpoly_diagonal]
  have htr : M.trace = ((N.trace : locAt c) : RatFunc ℂ) := by
    rw [hMN]; exact (AddMonoidHom.map_trace (locAt c).subtype.toAddMonoidHom N).symm
  have htev : evAt c N.trace = ∑ i, d i := by
    have e := AddMonoidHom.map_trace (evAt c).toAddMonoidHom N
    have e' : evAt c N.trace = (N.map (evAt c)).trace := e
    rw [e', hNev, Matrix.trace_units_conj', Matrix.trace_diagonal]
  refine ⟨fun k => ?_, ?_⟩
  · have hk : M.charpoly.coeff k = ((N.charpoly.coeff k : locAt c) : RatFunc ℂ) := by
      rw [hcp, coeff_map]; rfl
    refine ⟨hk ▸ (N.charpoly.coeff k).2, ?_⟩
    rw [← hev, coeff_map]
    exact congrArg (evAt c) (Subtype.ext hk)
  · refine ⟨htr ▸ N.trace.2, ?_⟩
    rw [← htev]
    exact congrArg (evAt c) (Subtype.ext htr)

end CharpolyEvaluation
end UniformisedCohomology
end
end
