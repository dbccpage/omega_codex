import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Tilt

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData
open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} (S : LocalData K)

def Alg : Type := MonoidAlgebra K S.tilt

instance instCommRingAlg : CommRing S.Alg := inferInstanceAs (CommRing (MonoidAlgebra K S.tilt))

instance instAlgebraSubtypePadicComplexMemIntermediateFieldPadicAlg : Algebra K S.Alg := inferInstanceAs (Algebra K (MonoidAlgebra K S.tilt))

def teich : S.tilt →* S.Alg := MonoidAlgebra.of K S.tilt

section
variable {R : Type} [CommRing R] [Algebra K R]

def lift (F : S.tilt →* R) : S.Alg →ₐ[K] R := MonoidAlgebra.lift K R S.tilt F

theorem lift_teich (F : S.tilt →* R) (x : S.tilt) : S.lift F (S.teich x) = F x :=
  MonoidAlgebra.lift_of (R := K) F x

end

theorem alg_induction {P : S.Alg → Prop} (d : S.Alg) (teich : ∀ x, P (S.teich x))
    (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (c : K) a, P a → P (c • a)) : P d :=
  MonoidAlgebra.induction_on (R := K) (M := S.tilt) d teich add smul

def ghost (n : ℕ) : S.Alg →ₐ[K] ℂ_[p] :=
  S.lift ((powMonoidHom S.q).comp ((Pi.evalMonoidHom _ n).comp S.tilt.subtype))

theorem ghost_teich (n : ℕ) (x : S.tilt) : S.ghost n (S.teich x) = x.1 n ^ S.q := S.lift_teich _ x

@[simp] theorem ghost_succ_teich (n : ℕ) (x : S.tilt) : S.ghost (n + 1) (S.teich x) = x.1 n :=
  (S.ghost_teich _ x).trans (x.2 n).2

def invFrobenius : S.Alg →ₐ[K] S.Alg := S.lift (S.teich.comp (S.root 1))

@[simp] theorem invFrobenius_teich (x : S.tilt) : S.invFrobenius (S.teich x) = S.teich (S.root 1 x) :=
  S.lift_teich _ x

theorem ghost_invFrobenius (n : ℕ) (d : S.Alg) : S.ghost n (S.invFrobenius d) = S.ghost (n + 1) d := by
  induction d using S.alg_induction with
  | teich x => rw [invFrobenius_teich, ghost_teich, ghost_teich, root_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]

inductive Integral : S.Alg → Prop
  | teich (x : S.tilt) : Integral (S.teich x)
  | const {c : K} : ‖c‖ ≤ 1 → Integral (algebraMap K S.Alg c)
  | add {a b : S.Alg} : Integral a → Integral b → Integral (a + b)
  | mul {a b : S.Alg} : Integral a → Integral b → Integral (a * b)

def integral : Subring S.Alg where
  carrier := {a | S.Integral a}
  zero_mem' := by simpa using Integral.const (S := S) (c := 0) (by simp)
  one_mem' := by simpa using Integral.teich (S := S) 1
  neg_mem' h := by simpa using (Integral.const (c := -1) (by simp)).mul h
  add_mem' := .add
  mul_mem' := .mul

def Vanishes (a : S.Alg) : Prop := S.Integral a ∧ ∀ n, ‖S.ghost n a‖ ≤ ‖S.π‖

def inf : Subring S.Alg := .closure {d | S.Vanishes (S.π • d)}

variable {S} {a d : S.Alg} {c : K}

theorem norm_ghost_le (hd : d ∈ S.inf) (n : ℕ) : ‖S.ghost n d‖ ≤ 1 := by
  refine (Subring.closure_le (t := (unitBall ℂ_[p]).comap (S.ghost n).toRingHom)).2 (fun a ha => ?_) hd
  have := ha.2 n
  rwa [map_smul, norm_smul_complex, mul_le_iff_le_one_right S.norm_pos] at this

theorem norm_ghost_smul_le {n : ℕ} (hd : ‖S.ghost n d‖ ≤ 1) : ‖S.ghost n (c • d)‖ ≤ ‖c‖ := by
  rw [map_smul, norm_smul_complex]
  exact mul_le_of_le_one_right (norm_nonneg _) hd

namespace Integral

theorem smul (ha : S.Integral a) (hc : ‖c‖ ≤ 1) : S.Integral (c • a) :=
  Algebra.smul_def c a ▸ (const hc).mul ha

theorem norm_ghost_le (ha : S.Integral a) (n : ℕ) : ‖S.ghost n a‖ ≤ 1 := by
  induction ha with
  | teich x => exact S.ghost_teich n x ▸ (unitBall _).pow_mem (x.2 n).1 _
  | const h => rwa [AlgHom.commutes]
  | add _ _ ha hb => exact map_add (S.ghost n) _ _ ▸ norm_add_le_of ha hb
  | mul _ _ ha hb => exact map_mul (S.ghost n) _ _ ▸ norm_mul_le_of ha hb

theorem mem_inf (ha : S.Integral a) : a ∈ S.inf :=
  Subring.subset_closure ⟨ha.smul S.norm_lt_one.le, fun n => norm_ghost_smul_le (ha.norm_ghost_le n)⟩

theorem map (ha : S.Integral a) (F : S.tilt →* S.tilt) : S.Integral (S.lift (S.teich.comp F) a) := by
  induction ha with
  | teich x => rw [lift_teich]; exact teich _
  | const h => rw [AlgHom.commutes]; exact const h
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul hb

theorem invFrobenius (ha : S.Integral a) : S.Integral (S.invFrobenius a) := ha.map _

theorem exists_sub_pow (ha : S.Integral a) :
    ∃ b, S.Integral b ∧ a - S.invFrobenius a ^ S.q = S.π • b := by
  simp only [Algebra.smul_def]
  induction ha with
  | teich x =>
    refine ⟨0, S.integral.zero_mem, ?_⟩
    rw [invFrobenius_teich, ← map_pow, ← pow_one S.q, root_pow, sub_self, mul_zero]
  | const h =>
    obtain ⟨b, hb, e⟩ := S.exists_eq_mul (S.frobenius _ h)
    exact ⟨_, const hb, by rw [AlgHom.commutes, ← map_mul, ← e, map_sub, map_pow, q]⟩
  | @add a b ha hb iha ihb =>
    obtain ⟨⟨a', ha', ea⟩, b', hb', eb⟩ := And.intro iha ihb
    obtain ⟨c, hc, ec⟩ := S.exists_eq_mul (c := p) norm_prime_lt_one
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (R := S.integral) hp.out ⟨_, ha.invFrobenius⟩
      ⟨_, hb.invFrobenius⟩ S.f
    refine ⟨_, S.integral.sub_mem (ha'.add hb')
      ((((const hc).mul ha.invFrobenius).mul hb.invFrobenius).mul r.2), ?_⟩
    replace hr := congrArg S.integral.subtype hr
    simp only [map_add, map_mul, map_pow, map_natCast, Subring.subtype_apply] at hr
    rw [← map_natCast (algebraMap K S.Alg), ec, map_mul, ← q] at hr
    rw [map_add, hr]
    linear_combination ea + eb
  | @mul a b ha hb iha ihb =>
    obtain ⟨⟨a', ha', ea⟩, b', hb', eb⟩ := And.intro iha ihb
    refine ⟨_, (ha'.mul hb).add (hb'.mul (S.integral.pow_mem ha.invFrobenius S.q)), ?_⟩
    rw [map_mul, mul_pow]
    linear_combination b * ea + S.invFrobenius a ^ S.q * eb

theorem exists_vanishes (ha : S.Integral a) : ∃ x, S.Vanishes (a - S.teich x) := by
  obtain ⟨b, hb, e⟩ := ha.exists_sub_pow
  obtain ⟨x, hx⟩ := S.exists_tilt_near ha.norm_ghost_le fun n => by
    rw [← ghost_invFrobenius, ← map_pow, ← map_sub, e]
    exact norm_ghost_smul_le (hb.norm_ghost_le n)
  refine ⟨S.root 1 x, S.integral.sub_mem ha (teich _), fun n => ?_⟩
  rw [map_sub, ghost_teich, root_apply, (x.2 n).2]
  exact hx n

end Integral

theorem teich_mem (x : S.tilt) : S.teich x ∈ S.inf := (Integral.teich x).mem_inf

theorem smul_mem (hc : ‖c‖ ≤ 1) (hd : d ∈ S.inf) : c • d ∈ S.inf :=
  Algebra.smul_def c d ▸ mul_mem (Integral.const hc).mem_inf hd

theorem pow_smul_mem (n : ℕ) (hd : d ∈ S.inf) : S.π ^ n • d ∈ S.inf :=
  smul_mem ((unitBall K).pow_mem S.norm_lt_one.le n) hd

theorem exists_integral (hd : d ∈ S.inf) : ∃ b ∈ S.inf, S.Integral (d - S.π • b) := by
  induction hd using Subring.closure_induction with
  | mem d hd =>
    obtain ⟨b, hb, e⟩ := hd.1.exists_sub_pow
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt S.one_lt_q
    have : S.Vanishes (S.invFrobenius (S.π • d)) :=
      ⟨hd.1.invFrobenius, fun n => by rw [ghost_invFrobenius]; exact hd.2 (n + 1)⟩
    rw [map_smul] at this e
    refine ⟨_, pow_smul_mem k (S.inf.pow_mem (Subring.subset_closure this) S.q), ?_⟩
    convert hb using 1
    rw [← smul_right_inj S.ne_zero, ← e, smul_pow, hk]
    module
  | zero => exact ⟨0, zero_mem _, by rw [smul_zero, sub_zero]; exact S.integral.zero_mem⟩
  | one => exact ⟨0, zero_mem _, by rw [smul_zero, sub_zero]; exact S.integral.one_mem⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨⟨a', ha', ea⟩, b', hb', eb⟩ := And.intro ha hb
    exact ⟨_, add_mem ha' hb', by rw [smul_add, add_sub_add_comm]; exact ea.add eb⟩
  | neg _ _ ha =>
    obtain ⟨a', ha', ea⟩ := ha
    exact ⟨_, neg_mem ha', by rw [smul_neg, ← neg_sub']; exact S.integral.neg_mem ea⟩
  | mul a b _ hb iha ihb =>
    obtain ⟨⟨a', ha', ea⟩, b', hb', eb⟩ := And.intro iha ihb
    refine ⟨_, add_mem (mul_mem ha' hb) (mul_mem hb' ea.mem_inf), ?_⟩
    convert ea.mul eb using 1
    simp only [Algebra.smul_def]
    ring

theorem exists_teich (hd : d ∈ S.inf) :
    ∃ x, ∃ b ∈ S.inf, d = S.teich x + S.π • b ∧ ‖x.1 0‖ ≤ max ‖S.π‖ ‖S.ghost 1 d‖ := by
  obtain ⟨b, hb, h⟩ := exists_integral hd
  obtain ⟨x, hx⟩ := h.exists_vanishes
  obtain ⟨b', e⟩ : ∃ b', S.π • b' = d - S.π • b - S.teich x := ⟨_, smul_inv_smul₀ S.ne_zero _⟩
  have hb' : b + b' ∈ S.inf := add_mem hb (Subring.subset_closure (by rwa [← e] at hx))
  replace e : S.teich x = d - S.π • (b + b') := by rw [smul_add, e]; abel
  refine ⟨x, _, hb', by rw [e, sub_add_cancel], ?_⟩
  rw [← ghost_succ_teich, e, map_sub]
  exact norm_sub_le_of (le_max_right _ _) (le_max_of_le_left (norm_ghost_smul_le (norm_ghost_le hb' 1)))

variable (S)

theorem exists_pow_smul_mem (d : S.Alg) : ∃ n, S.π ^ n • d ∈ S.inf := by
  induction d using S.alg_induction with
  | teich x => exact ⟨0, pow_smul_mem 0 (teich_mem x)⟩
  | add a b ha hb =>
    obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro ha hb
    exact ⟨m + n, by convert add_mem (pow_smul_mem n hm) (pow_smul_mem m hn) using 1; module⟩
  | smul c a ha =>
    induction c using S.scalar_induction with
    | integral c hc => exact ha.imp fun n hn => smul_comm c (S.π ^ n) a ▸ smul_mem hc hn
    | step c _ ih => exact ih.elim fun n hn => ⟨n + 1, by convert hn using 1; module⟩

theorem pole_induction {P : S.Alg → Prop} (mem : ∀ d ∈ S.inf, P d) (step : ∀ d, P (S.π • d) → P d)
    (d : S.Alg) : P d := by
  obtain ⟨n, hn⟩ := S.exists_pow_smul_mem d
  induction n generalizing d with
  | zero => exact mem d (by rwa [pow_zero, one_smul] at hn)
  | succ n ih => exact step d (ih _ (by rwa [← mul_smul, ← pow_succ]))

def param : S.Alg := S.π⁻¹ • S.teich S.piFlat - 1

theorem teich_piFlat : S.teich S.piFlat = S.π • (S.param + 1) := by
  rw [param, sub_add_cancel, smul_inv_smul₀ S.ne_zero]

@[simp] theorem ghost_param : S.ghost 1 S.param = 0 := by
  simp [param, Algebra.smul_def, S.ne_zero]

theorem smul_param_mem : S.π • S.param ∈ S.inf := by
  simpa [teich_piFlat] using sub_mem (teich_mem S.piFlat) (smul_mem S.norm_lt_one.le (one_mem S.inf))

variable {S}

theorem mem_of_param_mul_mem (h : S.π • S.param * d ∈ S.inf) : d ∈ S.inf := by
  induction d using S.pole_induction with
  | mem d hd => exact hd
  | step d ih =>
    have hd := ih (by rw [mul_smul_comm]; exact smul_mem S.norm_lt_one.le h)
    obtain ⟨x, b, hb, e, -⟩ := exists_teich hd
    rw [← sub_eq_iff_eq_add, ← smul_sub] at e
    have e' : S.teich (S.piFlat * x) =
        S.π • (S.π • S.param * d + S.π • d - S.teich S.piFlat * b) := by
      simp only [map_mul, ← e, teich_piFlat, Algebra.smul_def]
      ring
    have hle (n) : ‖(S.piFlat * x).1 0‖ ≤ ‖S.π‖ ^ S.q ^ n := by
      rw [← S.tilt_pow _ n, norm_pow, ← ghost_succ_teich, e']
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_ghost_smul_le
        (norm_ghost_le (sub_mem (add_mem h hd) (mul_mem (teich_mem _) hb)) _)) _
    have h0 : x.1 0 = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero (S.piFlat_ne_zero 0) <|
      norm_le_zero_iff.1 <| ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one S.norm_pos.le
        S.norm_lt_one).comp (tendsto_pow_atTop_atTop_of_one_lt S.one_lt_q)) hle
    have : S.Vanishes (S.π • (d - b)) :=
      e ▸ ⟨.teich x, fun n => by simp [ghost_teich, (S.tilt_eq_zero x n).2 h0, S.q_ne_zero]⟩
    exact sub_add_cancel d b ▸ S.inf.add_mem (Subring.subset_closure this) hb

theorem mem_of_param_pow_mul_mem {n : ℕ} (h : (S.π • S.param) ^ n * d ∈ S.inf) : d ∈ S.inf := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (mem_of_param_mul_mem (by rwa [← mul_assoc, ← pow_succ']))

theorem exists_sub_param_mul_mem (h : ‖S.ghost 1 d‖ ≤ 1) : ∃ b, d - S.param * b ∈ S.inf := by
  induction d using S.pole_induction with
  | mem d hd => exact ⟨0, by simpa⟩
  | step d ih =>
    obtain ⟨a, ha⟩ := ih ((norm_ghost_smul_le h).trans S.norm_lt_one.le)
    obtain ⟨a, rfl⟩ : ∃ a', S.π • a' = a := ⟨_, smul_inv_smul₀ S.ne_zero _⟩
    obtain ⟨x, b, hb, e, hx⟩ := exists_teich ha
    rw [map_sub, map_mul, ghost_param, zero_mul, sub_zero, max_eq_left (norm_ghost_smul_le h)] at hx
    obtain ⟨y, rfl⟩ := S.piFlat_dvd hx
    refine ⟨a + S.teich y, ?_⟩
    convert add_mem (teich_mem y) hb using 1
    rw [← smul_right_inj S.ne_zero]
    simp only [map_mul, teich_piFlat, Algebra.smul_def] at e ⊢
    linear_combination e

end MainClauses.AnabelianReciprocity.ProP.Comparison.BMax.LocalData
