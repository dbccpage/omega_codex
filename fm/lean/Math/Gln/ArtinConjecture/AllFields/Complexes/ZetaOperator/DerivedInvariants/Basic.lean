import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicCohomologyAction
noncomputable section
namespace ArtinAllFields.Zeta.DerivedInvariants
open Ch Fix
set_option backward.isDefEq.respectTransparency false
variable {A M M' T T' P : Type} [CommRing A] {q k : ℕ} {e n : ℤ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc A q) M]
  [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A q) M'] [AddCommGroup T] [DifferentialGrading T] [Module A T] [AddCommGroup T'] [DifferentialGrading T'] [Module A T']
  [AddCommGroup P] [DifferentialGrading P] [Module A P] {red : M → T} {red' : M' → T'} {F F' : M →ₗ[Cyc A q] M'} {κ : T → T} {κ' : T' → T'}

theorem two_le (c : IsCyc A q) : 2 ≤ q := by obtain ⟨p, hp, -, e, rfl⟩ := c; exact Nat.one_lt_pow (by simp) hp.one_lt
theorem per_zero : per A q 0 = MonoidAlgebra.of A _ (.ofAdd 1) - 1 := pow_one _
theorem per_eq (k) : per A q k = per A q 0 ^ if Even k then 1 else q - 1 := by rw [per_zero]; rfl
theorem per_two (k) : per A q (k + 2) = per A q k := by simp [per, Nat.even_add]
theorem per_one (c : IsCyc A q) : per A q 1 = per A q 0 ^ (q - 2) * per A q 0 := by
  rw [per_eq 1, ← pow_succ, if_neg Nat.not_even_one]; have := two_le c; congr 1; omega
theorem frob (c : IsCyc A q) {B : Type} [CommRing B] [Algebra A B] (x : B) : (x + 1) ^ q = x ^ q + 1 := by
  obtain ⟨p, hp, z, e, rfl⟩ := c
  rw [add_pow_prime_pow_eq hp, ← map_natCast (algebraMap A B) p, z]; simp
theorem pow_q (c : IsCyc A q) : per A q 0 ^ q = 0 := add_right_cancel (b := 1) (by
  rw [← frob c, per_zero, sub_add_cancel, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, zero_add]; rfl)
theorem aug_per (c : IsCyc A q) (k : ℕ) : Cyc.aug A q (per A q k) = 0 := by
  have := two_le c
  rw [per, map_pow, map_sub, map_one (Cyc.aug A q), Cyc.aug, MonoidAlgebra.lift_of, MonoidHom.one_apply, sub_self, zero_pow (by split_ifs <;> omega)]
theorem exps (c : IsCyc A q) (k : ℕ) : (if Even k then 1 else q - 1) + (if Even (k + 1) then 1 else q - 1) = q := by
  have := two_le c; simp only [Nat.even_add_one]; split_ifs <;> omega
theorem per_mul (c : IsCyc A q) (k : ℕ) : per A q k * per A q (k + 1) = 0 := by rw [per_eq k, per_eq (k + 1), ← pow_add, exps c, pow_q c]

open Polynomial in
theorem pow_dvd (c : IsCyc A q) {i j} (e : i + j = q) {x} (h : per A q 0 ^ i * x = 0) : per A q 0 ^ j ∣ x := by
  have : Fact (1 < q) := ⟨two_le c⟩
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 (MonoidAlgebra.induction_on (motive := (· ∈ (aeval (R := A) (per A q 0)).range)) x
    (fun g => ⟨(X + 1) ^ g.toAdd.val, by simp [per_zero, ← ofAdd_nsmul]⟩) (fun _ _ => add_mem) fun r _ h => Subalgebra.smul_mem _ h r)
  let r := AdjoinRoot.root (X ^ q : A[X])
  have one : (r + 1) ^ q = 1 := by rw [frob c, add_eq_right]; exact AdjoinRoot.mk_self
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Cyc A q →ₐ[A] _, ψ (per A q 0) = r :=
    ⟨MonoidAlgebra.lift A _ _ (AddChar.zmodChar q one).toMonoidHom, by simp [per_zero, AddChar.zmodChar_apply, ZMod.val_one]⟩
  obtain ⟨g, hg⟩ : X ^ q ∣ X ^ i * f := AdjoinRoot.mk_eq_zero.1 (by simpa [← aeval_algHom_apply, hψ, r] using congrArg ψ h)
  rw [← e, pow_add, mul_assoc] at hg
  simp [(isRegular_X_pow i).left hg]

omit [DifferentialGrading M] in
theorem pow_exact (c : IsCyc A q) [p : Module.Projective (Cyc A q) M] {i j} (e : i + j = q) {x : M} (h : per A q 0 ^ i • x = 0) :
    ∃ y, x = per A q 0 ^ j • y := by
  obtain ⟨s, hs⟩ := p.out
  choose y hy using fun m => pow_dvd c e (x := s x m) (by simpa using congrArg (s · m) h)
  exact ⟨∑ m ∈ (s x).support, y m • m, by simp only [Finset.smul_sum, smul_smul, ← hy]; exact (hs x).symm⟩
omit [DifferentialGrading M] in
theorem per_exact (c : IsCyc A q) [Module.Projective (Cyc A q) M] {x : M} (h : per A q k • x = 0) : ∃ y, x = per A q (k + 1) • y := by
  rw [per_eq] at h ⊢; exact pow_exact c (exps c k) h

theorem cast {x : P} (h : x ∈ DifferentialGrading.X e) (eq : e = n := by omega) : x ∈ DifferentialGrading.X n := eq ▸ h
omit [DifferentialGrading P] in
@[scoped simp] theorem sq (k : ℕ) (x : P) : (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • x = x := by simp [smul_smul, ← mul_pow]

section
variable (h : IsDifferentialGraded A P)
include h
theorem sgn_mem {x : P} (m : x ∈ DifferentialGrading.X n) : sgn A P x ∈ DifferentialGrading.X n := sgn_apply h m ▸ zsmul_mem m _
theorem sgn_sgn : ∀ x, sgn A P (sgn A P x) = x :=
  h.induct (fun n x m => by rw [sgn_apply h (sgn_mem h m), sgn_apply h m, smul_smul, Int.units_coe_mul_self, one_smul])
    fun x y a b => by simp only [map_add, a, b]
theorem map_sgn {B : Type} [CommRing B] [Module B M] (h' : IsDifferentialGraded B M) {f : P →+ M} (hf : Deg e f) :
    ∀ x, sgn B M (f x) = (e.negOnePow : ℤ) • f (sgn A P x) :=
  h.induct (fun n x m => by rw [sgn_apply h m, sgn_apply h' (hf m), map_zsmul, add_comm, Int.negOnePow_add, Units.val_mul, mul_smul])
    fun x y a b => by simp only [map_add, a, b, smul_add]
theorem sgn_d (x) : sgn A P (d x) = -d (sgn A P x) := by simpa using map_sgn h h (f := d) (e := -1) (fun _ _ => h.d_mem) x
end

variable {y z : Fix A q M} {l : ℕ}

section
omit [DifferentialGrading M] [DifferentialGrading M']
@[scoped simp] theorem zero_ap : (0 : Fix A q M) k = 0 := rfl
@[scoped simp] theorem add_ap : (y + z) k = y k + z k := rfl
@[scoped simp] theorem sub_ap : (y - z) k = y k - z k := rfl
@[scoped simp] theorem smul_ap (a : A) : (a • y) k = algebraMap A (Cyc A q) a • y k := rfl
@[scoped simp] theorem sum_ap {J : Type} (s : Finset J) (y : J → Fix A q M) : (∑ j ∈ s, y j) k = ∑ j ∈ s, y j k :=
  Finset.sum_apply (M := fun _ => M) k s y
@[scoped simp] theorem map_ap : map F y k = F (y k) := rfl
variable (A q) in
def mk (f : ℕ → M) : Fix A q M := f
@[scoped simp] theorem mk_ap (f : ℕ → M) : mk A q f k = f k := rfl
variable (A q) in
def one (l : ℕ) (x : M) : Fix A q M := fun k => if k = l then x else 0
@[scoped simp] theorem one_ap (x : M) : one A q l x k = if k = l then x else 0 := rfl
end

theorem mem_iff : y ∈ DifferentialGrading.X n ↔ ∀ k : ℕ, y k ∈ DifferentialGrading.X (n + k) := ⟨fun h k => h k trivial, fun h k _ => h k⟩
theorem one_mem {x : M} (m : x ∈ DifferentialGrading.X (n + l)) : one A q l x ∈ DifferentialGrading.X n := mem_iff.2 fun k => by by_cases e : k = l <;> simp [e, m]
variable (A q) in
def pre (k : ℕ) : Cyc A q := if k = 0 then 0 else per A q (k - 1)
theorem d_ap : d y k = (-1 : ℤ) ^ k • d (y k) + pre A q k • y (k - 1) := rfl
theorem d_zero (y : Fix A q M) : d y 0 = d (y 0) := by simp [d_ap, pre]
theorem d_succ (y : Fix A q M) (k : ℕ) : d y (k + 1) = (-1 : ℤ) ^ (k + 1) • d (y (k + 1)) + per A q k • y k := rfl
theorem d_low (h : ∀ l < k, y l = 0) : d y k = (-1 : ℤ) ^ k • d (y k) := by cases k <;> simp [d_zero, d_succ, h]

theorem isHom_map (h : IsHom e F) : IsHom e (map F) :=
  ⟨fun n y m => mem_iff.2 fun k => cast (h.deg (mem_iff.1 m k)), fun y => funext fun k => by simp [d_ap, h.comm]⟩
theorem htpy_map : Htpy (Cyc A q) e F F' → Htpy A e (map F) (map F') := fun ⟨H, deg, eq⟩ =>
  ⟨⟨⟨fun y => mk A q fun k => ((-1 : ℤ) ^ k • H) (y k), fun _ _ => funext fun _ => LinearMap.map_add ..⟩,
      fun a y => funext fun k => ((-1 : ℤ) ^ k • H).map_smul (algebraMap A (Cyc A q) a) (y k)⟩,
    fun n y m => mem_iff.2 fun k => zsmul_mem (cast (deg (mem_iff.1 m k))) _, fun y => funext fun k => by
      cases k <;> simp [d_zero, d_succ, eq, pow_succ]; module⟩

theorem act_ap (m) : act m y k = (if k < m then 0 else if Odd m ∧ Even k then per A q 0 ^ (q - 2) else 1) • (sgn (Cyc A q) M ^ m) (y (k - m)) := rfl
theorem act_lt (h : l < k) : act k y l = 0 := by simp [act_ap, h]
theorem act_self : act k y k = (sgn (Cyc A q) M ^ k) (y 0) := by simp [act_ap, ← Nat.not_even_iff_odd]
theorem act_zero : act 0 y = y := funext fun _ => by simp [act_ap]
theorem act_one : act 1 y (k + 1) = (if Even k then 1 else per A q 0 ^ (q - 2)) • sgn (Cyc A q) M (y k) := by
  by_cases h : Even k <;> simp [act_ap, Nat.even_add_one, h]

variable (h : IsDifferentialGraded (Cyc A q) M)
include h
theorem d_smul (a : A) (y : Fix A q M) : d (a • y) = a • d y := funext fun k => by simp only [d_ap, smul_ap, h.d_smul]; module
theorem smul_mem (a : A) (m : y ∈ DifferentialGrading.X n) : a • y ∈ DifferentialGrading.X n := mem_iff.2 fun k => h.smul_mem _ (mem_iff.1 m k)
theorem d_mem (m : y ∈ DifferentialGrading.X n) : d y ∈ DifferentialGrading.X (n - 1) := mem_iff.2 fun
  | 0 => by rw [d_zero]; exact cast (h.d_mem (mem_iff.1 m 0))
  | k + 1 => add_mem (zsmul_mem (cast (h.d_mem (mem_iff.1 m (k + 1)))) _) (h.smul_mem _ (cast (mem_iff.1 m k)))
theorem exists_homog (m : y ∈ DifferentialGrading.X n) : (∃ z, d z = y) → ∃ z ∈ DifferentialGrading.X (n + 1), d z = y := by
  rintro ⟨z, rfl⟩
  refine ⟨mk A q fun k => h.part (n + 1 + k) (z k), mem_iff.2 fun k => h.part_mem .., funext fun k => .trans ?_ (h.part_self (mem_iff.1 m k))⟩
  cases k <;> simp [d_zero, d_succ, h.d_part]; ring_nf

theorem map_act (h' : IsDifferentialGraded (Cyc A q) M') (hF : Deg e F) (k : ℕ) (y) : map F (act k y) = (e.negOnePow : ℤ) ^ k • act k (map F y) := by
  have (x : M) : F ((sgn (Cyc A q) M ^ k) x) = (e.negOnePow : ℤ) ^ k • (sgn (Cyc A q) M' ^ k) (F x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have : sgn (Cyc A q) M' (F x) = _ • F _ := map_sgn h h' (f := F.toAddMonoidHom) hF x
      simp only [pow_succ, Module.End.mul_apply, ih, this, map_zsmul, smul_smul, mul_assoc, Int.units_coe_mul_self, mul_one]
  exact funext fun l => by rw [map_ap, act_ap, map_smul, this, smul_comm]; rfl

theorem act_two : act 2 y (k + 2) = y k := by simp [act_ap, pow_two, sgn_sgn h, Nat.odd_iff]
theorem act_add_two : act (k + 2) y = act 2 (act k y) := funext fun
  | 0 | 1 => by rw [act_lt (by omega), act_lt (by omega)]
  | l + 2 => by rw [act_two h]; simp [act_ap, pow_succ, sgn_sgn h, Nat.odd_iff, Nat.even_iff]

variable (c : IsCyc A q)
include c
theorem dd (y : Fix A q M) : d (d y) = 0 := funext fun k => by
  have (k) (x : M) : per A q (k + 1) • per A q k • x = 0 := by rw [smul_smul, mul_comm, per_mul c, zero_smul]
  rcases k with _ | _ | k <;> simp only [d_zero, d_succ, map_add, map_zsmul, h.dd, h.d_smul, smul_add, this, zero_ap] <;> module

theorem isHom_act (k : ℕ) : IsHom (-k) (act k : Fix A q M → _) := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨by simp [Deg, act_zero], by simp [act_zero]⟩
  | one =>
    refine ⟨fun n y m => mem_iff.2 fun k => ?_, fun y => funext fun k => ?_⟩
    · rcases k with _ | k; · simp [act_lt]
      rw [act_one]; exact h.smul_mem _ (sgn_mem h (cast (mem_iff.1 m k)))
    rcases k with _ | _ | k
    · simp [d_zero, act_lt]
    · simp [d_zero, d_succ, act_lt, act_one, sgn_d h]
    simp only [d_succ, act_one, map_add, map_zsmul, map_smul, sgn_d h, h.d_smul, per_eq (k + 1), per_eq k, Nat.even_add_one]
    rw [show q - 1 = q - 2 + 1 by have := two_le c; omega]
    split_ifs <;> module
  | more k ih _ =>
    have : IsHom (-2) (act 2 : Fix A q M → _) := ⟨fun n y m => mem_iff.2 fun
      | 0 | 1 => by simp [act_lt]
      | k + 2 => by rw [act_two h]; exact cast (mem_iff.1 m k), fun y => funext fun k => by
        rcases k with _ | _ | _ | k <;> simp [d_zero, d_succ, act_lt, act_two h, per_two, pow_succ]⟩
    rw [show ⇑(act (k + 2)) = _ from funext fun _ => act_add_two h]
    exact (this.comp ih).cast (by omega)

theorem tail (ex : ∀ m ≥ n + l, ExactAt M m) (m : y ∈ DifferentialGrading.X n) (cy : d y = 0) (low : ∀ k < l, y k = 0) :
    ∃ z ∈ DifferentialGrading.X (n + 1), d z = y ∧ ∀ k < l, z k = 0 := by
  have (k : ℕ) (x : M) : ∃ z ∈ DifferentialGrading.X (n + k + 1), (k < l → z = 0) ∧ (l ≤ k ∧ x ∈ DifferentialGrading.X (n + k) ∧ d x = 0 → (-1 : ℤ) ^ k • d z = x) := by
    by_cases H : l ≤ k ∧ x ∈ DifferentialGrading.X (n + k) ∧ d x = 0
    · obtain ⟨z, m, e⟩ := h.exists_homog H.2.1 (ex _ (by omega) x H.2.1 H.2.2)
      exact ⟨_, zsmul_mem m ((-1) ^ k), by omega, by simp [e]⟩
    · exact ⟨0, zero_mem _, by simp, (absurd · H)⟩
  choose S S1 S2 S3 using this
  let w (k : ℕ) : M := k.rec (y 0) fun k w => y (k + 1) - per A q k • S k w
  have mw : ∀ k : ℕ, w k ∈ DifferentialGrading.X (n + k)
    | 0 => mem_iff.1 m 0
    | k + 1 => sub_mem (mem_iff.1 m _) (h.smul_mem _ (cast (S1 k _)))
  let z := mk A q fun k => S k (w k)
  have eq (k) : (y - d z) k = w k - (-1 : ℤ) ^ k • d (S k (w k)) := by cases k <;> simp [d_zero, d_succ, z, w]; abel
  refine ⟨z, mem_iff.2 fun k => cast (S1 k _), (sub_eq_zero.1 (funext fun k => ?_)).symm, fun k => S2 k _⟩
  induction k using Nat.strong_induction_on with | _ k ih
  rcases lt_or_ge k l with lt | le
  · simp [d_ap, z, low k lt, S2 k _ lt, S2 (k - 1) _ (by omega)]
  have := congrArg ((-1 : ℤ) ^ k • ·) (d_low (y := y - d z) ih)
  rw [eq] at this
  rw [eq, S3 k _ ⟨le, mw k, by simpa [cy, dd h c, h.dd] using this.symm⟩, sub_self]; rfl

theorem top_surj (ex : ∀ m > n, ExactAt M m) {x : M} (m : x ∈ DifferentialGrading.X n) (cy : d x = 0) (inv : ∃ z, d z = per A q 0 • x) :
    ∃ y : Fix A q M, y ∈ DifferentialGrading.X n ∧ d y = 0 ∧ y 0 = x := by
  obtain ⟨w, mw, e⟩ := h.exists_homog (h.smul_mem _ m) inv
  have my : one A q 0 x + one A q 1 w ∈ DifferentialGrading.X n := add_mem (one_mem (cast m)) (one_mem mw)
  obtain ⟨z, mz, dz, z0⟩ := tail h c (l := 2) (n := n - 1) (fun m _ => ex m (by omega)) (d_mem h my) (dd h c _) fun k _ => by
    interval_cases k <;> simp [d_zero, d_succ, cy, e]
  exact ⟨_, sub_mem my (cast mz), by rw [map_sub, dz, sub_self], by simp [z0]⟩

theorem top_inj (ex : ∀ m > n, ExactAt M m) (m : y ∈ DifferentialGrading.X n) (cy : d y = 0) (b : ∃ z, d z = y 0) : ∃ z, d z = y := by
  obtain ⟨w, mw, e⟩ := h.exists_homog (mem_iff.1 m 0) b
  have mw : one A q 0 w ∈ DifferentialGrading.X (n + 1) := one_mem (cast mw)
  obtain ⟨z, -, dz, -⟩ := tail h c (l := 1) ex (sub_mem m (cast (d_mem h mw))) (by simp [cy, dd h c]) (by simp [d_zero, e])
  exact ⟨z + one A q 0 w, by simp [dz]⟩

end ArtinAllFields.Zeta.DerivedInvariants
