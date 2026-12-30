import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part31
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative Polynomial ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su padicInt_isUnit_of_not_prime_dvd)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem k2_inv (k : ℕ) {R : ℤ_[p][X]} (h : ¬ (p : ℤ_[p]) ∣ R.eval 1) : ∃ L, X ^ p ^ k - 1 ∣ L * R - 1 := by
  have := (monic_X_pow_sub_C (1 : ℤ_[p]) (pow_ne_zero k hp.out.ne_zero)).finite_adjoinRoot
  obtain ⟨L, o⟩ := (by_contra fun n => by
    obtain ⟨m, a, b⟩ := exists_max_ideal_of_mem_nonunits n
    let f := (Ideal.Quotient.mk m).comp (AdjoinRoot.mk (X ^ p ^ k - C (1 : ℤ_[p])))
    have : CharP (_ ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 ((IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) m)).ge
      (PadicInt.maximalIdeal_eq_span_p.ge (Ideal.mem_span_singleton_self _)))))
    have x : f X - 1 = 0 := pow_eq_zero_iff (pow_ne_zero k hp.out.ne_zero) |>.1 (by rw [sub_pow_char_pow, one_pow, ← map_pow, ← map_one f, ← map_sub]; exact congrArg (Ideal.Quotient.mk m) AdjoinRoot.mk_self)
    obtain ⟨Q, e⟩ := X_sub_C_dvd_sub_C_eval (p := R) (a := 1)
    have := congrArg f e
    rw [map_sub, map_mul, map_sub, show f (C 1) = 1 from map_one f, x, zero_mul, show f R = 0 from Ideal.Quotient.eq_zero_iff_mem.2 b, zero_sub, neg_eq_zero] at this
    exact (((padicInt_isUnit_of_not_prime_dvd h).map C).map f).ne_zero this : IsUnit (AdjoinRoot.mk (X ^ p ^ k - C 1) R)).exists_left_inv
  obtain ⟨L, rfl⟩ := AdjoinRoot.mk_surjective L
  exact ⟨L, AdjoinRoot.mk_eq_mk.1 o⟩
theorem k2_alg {M N : Type} [AddCommGroup M] [Module ℤ_[p][X] M] [AddCommGroup N] [Module ℤ_[p][X] N] (σ : M →ₗ[ℤ_[p][X]] N) (δ : ℕ → N) (ν : ℕ → ℤ_[p][X]) (d1 : ∀ k (Q : ℤ_[p][X]), Q • δ k = 0 ↔ X ^ p ^ k - 1 ∣ Q) (d2 : ∀ k, ν k • δ (k + 1) = δ k)
    (Z D : ℕ → Submodule ℤ_[p][X] M) (z : ∀ k, Z k ≤ Z (k + 1) ∧ Z k ≤ D k ∧ Z k ≤ σ.ker ∧ ∀ m, (p : ℤ_[p][X]) • m ∈ D k) (e w : ℕ → M) (R Q P : ℕ → ℤ_[p][X]) (h : ∀ k, (X ^ p ^ k - 1 : ℤ_[p][X]) • e k ∈ Z k ∧ (X ^ p ^ k - 1 : ℤ_[p][X]) • w k ∈ Z k ∧
      w k - (X - 1 : ℤ_[p][X]) • e k ∈ D k ∧ e k - ν k • e (k + 1) ∈ Z (k + 1) ∧ σ (e k) = R k • δ k ∧ σ (w k) = Q k • δ k ∧ (Q k).eval 1 = 0 ∧ σ (w k - (X - 1 : ℤ_[p][X]) • e k) = (p * P k) • δ k) (u : ¬ (p : ℤ_[p]) ∣ (R 0).eval 1) (c : ℤ_[p][X]) :
    ∃ L K : ℕ → ℤ_[p][X], (L 0).eval 1 * (R 0).eval 1 = c.eval 1 ∧ ∀ k, K k • w k - (X - 1 : ℤ_[p][X]) • L k • e k ∈ D k ∧ L k • e k - ν k • L (k + 1) • e (k + 1) ∈ Z (k + 1) ∧ σ (K k • w k) = (c * (X - 1)) • δ k := by
  have ev : ∀ {k} {A : ℤ_[p][X]}, X ^ p ^ k - 1 ∣ A → A.eval 1 = 0 := by rintro _ _ ⟨_, rfl⟩; simp
  have r : ∀ k, X ^ p ^ k - 1 ∣ R k - R (k + 1) := fun k => (d1 k _).1 (by
    have := (z _).2.2.1 (h k).2.2.2.1
    rwa [LinearMap.mem_ker, map_sub, map_smul, (h _).2.2.2.2.1, (h _).2.2.2.2.1, smul_comm, d2, ← sub_smul] at this)
  replace u : ∀ k, ¬ (p : ℤ_[p]) ∣ (R k).eval 1 := Nat.rec u fun k o => sub_eq_zero.1 ((eval_sub _ _ _).symm.trans (ev (r k))) ▸ o
  have q : ∀ k, (X ^ p ^ k - 1 : ℤ_[p][X]) ∣ Q k - (X - 1) * R k - (p : ℤ_[p][X]) * P k := fun k => (d1 k _).1 (by rw [sub_smul, sub_smul, mul_smul, ← (h k).2.2.2.2.2.2.2, map_sub, map_smul, (h _).2.2.2.2.1, (h _).2.2.2.2.2.1, sub_self])
  choose y hy using fun k => show X - C 1 ∣ P k from dvd_iff_isRoot.2 (by simpa [(h k).2.2.2.2.2.2.1, hp.out.ne_zero] using ev (q k))
  choose L A hL using fun k => k2_inv k (u k)
  choose K B hK using fun k => k2_inv k (R := R k + (p : ℤ_[p][X]) * y k) (by simpa [dvd_add_left] using u k)
  refine ⟨fun k => c * L k, fun k => c * K k, by rw [eval_mul, mul_assoc, ← eval_mul, sub_eq_zero.1 (by simpa using ev ⟨_, hL 0⟩ : (L 0 * R 0).eval 1 - 1 = 0), mul_one], fun k => ⟨?_, ?_, ?_⟩⟩
  · convert add_mem (add_mem ((D k).smul_mem (c * L k) (h k).2.2.1) ((D k).smul_mem (c * (L k * B k - K k * A k)) ((z k).2.1 (h k).2.1))) ((z k).2.2.2 ((-c * L k * K k * y k) • w k)) using 1
    linear_combination (norm := module) (c * L k * hK k - c * K k * hL k) • w k
  · obtain ⟨s, hs⟩ := r k
    obtain ⟨t, ht⟩ : (X ^ p ^ k - 1 : ℤ_[p][X]) ∣ X ^ p ^ (k + 1) - 1 := by rw [pow_succ, pow_mul]; exact sub_one_dvd_pow_sub_one _ _
    convert add_mem ((Z _).smul_mem (c * L (k + 1)) (h k).2.2.2.1) ((Z _).smul_mem (c * (L (k + 1) * A k - L k * t * A (k + 1) - L k * L (k + 1) * s)) ((z k).1 (h k).1)) using 1
    linear_combination (norm := module) (c * L (k + 1) * hL k - c * L k * hL (k + 1) - c * L k * A (k + 1) * ht - c * L k * L (k + 1) * hs) • e k
  obtain ⟨s, hs⟩ := q k
  rw [map_smul, (h _).2.2.2.2.2.1, smul_smul, ← sub_eq_zero, ← sub_smul, d1]
  exact ⟨c * (K k * s + (X - 1) * B k), by rw [hy, C_1] at hs; linear_combination c * K k * hs + c * (X - 1) * hK k⟩
abbrev polynomialModuleOfSelfMap {G : Type} (c : G → G) : Module ℤ_[p][X] (G → ℤ_[p]) := .compHom _ (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] c : Module.End _ _)).toRingHom
theorem k2_x {G : Type} (c : G → G) (a : ℤ_[p]) (n : ℕ) (φ : G → ℤ_[p]) (x) : letI := polynomialModuleOfSelfMap (p := p) c; ((C a * X ^ n : ℤ_[p][X]) • φ) x = a * φ (c^[n] x) := by
  change aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] c : Module.End _ _) (C a * X ^ n) φ x = _
  rw [map_mul, map_pow, aeval_C, aeval_X]
  refine congrArg (a * ·) ?_
  induction n generalizing x with
  | zero => rfl
  | succ n i => rw [pow_succ']; exact i _
def k2S {G : Type} (c : G → G) (W : Submodule ℤ_[p] (G → ℤ_[p])) (h : ∀ φ ∈ W, φ ∘ c ∈ W) : letI := polynomialModuleOfSelfMap (p := p) c; Submodule ℤ_[p][X] (G → ℤ_[p]) :=
  letI := polynomialModuleOfSelfMap (p := p) c; ⟨W.toAddSubmonoid, fun Q _ m => aeval_apply_smul_mem_of_le_comap m Q _ h⟩
theorem k2_d (n : ℕ) (n0 : n ≠ 0) (f : ℕ → ℤ_[p]) (i : ℤ) : letI := polynomialModuleOfSelfMap (p := p) fun i : ℤ => i - 1; ((∑ j ∈ Finset.range n, C (f j) * X ^ j : ℤ_[p][X]) • fun i : ℤ => if (n : ℤ) ∣ i then (1 : ℤ_[p]) else 0) i = f (i % n).toNat := by
  letI := polynomialModuleOfSelfMap (p := p) fun i : ℤ => i - 1
  have a := Int.emod_nonneg i (Nat.cast_ne_zero.2 n0)
  have b := Int.emod_lt_of_pos i (Nat.cast_pos.2 n0.bot_lt)
  rw [Finset.sum_smul, Finset.sum_apply, Finset.sum_eq_single (i % n).toNat (fun j m o => ?_) fun o => (o (Finset.mem_range.2 (by omega))).elim] <;> simp only [k2_x, sub_eq_add_neg i, sub_eq_add_neg _ (1 : ℤ), add_right_iterate]
  · simp [a, ← sub_eq_add_neg, Int.dvd_self_sub_emod]
  rw [if_neg fun q => o ?_, mul_zero]
  rw [show i % n = j % n from Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by simpa [sub_eq_add_neg] using q)), Int.emod_eq_of_lt (by omega) (by simpa using m), Int.toNat_natCast]
theorem k2_up {Y : Su p} (l : Lw Y) (V : Subgroup Y.Q) (d g : Y.Q) {e w} (nc : l.IsNormCompatibleCuspidalFamily V d e w) (nK : ∀ x ∈ l.K, d⁻¹ * x * d ∈ l.K) (dV : d ∈ V) (nL : ∀ k, d ^ p ^ k ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k ∧ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ (k + 1) ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k ∧ (∀ x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k, d⁻¹ * x * d ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k) ∧
    (∀ i : ℤ, d ^ i * g * (d ^ i)⁻¹ ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k ⊓ V) ∧ ∑ i ∈ Finset.range (p ^ k), w k (d ^ i * g * (d ^ i)⁻¹) = 0) (un : ¬ (p : ℤ_[p]) ∣ e 0 g) (u : ℤ_[p]) : ∃ e' w' c, l.IsNormCompatibleCuspidalFamily V d e' w' ∧ c * e 0 g = u ∧ (∀ x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ 0 ⊓ V, e' 0 x = c * e 0 x) ∧
      ∀ k ≠ 0, ∀ i < p ^ k, w' k (d ^ i * g * (d ^ i)⁻¹) = if i = 1 then u else if i = 0 then -u else 0 := by
  let _ := polynomialModuleOfSelfMap (p := p) fun x => d⁻¹ * x * d
  let _ := polynomialModuleOfSelfMap (p := p) fun i : ℤ => i - 1
  have it : ∀ (n : ℕ) x, (fun x => d⁻¹ * x * d)^[n] x = (d ^ n)⁻¹ * x * d ^ n := fun n x => by
    induction n with
    | zero => simp
    | succ n i => rw [Function.iterate_succ_apply', i]; group
  have x1 : ∀ (n : ℕ) (φ : Y.Q → ℤ_[p]) x, ((X ^ n : ℤ_[p][X]) • φ) x = φ ((d ^ n)⁻¹ * x * d ^ n) := fun n φ x => by simpa [it] using k2_x (fun x => d⁻¹ * x * d) 1 n φ x
  have x2 : ∀ (a : ℤ_[p]) (n : ℕ) (φ : ℤ → ℤ_[p]) x, ((C a * X ^ n : ℤ_[p][X]) • φ) x = a * φ (x - n) := fun a n φ x => (k2_x _ a n φ x).trans (by simp [sub_eq_add_neg])
  let σ : (Y.Q → ℤ_[p]) →ₗ[ℤ_[p][X]] ℤ → ℤ_[p] := ⟨⟨fun φ i => φ (d ^ i * g * (d ^ i)⁻¹), fun _ _ => rfl⟩, fun Q φ => Q.induction_on' (fun a b s t => by rw [RingHom.id_apply, add_smul, add_smul]; exact congrArg₂ (· + ·) s t) fun n a => funext fun i => by
    rw [← C_mul_X_pow_eq_monomial]; exact (k2_x _ a n φ _).trans (Eq.trans (by rw [it]; group) (x2 a n _ i).symm)⟩
  let H := fun k => CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k ⊓ V
  have nH : ∀ k, ∀ x ∈ H k, d⁻¹ * x * d ∈ H k := fun k x o => ⟨(nL k).2.2.1 x o.1, V.mul_mem (V.mul_mem (V.inv_mem dV) o.2) dV⟩
  let Z := fun (a : ℤ_[p]) k => k2S _ ⟨⟨⟨{φ | ∀ x ∈ H k, a ∣ φ x}, fun s t x o => (s x o).add (t x o)⟩, fun _ _ => dvd_zero _⟩, fun c _ s x o => (s x o).mul_left c⟩ fun φ s x o => s _ (nH k x o)
  have gl : ∀ {B : Subgroup Y.Q} {φ} (Q : ℤ_[p][X]), (∀ x ∈ B, d⁻¹ * x * d ∈ B) → IsClassKillingSubgroup l.K B φ → IsClassKillingSubgroup l.K B (Q • φ) := fun {B} _ Q n m => ⟨m.1, (k2S _ ⟨⟨⟨{φ | A.P.OrdinarySubgroupMapCondition B φ ∧ ∀ d ∈ l.K, φ d = 0}, fun s t => ⟨⟨s.1.1.add t.1.1, fun a x b y => by
    simp [s.1.2 a x b y, t.1.2 a x b y, add_add_add_comm]⟩, fun x o => by simp [s.2 x o, t.2 x o]⟩⟩, ⟨continuousOn_const, by simp⟩, by simp⟩, fun c _ s => ⟨⟨s.1.1.const_smul c, fun a x b y => by simp [s.1.2 a x b y, mul_add]⟩, fun x o => by simp [s.2 x o]⟩⟩
    fun φ s => ⟨⟨s.1.1.comp (by fun_prop) n, fun a x b y => (congrArg φ (by group)).trans (s.1.2 _ (n a x) _ (n b y))⟩, fun x o => s.2 _ (nK x o)⟩).smul_mem Q m.2⟩
  have pe : ∀ {k B φ}, H k ≤ B → IsClassKillingSubgroup l.K B φ → (X ^ p ^ k - 1 : ℤ_[p][X]) • φ ∈ Z 0 k := fun {k B φ} le m x o => by
    have a := le ⟨(nL k).1, V.pow_mem dV _⟩
    have := m.2.1.2 _ a _ (mul_mem (mul_mem (inv_mem a) (le o)) a)
    rw [← mul_assoc, mul_inv_cancel_left, m.2.1.2 _ (le o) _ a] at this
    rw [sub_smul, one_smul, Pi.sub_apply, x1, zero_dvd_iff]
    linear_combination -this
  have p0 := fun k => pow_ne_zero k hp.out.ne_zero
  have rp : ∀ {k φ}, (X ^ p ^ k - 1 : ℤ_[p][X]) • φ ∈ Z 0 k → σ φ = (∑ j ∈ Finset.range (p ^ k), C (σ φ j) * X ^ j : ℤ_[p][X]) • fun i : ℤ => if ((p ^ k : ℕ) : ℤ) ∣ i then (1 : ℤ_[p]) else 0 := fun {k φ} m => funext fun i => by
    have : Function.Periodic (σ φ) (p ^ k : ℕ) := fun i => by
      have := zero_dvd_iff.1 (m _ ((nL k).2.2.2.1 (i + (p ^ k : ℕ))))
      rw [sub_smul, one_smul, Pi.sub_apply, x1, sub_eq_zero] at this
      exact this.symm.trans (congrArg φ (by generalize p ^ k = n; group))
    rw [k2_d _ (p0 k) fun j => σ φ j, Int.toNat_of_nonneg (Int.emod_nonneg i (Nat.cast_ne_zero.2 (p0 k))), Int.emod_def, mul_comm]
    exact (this.sub_int_mul_eq _).symm
  have xe : ∀ (φ : Y.Q → ℤ_[p]) x, ((X - 1 : ℤ_[p][X]) • φ) x = φ (d⁻¹ * x * d) - φ x := fun φ x => by simpa [sub_smul] using x1 1 φ x
  have ne : ∀ k (φ : Y.Q → ℤ_[p]) x, ((∑ i ∈ Finset.range p, X ^ (i * p ^ k) : ℤ_[p][X]) • φ) x = ∑ i ∈ Finset.range p, φ ((d ^ (i * p ^ k))⁻¹ * x * d ^ (i * p ^ k)) := fun k φ x => by simp only [Finset.sum_smul, Finset.sum_apply, x1]
  have md : ∀ k, w k - (X - 1 : ℤ_[p][X]) • e k ∈ Z p k := fun k x o => by rw [Pi.sub_apply, xe]; exact ((nc k).2.2 x o.2).1 o.1
  choose P hP using fun k (j : ℕ) => md k _ ((nL k).2.2.2.1 j)
  have pe1 := fun k => pe le_rfl (nc k).1
  have pe2 := fun k => pe (k := k) inf_le_left (nc k).2.1
  obtain ⟨L, K, l0, h⟩ := k2_alg σ (fun k i => if ((p ^ k : ℕ) : ℤ) ∣ i then 1 else 0) (fun k => ∑ i ∈ Finset.range p, X ^ (i * p ^ k)) (fun k Q => by
      have z : ((X ^ p ^ k - C 1 : ℤ_[p][X]) • fun i : ℤ => if ((p ^ k : ℕ) : ℤ) ∣ i then (1 : ℤ_[p]) else 0) = 0 := funext fun i => by
        rw [sub_smul, C_1, one_smul, Pi.sub_apply, ← one_mul (X ^ _), ← C_1, x2]; simp only [dvd_sub_self_right, one_mul, sub_self, Pi.zero_apply]
      have mo := monic_X_pow_sub_C (1 : ℤ_[p]) (p0 k)
      refine ⟨fun o => (modByMonic_eq_zero_iff_dvd mo).1 ?_, by rintro ⟨A, rfl⟩; rw [mul_comm, mul_smul, ← C_1, z, smul_zero]⟩
      have s := as_sum_range_C_mul_X_pow' _ ((natDegree_modByMonic_lt Q mo fun e => by simpa using congrArg (eval 1) e).trans_eq natDegree_X_pow_sub_C)
      rw [← modByMonic_add_div Q (X ^ p ^ k - C 1), add_smul, mul_comm, mul_smul, z, smul_zero, add_zero, s] at o
      refine s.trans (Finset.sum_eq_zero fun j m => ?_)
      have := (k2_d _ (p0 k) _ j).symm.trans (congrFun o j)
      rw [← Int.natCast_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 m), Int.toNat_natCast] at this
      simp only [this, Pi.zero_apply, map_zero, zero_mul]) (fun k => funext fun i => by
      rw [show (∑ i ∈ Finset.range p, X ^ (i * p ^ k) : ℤ_[p][X]) = ∑ j ∈ Finset.range (p ^ (k + 1)), C (if p ^ k ∣ j then 1 else 0) * X ^ j from Finset.sum_of_injOn (· * p ^ k) (fun _ _ _ _ => mul_right_cancel₀ (p0 k))
        (fun j m => by simpa [pow_succ', hp.out.pos] using m) (fun j m n => by rw [if_neg fun ⟨c, e⟩ => n ⟨c, by simpa [e, pow_succ, hp.out.pos] using m, (mul_comm _ _).trans e.symm⟩]; simp) (by simp), k2_d _ (p0 _) fun j => if p ^ k ∣ j then 1 else 0]
      simp only [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i (Nat.cast_ne_zero.2 (p0 _)))]
      simp only [Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 (pow_dvd_pow p k.le_succ))]) (Z 0) (Z p)
    (fun k => ⟨fun φ m x o => m x ⟨(nL k).2.1 o.1, o.2⟩, fun φ m x o => (dvd_zero _).trans (m x o), fun φ m => funext fun i => zero_dvd_iff.1 (m _ ((nL k).2.2.2.1 i)), fun φ x _ => by rw [Nat.cast_smul_eq_nsmul]; simp⟩) e w _ _
    (fun k => ∑ j ∈ Finset.range (p ^ k), C (P k j) * X ^ j) (fun k => ⟨pe1 k, pe2 k, md k, fun x o => by rw [Pi.sub_apply, ne, ← ((nc k).2.2 x o.2).2 o.1, sub_self], rp (pe1 k), rp (pe2 k), by simpa [σ, eval_finset_sum] using (nL k).2.2.2.2,
      (rp (by rw [smul_sub, smul_comm _ _ (e k)]; exact sub_mem (pe2 k) (Submodule.smul_mem _ _ (pe1 k)))).trans (by rw [Finset.mul_sum]; exact congrArg (· • _) (Finset.sum_congr rfl fun j _ => (congrArg (C · * _) (hP k j)).trans (by simp [mul_assoc])))⟩)
    (by simpa [σ] using un) (C u)
  refine ⟨fun k => L k • e k, fun k => K k • w k, (L 0).eval 1, fun k => ⟨gl _ (nH k) (nc k).1, gl _ (nL k).2.2.1 (nc k).2.1, fun x o => ⟨fun m => by simpa only [Pi.sub_apply, xe] using (h k).1 x ⟨m, o⟩,
    fun m => by simpa only [Pi.sub_apply, ne, zero_dvd_iff, sub_eq_zero] using (h k).2.1 x ⟨m, o⟩⟩⟩, by simpa [σ] using l0, fun x o => ?_, fun k n i o => ?_⟩
  · obtain ⟨A, q⟩ := X_sub_C_dvd_sub_C_eval (p := L 0) (a := 1)
    have := zero_dvd_iff.1 ((Z 0 0).smul_mem A (pe1 0) x o)
    rw [smul_smul, pow_zero, pow_one, mul_comm, ← C_1, ← q, sub_smul, Pi.sub_apply, sub_eq_zero] at this
    simpa using this.trans (by simpa using k2_x (fun x => d⁻¹ * x * d) ((L 0).eval 1) 0 (e 0) x)
  have := congrFun (h k).2.2 i
  rw [show C u * (X - 1) = ∑ j ∈ Finset.range (p ^ k), C (if j = 1 then u else if j = 0 then -u else 0) * X ^ j by
    obtain ⟨m, q⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow n hp.out.one_lt)
    simp [q, Finset.sum_range_succ', mul_sub, sub_eq_add_neg, mul_add], k2_d _ (p0 k) fun j => if j = 1 then u else if j = 0 then -u else 0, ← Int.natCast_mod, Nat.mod_eq_of_lt o, Int.toNat_natCast] at this
  exact zpow_natCast d i ▸ this
end ProPGrothendieck.CurveTowers.W
