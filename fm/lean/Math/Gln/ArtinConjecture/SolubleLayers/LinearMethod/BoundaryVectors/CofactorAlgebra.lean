import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingDefs
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open IsUltrametricDist
namespace ArtinSoluble.L.Vec.BoundaryCofactorAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [DecidableEq ι] {o : ι}

section
variable {A B : Type} [CommRing A] [CommRing B]

theorem map_thin (f : A →+* B) (a b : ι → A) (l) : f (thin o a b l) = thin o (fun i => f (a i)) (fun i => f (b i)) l := by
  unfold thin; split_ifs <;> simp

variable (J : ℕ → Ideal A) (J0 : J 0 = ⊤) (Jm : ∀ a b c, c ≤ a + b → J a * J b ≤ J c) {θ : A} {ξ y : ι → A}
  (hθ : θ ∈ J (4 * (p + 1))) (hξ : ∀ i, ξ i ∈ J 3) (hy : ∀ i, y i ∈ J 3)
include J0 Jm hθ hξ hy

theorem dominant₀ (p0 : (p : A) = 0) (hu : ∀ l, thin o (ξ · ^ p) y l - (if l = o then θ else 0) ∈ J (6 * (p + 1)))
    (hv : ∀ l, thin o ξ (y · ^ p) l - (if l = o then θ else 0) ∈ J (6 * (p + 1))) (l) :
    θ ^ p * ((ξ l ^ p) ^ p) ^ p ∈ J (p * (3 * p ^ 2 + 4 * (p + 1)) + 1) ∧ θ ^ 1 * (y l ^ p) ^ p ∈ J (1 * (3 * p ^ 2 + 4 * (p + 1)) + 1) := by
  have p2 := hp.out.two_le
  obtain ⟨F, hF⟩ : ∃ F : A →+* A, ∀ x, x ^ p = F x :=
    ⟨.mk' (powMonoidHom p) fun a b => by simp [add_pow_prime_eq hp.out, p0], fun _ => rfl⟩
  have mul {a b c x y} (h : x ∈ J a) (k : y ∈ J b) (l : c ≤ a + b) : x * y ∈ J c := Jm a b c l (Ideal.mul_mem_mul h k)
  have fr {a x} (h : x ∈ J a) : F x ∈ J (p * a) := hF x ▸
    Nat.rec (motive := fun n => x ^ n ∈ J (n * a)) (by simp [J0]) (fun n ih => by rw [pow_succ]; exact mul ih h (Nat.succ_mul n a).le) p
  have th {a b c} {x y : ι → A} (h : ∀ i, x i ∈ J a) (k : ∀ i, y i ∈ J b) (e : c ≤ a + b) : thin o x y l ∈ J c := by
    unfold thin; split_ifs
    exacts [mul (h _) (k _) e, add_mem (mul (h _) (k _) e) (mul (h _) (k _) e)]
  have cm (x y : ι → A) (l) : thin o x y l = thin o y x l := by unfold thin; split_ifs <;> ring
  have key (k : ℕ) (k0 : 0 < k) (θ : A) (r s : ι → A) (hθ : θ ∈ J (k * (4 * (p + 1)))) (hs : ∀ i, s i ∈ J (k * 3))
      (hu : ∀ l, thin o r s l - (if l = o then θ else 0) ∈ J (k * (6 * (p + 1))))
      (hv : ∀ l, thin o r (fun i => F (F (s i))) l - (if l = o then F θ else 0) ∈ J (p * (k * (6 * (p + 1))))) :
      θ * F (F (s l)) ∈ J (k * (3 * p ^ 2 + 4 * (p + 1)) + 1) := by
    have e : k * 2 ^ 2 ≤ k * p ^ 2 := by gcongr
    have := Nat.zero_le (k * p)
    refine (congrArg (· ∈ J _) ?_).mp (add_mem (sub_mem (th hs hv (by linarith)) (th (fun i => fr (fr (hs i))) hu (by linarith)))
      (mul (c := k * (3 * p ^ 2 + 4 * (p + 1)) + 1) (fr hθ) (hs l) (by linarith)))
    by_cases c : l = o <;> simp only [thin, c, ↓reduceIte] <;> ring
  simp only [hF, pow_one] at hu hv ⊢
  have u2 (l) := fr (fr (hu l))
  have v1 (l) := fr (hv l)
  simp only [map_sub, map_thin, apply_ite F, map_zero] at u2 v1
  exact ⟨key p (by omega) _ (fun i => F (F (y i))) _ (fr hθ) (fun i => fr (hξ i)) (fun l => by rw [cm]; exact v1 l) fun l => by rw [cm]; exact u2 l,
    key 1 one_pos θ (fun i => F (ξ i)) y (by simpa) hy (by simpa) (by simpa)⟩

theorem dominant (I : Ideal A) (p0 : (p : A) ∈ I) (hu : ∀ l, thin o (ξ · ^ p) y l - (if l = o then θ else 0) ∈ J (6 * (p + 1)) ⊔ I)
    (hv : ∀ l, thin o ξ (y · ^ p) l - (if l = o then θ else 0) ∈ J (6 * (p + 1)) ⊔ I) (l) :
    θ ^ p * ((ξ l ^ p) ^ p) ^ p ∈ J (p * (3 * p ^ 2 + 4 * (p + 1)) + 1) ⊔ I ∧ θ ^ 1 * (y l ^ p) ^ p ∈ J (1 * (3 * p ^ 2 + 4 * (p + 1)) + 1) ⊔ I := by
  simp only [← Ideal.mem_quotient_iff_mem_sup, map_sub, map_thin, map_mul, map_pow, apply_ite (Ideal.Quotient.mk I), map_zero] at hu hv ⊢
  exact dominant₀ (fun n => (J n).map (Ideal.Quotient.mk I)) (by simp only [J0, Ideal.map_top])
    (fun a b c h => (Ideal.map_mul _ _ _).ge.trans (Ideal.map_mono (Jm a b c h))) (Ideal.mem_map_of_mem _ hθ)
    (fun i => Ideal.mem_map_of_mem _ (hξ i)) (fun i => Ideal.mem_map_of_mem _ (hy i)) (Ideal.Quotient.eq_zero_iff_mem.2 p0) hu hv l
end

variable [Fintype ι]

theorem geom_mul {A : Type} [CommRing A] (c : ι → A) :
    (1 - ∑ j, MvPowerSeries.C (c j) * .X j) * Ring.inverse (1 - ∑ j, MvPowerSeries.C (c j) * .X j) = 1 :=
  Ring.mul_inverse_cancel _ (by simp [MvPowerSeries.isUnit_iff_constantCoeff])

theorem map_kap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : Matrix ι ι A) (m) : f (Symbol.kap c m) = Symbol.kap (c.map f) m := by
  rw [Symbol.kap, map_mul, f.map_det, ← MvPowerSeries.coeff_map, map_prod]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun i _ => inv_unique ?_ (geom_mul _)))
  simpa using congrArg (MvPowerSeries.map f) (geom_mul (c i))

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A]

theorem norm_kap {c : Matrix ι ι A} {B : ℝ} (B0 : 0 ≤ B) (h : ∀ i j, ‖c i j‖ ≤ B) (m) : ‖Symbol.kap c m‖ ≤ B ^ (Fintype.card ι + m.degree) := by
  have one (m : ι →₀ ℕ) : ‖MvPowerSeries.coeff (R := A) m 1‖ ≤ B ^ m.degree := by
    rw [MvPowerSeries.coeff_one]; split_ifs with e <;> simp [e, B0]
  rw [pow_add]
  refine norm_mul_le_of_le ?_ (Finset.prod_induction _ (fun f => ∀ m, ‖MvPowerSeries.coeff (R := A) m f‖ ≤ B ^ m.degree) (fun f g a b m => ?_) one (fun i _ m => ?_) m)
  · rw [Matrix.det_apply]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
    rw [norm_units_zsmul]
    exact (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _).trans (by simp))
  · rw [MvPowerSeries.coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x k => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 k, map_add, pow_add]; exact norm_mul_le_of_le (a _) (b _)
  have e := geom_mul (c i)
  generalize Ring.inverse (1 - ∑ j, MvPowerSeries.C (c i j) * .X j) = f at e ⊢
  rw [one_sub_mul, sub_eq_iff_eq_add, Finset.sum_mul] at e
  induction m using WellFoundedLT.induction with | _ m ih
  rw [e, map_add, map_sum]
  refine (norm_add_le_max _ _).trans (max_le (one m) (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_))
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  split_ifs with k
  · obtain ⟨m, rfl⟩ := exists_add_of_le k
    simpa [pow_add] using norm_mul_le_of_le (h i j) (ih m (CompatibilityTheory.lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))))
  · simp [B0]

theorem exists_ball (S : ι → Subring A) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : ∃ (O : Type) (_ : CommRing O) (v : O →+* A) (J : ℕ → Ideal O),
    (∀ x i, v x ∈ S i) ∧ (∀ x, ‖v x‖ ≤ 1) ∧ (∀ a, (∀ i, a ∈ S i) → ‖a‖ ≤ 1 → ∃ x, v x = a) ∧ (∀ n x, x ∈ J n ↔ ‖v x‖ ≤ r ^ n) ∧
    J 0 = ⊤ ∧ ∀ a b c, c ≤ a + b → J a * J b ≤ J c := by
  let O : Subring A := {
    carrier := {a | (∀ i, a ∈ S i) ∧ ‖a‖ ≤ 1}, one_mem' := by simp, zero_mem' := by simp, neg_mem' := by simp
    mul_mem' := fun a b => ⟨fun i => mul_mem (a.1 i) (b.1 i), by simpa using norm_mul_le_of_le a.2 b.2⟩
    add_mem' := fun a b => ⟨fun i => add_mem (a.1 i) (b.1 i), (norm_add_le_max _ _).trans (max_le a.2 b.2)⟩ }
  let J (n : ℕ) : Ideal O := {
    carrier := {x | ‖x.1‖ ≤ r ^ n}, zero_mem' := by simp [r0.le]
    add_mem' := fun {x y} a b => (norm_add_le_max x.1 y.1).trans (max_le a b)
    smul_mem' := fun c _ h => (norm_mul_le_of_le c.2.2 h).trans (one_mul _).le }
  exact ⟨O, inferInstance, O.subtype, J, fun x => x.2.1, fun x => x.2.2, fun a h k => ⟨⟨a, h, k⟩, rfl⟩, fun _ _ => .rfl,
    eq_top_iff.2 fun x _ => x.2.2, fun a b c h => Ideal.mul_le.2 fun x hx y hy =>
      (norm_mul_le_of_le (a₁ := x.1) hx hy).trans (pow_add r a b ▸ pow_le_pow_of_le_one r0.le r1.le h)⟩

theorem exists_cof [CompleteSpace A] (S : ι ⊕ ι → Subring A) (cl : ∀ i, IsClosed (S i : Set A)) {r : ℝ} (r0 : 0 < r) (r1 : r < 1)
    {T T' ω h : A} {ξ y : ι → A} {W z : ι ⊕ ι → A} (mem : ∀ k, T ∈ S k ∧ T' ∈ S k ∧ ω ∈ S k ∧ h ∈ S k ∧ (∀ i, ξ i ∈ S k) ∧ ∀ i, y i ∈ S k)
    (mW : ∀ i k, W i ∈ S k) (mz : ∀ i, ∀ k ≠ i, z i ∈ S k) (nω : ‖ω‖ ≤ 1) (nh : ‖h‖ ≤ 1) (nW : ∀ i, ‖W i‖ ≤ 1)
    (eT : T' * T = 1) (eω : ω ^ (p - 1) = -1) (eh : 2 * h = 1) (nT : ‖T‖ ≤ r ^ (4 * (p + 1))) (nT' : ‖T'‖ ≤ (r ^ (4 * (p + 1)))⁻¹)
    (np : ‖(p : A)‖ ≤ (r ^ (4 * (p + 1))) ^ p ^ 3) (nξ : ∀ i, ‖ξ i‖ ≤ r ^ 3) (ny : ∀ i, ‖y i‖ ≤ r ^ 3)
    (zl : ∀ i, z (.inl i) * ((ξ i ^ p) ^ p) ^ p = 1 ∧ ‖z (.inl i)‖ ≤ (r ^ (p * (3 * p ^ 2)))⁻¹)
    (zr : ∀ i, z (.inr i) * (y i ^ p) ^ p = 1 ∧ ‖z (.inr i)‖ ≤ (r ^ (1 * (3 * p ^ 2)))⁻¹)
    (hl : ∀ l, ‖W (.inl l) - 1 - (thin o (ξ · ^ p) y l + thin o ξ (y · ^ p) l)‖ ≤ r ^ (6 * (p + 1)))
    (hr : ∀ l, ‖W (.inr l) - 1 - ω * (thin o (ξ · ^ p) y l - thin o ξ (y · ^ p) l)‖ ≤ r ^ (6 * (p + 1))) :
    ∃ c, Symbol.IsCof S (fun i => W i - centre o T i) c ∧ ∀ i j, ‖c i j‖ ≤ ((r ^ (4 * (p + 1))) ^ p ^ 3)⁻¹ := by
  have p2 := hp.out.two_le
  obtain ⟨O, _, v, J, vS, v1, up, hJ, J0, Jm⟩ := exists_ball S r0 r1
  have le {n} : r ^ n ≤ 1 := pow_le_one₀ r0.le r1.le
  obtain ⟨T, rfl⟩ := up T (by simp [mem]) (nT.trans le)
  obtain ⟨ω, rfl⟩ := up ω (by simp [mem]) nω
  obtain ⟨h, rfl⟩ := up h (by simp [mem]) nh
  obtain ⟨ω', eω⟩ : ∃ x, v x * v ω = 1 := ⟨-ω ^ (p - 2), by
    rw [map_neg, map_pow, neg_mul, ← pow_succ, show p - 2 + 1 = p - 1 by omega, eω, neg_neg]⟩
  choose ξ' eξ using fun i => up (ξ i) (by simp [mem]) ((nξ i).trans le)
  choose y' ey using fun i => up (y i) (by simp [mem]) ((ny i).trans le)
  choose W' eW using fun i => up (W i) (mW i) (nW i)
  let I := Ideal.span {(p : O)} ⊔ Ideal.span (Set.range fun i => W' i - centre o T i)
  have gen (i) : W' i - centre o T i ∈ I := Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have vc (i) : v (centre o T i) = centre o (v T) i := by unfold centre; split_ifs <;> simp
  have vm (x) {a : A} {b} (k : ‖a‖ ≤ b) : ‖v x * a‖ ≤ b := by simpa using norm_mul_le_of_le (v1 x) k
  have uv (l) (s x : O) (e : v x = v h * (thin o (ξ · ^ p) y l + thin o ξ (y · ^ p) l + v s * v ω * (thin o (ξ · ^ p) y l - thin o ξ (y · ^ p) l))) :
      x - (if l = o then h * T else 0) ∈ J (6 * (p + 1)) ⊔ I := by
    refine Submodule.mem_sup.2 ⟨_, (hJ _ _).2 ?_, _, I.mul_mem_left h (add_mem (gen (.inl l)) (I.mul_mem_left s (gen (.inr l)))), sub_add_cancel _ _⟩
    refine (congrArg norm ?_).trans_le (vm (-h) ((norm_add_le_max _ _).trans (max_le (hl l) (vm s (hr l)))))
    by_cases c : l = o <;> simp [centre, c, e, eW] <;> ring
  have D := dominant (o := o) (θ := h * T) (ξ := ξ') (y := y') J J0 Jm (Ideal.mul_mem_left _ _ ((hJ _ _).2 nT)) (by simpa [hJ, eξ]) (by simpa [hJ, ey]) I
    (Ideal.mem_sup_left (Ideal.subset_span rfl))
    (fun l => uv l ω' _ (by simp only [map_thin, map_pow, eξ, ey, eω]; linear_combination -thin o (ξ · ^ p) y l * eh))
    fun l => uv l (-ω') _ (by simp only [map_thin, map_pow, eξ, ey, map_neg, neg_mul, eω]; linear_combination -thin o ξ (y · ^ p) l * eh)
  suffices H : ∀ i, ∃ c : ι ⊕ ι → A, (∀ j, ∀ k ≠ i, c j ∈ S k) ∧ (c ⬝ᵥ fun i => W i - centre o (v T) i) = 1 ∧
      ∀ j, ‖c j‖ ≤ ((r ^ (4 * (p + 1))) ^ p ^ 3)⁻¹ by
    choose c a b d using H; exact ⟨c, ⟨a, b⟩, d⟩
  intro i
  obtain ⟨k, kp, x, hx, z1, z2⟩ : ∃ k ≤ p, ∃ x, (h * T) ^ k * x ∈ J (k * (3 * p ^ 2 + 4 * (p + 1)) + 1) ⊔ I ∧ z i * v x = 1 ∧
      ‖z i‖ ≤ (r ^ (k * (3 * p ^ 2)))⁻¹ := by
    rcases i with i | i
    exacts [⟨p, le_rfl, _, (D i).1, by simpa only [map_pow, eξ] using zl i⟩, ⟨1, by omega, _, (D i).2, by simpa only [map_pow, ey] using zr i⟩]
  obtain ⟨N, N1, N2, N3⟩ : ∃ N, (∀ k ≠ i, N ∈ S k) ∧ N * v ((h * T) ^ k * x) = 1 ∧ ‖N‖ ≤ (r ^ (k * (3 * p ^ 2 + 4 * (p + 1))))⁻¹ :=
    ⟨(v 2 * T') ^ k * z i, fun k e => mul_mem (pow_mem (mul_mem (vS _ _) (mem k).2.1) _) (mz i k e),
      by rw [map_mul, map_pow, map_mul, mul_mul_mul_comm, z1, ← mul_pow, mul_mul_mul_comm, map_ofNat, eh, eT]; simp,
      (norm_mul_le_of_le ((_root_.norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (vm 2 nT') k)) z2).trans_eq (by ring)⟩
  have big : (r ^ (4 * (p + 1))) ^ p ^ 3 ≤ r ^ (k * (3 * p ^ 2 + 4 * (p + 1)) + 1) := by
    rw [← pow_mul]; refine pow_le_pow_of_le_one r0.le r1.le ?_
    linarith [Nat.mul_le_mul_right (3 * p ^ 2 + 4 * (p + 1)) kp, Nat.mul_le_mul_right (p ^ 3) p2, Nat.mul_le_mul_right (p ^ 2) p2, Nat.mul_le_mul_right p p2]
  generalize k * (3 * p ^ 2 + 4 * (p + 1)) = E at hx N3 big
  rw [← sup_assoc, sup_of_le_left (a := J _) (by rw [Ideal.span_singleton_le_iff_mem, hJ, map_natCast]; exact np.trans big)] at hx
  obtain ⟨e, he, _, ha, E⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
  have lt : ‖N * v e‖ < 1 := (norm_mul_le_of_le N3 ((hJ _ _).1 he)).trans_lt (by rwa [pow_succ, inv_mul_cancel_left₀ (by positivity)])
  refine ⟨fun j => (∑' n, (N * v e) ^ n) * N * v (a j), fun j k c =>
    mul_mem (mul_mem (tsum_mem (cl k) fun n => pow_mem (mul_mem (N1 k c) (vS _ _)) _) (N1 k c)) (vS _ _), ?_, fun j => ?_⟩
  · simp only [← E, map_add, map_sum, map_mul, map_sub, eW, vc, mul_add N] at N2
    simp only [dotProduct, mul_assoc, ← Finset.mul_sum]
    rw [eq_sub_of_add_eq' N2, geom_series_mul_neg _ lt]
  · refine (norm_mul_le_of_le (norm_mul_le_of_le (norm_tsum_le_of_forall_le fun n =>
      (_root_.norm_pow_le _ n).trans (pow_le_one₀ (norm_nonneg _) lt.le)) N3) (v1 _)).trans ?_
    rw [one_mul, mul_one]
    exact inv_anti₀ (by positivity) (big.trans (pow_le_pow_of_le_one r0.le r1.le (Nat.le_succ _)))

end ArtinSoluble.L.Vec.BoundaryCofactorAlgebra
