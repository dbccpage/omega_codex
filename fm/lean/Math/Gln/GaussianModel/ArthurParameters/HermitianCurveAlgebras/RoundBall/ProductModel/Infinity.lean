import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.GeneratedLineBundle

namespace ArthurParameters.Spectator.Round.Plane

open Function Filter Line Polynomial

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {c q n : ℕ} {P : Plane k K c} {x a b ε : K} {L M : P.Line} {j : ℤ} {β : Side}

theorem mem_of_isIntegral {A : Subalgebra k K} (h : IsIntegral A x) (m : a ∈ A) (e : a * x = 1) : x ∈ A := by
  have l := (algebraMap_isIntegral_iff.2 (integralClosure.AlgebraIsIntegral (R := A) (A := K))).isLocalHom fun _ _ e => Subtype.ext congr(($e).1)
  obtain ⟨z, E⟩ := (l.1 ⟨a, m⟩ (.of_mul_eq_one (⟨x, h⟩ : integralClosure A K) (Subtype.ext e))).exists_left_inv
  exact left_inv_eq_right_inv (congrArg Subtype.val E) e ▸ z.2

theorem eventually_pow_mem {Λ : Subalgebra k K} {w : Kˣ} (hw : w⁻¹.1 ∈ Λ) (hx : w⁻¹.1 ^ c * x ∈ Λ) (int : IsIntegral Λ x) (h : IsIntegral Λ (w * x ^ n)) :
    ∀ᶠ m in atTop, x ^ m ∈ Λ := by
  have up {c x} (h : w⁻¹.1 ^ c * x ∈ Λ) : ∀ᶠ m in atTop, w⁻¹.1 ^ m * x ∈ Λ := eventually_atTop.2 ⟨c, fun m l => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
    rw [pow_add, mul_assoc]; exact Λ.mul_mem (pow_mem hw m) h⟩
  let B : Subalgebra Λ K :=
    { carrier := {x | ∀ᶠ m in atTop, w⁻¹.1 ^ m * x ∈ Λ}
      algebraMap_mem' r := up (c := 0) (by simp)
      add_mem' a b := (a.and b).mono fun _ h => by rw [mul_add]; exact add_mem h.1 h.2
      mul_mem' a b := let ⟨m, a, b⟩ := (a.and b).exists; up (c := m + m) (by rw [pow_add, mul_mul_mul_comm]; exact Λ.mul_mem a b) }
  have le : Algebra.adjoin Λ {x, w * x ^ n} ≤ B := Algebra.adjoin_le (Set.pair_subset (up hx) (B.mul_mem (up (c := 1) (by simp)) (B.pow_mem (up hx) n)))
  obtain ⟨s, e⟩ := fg_adjoin_of_finite (R := Λ) (Set.toFinite {x, w * x ^ n}) (by simp [int, h])
  obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 fun _ h => le (e.le (Submodule.subset_span h))).exists
  refine eventually_atTop.2 ⟨n * m, fun r l => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  have : (w * x ^ n) ^ m * x ^ r ∈ Algebra.adjoin Λ {x, w * x ^ n} := Subalgebra.mul_mem _ (pow_mem (Algebra.subset_adjoin (by simp)) _) (pow_mem (Algebra.subset_adjoin (by simp)) _)
  have := Submodule.span_induction (p := fun x _ => w⁻¹.1 ^ m * x ∈ Λ) hm (by simp) (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
    (fun r _ _ a => by rw [mul_smul_comm]; exact Λ.mul_mem r.2 a) (e.ge this)
  rwa [← mul_assoc, ← mul_pow, Units.inv_mul_cancel_left, ← pow_mul, ← pow_add] at this

theorem inv_mem : P.w⁻¹.1 ∈ (-P.h₁) (.inf, β) := by simpa using w_on (P := P) (α := .inf) (β := β) (n := -1) (j := 1) (j' := 0) (by simp)

theorem one_h₁ : 1 ∈ P.h₁.Γ := S_le_Γ (P.one zero_le_one le_rfl)

theorem inv_regular : P.w⁻¹.1 ∈ (0 : P.Line) (.inf, β) := mul_one P.w⁻¹.1 ▸ Line.mul_mem inv_mem (mem_Γ.1 one_h₁ _)

theorem inv_pow_mem (h : x ∈ P.S j 0) : P.w⁻¹.1 ^ j.toNat * x ∈ (0 : P.Line) (.inf, β) :=
  mul_mem (pow_on inv_mem _) (mem_Γ.1 (S_le_Γ (P.mono (j' := j.toNat) (m' := 0) h) rfl) _)

theorem affine_mem {α} (n : α ≠ .inf) (j : ℤ) : 1 ∈ (j • P.h₁) (α, β) := by
  simpa using w_on (P := P) (α := α) (β := β) (n := 0) (j := 0) (j' := j) (by cases α <;> simp at n ⊢)

variable (P) in
def Large (b : K) : Prop := ∀ A : Subalgebra k K, IsIntegral A b → IsIntegral A P.w.1

theorem Large.pow (h : P.Large b) (l : 0 < n) : P.Large (b ^ n) := fun A i => h A (i.of_pow l)

theorem Large.mem (h : P.Large b) {A : Subalgebra k K} (hb : b ∈ A) (hw : P.w⁻¹.1 ∈ A) : P.w.1 ∈ A :=
  mem_of_isIntegral (h A (isIntegral_algebraMap (x := (⟨b, hb⟩ : A)))) hw P.w.inv_mul

theorem Large.ample (h : P.Large b) (hb : b ∈ L.Γ) (one : 1 ∈ L.Γ) : ∃ n : ℕ, 1 ∈ ((n : ℤ) • L - P.h₁).Γ := by
  have up {i x} (n : ℕ) (h : x ∈ ((n : ℤ) • L) i) : ∀ᶠ m : ℕ in atTop, x ∈ ((m : ℤ) • L) i := eventually_atTop.2 ⟨n, fun m l =>
    Nat.le_induction h (fun _ _ h => mul_one x ▸ mul_mem h (mem_Γ.1 one i)) m l⟩
  refine ((eventually_all.2 fun (α, β) => ?_).exists (f := atTop)).imp fun _ => mem_Γ.2
  obtain rfl | ne := eq_or_ne α .inf
  · let A : Subalgebra k K :=
      { carrier := {x | ∀ᶠ m : ℕ in atTop, x ∈ ((m : ℤ) • L) (.inf, β)}
        algebraMap_mem' r := up 0 (Line.cast (L := 0) ((P.ring _).algebraMap_mem r))
        add_mem' a b := (a.and b).mono fun _ h => add_mem h.1 h.2
        mul_mem' a b := let ⟨m, a, b⟩ := (a.and b).exists; up (m + m) (mul_mem a b) }
    exact (h.mem (A := A) (up 1 (Line.cast (mem_Γ.1 hb _))) (up 0 (Line.cast inv_regular))).mono fun _ h => P.w.mul_inv ▸ mul_mem h inv_mem
  · exact (up (i := (α, β)) 0 (Line.cast one_mem)).mono fun _ h => mul_one (1 : K) ▸ mul_mem h (affine_mem ne (-1))

def cut (ε a b : K) : Fin 3 → K := ![ε * a, ε * b + (1 - ε), ε]

theorem Large.eventually_gens (h : P.Large b) (eq : b ^ q + b = a ^ (q + 1)) (pos : 0 < q) (idem : IsIdempotentElem ε) (ha : a ∈ P.S j 0) (hb : b ∈ P.S j 0)
    (hε : ε ∈ P.S j 0) (unit : IsUnit b) (dvd : ∃ f : k[X], f ≠ 0 ∧ ∃ j, ∃ z ∈ P.S j 0, b * z = aeval P.w.1 f) : ∀ᶠ n : ℕ in atTop, ∃ L : P.Line, Gens L (cut ε a b ^ n) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subalgebra k K, ∀ x, x ∈ Λ ↔ ∀ β (p : P.Point (.inf, β)), P.w⁻¹.1 ∈ p.ideal → x ∈ p.ring :=
    ⟨⨅ (β) (p : P.Point (.inf, β)) (_ : P.w⁻¹.1 ∈ p.ideal), p.ring, by simp [Algebra.mem_iInf]⟩
  have π {β} : P.w⁻¹.1 ∈ (0 : P.Line) (.inf, β) := inv_regular
  have hw := (hΛ _).2 fun _ p _ => p.mem_ring π
  have pole {j x} (h : x ∈ P.S j 0) := (hΛ _).2 fun _ p _ => p.mem_ring (inv_pow_mem h)
  obtain ⟨z, inv⟩ := unit.exists_right_inv
  obtain ⟨d, hz⟩ : ∃ d, P.w⁻¹.1 ^ d * z ∈ Λ := by
    obtain ⟨f, n, j, x, m, e⟩ := dvd
    refine ⟨j.toNat, (hΛ _).2 fun β p h => ?_⟩
    have poly (f : k[X]) : aeval P.w⁻¹.1 f ∈ P.ring (.inf, β) := Algebra.adjoin_singleton_le (S := P.ring _) π (aeval_mem_adjoin_singleton k _)
    refine ⟨_, poly f.reverse, fun z => p.one ?_, Set.mem_of_eq_of_mem ?_ (mul_mem (pow_on π f.natDegree) (inv_pow_mem m))⟩
    · rw [← f.reverse.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, Submodule.add_mem_iff_right _ (p.mul h (poly _)), Algebra.algebraMap_eq_smul_one] at z
      exact (Submodule.smul_mem_iff _ (by simpa)).1 z
    let _ := P.w.invertible
    have r : aeval P.w⁻¹.1 f.reverse * P.w ^ f.natDegree = b * x := (eval₂_reverse_mul_pow (algebraMap k K) P.w.1 f).trans e.symm
    have u : P.w.1 ^ f.natDegree * P.w⁻¹.1 ^ f.natDegree = 1 := by rw [← mul_pow, P.w.mul_inv, one_pow]
    linear_combination P.w⁻¹.1 ^ j.toNat * (P.w⁻¹.1 ^ f.natDegree * (z * r + x * inv) - z * aeval P.w⁻¹.1 f.reverse * u)
  have w : P.w.1 ∈ Algebra.adjoin Λ {b} := h.mem (A := (Algebra.adjoin Λ {b}).restrictScalars k) (Algebra.self_mem_adjoin_singleton Λ b) ((Algebra.adjoin Λ {b}).algebraMap_mem ⟨_, hw⟩)
  have int : IsIntegral Λ z := by
    obtain ⟨f, e⟩ := Algebra.adjoin_mem_exists_aeval Λ b (Subalgebra.mul_mem _ (pow_mem w d) (algebraMap_mem _ (⟨_, hz⟩ : Λ)))
    replace e : aeval b f = z := e.trans (by change _ * (_ * z) = z; rw [← mul_assoc, ← mul_pow, P.w.mul_inv, one_pow, one_mul])
    let _ := invertibleOfRightInverse b z inv
    exact ⟨(1 - X * f).reverse, by nontriviality Λ; rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero] <;> simp,
      (eval₂_reverse_eq_zero_iff (algebraMap Λ K) b _).2 (by simp [← aeval_def, e, inv])⟩
  obtain ⟨n, hn⟩ : ∃ n, IsIntegral Λ (P.w * z ^ n) := Algebra.adjoin_induction (p := fun x _ => ∃ n, IsIntegral Λ (x * z ^ n))
    (by rintro _ rfl; exact ⟨1, by simp [inv, isIntegral_one]⟩) (fun r => ⟨0, isIntegral_algebraMap.mul (int.pow 0)⟩)
    (fun _ _ _ _ ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert (a.mul (int.pow n)).add (b.mul (int.pow m)) using 1; ring⟩)
    (fun _ _ _ _ ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert a.mul b using 1; ring⟩) w
  have iε : IsIntegral Λ ε := ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C _), by simp [← aeval_def, mul_sub, idem.eq]⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' pos
  have az : (a * z) ^ (q + 2) = z * (1 + z ^ q) := calc
    _ = z * (b * z) ^ (q + 1) + b * z * z ^ (q + 1) := by linear_combination -z ^ (q + 2) * eq
    _ = _ := by rw [inv]; ring
  have one := isIntegral_one.add (int.pow q)
  have small {x c n} (a : P.w⁻¹.1 ^ c * x ∈ Λ) (i : IsIntegral Λ x) (h : IsIntegral Λ (P.w * x ^ n)) := eventually_pow_mem (x := ε * x) (c := j.toNat + c) (n := n) hw
    (by rw [pow_add, mul_mul_mul_comm]; exact Λ.mul_mem (pole hε) a) (iε.mul i) (by rw [mul_pow, mul_left_comm]; exact (iε.pow n).mul h)
  filter_upwards [small (x := a * z) (c := j.toNat + d) (n := (q + 2) * n) (by rw [pow_add, mul_mul_mul_comm]; exact Λ.mul_mem (pole ha) hz)
    (.of_pow (n := q + 2) (by omega) (az ▸ int.mul one)) (by rw [pow_mul, az, mul_pow, ← mul_assoc]; exact hn.mul (one.pow n)), small hz int hn] with n A B
  have mem (l) : cut ε a b l ∈ (((j.toNat + j.toNat : ℕ) : ℤ) • P.h₁).Γ := S_le_Γ (j := (j.toNat + j.toNat : ℕ)) (m := 0) <| by
    fin_cases l
    exacts [P.mul' hε ha, add_mem (P.mul' hε hb) (sub_mem (P.one (by omega) le_rfl) (P.mono hε)), P.mono hε]
  refine exists_gens fun (α, β) p => ?_
  by_cases zero : 1 ∈ p.zero P.h₁
  · obtain rfl : α = .inf := by_contra fun n => p.one (by simpa using zero 1 (Line.cast (affine_mem n (-1))))
    have π := one_mul P.w⁻¹.1 ▸ zero _ inv_mem
    obtain ⟨r, hr, nr, A⟩ := (hΛ _).1 A β p π
    obtain ⟨s, hs, ns, B⟩ := (hΛ _).1 B β p π
    have E (l) : (cut ε a b ^ n) l * (r * s * (ε * z + (1 - ε)) ^ n) = r * s * ![ε * (a * z), 1, ε * z] l ^ n := by
      rw [mul_left_comm, Pi.pow_apply, ← mul_pow]
      congr 2
      fin_cases l <;> simp [cut]
      exacts [by linear_combination a * (z - 1) * idem.eq, by linear_combination (b - 1) * (z - 1) * idem.eq + ε * inv, by linear_combination (z - 1) * idem.eq]
    refine ⟨r * s * (ε * z + (1 - ε)) ^ n, fun l => ?_, 1, by rw [E]; simpa using p.prime hr hs nr ns⟩
    rw [E]
    fin_cases l
    exacts [mul_right_comm r _ s ▸ mul_mem A hs, by simpa using mul_mem (N := 0) hr hs, (mul_assoc r s _).symm ▸ mul_mem hr B]
  obtain ⟨l, ne⟩ : ∃ l, cut ε a b l ∉ p.zero (((j.toNat + j.toNat : ℕ) : ℤ) • P.h₁) := by
    by_contra! H
    have one := one_pow (M := K) _ ▸ pow_Γ (one_h₁ (P := P)) (j.toNat + j.toNat)
    exact p.pow_ne one_h₁ zero (2 * (j.toNat + j.toNat)) (Set.mem_of_eq_of_mem (by simp [cut]; linear_combination (b - 1) * idem.eq)
      (Submodule.add_mem _ (p.zero_mul (H 1) (sub_mem one (mem 2))) (p.zero_mul (H 2) one)))
  obtain ⟨σ, m, ne⟩ := not_forall₂.1 (p.pow_ne (mem l) ne n)
  exact ⟨σ, fun l => mul_mem (mem_Γ.1 (pow_Γ (mem l) n) _) m, l, ne⟩

variable [Infinite k] (s : P.Part)

theorem Large.dot_pos (h : P.Large b) (g : Gens L ![a, b, 1]) : 0 < s.dot P.h₂ L := by
  obtain ⟨n, h⟩ := h.ample (g.mem 1) (g.mem 2)
  exact pos_of_mul_pos_right ((s.dot_comm P.h₁ _ ▸ s.dot_pos).trans_le (by simpa using s.dot_le gen₂ h)) n.cast_nonneg

theorem Large.dot_le {a' b' : K} (h : P.Large b) (g : Gens L ![a, b, 1]) (g' : Gens M ![a', b', 1]) (l : 2 ≤ q) (eq : b ^ q + b = a ^ (q + 1))
    (eq' : b' ^ q + b' = a' ^ (q + 1)) (hx : x ∈ P.S j 0) (unit : IsUnit x) (e : (a ^ q ^ 2 - a) * x = a' ^ q ^ 2 - a') : s.dot P.h₂ L ≤ s.dot P.h₂ M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' l
  have one {L : P.Line} (h : 1 ∈ L.Γ) (n : ℕ) : 1 ∈ ((n : ℤ) • L).Γ := one_pow (M := K) n ▸ pow_Γ h n
  have mem {L : P.Line} {a b : K} (g : Gens L ![a, b, 1]) : b ^ (d + 2) + b ∈ (((d + 2 : ℕ) : ℤ) • L).Γ :=
    add_mem (pow_Γ (g.mem 1) _) (mul_one b ▸ mul_Γ (g.mem 1) (one (g.mem 2) (d + 1)))
  have mem' {L : P.Line} {a b : K} (g : Gens L ![a, b, 1]) := sub_mem (pow_Γ (mem g) (d + 1)) (one (one (g.mem 2) _) _)
  let f (b : K) := (b ^ (d + 2) + b) * ((b ^ (d + 2) + b) ^ (d + 1) - 1) ^ (d + 3)
  obtain ⟨n, ample⟩ := h.ample (g.mem 1) (g.mem 2)
  have span (m : ℕ) : Spans ![(d + 2 : ℤ) ^ 3 • L, (m : ℤ) • L] ![f b, 1] := by
    refine .of_points (Fin.forall_fin_two.2 ⟨mul_Γ (N := (d + 2 : ℤ) ^ 3 • L) (mem g) (pow_Γ (mem' g) _), one (g.mem 2) m⟩) fun _ p => ?_
    by_cases z : 1 ∈ p.zero L
    swap; · exact ⟨1, by simpa using p.pow_ne (g.mem 2) z m⟩
    have nb : b ∉ p.zero L := fun y => by
      have : a ∈ p.zero L := not_not.1 fun n => p.pow_ne (x := a) (g.mem 0) n (d + 2 + 1) <| by
        rw [← eq, ← one_mul (_ + b)]; exact p.zero_mul z (mem g)
      simpa [Fin.exists_fin_succ, this, y, z] using g.point p
    have A : b ^ (d + 2) + b ∉ p.zero (((d + 2 : ℕ) : ℤ) • L) := fun y => p.pow_ne (g.mem 1) nb (d + 2) <| by
      simpa using sub_mem y (p.zero_mul z (mul_Γ (g.mem 1) (one (g.mem 2) d) rfl))
    refine ⟨0, fun y => p.mul_ne (mem g) (pow_Γ (mem' g) _) A (p.pow_ne (mem' g) (fun y => p.pow_ne (mem g) A (d + 1) ?_) (d + 3))
      (Set.mem_of_eq_of_mem (mul_one (f b)).symm (p.zero_mul (L := (d + 2 : ℤ) ^ 3 • L) y one_Γ))⟩
    simpa using add_mem y (p.zero_mul z (one (g.mem 2) (d ^ 2 + 3 * d + 1)))
  have := s.dot_nonneg gen₂ ((span ((d + 2) ^ 3 + (d + 3) * (j.toNat * n))).mem_of (x := x ^ (d + 3)) (M := (d + 2 : ℤ) ^ 3 • (M - L)) (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    (by rw [Ne, (unit.pow _).mul_left_eq_zero]; exact s.ne_zero)
  · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (d + 2 : ℝ) ^ 3) (by simpa using this) (by positivity))
  · rw [Matrix.cons_val_zero, Matrix.cons_val_zero, show x ^ (d + 3) * f b = f b' by
      have (a : K) : a ^ (d + 2 + 1) * ((a ^ (d + 2 + 1)) ^ (d + 1) - 1) ^ (d + 3) = (a ^ (d + 2) ^ 2 - a) ^ (d + 3) := by rw [← mul_pow]; congr 1; ring
      simp only [f, eq, eq', this]; rw [← e, mul_pow, mul_comm]]
    exact mul_Γ (mem g') (pow_Γ (mem' g') _)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_Γ (pow_Γ (mul_one x ▸ mul_Γ (S_le_Γ (P.mono (j' := j.toNat) (m' := 0) hx) rfl) (one ample j.toNat) rfl) _) (one (g'.mem 2) ((d + 2) ^ 3))

end ArthurParameters.Spectator.Round.Plane
