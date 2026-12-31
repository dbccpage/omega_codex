import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Main
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.LevelLaw

namespace ConjugateThetaModels.J

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Fld}
  {e : Qb →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem exists_nsmul_mem_lattice_of_isRat {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ StandardLattice₂ g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem exists_conjugate_theta_function (s : InSiegelHalfSpace₂ Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), InSiegelHalfSpace₂ Ω' ∧
    Hol Ω' 1 F ∧ (∀ l ∈ StandardLattice₂ g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, IsLevelTransformationLaw Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := exists_isLevelTransformationLaw_graph s σ
  obtain ⟨a, a1, a2⟩ := dense_isRat.exists_mem_open (isOpen_ne_fun s.hol.continuous
    (continuous_const (y := 0))) (Function.ne_iff.1 s.Th_ne)
  obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_lattice_of_isRat a1
  have mo : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ StandardLattice₂ g → (k * n) • a ∈ StandardLattice₂ g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, u2⟩, u3⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (u2 a (by rw [mul_comm]; exact mo _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, v4⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nsmul_inv_natCast_smul₂ (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (v4 c (mo n hm)) (u3 c hm))
  have e1 := (v3 ((4 * m) • c) (mo n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := exists_int_sym_of_mem_lattice (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), ThetaTorsionValues.ex_congr (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ThetaTorsionValues.sym_smul_left] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, ThetaTorsionValues.sym_smul_right, hi]
      push_cast
      ring), ThetaTorsionValues.ex_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have mo' : ∀ {a}, n • a ∈ StandardLattice₂ g → (n * (m * (4 * m))) • a ∈ StandardLattice₂ g := fun e => by
    rw [mul_comm]
    exact mo _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (mo' ha)).1, fun b hb =>
    (v3 a (mo' ha)).2 b (mo' hb)⟩⟩
  obtain ⟨l, b1, y, b2, e⟩ := v2 x hx
  exact ⟨l, b1, _, nsmul_mem b2 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem exists_sign_tr_of_isLevelTransformationLaw (s : InSiegelHalfSpace₂ Ω) (p : ∀ l ∈ StandardLattice₂ g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : IsLevelTransformationLaw Ω σ F n U) {b} (hb : b ∈ StandardLattice₂ g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ StandardLattice₂ g → tr 1 b F x = ε * F x := by
  obtain ⟨u1, u2, u3⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := u2 b hb
  obtain ⟨k, rfl⟩ := PeriodLatticeBasis.mem_standardLattice_iff_exists_lat.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, a4, e⟩ := u2 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nsmul_inv_natCast_smul₂ hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.tr_lat k) a)
  rw [tr, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (u3 a a3).1,
    (u3 _ (nsmul_mem a1 n)).2 a a3, (u3 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have m2 := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (lat k) = β, U a = y, n • l₂ = l₃ at c1 m m2 ⊢
  obtain ⟨i, hi⟩ := exists_int_sym_of_mem_lattice m a4
  obtain ⟨j, hj⟩ := exists_int_sym_of_mem_lattice m m2
  obtain ⟨o, ho⟩ := exists_int_sym_of_mem_lattice m2 a4
  rw [tr, add_add_add_comm, ← smul_add, p _ (add_mem a4 m2), p _ a4, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← ThetaTorsionValues.ex_add, ← ThetaTorsionValues.ex_add]
  congr 1
  refine ThetaTorsionValues.ex_congr (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, ThetaTorsionValues.sym_add_left, ThetaTorsionValues.sym_add_right, ThetaTorsionValues.sym_smul_left,
    ThetaTorsionValues.sym_smul_right, hi, hj, ho, ThetaTorsionValues.sym_swap (a := l₃) (b := y)]
  push_cast
  ring

theorem conj_th (h : InSiegelHalfSpace₂ Ω) (σ : RingAut ℂ) : ∃ Ω' F, InSiegelHalfSpace₂ Ω' ∧ Sec Ω' (IntegralVectors₂ _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g), (∀ l ∈ IntegralVectors₂ _, U l ∈ IntegralVectors₂ _) ∧ ∀ a, N • a ∈ IntegralVectors₂ _ →
      σ (ThetaSeriesValue Ω (re a)) = F (re (U a)) ∧
        ∀ b, N • b ∈ IntegralVectors₂ _ → σ (ex (sy a b : ℚ)) = ex (sy (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, x2⟩, k⟩ := exists_conjugate_theta_function h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_lattice_of_isRat x1
    refine ⟨tr 1 (re b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := exists_sign_tr_of_isLevelTransformationLaw h p m0 hU (re_mem_realLattice_iff.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ x2]
    · refine Continuous.ext_on dense_isRat (h1.tr s _).continuous (h1.smul _).continuous
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_lattice_of_isRat hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := exists_sign_tr_of_isLevelTransformationLaw h p (by positivity) hU (re_mem_realLattice_iff.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ x2]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, u2⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := exists_rat_restriction_of_mapsTo_lattice u1
    have e : ∀ a b : RationalVectorPair (Fin g), ((sy a b : ℚ) : ℂ) = (sym (re a) (re b) : ℝ) := fun a b => by
      simp [sym, sy, re, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (u2 _ (nsmul_re_mem_Ln_iff.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (u2 _ (nsmul_re_mem_Ln_iff.2 ha)).2 _ (nsmul_re_mem_Ln_iff.2 hb)]⟩⟩

theorem algebraicThetaWithGaloisLaw_of_continuous {c E θ} {Φ : Gal M →* AddMonoid.End (RationalVectorPair (Fin g) ⧸ IntegralVectors₂ (Fin g))} (h : ComplexPlaceModel e Ω c E θ)
    (hc : c ≠ 0) (k : Lc E θ Φ)
    (u : ∃ m, ∀ g : Gal M, InertAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicThetaWithGaloisLaw E θ Φ := by
  refine ⟨fun r hr => ThetaRelations₂.of_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.th] using thetaRelations_theta_re h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_aut e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3⟩ := conj_th h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [tr, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.th, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ConjugateThetaModels.J
