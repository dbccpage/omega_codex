import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.IwahoriExponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FunctionalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PlaceOfEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanInertiaFiltration

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.Local (lr Has)
namespace Auto

theorem val (S : Finset Nat.Primes) (c : Nat.Primes → ℤ) (p : Nat.Primes) : padicValRat p (∏ l ∈ S, ((l : ℕ) : ℚ) ^ c l) = if p ∈ S then c p else 0 := by
  have := Fact.mk p.2
  have n (l : Nat.Primes) : ((l : ℕ) : ℚ) ^ c l ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
  induction S using Finset.induction_on with
  | empty => simp
  | insert l S hl ih =>
    have := Fact.mk l.2
    rw [Finset.prod_insert hl, padicValRat.mul (n l) (Finset.prod_ne_zero_iff.2 fun l _ => n l), ih, padicValRat.zpow, padicValRat.of_nat]
    by_cases h : p = l
    · subst h; simp [hl]
    · simp [h, padicValNat_primes (Nat.Primes.coe_nat_injective.ne h)]

theorem core (res : MainTheorems₃.Result) [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] {Y β μ ε} {Q : ℕ} (hY : Has Y (sys β)) (w : WeakFunctionalEquation (β ·) μ Q ε) : Adelic Y β Q ∧ ε = I ^ ⌊μ.sum.re⌋ * ∏ᶠ v, EpsilonFactors₂.root Y v := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have api := Local.s_lr ℚ (res.1.1.2 ℚ).1
  obtain ⟨ev, ⟨μ', N, ε', E⟩, pr⟩ := (res.2.product ℚ).2.2 Y _ hY
  have qe (p) : q (e p) = (p : ℕ) := by rw [q, (he p).1]
  have se (p) : sys β (e p) = β p := by rw [sys, (he p).1]
  have E' : EpsilonFactors₂.HasRationalFunctionalEquation (fun p => lr (sys β) (e p)) μ' N ε' := by
    obtain ⟨⟨D, r⟩, m, hN, hε, T, Λ, d, f, P⟩ := E
    exact ⟨⟨D, fun p => r _⟩, m, hN, hε, T, Λ, d, f, fun s hs => by simpa only [Function.comp_def, qe] using e.hasProd_iff.2 (P s hs)⟩
  obtain ⟨hβ, rfl, rfl, rfl⟩ := s_uniq _ _ _ _ _ _ _ _ (WeakFunctionalEquation.of_eqn E') w
    ((e.injective.tendsto_cofinite.eventually hY.2).mono fun p h => ((api.sat Y _ hY).2 _ _ h).trans (se p))
  obtain ⟨k, hk, hN, hε⟩ := pr _ _ _ E
  have l : lr (sys β) = sys β := funext (e.surjective.forall.2 fun p => (congrFun hβ p).trans (se p).symm)
  have c (p) : EpsilonFactors₂.cond Y (e p) = Q.factorization p := by
    have fin : {p | EpsilonFactors₂.cond Y (e p) ≠ 0}.Finite := (e.injective.tendsto_cofinite.eventually ev).mono fun _ h => h.1
    rw [← finprod_comp_equiv e, finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ (fun p h => by by_contra z; exact h (by simp at z; simp [z]))] at hN
    have : (Q : ℚ) = ∏ l ∈ fin.toFinset, ((l : ℕ) : ℚ) ^ EpsilonFactors₂.cond Y (e l) := Rat.cast_injective (α := ℝ) (by simpa [qe] using hN)
    have t := val fin.toFinset (fun l => EpsilonFactors₂.cond Y (e l)) p
    rw [← this, padicValRat.of_nat, ← Nat.factorization_def _ p.2] at t
    rw [t]
    split_ifs with z
    · rfl
    · simpa using z
  refine ⟨⟨hY, l, e.surjective.forall.2 fun p => by rw [c, (he p).1], fun R p t hR => ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := Local.PlaceOfEmbedding₆.place t
    obtain ⟨p', rfl⟩ := e.surjective v
    obtain rfl : p' = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 (EpsilonFactors₂.CondK.mem_place hv)))
    have := (res.2.exponent R ℚ hR Y _ hY p' t _ hv).2
    rw [l, se, c] at this
    exact_mod_cast this.symm
  · rw [hε, hk]; simp

theorem shifts_re (κ : ArchimedeanType) (e m : ℕ) : ∀ x ∈ κ.shifts e m, 0 ≤ x.re := by
  intro x hx
  cases κ with
  | hol w =>
    rcases Multiset.mem_add.1 hx with hx | hx
    · obtain ⟨j, hj, hx⟩ := Multiset.mem_bind.1 hx
      have : (0 : ℝ) ≤ m - 2 * j := by have := Multiset.mem_range.1 hj; exact_mod_cast (by omega : (0 : ℤ) ≤ m - 2 * j)
      have : 0 ≤ (((m : ℂ) - 2 * j) * w / 2).re := by simp; positivity
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact this
      · rw [Multiset.mem_singleton.1 hx, add_re, one_re]; linarith
    · split_ifs at hx
      · rw [Multiset.mem_singleton.1 hx, natCast_re]; positivity
      · simp at hx
  | maass t =>
    rw [ArchimedeanType.shifts] at hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [add_re, natCast_re]; simp

theorem sign_eq {κ N} {χ : DirichletCharacter ℂ N} {f b e ξ} (h : Normal κ χ f b e ξ) : sign κ e ξ = I ^ ⌊(κ.shifts e 1).sum.re⌋ * ξ := by
  obtain ⟨e1, p⟩ := h.parity
  rw [sign]
  congr 1
  cases κ with
  | hol w =>
    obtain rfl : e = 0 := by
      by_contra c
      obtain rfl : e = 1 := by omega
      exact h.ne (funext fun z => by have := congrFun p z; simp [ArchimedeanType.refl] at this; simpa using (by linear_combination this / 2 : f z = 0))
    have : ((ArchimedeanType.hol w).shifts 0 1).sum.re = (w + 1 : ℤ) := by simp [ArchimedeanType.shifts]; ring
    rw [this, Int.floor_intCast]; simp [ArchimedeanType.k]
  | maass t =>
    have : ((ArchimedeanType.maass t).shifts e 1).sum.re = (2 * e : ℕ) := by simp [ArchimedeanType.shifts, Multiset.range_succ, Nat.mod_eq_of_lt (Nat.lt_succ_of_le e1)]; ring
    rw [this, Int.floor_natCast, zpow_natCast, pow_mul]; simp [ArchimedeanType.k]
end Auto
open GeneralLinearForms.ClassicalNewforms.Auto

theorem s_auto (B : Base) (h11 : All St_eqn) (h21 : B.St_pow) (h32 : Table) : St_auto := fun res _ κ N χ f b e ξ h => by
  have eta {Y} (hY : Has Y (sys (roots χ b))) : Adelic Y (roots χ b) N ∧ ξ = ∏ᶠ v, EpsilonFactors₂.root Y v :=
    (core res hY (h11 κ N χ h.pos f b e ξ h).1).imp_right fun x => mul_left_cancel₀ (zpow_ne_zero _ I_ne_zero) ((sign_eq h).symm.trans x)
  refine ⟨?_, fun sq => ?_⟩
  · obtain ⟨ρ, -, hρ, -⟩ := B.form κ N χ f b h.toIsEigen
    exact (B.aut res 2 ρ _ hρ).imp fun Y y => eta y.1
  rintro rfl
  obtain ⟨hb, pw⟩ := h21.1 κ N f b e ξ sq h
  have bd {p : ℕ} (hp : p.Prime) (d : p ∣ N) (m) : p * b p ^ 2 = 1 ∧ sym m (roots (1 : DirichletCharacter ℂ N) b p) = {b p ^ m} := by
    have := hb p (Nat.mem_primeFactors.2 ⟨hp, d, h.pos.ne'⟩)
    rw [Symm.roots_bad _ _ (MulChar.map_nonunit _ (by rwa [ZMod.isUnit_prime_iff_not_dvd hp, not_not])), if_neg (by rintro z; simp [z] at this), Symm.single]
    exact ⟨this, rfl⟩
  have gd {p : ℕ} (hp : p.Prime) (d : ¬p ∣ N) (m) : let β := sym m (roots (1 : DirichletCharacter ℂ N) b p); β.card = m + 1 ∧ β.prod = 1 ∧ ∀ z ∈ β, ‖z‖ = 1 := by
    have o : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).2 d)
    obtain ⟨x, y, -, xy, r⟩ := Symm.roots_good 1 b (o ▸ one_ne_zero)
    have n := (h32 κ N 1 f b e ξ h).2 p hp d
    rw [r] at n ⊢
    refine ⟨by rw [Symm.pair_range]; simp, Symm.pair_prod (xy.trans o) m, fun z hz => ?_⟩
    rw [Symm.pair_range] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    simp [n x (by simp), n y (by simp)]
  obtain ⟨pl, he⟩ := rational_places_aux_one
  let g (v : Pl ℚ) : ℂ := if Ideal.absNorm v.asIdeal ∣ N then -√(Ideal.absNorm v.asIdeal : ℝ) * b (Ideal.absNorm v.asIdeal) else 1
  have key (m) (hm : m ≥ 1) : ∃ ε Λ Y, Complete (fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) (κ.shifts e m) (N ^ m) ε Λ ∧
      Adelic Y (fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) (N ^ m) ∧ Y.r = 1 ∧ ε = I ^ ⌊(κ.shifts e m).sum.re⌋ * ∏ᶠ v, EpsilonFactors₂.root Y v ∧ ∀ v, EpsilonFactors₂.root Y v = g v ^ m := by
    obtain ⟨ε, Λ, hε, C, -⟩ := pw m hm
    obtain ⟨σ, ir, hσ⟩ := h21.2.2 κ N f b e ξ m sq h
    obtain ⟨Y, hY, rk, one⟩ := B.aut res _ σ (fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) hσ
    obtain ⟨A, r⟩ := core (μ := κ.shifts e m) (ε := ε) (Q := N ^ m) res hY ⟨⟨m + 1, fun p => by
      have p1 : (1 : ℝ) < √((p : ℕ) : ℝ) := Real.lt_sqrt_of_sq_lt (by exact_mod_cast p.2.one_lt)
      by_cases d : (p : ℕ) ∣ N
      · obtain ⟨x, y⟩ := bd p.2 d m
        have n : ((p : ℕ) : ℝ) * ‖b p‖ ^ 2 = 1 := by simpa using congrArg norm x
        have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
        have n1 : ‖b p‖ ≤ 1 := by by_contra c; nlinarith [not_le.1 c, sq_nonneg ‖b p‖]
        simp only [y, Multiset.card_singleton, Multiset.mem_singleton, forall_eq, norm_pow]
        exact ⟨by omega, pow_ne_zero _ (by rintro z; simp [z] at x), (pow_le_one₀ (norm_nonneg _) n1).trans_lt p1⟩
      · obtain ⟨x, -, y⟩ := gd p.2 d m
        exact ⟨x.le, fun z hz => ⟨norm_ne_zero_iff.1 (y z hz ▸ one_ne_zero), y z hz ▸ p1⟩⟩⟩, shifts_re κ e m, by have := h.pos; positivity, by rcases hε with rfl | rfl <;> simp,
      0, Λ, C.1, C.2.1, fun s hs => by
      convert C.2.2 s hs using 1
      · rfl
      rw [SelbergMembership.ig, Multiset.prod_map_inv, Multiset.map_zero, Multiset.prod_zero, mul_one, ofReal_natCast, div_mul_eq_div_div_swap, div_eq_mul_inv _ (Multiset.prod _)]⟩
    refine ⟨ε, Λ, Y, C, A, one ir, r, pl.surjective.forall.2 fun p => ?_⟩
    obtain ⟨n, F, x⟩ := Y
    obtain rfl : n = 1 := one ir
    have L := (Local.s_lr ℚ (res.1.1.2 ℚ).1).congr (FunctorialLifts₂.sat (F 0)) (sys fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) (hY.2.mono fun v s => by
      obtain ⟨c, hc, s⟩ := (Local.LocalInverseRoots.sat_iff hY.1).1 s
      rw [s, FunctorialLifts₂.sat_eq (hc 0)]; simp)
    have L := congrFun (L.trans A.2.1) (pl p)
    have rk : (F 0).n = m + 1 := by simpa [RealIsobaricSum.rank] using rk
    have eg := Local.LocalInverseRoots.eigen hY 0
    obtain ⟨lo, iw, -⟩ := res.2.product ℚ
    simp only [sys, (he p).1] at L
    simp only [EpsilonFactors₂.root, g, (he p).1, Fin.prod_univ_one]
    split_ifs with d
    · simpa only [q, (he p).1] using bad lo iw eg rk (by simpa [q, (he p).1] using (bd p.2 d m).1) (L.trans (bd p.2 d m).2)
    · rw [one_pow]; exact good lo iw eg (by rw [L, rk, (gd p.2 d m).1]) (by rw [L, (gd p.2 d m).2.1])
  intro m hm
  obtain ⟨-, -, Y₁, -, A₁, -, -, r₁⟩ := key 1 le_rfl
  obtain ⟨ε, Λ, Y, C, A, one, hε, r⟩ := key m hm
  simp only [Symm.one, pow_one] at A₁ r₁
  have fin : Function.HasFiniteMulSupport (EpsilonFactors₂.root Y₁) := ((res.2.product ℚ).2.2 Y₁ _ A₁.1).1.mono fun _ x => x.2
  refine ⟨⟨Λ, ?_⟩, Y, A, one, ?_⟩
  · rw [(eta A₁.1).2, finprod_pow fin]
    simpa only [hε, r, r₁] using C
  · rintro v _ rfl
    simp only [r, g, ite_pow, one_pow]

end GeneralLinearForms.ClassicalNewforms
