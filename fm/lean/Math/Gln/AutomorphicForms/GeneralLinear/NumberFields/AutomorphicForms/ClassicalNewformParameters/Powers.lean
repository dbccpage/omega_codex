import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricPowerParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.LocalTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.LevelConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.ArtinCharacterData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Pow
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal
variable {κ : ArchimedeanType} {N : ℕ} {f b e ξ}

theorem param {B : Base} (hs : B.St_sym) (sq : Squarefree N) (h : Normal κ (1 : DirichletCharacter ℂ N) f b e ξ) (m : ℕ) : ∃ σ : Rep B.Z (m + 1), Schur σ ∧ (∀ t, σ (B.Z.real t) = 1) ∧
    (∀ᶠ p in cofinite, (σ (B.θ p)).1.charpoly.roots = sym m (roots (1 : DirichletCharacter ℂ N) b p)) ∧ (∀ p ∈ N.primeFactors, p * b p ^ 2 = 1) ∧
    ∃ ε, B.Data (trc σ) (fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) (κ.shifts e m) (m * N.factorization ·) ε := by
  obtain ⟨ρ, s, ev, one⟩ := B.form κ N 1 f b h.toIsEigen
  obtain ⟨T, r, k, q, n, i⟩ := exists_sym m
  have s' (t) : (T.comp ρ) (B.Z.real t) = 1 := (congrArg T (s t)).trans (map_one T)
  obtain ⟨bad, D⟩ := hs κ N f b e ξ ρ m _ sq h ev (isChar_traceCharacter (T.comp ρ)) (fun t => by rw [trc, trc, s', map_one]) fun z => k (ρ z)
  refine ⟨T.comp ρ, ⟨m.succ_pos, fun M c => ?_⟩, s', ev.mono fun p x => x ▸ r _, fun p x => (bad ⟨p, Nat.prime_of_mem_primeFactors x⟩ (Nat.dvd_of_mem_primeFactors x)).1, D⟩
  by_cases o : N = 1
  · refine i.2 M fun g => ?_
    obtain ⟨z, x⟩ := one o _ (n g)
    exact show Commute M (T (q g)).1 from x ▸ c z
  · obtain ⟨p, P, d⟩ := Nat.exists_prime_and_dvd o
    exact (spin_schur ((T.comp ρ).comp ((B.j ⟨p, P⟩).comp (.inr _ _))) (bad ⟨p, P⟩ d).2).2 M fun g => c _

theorem sym_conj {x y : ℂ} (a : ‖x‖ ≤ 1) (c : ‖y‖ ≤ 1) (h : x * y = 1) (m : ℕ) : (sym m {x, y}).map conj = sym m {x, y} := by
  have n : ‖x‖ = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg x]
  obtain rfl : y = conj x := (eq_inv_of_mul_eq_one_right h).trans (inv_eq_conj n)
  conv_rhs => rw [Multiset.pair_comm]
  simp [-Multiset.insert_eq_cons, Symm.pair]

theorem powers {B : Base} (hd : B.St_data) (hs : B.St_sym) : Powers := fun κ N f b e ξ sq h => by
  obtain ⟨_, -, -, -, bad, _, D1⟩ := param hs sq h 1
  refine ⟨bad, fun m m1 => ?_⟩
  obtain ⟨σ, i, s, -, -, ε, D⟩ := param hs sq h m
  obtain ⟨-, r, Λ, n, z, fe, ok⟩ := (hd _ _ _ _ _ _ (isChar_traceCharacter σ) D).2 fun t => by rw [trc, trc, s, map_one]
  obtain rfl : r = 0 := Nat.cast_eq_zero.1 (z.symm.trans (mean_zero σ i s (by omega)))
  obtain ⟨_, r1⟩ := D1.2.1.roots
  have fin : ∀ᶠ p : Nat.Primes in cofinite, ¬(p : ℕ) ∣ N :=
    (Subtype.val_injective.tendsto_cofinite.eventually N.divisors.eventually_cofinite_notMem).mono fun p n d => n (Nat.mem_divisors.2 ⟨d, h.pos.ne'⟩)
  have re := (EpsilonFactors₂.eqnApi.uniq (EpsilonFactors₂.eqnApi.star D.2.1) D.2.1 (fin.mono fun p n => by
    have u := MulChar.one_apply (R' := ℂ) ((ZMod.isUnit_prime_iff_not_dvd p.2).2 n)
    obtain ⟨x, y, -, a, c⟩ := Symm.roots_good (1 : DirichletCharacter ℂ N) b (u ▸ one_ne_zero)
    have := (r1 p).2
    simp only [Symm.one, c] at this ⊢
    exact sym_conj (this x (by simp)).2 (this y (by simp)).2 (a.trans u) m)).2.2.2
  refine ⟨ε, Λ, mul_self_eq_one_iff.1 ?_, ⟨ok.order.1, fe, fun s x => ?_⟩, ok.zeros⟩
  · nth_rw 2 [← re]
    rw [mul_conj', D.2.1.norm]; simp
  have Q := Conv.prod_fact (pow_ne_zero m h.pos.ne')
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul] at Q
  convert ok.euler s (by linarith) using 1
  · rfl
  simp only [GeneralLinearForms.B.LFunctionData.L, Q, SelbergMembership.ig, Multiset.prod_map_inv, Multiset.replicate_zero, Multiset.map_zero, Multiset.prod_zero, mul_one]
  rw [Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), ofReal_natCast, show ((1 / 2 : ℝ) : ℂ) * s = s / 2 by push_cast; ring, div_mul_eq_div_div_swap, div_eq_mul_inv (Λ s)]

theorem quarter (hA : AtkinLehner) (hl : LevelIsConductor) (hp : Powers) : NoQuarter := fun N f sq h => by
  have : NeZero N := ⟨sq.ne_zero⟩
  refine (Submodule.eq_bot_iff _).1 (Submodule.span_eq_bot.2 ?_) f (hA.span (κ := .maass 0) (χ := 1) (NeZero.pos N) (by simpa [IsForm] using h))
  rintro _ ⟨M, d, m, ψ, g, a, -, c, new, -⟩
  obtain rfl := (DirichletCharacter.changeLevel_eq_one_iff m).1 c
  obtain ⟨x, b, e, ξ, h⟩ := hA.normal new
  exfalso
  by_cases o : M = 1
  · obtain ⟨g, ex, l⟩ := Match.adelic h.toIsEigen (.inr rfl)
    refine Link.ST.minkowski_noAlgebraicEigenformLevelOne_holds g (by_contra fun ne => ?_) (FiniteCoverTheory.Rational.isAlgebraic (by simpa using ex))
    obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal _ ne
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := ⟨P, max.isPrime, fun z => g.level_ne_bot (le_bot_iff.1 (z ▸ le))⟩
    exact (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).ne_one (Nat.dvd_one.1 (o ▸ (l v).1.1 (Ideal.dvd_iff_le.2 le)))
  obtain ⟨p, hP, d⟩ := Nat.exists_prime_and_dvd o
  have k := (hp _ M _ b e ξ (sq.squarefree_of_dvd m) h).1 p (Nat.mem_primeFactors.2 ⟨hP, d, h.pos.ne'⟩)
  obtain ⟨E, _, _, _, r, -, -, A, -⟩ := hl _ M _ _ b e ξ h (.inr rfl)
  obtain ⟨v, hv⟩ := RationalAutomorphy.place
  obtain ⟨n, i⟩ := hv ⟨p, hP⟩
  obtain ⟨⟨P, _, _⟩⟩ := (v ⟨p, hP⟩).asIdeal.nonempty_primesOver (S := 𝓞 E)
  obtain ⟨σ, s⟩ := FiniteCoverTheory.Forms.AllPrimesCuspForms.exists_frob P (v ⟨p, hP⟩).asIdeal
  obtain ⟨w, q⟩ := (A p P hP ‹_› (by simpa using (P.mem_of_liesOver (v ⟨p, hP⟩).asIdeal _).1 i)).2 σ (by rw [n] at s; exact s)
  rw [Symm.roots_bad _ b (MulChar.map_nonunit _ fun u => (ZMod.isUnit_prime_iff_not_dvd hP).1 u d), if_neg fun z => by simp [z] at k] at q
  have := Artin.norm_root (A := (r σ).val.toLin'.restrict w) (orderOf_pos σ).ne' (z := b p) (by
    ext1 y
    rw [Module.End.pow_restrict]
    exact Subtype.ext (by simp [← Matrix.toLin'_pow, ← Units.val_pow_eq_pow_val, ← map_pow])) (by simp [q])
  have k := congrArg norm k
  simp [this, hP.ne_one] at k

end Pow

theorem s_pow (B : Base) (hA : AtkinLehner) (hd : B.St_data) (hm : B.St_match) (hs : B.St_sym) : B.St_pow :=
  ⟨Pow.powers hd hs, Pow.quarter hA hm.1 (Pow.powers hd hs), fun _ _ _ _ _ _ m sq h => (Pow.param hs sq h m).imp fun _ k => ⟨Cuspidal.UnitaryCharacterTheory.schur_irr k.1, k.2.2.1⟩⟩

end GeneralLinearForms.ClassicalNewforms
