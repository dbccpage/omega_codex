import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.UnramifiedSelfTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.QuadraticDirichletCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.MinkowskiLevelOne

noncomputable section
namespace GeneralLinearForms.Link.ST.Half
open NumberField Filter Polynomial
open FiniteCoverTheory.Statement
open GaussianFoundations.Statement (Hecke)

section
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

theorem arc_congr {b b' : J → NumberFieldPrime K → ℝ} {l c : ℝ} (h : Arc b l c) (e : ∀ᶠ v in cofinite, ∀ i, b i v = b' i v) : Arc b' l c := fun x y k =>
  ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (h x y k) (e.mono fun v e => by simp only [e])

theorem circles_congr {b b' : J → NumberFieldPrime K → ℂ} {P P' : Prop} (h : Circles b P) (e : ∀ᶠ v in cofinite, ∀ i, b i v = b' i v) (p : P' → P) : Circles b' P' :=
  ⟨arc_congr h.1 (e.mono fun _ e i => by rw [e]), fun k => ⟨((h.2 (p k)).1.and e).mono fun _ h i => h.2 i ▸ h.1 i,
    arc_congr (h.2 (p k)).2 (e.mono fun _ e i => by rw [e])⟩⟩
end

theorem one_of_ne_zero {m : ℕ} {x : ZMod m} (h : (1 : DirichletCharacter ℂ m) x ≠ 0) : (1 : DirichletCharacter ℂ m) x = 1 :=
  MulChar.one_apply (by_contra fun u => h (MulChar.map_nonunit _ u))

theorem sqrt_ne (v : NumberFieldPrime ℚ) (w : ℕ) : (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).pos)).ne')

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {w : ℕ} {s : ℂ}

theorem coefficients {g : RankTwoForms.Statement.Eigenform ℚ} {v : NumberFieldPrime ℚ} (h : polynomial (satake g) w v = heckePolynomial χ a w v) :
    g.α v + g.β v = a v.asIdeal.absNorm / (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w ∧ g.α v * g.β v = χ v.asIdeal.absNorm := by
  have n := sqrt_ne v w
  have sq : (v.asIdeal.absNorm : ℂ) ^ (w : ℤ) = (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w * (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), zpow_natCast]; rfl
  simp only [polynomial, heckePolynomial, sq] at h
  generalize (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w = q at h n
  have e0 := congr(eval 0 $h)
  have e1 := congr(eval 1 $h)
  simp [satake] at e0 e1
  exact ⟨eq_div_of_mul_eq n (by linear_combination e0 - e1), mul_right_cancel₀ (mul_ne_zero n n) (by linear_combination e0)⟩

theorem circles (two : RankTwo ℚ) (h : HasAdelicForm χ a w s) (c : N = 1 ∨ s ≠ 0 ∧ ¬Dihedral a) :
    Circles (fun (_ : Unit) (v : NumberFieldPrime ℚ) => a v.asIdeal.absNorm / (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w) (χ = 1) := by
  obtain ⟨g, ex, h⟩ := h
  have good : ∀ᶠ v : NumberFieldPrime ℚ in cofinite, g.α v * g.β v ≠ 0 ∧
      g.α v + g.β v = a v.asIdeal.absNorm / (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w ∧ g.α v * g.β v = χ v.asIdeal.absNorm := by
    filter_upwards [(Automorphic.primeFactors g.level).eventually_cofinite_notMem] with v n
    replace n := mt (Automorphic.mem_primeFactors g.level_ne_bot).2 n
    have r := FiniteCoverTheory.Forms.AllPrimesCuspForms.ramanujan n
    exact ⟨norm_ne_zero_iff.1 (by simp [r]), coefficients ((h v).2 (mt (h v).1.2 n))⟩
  have twist (ψ : Hecke ℚ) (t : IsTwist (satake g) (satake g) ψ) :
      ∀ᶠ v : NumberFieldPrime ℚ in cofinite, ψ.χ v.asIdeal ^ 2 = 1 ∧ ψ.χ v.asIdeal * a v.asIdeal.absNorm = a v.asIdeal.absNorm := by
    filter_upwards [good, t] with v ⟨n, e, _⟩ t
    have p := congr(($t).prod)
    have q := congr(($t).sum)
    simp only [satake, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at p q
    rw [eq_div_iff (sqrt_ne v w)] at e
    exact ⟨mul_right_cancel₀ n (by linear_combination -p), by rw [← e, ← mul_assoc, mul_add, ← q]⟩
  have top (e : N = 1) : g.level = ⊤ := by
    by_contra ne
    obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal _ ne
    let v : NumberFieldPrime ℚ := ⟨P, max.isPrime, fun z => g.level_ne_bot (le_bot_iff.1 (z ▸ le))⟩
    exact (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).ne_one (Nat.dvd_one.1 (e ▸ (h v).1.1 (Ideal.dvd_iff_le.2 le)))
  have ne : s ≠ 0 := c.elim (fun e z => minkowski_noAlgebraicEigenformLevelOne_holds g (top e) (FiniteCoverTheory.Rational.isAlgebraic (by simpa [z] using ex))) (·.1)
  have no : ¬SelfTwist (satake g) := by
    rintro ⟨ψ, fr, t⟩
    have tw := twist ψ t
    rcases c with e | ⟨-, d⟩
    · obtain ⟨ψ', u, same⟩ := st_unr ℚ g ψ (top e) t
      have := st_dir ψ' ((same.and tw).mono fun v k => k.1 ▸ k.2.1)
      rw [u, Ideal.absNorm_top] at this
      obtain ⟨η, k⟩ := this
      refine fr (same.mono fun v e n => n ?_)
      rw [← e, ← k, Subsingleton.elim (v.asIdeal.absNorm : ZMod 1) 1, map_one]
    · obtain ⟨η, k⟩ := st_dir ψ (tw.mono fun _ => And.left)
      refine d ⟨_, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 ψ.ne_bot), η, ?_, ?_⟩
      · rintro rfl
        refine fr (tw.mono fun v e n => n ?_)
        rw [← k] at e ⊢
        exact one_of_ne_zero fun z => by simp [z] at e
      · rw [← Nat.cofinite_eq_atTop]
        filter_upwards [((eventually_cofinite.1 tw).image fun v => v.asIdeal.absNorm).eventually_cofinite_notMem] with p n P
        obtain ⟨v, rfl⟩ := QuadraticDirichletCharacters.exists_place P
        rw [k]
        exact (not_not.1 fun z => n ⟨v, z, rfl⟩).2
  have spread : Spread (satake g) := (two.spread g (fun _ => s) (fun _ => -s) ex).2 fun e =>
    ne (by linear_combination (1 / 2) * congrFun e (algebraMap ℚ ℂ))
  refine circles_congr (two.circles Unit (fun _ => g) (fun _ => ⟨no, spread⟩) Subsingleton.pairwise)
    (good.mono fun v e _ => by simpa [satake] using e.2.1) ?_
  rintro rfl
  refine good.mono fun v e _ => ?_
  simpa [satake] using e.2.2.trans (one_of_ne_zero (e.2.2 ▸ e.1))

end Half

theorem halfPlane (two : RankTwo ℚ) : HalfPlane where
  maass N p χ μ f a h c := by
    obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq (μ - 1 / 4) two_pos
    obtain rfl : μ = 1 / 4 + r ^ 2 := by linear_combination -e
    simpa using Half.circles two (FiniteCoverTheory.Rational.dictionary.maass N p χ r f a h) (c.imp_right (And.imp_left (by simp)))
  holomorphic N p χ w f a h c :=
    Half.circles two (FiniteCoverTheory.Rational.dictionary.holomorphic N p χ w f a h) (c.imp_right (And.imp_left (by simp)))

end GeneralLinearForms.Link.ST
