import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.RationalAutomorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Main

open NumberField Filter Polynomial
open GaussianFoundations LanglandsGroupTheory FiniteCoverTheory.Statement
open ModelCorollaries.Statement (Corresponds)
open FiniteCoverTheory.Forms (atCoset unitExp)

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
open GeneralLinearForms.Link GeneralLinearForms.Link.ST
variable {M : ℕ} {χ : DirichletCharacter ℂ M}

theorem adelic {κ f b} (h : IsEigen κ χ f b) : ∃ (w : ℕ), ∃ s, HasAdelicForm χ (fun p => (√(p : ℝ) : ℂ) ^ w * b p) w s := by
  have q {p : ℕ} (P : p.Prime) : (√(p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 P.pos)).ne'
  cases κ with
  | hol w =>
    obtain ⟨⟨g, rfl⟩, m⟩ := h.form
    refine ⟨w, _, FiniteCoverTheory.Rational.dictionary.holomorphic M h.pos χ w g _ ⟨fun γ hγ z => ?_, fun z => h.ne (by rw [z]; rfl), fun p P n z => ?_⟩⟩
    · rw [m γ hγ z, ← zpow_natCast]; rfl
    · have := congrFun (h.eigen p P n) z
      simp only [hecke, ArchimedeanType.k, add_sub_cancel_right, zpow_natCast, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [div_eq_iff (pow_ne_zero _ (q P))] at this
      rw [this]; ring
  | maass t =>
    refine ⟨0, _, FiniteCoverTheory.Rational.dictionary.maass M h.pos χ t f _ ⟨h.form, h.ne, fun p P n z => ?_⟩⟩
    have := congrFun (h.eigen p P n) z
    have sq : (p : ℂ) = (√(p : ℝ) : ℂ) * √(p : ℝ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt p.cast_nonneg]; rfl
    simp only [hecke, ArchimedeanType.k, zero_sub, zpow_neg_one, Pi.smul_apply, smul_eq_mul] at this
    rw [pow_zero, one_mul, ← this]
    generalize f (UpperHalfPlane.ofComplex (p * z)) = x
    generalize ∑ j ∈ .range p, f (UpperHalfPlane.ofComplex ((z + j) / p)) = y
    have := q P
    generalize (√(p : ℝ) : ℂ) = r at *
    rw [sq]; field_simp

theorem form_of {b : ℕ → ℂ} {w : ℕ} {s} (pos : 0 < M) (h : HasAdelicForm χ (fun p => (√(p : ℝ) : ℂ) ^ w * b p) w s) : ∃ g : RankTwoForms.Statement.Eigenform ℚ,
    (∀ᶠ v in cofinite, satake g v = sys (roots χ b) v) ∧ FiniteDet (satake g) ∧ (M = 1 → Fourth (satake g) ∧ Spread (satake g)) := by
  obtain ⟨g, ex, h⟩ := h
  have good : ∀ᶠ v : NumberFieldPrime ℚ in cofinite, g.α v * g.β v ≠ 0 ∧ g.α v + g.β v = b v.asIdeal.absNorm ∧ g.α v * g.β v = χ v.asIdeal.absNorm := by
    filter_upwards [(Automorphic.primeFactors g.level).eventually_cofinite_notMem] with v n
    replace n := mt (Automorphic.mem_primeFactors g.level_ne_bot).2 n
    have r := FiniteCoverTheory.Forms.AllPrimesCuspForms.ramanujan n
    have c := Half.coefficients ((h v).2 (mt (h v).1.2 n))
    exact ⟨norm_ne_zero_iff.1 (by simp [r]), c.1.trans (mul_div_cancel_left₀ _ (Half.sqrt_ne v w)), c.2⟩
  refine ⟨g, good.mono fun v ⟨n, a, m⟩ => ?_, ⟨M.totient, Nat.totient_pos.2 pos, good.mono fun v ⟨n, a, m⟩ => ?_⟩, fun e => ?_⟩
  · rw [sys, roots, ← a, ← m, show X ^ 2 - C (g.α v + g.β v) * X + C (g.α v * g.β v) = (X - C (g.α v)) * (X - C (g.β v)) by simp only [map_add, map_mul]; ring,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C, Multiset.filter_eq_self.2 (by simpa [not_or] using n)]
    rfl
  · obtain ⟨u, hu⟩ : IsUnit (v.asIdeal.absNorm : ZMod M) := by_contra fun u => n (m.trans (MulChar.map_nonunit _ u))
    rw [show (satake g v).prod = χ u by rw [hu, ← m]; simp [satake], ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]
  have top : g.level = ⊤ := by
    by_contra ne
    obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal _ ne
    let v : NumberFieldPrime ℚ := ⟨P, max.isPrime, fun z => g.level_ne_bot (le_bot_iff.1 (z ▸ le))⟩
    exact (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).ne_one (Nat.dvd_one.1 (e ▸ (h v).1.1 (Ideal.dvd_iff_le.2 le)))
  have ne : s ≠ 0 := fun z => minkowski_noAlgebraicEigenformLevelOne_holds g top (FiniteCoverTheory.Rational.isAlgebraic (by simpa [z] using ex))
  refine ⟨(joinTwo.2 ℚ).fourth g ?_, ((joinTwo.2 ℚ).spread g (fun _ => s) (fun _ => -s) ex).2 fun e => ne (by linear_combination (1 / 2) * congrFun e (algebraMap ℚ ℂ))⟩
  rintro ⟨ψ, fr, t⟩
  have tw : ∀ᶠ v : NumberFieldPrime ℚ in cofinite, ψ.χ v.asIdeal ^ 2 = 1 := by
    filter_upwards [good, t] with v ⟨n, _⟩ t
    have p := congr(($t).prod)
    simp only [satake, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at p
    exact mul_right_cancel₀ n (by linear_combination -p)
  obtain ⟨ψ', u, same⟩ := st_unr ℚ g ψ top t
  have := st_dir ψ' ((same.and tw).mono fun v k => k.1 ▸ k.2)
  rw [u, Ideal.absNorm_top] at this
  obtain ⟨η, k⟩ := this
  refine fr (same.mono fun v e n => n ?_)
  rw [← e, ← k, Subsingleton.elim (v.asIdeal.absNorm : ZMod 1) 1, map_one]

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N ℚ)

include Λ in
theorem form (hE : Equipped L) (a : IsAbsolute N) (κ M) (χ : DirichletCharacter ℂ M) (f b) (h : IsEigen κ χ f b) : ∃ ρ : Rep Z 2, (∀ t, ρ (Z.real t) = 1) ∧
    (∀ᶠ p in cofinite, (ρ (frob N p)).1.charpoly.roots = roots χ b p) ∧ (M = 1 → ∀ s : Matrix.unitaryGroup (Fin 2) ℂ, s.1.det = 1 → s ∈ Set.range ρ) := by
  obtain ⟨w, s, ad⟩ := adelic h
  obtain ⟨g, e, fin, one⟩ := form_of h.pos ad
  obtain ⟨ρ, irr, cor⟩ := (st_two Λ hE a).2 g
  obtain ⟨t, σ, still, cs, sq, z⟩ := st_norm Λ _ ρ _ irr cor
  obtain rfl := z fin
  rw [show tw (satake g) 0 = satake g from funext fun v => by simp [tw]] at cs
  refine ⟨σ.comp (into Λ), fun t => still _ t rfl, (corr Λ _ _).1 ((cs.and e).mono fun v k => ⟨k.1.1, fun u f => (k.1.2 u f).trans k.2⟩), fun m s hs => ?_⟩
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨G, lw, mem⟩ := st_law Λ Unit (fun _ => 2) (fun _ => σ) _ fun _ => ⟨still, cs⟩
  have full : Full (fun _ : Unit => 2) G := by
    refine st_larsen _ (st_proj _) G lw.1 (mixedFourthMoments_holds _ ℚ _ G lw (fun _ => (one m).1) Subsingleton.pairwise) fun _ => ?_
    obtain ⟨g, z, ns⟩ := (st_inf Λ ι hE a i _ ρ _ irr cor).1 (one m).2
    have c : Continuous unitExp := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
    refine ⟨fun r _ => σ (atCoset Λ ι g (unitExp (r * z))), ⟨continuous_pi fun j => σ.continuous.comp ((atCoset Λ ι g).continuous.comp
      (c.comp (by fun_prop))), fun r s => funext fun j => ?_⟩, fun r => (mem _).2 ⟨_, rfl⟩, ?_⟩
    · have : unitExp ((r + s : ℝ) * z) = unitExp (r * z) * unitExp (s * z) := Units.ext (by simp [unitExp, add_mul, Complex.exp_add])
      simp only [this, map_mul, Pi.mul_apply]
    · rw [scalar_iff_traceNormSq_eq] at ns ⊢
      simpa only [Complex.ofReal_one, one_mul, sq] using ns
  obtain ⟨u, hu⟩ := (mem _).1 (full (fun _ => s) fun _ => hs)
  exact ⟨u, (congrFun hu ()).symm⟩

end GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
