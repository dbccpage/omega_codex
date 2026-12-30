import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SwanRationality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FunctionalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.EigenformParameter

open NumberField Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open Automorphic (IsChar)
open FiniteCoverTheory.Statement FiniteCoverTheory.Forms.AllPrimesCuspForms
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Match
variable {κ : ArchimedeanType} {N : ℕ} {χ : DirichletCharacter ℂ N} {f b e ξ}

theorem data (B : Base) (he : All St_eqn) (h : Normal κ χ f b e ξ) {d φ β μ a ε} (c : IsChar d φ) (D : B.Data φ β μ a ε)
    (ev : ∀ᶠ p : Nat.Primes in cofinite, β p = roots χ b p) :
    (∀ p : Nat.Primes, β p = roots χ b p) ∧ μ = κ.shifts e 1 ∧ (∀ p : Nat.Primes, a p = N.factorization p) ∧ ε = sign κ e ξ := by
  obtain ⟨h1, h2, h3, h4⟩ := s_uniq _ _ _ _ _ _ _ _ (WeakFunctionalEquation.of_eqn D.2.1) (he κ N χ h.pos f b e ξ h).1 ev
  exact ⟨congrFun h1, h2, fun p => seven B c D h3 p p.2, h4⟩

theorem adelic (h : IsEigen κ χ f b) (k : κ = .hol 0 ∨ κ = .maass 0) : HasAdelicForm χ b 0 0 := by
  rcases k with rfl | rfl
  · obtain ⟨⟨g, rfl⟩, m⟩ := h.form
    simpa using FiniteCoverTheory.Rational.dictionary.holomorphic N h.pos χ 0 g b ⟨fun γ hγ z => by rw [m γ hγ z, ← zpow_natCast]; rfl, fun z => h.ne (by rw [z]; rfl),
      fun p P n z => by simpa [hecke, ArchimedeanType.k] using congrFun (h.eigen p P n) z⟩
  · suffices HasAdelicForm χ b 0 (.I * (0 : ℝ)) by simpa using this
    refine FiniteCoverTheory.Rational.dictionary.maass N h.pos χ _ f _ ⟨h.form, h.ne, fun p P n z => ?_⟩
    have := congrFun (h.eigen p P n) z
    have sq : (p : ℂ) = (√(p : ℝ) : ℂ) * √(p : ℝ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt p.cast_nonneg]; rfl
    simp only [hecke, ArchimedeanType.k, zero_sub, zpow_neg_one, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    generalize f (UpperHalfPlane.ofComplex (p * z)) = x
    generalize ∑ j ∈ .range p, f (UpperHalfPlane.ofComplex ((z + j) / p)) = y
    have : (√(p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 P.pos)).ne'
    generalize (√(p : ℝ) : ℂ) = r at *
    rw [sq]; field_simp

theorem charpoly_top {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {W : Submodule ℂ (Fin d → ℂ)} (t : W = ⊤) (h : ∀ w ∈ W, A.toLin' w ∈ W) :
    (A.toLin'.restrict h).charpoly = A.charpoly := by
  rw [← (LinearEquiv.ofTop W t).charpoly_conj, ← Matrix.charpoly_toLin']
  congr 1

theorem good {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {r : Gal(E/ℚ) →* GL (Fin 2) ℂ} {β a} (A : IsArtin r β a) {g v} (F : Fits g r v) {p : ℕ} (hp : p.Prime)
    (n : v.asIdeal.absNorm = p) (m : (p : 𝓞 ℚ) ∈ v.asIdeal) (d : ¬p ∣ N) (k : polynomial (satake g) 0 v = heckePolynomial χ b (0 : ℕ) v) : β p = roots χ b p := by
  obtain ⟨⟨P, _, _⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 E)
  obtain ⟨σ, s⟩ := exists_frob P v.asIdeal
  obtain ⟨h, e⟩ := (A p P hp ‹_› (by simpa using (P.mem_of_liesOver v.asIdeal _).1 m)).2 σ (n ▸ s)
  have t : fixed r P 0 = ⊤ := by
    simp only [fixed, iInf_eq_top]
    intro τ i
    rw [(F P τ).1 fun x => by simpa using i x]
    simp
  rw [← e, charpoly_top _ t, charpoly_iff.2 ((F P σ).2 s), k, heckePolynomial, n, roots, Multiset.filter_eq_self.2]
  · simp
  · rintro _ z rfl
    exact (((ZMod.isUnit_prime_iff_not_dvd hp).2 d).map χ).ne_zero (by simpa using isRoot_of_mem_roots z)

end Match
open Match

theorem s_match (B : Base) (he : All St_eqn) (hd : B.St_data) (ha : B.St_artin) (hc : B.St_conj) : B.St_match := by
  refine ⟨fun κ N χ f b e ξ h k => ?_, fun κ N χ f b e ξ ρ h ev => ?_⟩
  · obtain ⟨g, ex, l⟩ := adelic h.toIsEigen k
    obtain ⟨r, fin, irr, all⟩ := FiniteCoverTheory.Main.artin_at_every_prime ℚ g (FiniteCoverTheory.Rational.isAlgebraic (by simpa using ex))
    obtain ⟨K, ρ, inj, eq⟩ := Link.ST.MinkowskiRankTwo.exists_faithful r fin
    have := NumberField.of_module_finite ℚ K
    obtain ⟨c, -, β, μ, a, ε, A, D⟩ := ha K.1 2 ρ
    obtain ⟨v, hv⟩ := RationalAutomorphy.place
    have fin : ∀ᶠ p : Nat.Primes in cofinite, ¬(p : ℕ) ∣ N :=
      (Subtype.val_injective.tendsto_cofinite.eventually N.divisors.eventually_cofinite_notMem).mono fun p n d => n (Nat.mem_divisors.2 ⟨d, h.pos.ne'⟩)
    obtain ⟨h1, rfl, h3, -⟩ := data B he h c D (fin.mono fun p n => by
      have n' := (hv p).1 ▸ n
      exact good A ((fits_factor eq).2 (all _ (mt (l _).1.1 n'))) p.2 (hv p).1 (hv p).2 n ((l _).2 n'))
    have inf := (hc K.1 ρ _ D.2.2.1).2
    refine ⟨K, inferInstance, this, inferInstance, ρ, (injective_iff_map_eq_one ρ).2 inj, fun V s => irr V fun σ => ?_, fun p P hp i m => ?_, k.imp ?_ ?_⟩
    · rw [show r σ = ρ (AlgEquiv.restrictNormalHom K σ) from congr($eq.symm σ)]
      exact s _
    · rw [← h1 ⟨p, hp⟩]
      exact (A p P hp i m).imp_left (·.trans (by exact_mod_cast h3 ⟨p, hp⟩))
    · rintro rfl
      exact ⟨rfl, by simpa [ArchimedeanType.shifts] using inf⟩
    · rintro rfl
      refine ⟨rfl, ?_⟩
      convert inf using 1
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.parity.1 <;> norm_num [ArchimedeanType.shifts]
  · have c : IsChar 2 fun z => (ρ z).1.trace := ⟨(Submonoid.subtype _).comp ρ.toMonoidHom, continuous_subtype_val.comp ρ.continuous, fun z => (ρ z).2, fun _ => rfl⟩
    obtain ⟨β, μ, a, ε, D⟩ := B.exists_data c
    obtain ⟨_, r1⟩ := D.2.1.roots
    obtain ⟨h1, rfl, h3, rfl⟩ := data B he h c D (((hd _ _ _ _ _ _ c D).1.and ev).mono fun p ⟨x, y⟩ => Main.Top.vandermonde_moment_uniqueness.2 _ _
      (fun m => (Multiset.mem_add.1 m).elim (fun m => ((r1 p).2 0 m).1 rfl) fun m => (Multiset.mem_filter.1 m).2 rfl) fun j _ =>
        (x j).symm.trans (by rw [← y, ← GaussianFoundations.Motives.Induction.trace_pow, map_pow]; rfl))
    simpa only [Base.Data, h1, h3] using D

end GeneralLinearForms.ClassicalNewforms
