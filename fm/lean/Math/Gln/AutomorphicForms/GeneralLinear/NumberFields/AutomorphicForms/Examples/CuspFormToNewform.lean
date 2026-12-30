import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.IntegralConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Main

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Automorphic (IsChar)
open scoped MatrixGroups Classical ModularForm Real

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace Back
open GeneralLinearForms.ClassicalNewforms
variable {N : ℕ} {χ : DirichletCharacter ℂ N}

theorem of_roots {c : ℕ → ℂ} {p : ℕ} {x : ℂ} (h : roots χ c p = two x 1) : c p = x ∧ χ p = 1 := by
  have e : two x 1 = two (c p) (χ p) := Multiset.eq_of_le_of_card_le (h ▸ Multiset.filter_le _ _) (by rw [card_two, card_two])
  exact ⟨by rw [← sum_two (c p) (χ p), ← e, sum_two], by rw [← prod_two (c p) (χ p), ← e, prod_two]⟩

theorem atTop_of_cofinite {P : ℕ → Prop} (h : ∀ᶠ p : Nat.Primes in cofinite, P p) : ∀ᶠ p : ℕ in atTop, p.Prime → P p := by
  rw [← Nat.cofinite_eq_atTop]
  refine (Set.Finite.image Subtype.val h).subset fun p hp => ?_
  have hp' : ¬(p.Prime → P p) := hp
  rw [Classical.not_imp] at hp'
  exact ⟨⟨p, hp'.1⟩, hp'.2, rfl⟩

theorem trivial_char (hN : 0 < N) (h : ∀ᶠ p : ℕ in atTop, p.Prime → χ p = 1) : χ = 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine MulChar.ext fun a => ?_
  obtain ⟨p, lt, pr, e⟩ := Nat.forall_exists_prime_gt_and_eq_mod a.isUnit M
  rw [MulChar.one_apply_coe, ← e, hM p lt.le pr]

theorem fix {w : ℕ} {f : ℍ → ℂ} (hN : 0 < N) (h : IsForm (.hol w) (1 : DirichletCharacter ℂ N) f) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) :
    f ∣[(w + 1 : ℤ)] γ = f := by
  have e := (((formSpaceCharacterization (.hol w) N hN).1 _ f).1 h).2 γ hγ
  have u : IsUnit ((γ 1 1 : ℤ) : ZMod N) := (Group.isUnit (⟨γ, hγ⟩ : Gamma0 N)).map (Gamma0Map N)
  rwa [MulChar.one_apply u, one_smul] at e

theorem cusp {w : ℕ} {f : ℍ → ℂ} (hN : 0 < N) (h : IsForm (.hol w) (1 : DirichletCharacter ℂ N) f) : ∃ g : CuspForm (Gamma0 N) (w + 1), ⇑g = f := by
  have : NeZero N := ⟨hN.ne'⟩
  have k := fix hN h
  obtain ⟨⟨g, rfl⟩, -⟩ := h
  refine ⟨⟨⟨g, ?_⟩, g.holo', fun hc => g.zero_at_cusps' ?_⟩, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact k γ hγ
  · rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢

theorem series {w : ℕ} {f : ℍ → ℂ} {c e ξ} (h : Normal (.hol w) (1 : DirichletCharacter ℂ N) f c e ξ) (z : ℍ) :
    HasSum (fun m => (rt m ^ w * c m) • Function.Periodic.qParam 1 z ^ m) (f z) := by
  obtain ⟨-, d, ex, hc⟩ := h.coeff
  obtain ⟨four, A, hA⟩ := s_four (.hol w)
  have neg : ∀ n > 0, d (-n) = 0 := fun n hn => by
    have := (hA f (((formSpaceCharacterization (.hol w) N h.pos).1 _ f).1 h.form).1 (by
      rw [← zq_T_eq_up_one, act_ratCastSL_eq_slash]
      exact fix h.pos h.form _ (Gamma0_mem.2 (by simp [ModularGroup.T])))).2.2 n hn
    rwa [(four f d ex).1, ite_eq_right (by simp only [ArchimedeanType.k]; omega)] at this
  have s := ((Nat.cast_injective (R := ℤ)).hasSum_iff fun n hn => by
    have n0 : 0 < -n := by
      by_contra k
      exact hn ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
    have := neg _ n0
    rw [neg_neg] at this
    simp only [this, zero_mul]).2 (ex.2.2 z)
  have y0 : ((√z.im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 z.im_pos).ne'
  have k : ((√z.im : ℝ) : ℂ) ^ (ArchimedeanType.hol w).k = ((√z.im : ℝ) : ℂ) ^ (w + 1) := by rw [← zpow_natCast]; rfl
  rw [k] at s
  rw [← hasSum_mul_left_iff (pow_ne_zero (w + 1) y0)]
  convert s using 1
  funext m
  have q : Function.Periodic.qParam 1 z ^ m = cexp (-2 * π * (m * z.im)) * cexp (2 * π * I * m * z.re) := by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have := Complex.re_add_im (z : ℂ)
    rw [coe_re, coe_im] at this
    rw [← this]
    simp only [ofReal_one, div_one]
    linear_combination (2 * π * m * z.im) * I_mul_I
  simp only [Function.comp, ArchimedeanType.W, Int.cast_natCast, Nat.abs_cast, Real.sqrt_mul m.cast_nonneg, hc, q, smul_eq_mul, rt]
  push_cast
  ring

end Back
open Back GeneralLinearForms.ClassicalNewforms

theorem s_back (h18 : St_onto) : St_back := by
  intro res φ b w tr hw inf
  obtain ⟨B, hB⟩ := h18 res
  obtain ⟨ρ, st, irr, ev⟩ := hB φ b tr
  obtain ⟨N, β', ε', E, ev'⟩ := s_eqn res φ b w tr hw inf
  have c : IsChar 2 fun z => (ρ z).1.trace := ⟨(Submonoid.subtype _).comp ρ.toMonoidHom, continuous_subtype_val.comp ρ.continuous, fun z => (ρ z).2, fun _ => rfl⟩
  obtain ⟨β, μ, a, ε, D⟩ := B.exists_data c
  obtain ⟨_, r1⟩ := D.2.1.roots
  have nz : ∀ x : ℂ, 0 ∉ two x 1 := fun x m => by simpa [prod_two] using Multiset.prod_eq_zero m
  have eβ : ∀ᶠ p : Nat.Primes in cofinite, β p = two (b p) 1 := ((s_data B _ _ _ _ _ _ c D).1.and ev).mono fun p ⟨x, y⟩ =>
    Main.Top.vandermonde_moment_uniqueness.2 _ _ (fun m => (Multiset.mem_add.1 m).elim (fun m => ((r1 p).2 0 m).1 rfl) (nz _)) fun j _ =>
      (x j).symm.trans (by rw [← y, ← GaussianFoundations.Motives.Induction.trace_pow, map_pow]; rfl)
  obtain ⟨-, rfl, h3, -⟩ := EpsilonFactors₂.eqnApi.uniq D.2.1 E ((eβ.and ev').mono fun p h => h.1.trans h.2.symm)
  have h4 : ∀ p : Nat.Primes, a p = N.factorization p := fun p => seven B c D h3 p p.2
  have hN : 0 < N := by exact_mod_cast E.pos
  obtain ⟨χ, f, c, ξ, h, -, hr⟩ := modular B (.hol w) ρ β 0 ε N hN (.inl rfl) st irr (by simpa only [Base.Data, h4] using D)
  have big := (atTop_of_cofinite (P := fun p => β p = two (b p) 1) eβ).mono fun p k pr => of_roots ((hr p pr).trans (k pr))
  obtain rfl := trivial_char hN (big.mono fun p k pr => (k pr).2)
  obtain ⟨g, rfl⟩ := cusp hN h.form
  exact ⟨N, g, c, ξ, h, fun n => (ModularFormClass.qExpansion_coeff_unique one_pos (by simp) (series h) n).symm, big.mono fun p k pr => (k pr).1⟩

end GeneralLinearForms.Examples₂
