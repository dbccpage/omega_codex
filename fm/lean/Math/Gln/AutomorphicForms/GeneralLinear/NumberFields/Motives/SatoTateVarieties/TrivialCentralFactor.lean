import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.SixExponentials
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.IdelicCharacters

open NumberField Filter Matrix
open ModelCorollaries.Statement (Rep Corresponds mat)
open ModelCorollaries.Central (flow flow_add eq_of_pow frequency)
open GaussianFoundations.Statement (Hecke)
open Automorphic (IsChar drift)
open LanglandsGroupTheory.Forms (powerSum)

noncomputable section
namespace GeneralLinearForms.Link.ST.Var

variable {K : Type} [Field K] [NumberField K]

theorem algebraic_ideal (ψ : Hecke K) (I : Ideal (𝓞 K)) : (∀ v : NumberFieldPrime K, v.asIdeal ∣ I → IsAlgebraic ℚ (ψ.χ v.asIdeal)) → IsAlgebraic ℚ (ψ.χ I) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun _ => by rw [map_zero]; exact isAlgebraic_zero
  | h₂ x u => exact fun _ => by rw [isUnit_iff_eq_one.1 u, map_one]; exact isAlgebraic_one
  | h₃ a p _ hp ih =>
    intro h
    rw [map_mul]
    exact (h ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ (dvd_mul_right ..)).mul (ih fun v d => h v (d.mul_left _))

theorem value_nat (ψ : Hecke K) {a : ℕ} (pos : 0 < a) (h : a ≡ 1 [MOD ψ.𝔪.absNorm]) :
    ψ.χ (Ideal.span {(a : 𝓞 K)}) = Circle.exp ((∑ w, ψ.t w) * Real.log a) := by
  have m : (a : 𝓞 K) - 1 ∈ ψ.𝔪 := by
    obtain ⟨c, e⟩ := (Nat.modEq_iff_dvd.1 h.symm)
    have : (a : 𝓞 K) - 1 = ψ.𝔪.absNorm * (c : 𝓞 K) := by exact_mod_cast congr(($e : 𝓞 K))
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have ne : (a : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [ψ.principal _ (by exact_mod_cast pos.ne') m, Circle.coe_exp]
  have v (w : InfinitePlace K) : w ((a : 𝓞 K) : K) = a := by
    rw [← w.norm_embedding_eq]; simp
  simp only [v]
  simp only [map_natCast, Complex.ofReal_natCast, div_self ne, _root_.one_zpow, mul_one, Complex.cpow_def_of_ne_zero ne, ← Complex.exp_sum, ← Complex.natCast_log]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem drift_eq_zero (ψ : Hecke K) (h : ∀ᶠ v : NumberFieldPrime K in cofinite, IsAlgebraic ℚ (ψ.χ v.asIdeal)) : drift ψ = 0 := by
  have pos : 0 < ψ.𝔪.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 ψ.ne_bot)
  have big : ∀ᶠ p : Nat.Primes in cofinite, ψ.𝔪.absNorm < p.1 :=
    Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop _)
  have good : ∀ᶠ p : Nat.Primes in cofinite, IsAlgebraic ℚ (Circle.exp ((ψ.𝔪.absNorm.totient * ∑ w, ψ.t w) * Real.log p.1) : ℂ) := by
    filter_upwards [big, Maass.Legs.eventually_primesAbove.2 h] with p big h
    have e := value_nat ψ (pow_pos p.2.pos _) (Nat.ModEq.pow_totient (Nat.coprime_of_lt_prime pos.ne' big p.2))
    have a := (algebraic_ideal ψ (.span {(p.1 : 𝓞 K)}) fun v d => h v (Maass.Legs.mem_primesAbove.2 (Ideal.dvd_span_singleton.1 d))).pow ψ.𝔪.absNorm.totient
    rw [← map_pow, Ideal.span_singleton_pow, ← Nat.cast_pow, e, Nat.cast_pow, Real.log_pow, ← mul_assoc, mul_comm (∑ w, ψ.t w)] at a
    exact a
  have inf := frequently_cofinite_iff_infinite.1 good.frequently
  have := GaussianFoundations.Motives.Classic.eq_zero_of_three_primes (p := fun a : Fin 3 => (inf.natEmbedding _ a).1.1)
    (Subtype.val_injective.comp (Subtype.val_injective.comp ((inf.natEmbedding _).injective.comp Fin.val_injective))) (fun a => (inf.natEmbedding _ a).1.2)
    fun a => (inf.natEmbedding _ a).2
  have z := (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (Nat.totient_pos.2 pos).ne')
  rw [drift, z, zero_div]

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {Λ : LanglandsGroupTheory.Labels N K} (two : St_two Λ)
include two

theorem linear {η : Λ.group → ℂ} (c : IsChar 1 η) (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → IsAlgebraic ℚ (η u)) (r : ℝ) : η (flow Λ r) = 1 := by
  obtain ⟨ψ, e⟩ := two.1 η c
  have z := drift_eq_zero ψ (by filter_upwards [h, e, Λ.eventually_exists] with v h e ⟨u, f⟩ using e u f ▸ h u f)
  rw [frequency c (Automorphic.Rankin.idelic ψ) ?_ r, Automorphic.Rankin.idelic_real, z]
  · simp
  filter_upwards [e, (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem] with v e n u f
  rw [Automorphic.Rankin.idelic_prime ψ n, e u f]

theorem still {d : ℕ} {ρ : Rep Λ.group d} {a : NumberFieldPrime K → Multiset ℂ} (c : Corresponds Λ ρ a) (h : ∀ᶠ v in cofinite, ∀ z ∈ a v, IsAlgebraic ℚ z) : NoFlow Λ ρ := by
  have key := Automorphic.Curve.char_induction (P := fun d f => ∃ e : Λ.group → Multiset ℂ, (∀ u j, f (u ^ j) = powerSum (e u) j) ∧
    ((∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ z ∈ e u, IsAlgebraic ℚ z) → ∀ r, f (flow Λ r) = d)) (ModelCorollaries.Statement.isChar_mat ρ)
    ⟨0, by simp [powerSum], by simp⟩ ?_ ?_
  · obtain ⟨e, p, k⟩ := key
    have same u : e u = (ρ u).1.charpoly.roots := GaussianFoundations.Motives.Arithmetic.eq_of_power_sums fun j => (p u j).symm.trans (LanglandsGroupTheory.Forms.trace_pow (mat ρ) u j)
    intro u t e
    obtain rfl : u = flow Λ t := Subtype.ext e
    refine eq_one_of_trace _ (k ?_ t)
    filter_upwards [c, h] with v c h u f
    rwa [same, c.2 u f]
  · rintro d e f g - - ⟨x, p, k⟩ ⟨y, q, l⟩
    refine ⟨x + y, fun u j => by simp [p, q, powerSum], fun h r => ?_⟩
    rw [Pi.add_apply, k (h.mono fun v h u f z m => h u f z (Multiset.mem_add.2 (.inl m))), l (h.mono fun v h u f z m => h u f z (Multiset.mem_add.2 (.inr m))),
      Nat.cast_add]
  · intro d σ cont inv schur
    refine ⟨fun u => (σ u).charpoly.roots, LanglandsGroupTheory.Forms.trace_pow σ, fun h r => ?_⟩
    have un u : σ u ∈ unitaryGroup (Fin (d + 1)) ℂ := mem_unitaryGroup_iff'.2 (by rw [← inv, ← map_mul, inv_mul_cancel, map_one])
    have det := linear two (η := fun u => (σ u).det)
      (Automorphic.isChar_one_iff.2 ⟨cont.matrix_det, fun u => CStarRing.norm_of_mem_unitary (det_of_mem_unitary (un u)), by simp⟩)
      (h.mono fun v h u f => by
        rw [det_eq_prod_roots_charpoly]
        exact Multiset.prod_induction _ _ (fun _ _ => IsAlgebraic.mul) isAlgebraic_one (h u f))
    have : σ (flow Λ r) = 1 := by
      refine eq_of_pow (f := fun t => σ (flow Λ t)) (g := 1) (by simp [flow_add]) (by simp) d.succ_pos (fun t => ?_) r
      obtain ⟨c, e⟩ := schur (σ (flow Λ t)) fun z => Commute.map (Subtype.ext (Z.real_comm t z)) σ
      have root : c ^ (d + 1) = 1 := by simpa [e] using det t
      simp [e, smul_pow, root]
    simp [this]

end GeneralLinearForms.Link.ST.Var
