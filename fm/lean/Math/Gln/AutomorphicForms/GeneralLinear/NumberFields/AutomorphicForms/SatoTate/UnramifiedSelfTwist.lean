import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

noncomputable section
namespace GeneralLinearForms.Link.ST.UnramifiedSelfTwist
open NumberField GaussianFoundations.Ideles Automorphic Standard Rankin FiniteCoverTheory.Forms.AllPrimesCuspForms
open Filter (cofinite)
open RankTwoForms.Statement (Eigenform)
open GaussianFoundations.Statement (Hecke)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {X : Twist f} {ψ : Hecke F}

theorem regular_of_deep (d : X.Deep) (e : ∀ v : Place F, ψ.χ v.asIdeal = X.value v) (φ : Hecke F) (k : φ.𝔪 ∣ f.level) :
    traces f * values (ψ * φ) ∈ regular F := by
  have le (v) : absAt v f.level ≤ absAt v φ.𝔪 := by
    obtain ⟨𝔡, e⟩ := k
    rw [e, absAt_mul φ.ne_bot (right_ne_zero_of_mul (e ▸ f.level_ne_bot))]; exact mul_le_of_le_one_right (absAt_pos ..).le (absAt_le_one ..)
  let Y : Twist f := ⟨X.𝔠, X.ne, X.le, X.χ * idelic φ, fun {u} h => by
    simp [X.kills h, arch_eq_one_iff.1 h.1, idelic_of_congr φ (fun v => (h.2 v).1) fun v => (h.2 v).2.trans ((X.le v).trans (le v))]⟩
  have mul (c) : Y.χ c = X.χ c * idelic φ c := rfl
  refine twist_regular (X := Y) (fun v m => ?_) fun v => ?_
  · obtain ⟨small, u, e, l, n⟩ := d v m
    exact ⟨small, u, e, l, by rwa [mul, idelic_local φ e (l.trans (small.trans (Twist.sq_level_le.trans (le v)))), mul_one]⟩
  rw [GaussianFoundations.Statement.Hecke.mul_χ, e, Twist.value, Twist.value, mul, show Y.S = X.S from rfl]
  split_ifs with m
  · simp
  · rw [← idelic_prime φ fun d => X.out v m (d.trans k)]; rfl

end UnramifiedSelfTwist

open NumberField GaussianFoundations.Ideles Automorphic Standard Rankin FiniteCoverTheory.Forms.AllPrimesCuspForms in
theorem st_unr (K : Type) [Field K] [NumberField K] : St_unr K := by
  classical
  intro f ψ top tw
  have out (v : NumberFieldPrime K) : ¬v.asIdeal ∣ f.level := fun d => v.isPrime.ne_top (top_le_iff.1 (top ▸ Ideal.le_of_dvd d))
  obtain ⟨X, eX, dX⟩ := exists_conductor f (idelic ψ) fun v d => (out v d).elim
  obtain ⟨Y, eY, dY⟩ := exists_conductor f 1 fun v d => (out v d).elim
  obtain ⟨ψ', e'⟩ := dX.exists_hecke
  obtain ⟨ψ₁, e₁⟩ := dY.exists_hecke
  have one (v : NumberFieldPrime K) : ψ₁.χ v.asIdeal = 1 := by
    have : v ∉ Y.S := fun m => by obtain ⟨-, u, -, -, n⟩ := dY v m; exact n (by rw [eY]; rfl)
    rw [e₁, Twist.value, if_neg this, eY]; rfl
  have same : ∀ᶠ v : NumberFieldPrime K in Filter.cofinite, ψ'.χ v.asIdeal = ψ.χ v.asIdeal := by
    filter_upwards [X.S.eventually_cofinite_notMem, (primeFactors ψ.𝔪).eventually_cofinite_notMem] with v a b
    rw [e', Twist.value, if_neg a, eX, ← idelic_prime ψ (mt (mem_primeFactors ψ.ne_bot).2 b)]; rfl
  refine ⟨ψ', by_contra fun ne => ?_, same⟩
  obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal _ ne
  let v : NumberFieldPrime K := ⟨P, max.isPrime, fun z => ψ'.ne_bot (le_bot_iff.1 (z ▸ le))⟩
  have zero : ψ'.χ v.asIdeal = 0 := ψ'.eq_zero _ fun c => isCoprime_place.1 c (Ideal.dvd_iff_le.2 le)
  have atv (k : ℕ+) : (traces f * (values ψ₁ - values ψ')) (v, k) = f.α v ^ (k : ℕ) + f.β v ^ (k : ℕ) := by
    simp [FiniteCoverTheory.Forms.AllPrimesCuspForms.traces, values, one, zero]
  have r := ramanujan (out v)
  have kn : traces f * (values ψ₁ - values ψ') ∈ known v := by
    refine ⟨?_, _, fun η u => ?_, .of_forall fun _ _ => rfl⟩
    · simp only [atv]; exact add_mem (mem_waves r.1) (mem_waves r.2)
    · have k : η.𝔪 ∣ f.level := by rw [u, top]
      convert sub_mem (UnramifiedSelfTwist.regular_of_deep dY e₁ η k) (UnramifiedSelfTwist.regular_of_deep dX e' η k) using 1
      rw [values_mul, values_mul]; ring
  have z := rigid kn (by
    filter_upwards [same, tw] with w a b k
    have := congr((($b).map (· ^ (k : ℕ))).sum)
    simp [FiniteCoverTheory.Statement.satake, mul_pow] at this
    simp only [FiniteCoverTheory.Forms.AllPrimesCuspForms.traces, values, one, a, Pi.mul_apply, Pi.sub_apply, one_pow]
    linear_combination this)
  have z1 := z 1
  have z2 := z 2
  rw [atv] at z1 z2
  replace z1 : f.α v ^ 1 + f.β v ^ 1 = 0 := z1
  replace z2 : f.α v ^ 2 + f.β v ^ 2 = 0 := z2
  have : f.α v ^ 2 = 0 := by linear_combination (1 / 2) * z2 + (1 / 2) * (f.α v - f.β v) * z1
  simp [pow_eq_zero_iff two_ne_zero |>.1 this] at r

end GeneralLinearForms.Link.ST
