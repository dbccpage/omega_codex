import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open MvPowerSeries Filter Topology Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
theorem padicInt_continuous_ringHom_ext {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] {e e' : ℤ_[p] →+* R} (c : Continuous e) (c' : Continuous e') (a) : e a = e' a :=
  congrFun (PadicInt.denseRange_intCast.equalizer c c' (funext fun n => by simp)) a
theorem finite_zeros_padic_powerSeries (G : PowerSeries ℤ_[p]) (h : G ≠ 0) : {t : ℂ_[p] | ∃ e : PowerSeries ℤ_[p] →+* ℂ_[p], Continuous e ∧ e PowerSeries.X = t ∧ e G = 0}.Finite := by
  obtain ⟨μ, H, hH, rfl⟩ := WfDvdMonoid.max_power_factor' h (x := (p : PowerSeries ℤ_[p])) (by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast]; exact PadicInt.irreducible_p.not_isUnit)
  obtain ⟨f, u, hf⟩ := H.exists_isWeierstrassFactorization fun k => hH (by
    have : ∀ n, ∃ c, PowerSeries.coeff n H = p * c := fun n => by
      have := congrArg (PowerSeries.coeff n) k
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
      exact this
    choose c hc using this
    refine ⟨PowerSeries.mk c, PowerSeries.ext fun n => ?_⟩
    rw [hc, ← map_natCast (PowerSeries.C (R := ℤ_[p])), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk])
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  have cι : Continuous ι := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  refine (Polynomial.finite_setOfPred_isRoot (hf.isDistinguishedAt.monic.map ι).ne_zero).subset ?_
  rintro t ⟨e, c, rfl, z⟩
  have k : e.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.eval₂RingHom ι (e PowerSeries.X) :=
    Polynomial.ringHom_ext (fun a => by
      simpa using padicInt_continuous_ringHom_ext (e := e.comp PowerSeries.C) (c.comp WithPiTopology.continuous_C) cι a) (by simp)
  rw [hf.eq_mul, map_mul, map_mul, map_pow, map_natCast, mul_eq_zero, (hf.isUnit.map e).mul_left_eq_zero] at z
  have := DFunLike.congr_fun k f
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map]
  exact this.symm.trans (z.resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
theorem eventually_slope_substitution_ne_zero (F : MvPowerSeries (Fin 2) ℤ_[p]) (h : F ≠ 0) : ∀ᶠ β : ℕ in atTop, ∀ s : MvPowerSeries (Fin 2) ℤ_[p] →+* PowerSeries ℤ_[p], Continuous s →
    s (X 0) = PowerSeries.X → s (X 1) = (1 + PowerSeries.X) ^ β - 1 → s F ≠ 0 := by
  classical
  have ex : ∃ n, ∃ d : Fin 2 →₀ ℕ, d 0 + d 1 = n ∧ coeff d F ≠ 0 := by
    by_contra! k
    exact h (MvPowerSeries.ext fun d => k _ d rfl)
  obtain ⟨d₀, h0, h1⟩ := Nat.find_spec ex
  have mi : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < Nat.find ex → coeff d F = 0 := fun d k => by
    by_contra! l
    exact Nat.find_min ex k ⟨d, rfl, l⟩
  set n := Nat.find ex
  let T := Finset.finsuppAntidiag (Finset.univ : Finset (Fin 2)) n
  have mT : ∀ d, d ∈ T ↔ d 0 + d 1 = n := fun d => by simp [T]
  let W : Polynomial ℤ_[p] := ∑ d ∈ T, Polynomial.monomial (d 1) (coeff d F)
  have hW : W ≠ 0 := fun k => h1 (by
    have := congrArg (Polynomial.coeff · (d₀ 1)) k
    simp only [W, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rwa [Finset.sum_eq_single d₀ (fun d m ne => if_neg fun e => ne (Finsupp.ext (Fin.forall_fin_two.2 ⟨by have := (mT d).1 m; omega, e⟩))) fun k => (k ((mT _).2 h0)).elim, if_pos rfl] at this)
  rw [← Nat.cofinite_eq_atTop]
  refine Eventually.mono ((Polynomial.finite_setOfPred_isRoot hW).preimage (Nat.cast_injective (R := ℤ_[p])).injOn).compl_mem_cofinite fun β hβ s c s0 s1 z => hβ ?_
  let U : PowerSeries ℤ_[p] := ∑ i ∈ Finset.range β, (1 + PowerSeries.X) ^ i
  have sU : s (X 1) = PowerSeries.X * U := by
    rw [s1, ← mul_geom_sum, add_sub_cancel_left]
  have cU : PowerSeries.constantCoeff U = β := by simp [U]
  have sm : ∀ d a, s (monomial d a) = PowerSeries.X ^ (d 0 + d 1) * (PowerSeries.C a * U ^ d 1) := fun d a => by
    have : monomial d a = C a * X 0 ^ d 0 * (X 1 ^ d 1 : MvPowerSeries (Fin 2) ℤ_[p]) := by
      rw [X_pow_eq, X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      congr 2
      exact Finsupp.ext (Fin.forall_fin_two.2 (by simp))
    rw [this, map_mul, map_mul, map_pow, map_pow, s0, sU, show s (C a) = PowerSeries.C a from
      padicInt_continuous_ringHom_ext (e := s.comp C) (c.comp WithPiTopology.continuous_C) WithPiTopology.continuous_C a]
    ring
  have a := ((WithPiTopology.hasSum_of_monomials_self F).map s c).map (PowerSeries.coeff n) (WithPiTopology.continuous_coeff ℤ_[p] _)
  rw [z, map_zero] at a
  have := a.unique (hasSum_sum_of_ne_finset_zero (s := T) fun d m => by
    simp only [Function.comp, sm, PowerSeries.coeff_X_pow_mul']
    split_ifs with l
    · rw [mi d (lt_of_le_of_ne l fun e => m ((mT d).2 e))]; simp
    · rfl)
  show W.eval (β : ℤ_[p]) = 0
  rw [this, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d m => ?_
  simp only [Function.comp, sm, PowerSeries.coeff_X_pow_mul', (mT d).1 m]
  simp [cU]
theorem exists_continuous_eval_at_prime_pow_roots_of_unity {I : Type} [Finite I] (a : I → ℂ_[p]) (h : ∀ i, ∃ m, a i ^ p ^ m = 1) : ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev ∧ ∀ i, ev (X i) = a i - 1 :=
  IR.exists_continuous_eval_X_eq ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)
    (fun z => (norm_algebraMap' ℂ_[p] z.1).trans_le z.2) _ fun i => by
      obtain ⟨m, k⟩ := h i
      exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := m) (by simp [k])
theorem eval_series_ne_zero_of_ne_zero (F : MvPowerSeries (Fin 2) ℤ_[p]) (h : F ≠ 0) : ∀ᶠ β : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ θ : ℂ_[p], IsPrimitiveRoot θ (p ^ m) →
    ∀ ev : MvPowerSeries (Fin 2) ℤ_[p] →+* ℂ_[p], Continuous ev → ev (X 0) = θ - 1 → ev (X 1) = θ ^ β - 1 → ev F ≠ 0 := by
  refine (eventually_slope_substitution_ne_zero F h).mono fun β hβ => ?_
  obtain ⟨s, c, e⟩ := IR.exists_continuous_eval_mvPowerSeries (p := p) (J := Unit) ![X (), (1 + X ()) ^ β - 1] (Fin.forall_fin_two.2 (by simp))
  have f := ((finite_zeros_padic_powerSeries _ (hβ s c (e 0) (e 1))).image fun t => orderOf (t + 1)).preimage (Nat.pow_right_injective (Fact.out : p.Prime).two_le).injOn
  rw [← Nat.cofinite_eq_atTop]
  refine Eventually.mono f.compl_mem_cofinite fun m hm θ hθ ev d e0 e1 z => hm ?_
  obtain ⟨r, k, l⟩ := exists_continuous_eval_at_prime_pow_roots_of_unity (I := Unit) (fun _ => θ) fun _ => ⟨m, hθ.pow_eq_one⟩
  refine ⟨θ - 1, ⟨r, k, l (), ?_⟩, by simpa using hθ.eq_orderOf.symm⟩
  rw [← z]
  exact DFunLike.congr_fun (IR.continuous_eval_mvPowerSeries_ext (e := r.comp s) (k.comp c) d (Fin.forall_fin_two.2 (by simp [e, l, e0, e1]))) F
theorem exists_cocycle_descent_forget_cusp {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (Y : MovingFourthPointWithInvolution χ) {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R]
    (κ : Y.Q →* R) (z : Y.Q → R) (cκ : Continuous κ) (cz : Continuous z) (h : ∀ u v, z (u * v) = z u + κ u * z v)
    (k3 : κ (Y.A.N.S.c 3 (ofAdd 1)) = 1) (z3 : z (Y.A.N.S.c 3 (ofAdd 1)) = 0) :
    ∃ (κ' : Y.P →* R) (z' : Y.P → R), Continuous κ' ∧ Continuous z' ∧ (∀ u v, z' (u * v) = z' u + κ' u * z' v) ∧ (∀ q, κ' (Y.A.φ q) = κ q) ∧ ∀ q, z' (Y.A.φ q) = z q := by
  have i : ∀ u, κ u * κ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  let D : Subgroup Y.Q :=
    { carrier := {u | κ u = 1 ∧ z u = 0}
      one_mem' := ⟨map_one κ, IR.twistedCocycle_one h⟩
      mul_mem' := fun a b => ⟨by rw [map_mul, a.1, b.1, mul_one], by rw [h, a.2, b.2]; simp⟩
      inv_mem' := fun {u} a => ⟨by simpa [a.1] using i u, by rw [IR.twistedCocycle_inv h, a.2]; simp⟩ }
  have : D.Normal := ⟨fun u a v => ⟨by rw [map_mul, map_mul, a.1, mul_one, i], by
    rw [h, h, map_mul, a.1, a.2, IR.twistedCocycle_inv h]; linear_combination (-z v) * i v⟩⟩
  have m : ∀ u v, Y.A.φ u = Y.A.φ v → κ u = κ v ∧ z u = z v := fun u v e => by
    have : u⁻¹ * v ∈ (Y.A.φ.toMonoidHom.ker : Set Y.Q) := show Y.A.φ (u⁻¹ * v) = 1 by rw [map_mul, map_inv, e, inv_mul_cancel]
    rw [Y.A.ker] at this
    have : u⁻¹ * v ∈ D := closure_minimal (t := D) (Subgroup.normalClosure_le_normal (N := D) (Set.singleton_subset_iff.2 ⟨k3, z3⟩))
      ((isClosed_eq cκ continuous_const).inter (isClosed_eq cz continuous_const)) this
    rw [← mul_inv_cancel_left u v, map_mul κ u, h u, this.1, this.2]
    simp
  choose s hs using Y.A.onto
  have a : ∀ q, κ (s (Y.A.φ q)) = κ q := fun q => (m _ _ (hs _)).1
  have b : ∀ q, z (s (Y.A.φ q)) = z q := fun q => (m _ _ (hs _)).2
  have qm := IsQuotientMap.of_surjective_continuous Y.A.onto Y.A.φ.continuous
  refine ⟨⟨⟨κ ∘ s, by simpa using a 1⟩, fun u v => ?_⟩, z ∘ s, qm.continuous_iff.2 (cκ.congr fun q => (a q).symm), qm.continuous_iff.2 (cz.congr fun q => (b q).symm), fun u v => ?_, a, b⟩
  · simpa [hs] using a (s u * s v)
  · simpa [hs, h] using b (s u * s v)
end ProPGrothendieck.FourPuncturedLine
