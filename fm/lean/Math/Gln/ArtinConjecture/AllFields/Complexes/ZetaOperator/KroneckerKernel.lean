import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.EulerFactors
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernelDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} (κ : X.KroneckerData R) {S : Set (Pl K)} {la la' χ : (Af K)ˣ → R}

theorem isKernel (N₁ N₂ : ℕ) : X.IsKernel (kernel κ N₁ N₂) := RankOneMeasure.kernel_cocycle X κ

theorem isSide (X : Side p K) : Kron.IsSide p (deg K) X.P := by
  have := X.totallyComplex
  have hp : p.Prime := Fact.out
  refine ⟨X.nonempty.2.1, ?_, by simp [← NumberField.InfinitePlace.sum_mult_eq, mul_comm]⟩
  have fin := (Lc.finite_wild p K).subset X.nonempty.2.1
  rw [← X.sum_locDeg.1, finsum_mem_eq_finite_toFinset_sum _ fin, finprod_mem_eq_finite_toFinset_prod _ fin, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v m => ?_
  have := Ideal.absNorm_dvd_norm_of_mem (I := v.asIdeal) (X.nonempty.2.1 (fin.mem_toFinset.1 m))
  rw [← map_natCast (algebraMap ℤ (NumberField.RingOfIntegers K)), Algebra.norm_algebraMap, ← Nat.cast_pow, Int.natCast_dvd_natCast] at this
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 this
  have ne : v.valuation K p ≠ 0 := by simp [hp.ne_zero]
  obtain ⟨e, he⟩ := Int.exists_eq_neg_ofNat ((WithZero.log_le_iff_le_exp ne).2 (Lc.valuation_nat_le v p))
  rw [locDeg, he, NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding', ← WithZero.exp_log ne, he,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change ((Ideal.absNorm v.asIdeal : NNReal) ^ (-e : ℤ) : NNReal) = (_ : ℝ)
  simp [hf, pow_mul']

theorem monic {J : Type} [Fintype J] [DecidableEq J] (F : Submodule K (J → K)) : Kron.IsMonic X.P p (Fintype.card J * deg K) (κ.c J) F := by
  obtain ⟨ζ, h⟩ := X.mu
  exact Kron.monic_all κ X.odd (isSide X) (h.isUnit_unit (NeZero.ne p)) (fun _ => RankOneMeasure.dvd_eps X _ _) F

theorem exists_kernel_eq_map (f : R →ₐ[ℤ_[p]] R') : ∃ κ' : X.KroneckerData R', ∀ N₁ N₂ s U, kernel κ' N₁ N₂ s U = f (kernel κ N₁ N₂ s U) := by
  have := Kron.exists_map κ f.toRingHom
  rw [show f.toRingHom.toMonoidHom.comp ((Units.coeHom R).comp ((eps p X.P R).comp princ)) = (Units.coeHom R').comp ((eps p X.P R').comp princ) from
    MonoidHom.ext fun _ => f.commutes _] at this
  exact this.imp fun _ h _ _ _ _ => h _ _ _

variable (lev : IsLev p S) (nil : IsNilpotent (p : R))
include lev nil

theorem zetaOne_lin (h : IsClassFn S la) (h' : IsClassFn S la') (a : R) : zetaOne κ S (a • la + la') = a * zetaOne κ S la + zetaOne κ S la' := by
  obtain ⟨n, x, y, z⟩ := ((RankOneMeasure.eventually_deep X lev nil h).and ((RankOneMeasure.eventually_deep X lev nil h').and
    (RankOneMeasure.eventually_deep X (la := a • la + la') lev nil (RankOneMeasure.classFn_op h h' (a * · + ·))))).exists
  have := x.isLab.map_top (RankOneMeasure.isFam_fund_rank_one X) (AddMonoidHom.mulLeft a)
  simp only [AddMonoidHom.coe_mulLeft] at this
  simp only [x.zetaOne, y.zetaOne, z.zetaOne, RankOneMeasure.tp, this, ← x.isLab.top_add (RankOneMeasure.isFam_fund_rank_one X), RankOneMeasure.weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_assoc]

theorem zetaOne_map (f : R →ₐ[ℤ_[p]] R') {κ' : X.KroneckerData R'} (e : ∀ s U, kernel κ' 1 1 s U = f (kernel κ 1 1 s U)) (h : IsClassFn S la) :
    zetaOne κ' S (f ∘ la) = f (zetaOne κ S la) := by
  obtain ⟨n, x, y⟩ := ((RankOneMeasure.eventually_deep X lev nil h).and
    (RankOneMeasure.eventually_deep X (la := f ∘ la) lev (by simpa using nil.map f) (RankOneMeasure.classFn_op h h fun a _ => f a))).exists
  have (x : (Af K)ˣ) : f (eps p X.P R x) = eps p X.P R' x := f.commutes _
  simp only [x.zetaOne, y.zetaOne, RankOneMeasure.tp, x.isLab.map_top (RankOneMeasure.isFam_fund_rank_one X) f, ← RankOneMeasure.kernel_one, e, RankOneMeasure.weight, map_mul, this, Function.comp_apply]

theorem isClassFn_bval_of_isClassFn (h : IsClassFn S la) : IsClassFn S (boundaryValue κ S χ la) := by
  have a : IsClassFn S fun x => (eps p .univ R x⁻¹ : R) := ⟨((eps_smooth .univ nil).comp_continuous continuous_inv).comp _,
    fun x u => by simp [show eps p .univ R (princ u) = 1 by simpa [eps, Lc.part_empty] using eps_princ (p := p) (R := R) .univ u],
    fun x u m => by simp [eps_unit _ _ lev.wild m]⟩
  convert RankOneMeasure.classFn_op a (RankOneMeasure.classFn_translates X lev.finite h fun la => zetaOne κ S fun h => la h * χ h) (· * ·) using 2 with x
  simp only [boundaryValue, mul_comm x]

end ArtinAllFields.Zeta
