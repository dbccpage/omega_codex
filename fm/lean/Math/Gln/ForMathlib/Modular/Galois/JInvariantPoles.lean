import Gln.ForMathlib.Modular.Functions.LocalIntersection
import Gln.ForMathlib.Group.Dickson
import Gln.ForMathlib.Height.Growth
import Gln.ForMathlib.Modular.Hecke.Height
import Gln.ForMathlib.NumberField.Galois.Complex
import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Function Modular NumberField IsDedekindDomain Module Real AbsoluteValue
open scoped MatrixGroups

namespace SerreUniformityTheory

variable {O : ValuationSubring ℂ} {p : ℕ} {τ : ℍ}

section Multiplicative

variable [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {j y : K}
  {w : HeightOneSpectrum (𝓞 K)} {v : Fin 2 → ZMod p}

theorem valuation_natCast_eq_one_iff (hO : O.comap ι = (w.valuation K).valuationSubring) {m : ℕ} :
    O.valuation m = 1 ↔ ¬w.residueChar ∣ m := by
  rw [← map_natCast ι, w.valuation_eq_one_iff_of_comap_eq hO, w.valuation_natCast_eq_one_iff]

theorem le_ord_lineUnit_div (hj : ι j = jInvariant τ) (hv : v ≠ 0)
    (hy : ι y = lineUnit v 1 τ) {e : ℕ} {t : ℤ}
    (ord_j : w.ord j = e * t) (neg : t < 0) (tame : ¬p ∣ e) : e * p ≤ w.ord (y / j ^ 2) := by
  obtain ⟨O, hO⟩ := w.exists_valuationSubring_comap_eq ι
  have mem_iff {x} : ι x ∈ O ↔ 0 ≤ w.ord x :=
    (w.mem_iff_valuation_le_one_of_comap_eq hO).trans w.ord_nonneg_iff.symm
  have y_ne : y ≠ 0 := (map_ne_zero ι).1 (hy.trans_ne (lineUnit_ne_zero hv (by simp) τ))
  have e_pos : 0 < e := Nat.pos_of_ne_zero fun zero ↦ tame (by simp [zero])
  have e_le : e ≤ -w.ord j := by nlinarith
  have j_ne : j ≠ 0 := fun zero ↦ by simp [zero, e_pos.ne'] at e_le
  suffices e * p ≤ w.ord y - 2 * w.ord j by rwa [w.ord_div y_ne (pow_ne_zero 2 j_ne), w.ord_pow]
  obtain small | large :
      ι (y * j ^ (p - 1)) ∈ O ∨ O.valuation (ι (y ^ p * j)) = O.valuation (ι (j ^ p)) := by
    simpa only [map_mul ι, map_pow ι, hy, hj] using
      lineUnit_dichotomy_of_jInvariant_notMem hv (by rw [← hj, mem_iff]; omega)
  · have zero : 0 ≤ w.ord y + (p - 1) * w.ord j := by
      simpa [w.ord_mul, y_ne, j_ne, NeZero.pos] using mem_iff.1 small
    have le : e * p ≤ w.ord y - w.ord j := by nlinarith
    omega
  · have ord_eq : w.ord (y ^ p * j) = w.ord (j ^ p) :=
      congrArg (-·.log) ((HeightOneSpectrum.isEquiv_of_comap_eq hO).eq_iff.1 large)
    have mul_eq : e * -t = p * (w.ord y - w.ord j) := by
      simp [w.ord_mul, y_ne, j_ne] at ord_eq
      linarith
    have p_le : p ≤ -t := Int.le_of_dvd (by omega)
      ((Int.Prime.dvd_mul' Fact.out ⟨_, mul_eq⟩).resolve_left (mt Int.ofNat_dvd.1 tame))
    obtain ⟨le, nonneg⟩ : e * p ≤ -w.ord j ∧ 0 ≤ w.ord y - w.ord j := by
      constructor <;> nlinarith
    omega

variable [Algebra K ℂ] (hj : algebraMap K ℂ j = jInvariant τ)
  (misses : ¬GeneralLinearGroup.det.ker ≤ galoisImage p τ)
include hj misses

omit [NumberField K] in
theorem exists_lineUnit_mem : ∃ v ≠ 0, ∃ H : Subgroup Gal(ℂ/K), H.Normal ∧ ¬p ∣ H.index ∧
    lineUnit (p := p) v 1 τ ∈ IntermediateField.fixedField H := by
  let Γ := (galoisGraph p τ).comap ((MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).prodMap (.id _))
  let aut : Γ →* Gal(ℂ/K) := (MonoidHom.fst ..).comp Γ.subtype
  let matrix : Γ →* GL (Fin 2) (ZMod p) := (MonoidHom.snd ..).comp Γ.subtype
  have surjective : Surjective aut := fun σ ↦ by
    obtain ⟨M, hM⟩ := exists_isGaloisMatrix (σ := σ.toRingEquiv) (hj ▸ σ.commutes j) p
    exact ⟨⟨(σ, .mk'' M hM.isUnit_det), hM⟩, rfl⟩
  have range_le : matrix.range ≤ galoisImage p τ := fun _ ⟨x, eq⟩ ↦ ⟨_, x.2, eq⟩
  obtain ⟨v, hv, N, normal, index, stable⟩ :=
    Dickson.exists_normal matrix (mt (·.trans range_le) misses)
  refine ⟨v, hv, N.map aut, normal.map aut surjective,
    mt (·.trans (N.index_map_dvd surjective)) index, ?_⟩
  rintro ⟨_, ⟨⟨σ, g⟩, hσ⟩, hx, rfl⟩
  obtain ⟨t, ht : g.1 *ᵥ v = t • v⟩ := stable _ hx
  have t_ne : t ≠ 0 := left_ne_zero_of_smul (ht.symm.trans_ne ((smul_ne_zero_iff_ne g).2 hv))
  have same_line : lineUnit v (g * 1) τ = lineUnit v 1 τ := by
    simp [lineUnit, deltaQuotientSum, ← replicateCol_mulVec, ht, t_ne, -mulVec_fin_two]
  exact (hσ.map_apply lineUnit_mem 1).trans same_line

theorem mul_truncatedCount_le {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ w ∈ S, w.ord j < 0) :
    p * truncatedCount (K := K) S ≤ 3 * absLogHeight₁ (jInvariant τ) + (14 * log p + 76) := by
  obtain ⟨v, hv, H, _, index, mem⟩ := exists_lineUnit_mem hj misses
  have : H.FiniteIndex := ⟨fun zero ↦ index (by simp [zero])⟩
  let L := IntermediateField.fixedField H
  have : NumberField L := .of_module_finite K L
  obtain ⟨y, hy⟩ : ∃ y, algebraMap L ℂ y = lineUnit v 1 τ := ⟨⟨_, mem⟩, rfl⟩
  have algebraic : IsAlgebraic ℚ (jInvariant τ) :=
    hj ▸ (Algebra.IsAlgebraic.isAlgebraic j).algebraMap
  let J := ![jInvariant τ, 1]
  have poles (O : ValuationSubring ℂ) (s) (clears : ∀ i, s * J i ∈ O) : s ^ 1 *
      lineUnit v 1 τ ∈ O := by
    simpa using! mul_deltaQuotientSum_mem zero_le_one _
      (by simpa [J] using clears 1) (clears 0)
  have conjugates (σ : ℂ ≃+* ℂ) (l) (le : ∀ i, log⁺ ‖σ (J i)‖ ≤ l) :
      ‖σ (lineUnit v 1 τ)‖ ≤ exp ((1 : ℕ) * l + (14 * log p + 76)) := by
    grw [lineUnit, norm_map_deltaQuotientSum_le zero_le_one, ← le 0]
    simp [J, add_assoc]
  have height_le : absLogHeight₁ (lineUnit v 1 τ) ≤
      absLogHeight₁ (jInvariant τ) + (14 * log p + 76) := by
    simpa [J, ← absLogHeight₁_eq_absLogHeight] using (isAlgebraic_and_absLogHeight₁_le
      (by simp [J, Fin.forall_fin_two, algebraic, isAlgebraic_one]) (i := 1) rfl (by positivity) poles conjugates).2
  let x := y / algebraMap K L j ^ 2
  let b := (S : Set (HeightOneSpectrum (𝓞 K))).indicator fun _ ↦ (1 : ℝ)
  have finite : b.HasFiniteSupport := S.finite_toSet.subset Set.support_indicator_subset
  have order (Q : HeightOneSpectrum (𝓞 L)) (pos : 0 < p * b (Q.under (𝓞 K))) :
      Q.asIdeal.ramificationIdx (𝓞 K) * (p * b (Q.under (𝓞 K))) ≤ Q.ord x := by
    have hQ : Q.under (𝓞 K) ∈ S := by_contra fun notMem ↦ by simp [b, notMem] at pos
    have e_dvd : Q.asIdeal.ramificationIdx (𝓞 K) ∣ H.index :=
      Q.ramificationIdx_dvd_finrank.trans (IntermediateField.finrank_fixedPoints_dvd_index H)
    grw [← le_ord_lineUnit_div (ι := algebraMap L ℂ) hj hv hy (Q.ord_algebraMap j) (hS _ hQ)
      (mt (·.trans e_dvd) index)]
    simp [b, hQ]
  calc _ ≤ absLogHeight₁ x := by
        rw [truncatedCount_eq_primeAverage, ← primeAverage_const_mul]
        exact primeAverage_le_absLogHeight₁ (finite.fun_mul_right _) order
    _ ≤ absLogHeight₁ (lineUnit v 1 τ) + 2 * absLogHeight₁ (jInvariant τ) := by
        grw [absLogHeight₁_div_le, ← hy, ← hj]
        simp [absLogHeight₁_pow, absLogHeight₁_map]
    _ ≤ _ := by
        grw [height_le]
        exact le_of_eq (by ring)

theorem exists_jInvariant_integral_away_log_le :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ O : ValuationSubring ℂ, O.valuation m = 1 → jInvariant τ ∈ O) ∧
      log m ≤ finrank ℚ K / p * (3 * absLogHeight₁ (jInvariant τ) + (14 * log p + 76)) := by
  have finite : {w : HeightOneSpectrum (𝓞 K) | w.ord j < 0}.Finite :=
    (HeightOneSpectrum.hasFiniteSupport_ord j).subset fun _ pole ↦ pole.out.ne
  obtain ⟨S, hS⟩ := finite.exists_finset_coe
  set ι := algebraMap K ℂ
  refine ⟨∏ w ∈ S, w.residueChar, S.prod_ne_zero_iff.2 fun w _ ↦ w.residueChar_prime.ne_zero,
    fun O unit ↦ hj ▸ ?_, ?_⟩
  ·
    obtain top | ne_top := eq_or_ne (O.comap ι) ⊤
    · exact top.ge (ValuationSubring.mem_top j)
    obtain ⟨w, hO⟩ : ∃ w : HeightOneSpectrum (𝓞 K), O.comap ι = (w.valuation K).valuationSubring :=
      ValuationSubring.exists_heightOneSpectrum_eq_of_ne_top ne_top
    rw [valuation_natCast_eq_one_iff hO] at unit
    rw [w.mem_iff_valuation_le_one_of_comap_eq hO, ← w.ord_nonneg_iff, ← not_lt]
    exact fun pole ↦ unit (S.dvd_prod_of_mem _ (hS.ge pole))
  · grw [log_prod_residueChar_le, ← mul_truncatedCount_le hj misses hS.le, ← mul_assoc,
      div_mul_cancel₀ _ (NeZero.ne _)]

end Multiplicative

end SerreUniformityTheory
