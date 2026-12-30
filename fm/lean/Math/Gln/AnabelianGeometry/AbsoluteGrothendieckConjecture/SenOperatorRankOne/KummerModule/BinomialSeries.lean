import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Quotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.SenOperatorRankOne.Inst

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem C_prime_mem_padicSeriesMaxIdeal : (MvPowerSeries.C (p : ℤ_[p]) : padicIntSeries p) ∈ padicSeriesMaxIdeal p :=
  Ideal.subset_span (by simp)

theorem X_mem_padicSeriesMaxIdeal : (MvPowerSeries.X 0 : padicIntSeries p) ∈ padicSeriesMaxIdeal p :=
  Ideal.subset_span (by simp)

theorem mem_padicSeriesMaxIdeal_pow_of_dvd_coeff : ∀ (K : ℕ) (f : padicIntSeries p),
    (∀ j < K, (p : ℤ_[p]) ^ (K - j) ∣ coeff (single (0 : Fin 1) j) f) → f ∈ padicSeriesMaxIdeal p ^ K := by
  intro K
  induction K with
  | zero => intro f _; simp
  | succ K ih =>
    intro f hf
    obtain ⟨g, hg⟩ : ∃ g : padicIntSeries p, g = fun I => coeff (I + single 0 1) f := ⟨_, rfl⟩
    have hgc : ∀ n : ℕ, coeff (single (0 : Fin 1) n) g = coeff (single (0 : Fin 1) (n + 1)) f := by
      intro n
      rw [hg, single_add]
      rfl
    have hdec : f = MvPowerSeries.C (coeff (single (0 : Fin 1) 0) f) + MvPowerSeries.X 0 * g := by
      refine finOne_ext_coeff_single fun n => ?_
      rcases n with _ | n
      · rw [map_add, coeff_single_zero_X_mul, add_zero, coeff_C, if_pos (by simp)]
      · rw [map_add, binomialSeries_coeff_X_mul_succ, coeff_C, if_neg (by simp), zero_add, hgc]
    have hgm : g ∈ padicSeriesMaxIdeal p ^ K := ih g fun j hj => by
      rw [hgc]
      have := hf (j + 1) (by omega)
      rwa [show K + 1 - (j + 1) = K - j by omega] at this
    have hCm : MvPowerSeries.C (coeff (single (0 : Fin 1) 0) f) ∈ padicSeriesMaxIdeal p ^ (K + 1) := by
      obtain ⟨b, hb⟩ := hf 0 (by omega)
      rw [hb, Nat.sub_zero, map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow C_prime_mem_padicSeriesMaxIdeal _)
    have hXg : MvPowerSeries.X 0 * g ∈ padicSeriesMaxIdeal p ^ (K + 1) := by
      have e : padicSeriesMaxIdeal p ^ (K + 1) = padicSeriesMaxIdeal p * padicSeriesMaxIdeal p ^ K := pow_succ' _ _
      rw [e]
      exact Ideal.mul_mem_mul X_mem_padicSeriesMaxIdeal hgm
    rw [hdec]
    exact Ideal.add_mem _ hCm hXg

theorem pow_sub_dvd_ringChoose (K : ℕ) (c : ℤ_[p]) (hc : (p : ℤ_[p]) ^ K ∣ c) (j : ℕ) (hj : 1 ≤ j) :
    (p : ℤ_[p]) ^ (K - j) ∣ Ring.choose c j := by
  obtain ⟨v, j', hj', hjeq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := j) (by omega) p (Fact.out : p.Prime).ne_one
  have hsm := Ring.choose_smul_choose c hj
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at hsm
  have hdiv : (p : ℤ_[p]) ^ K ∣ (j : ℤ_[p]) * Ring.choose c j := hsm ▸ Dvd.dvd.mul_right hc _
  have hjc : (j : ℤ_[p]) = (p : ℤ_[p]) ^ v * (j' : ℤ_[p]) := by
    rw [hjeq]
    push_cast
    ring
  rw [hjc, mul_assoc] at hdiv
  have hu : IsUnit ((j' : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => hj' ?_)
    rw [PadicInt.norm_lt_one_iff_dvd] at hlt
    have h1 : (p : ℤ_[p]) ^ 1 ∣ ((j' : ℤ) : ℤ_[p]) := by simpa using hlt
    rw [PadicInt.pow_p_dvd_int_iff] at h1
    exact_mod_cast (by simpa using h1 : (p : ℤ) ∣ (j' : ℤ))
  have hj0 : j' ≠ 0 := by
    rintro rfl
    omega
  have hpv : p ^ v ≤ j := by
    rw [hjeq]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj0)
  have hvp : v < p ^ v := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  by_cases hvK : v ≤ K
  · have h2 : (p : ℤ_[p]) ^ (K - v) ∣ (j' : ℤ_[p]) * Ring.choose c j := by
      rw [← Nat.sub_add_cancel hvK, pow_add, mul_comm ((p : ℤ_[p]) ^ (K - v))] at hdiv
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ padicInt_prime_ne_zero)).1 hdiv
    have h3 : (p : ℤ_[p]) ^ (K - v) ∣ Ring.choose c j := hu.dvd_mul_left.1 h2
    exact (pow_dvd_pow _ (by omega)).trans h3
  · rw [show K - j = 0 by omega, pow_zero]
    exact one_dvd _

theorem binomialSeries_sub_one_mem_padicSeriesMaxIdeal_pow (K : ℕ) (c : ℤ_[p]) (hc : (p : ℤ_[p]) ^ K ∣ c) :
    padicBinomialSeries₂ (RingHom.id ℤ_[p]) c - 1 ∈ padicSeriesMaxIdeal p ^ K := by
  apply mem_padicSeriesMaxIdeal_pow_of_dvd_coeff
  intro j _
  rcases j with _ | j
  · rw [single_zero, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]
    exact dvd_zero _
  · rw [map_sub, coeff_single_padicBinomialSeries, coeff_one, if_neg (by simp), sub_zero, RingHom.id_apply]
    exact pow_sub_dvd_ringChoose K c hc (j + 1) (by omega)

theorem hasSubst_binomialSeries_sub_one (a : ℤ_[p]) :
    HasSubst (fun _ : Fin 1 => (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1 : padicIntSeries p)) :=
  hasSubst_of_constantCoeff_zero fun _ => by rw [map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]

theorem sub_bin (a c : ℤ_[p]) :
    binomialSubstPadicInt p a (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) = padicBinomialSeries₂ (RingHom.id ℤ_[p]) (c * a) := by
  have hinj : Function.Injective
      (MvPowerSeries.map (σ := Fin 1) (PadicInt.Coe.ringHom (p := p))) := by
    intro f g h
    ext I
    have := congrArg (coeff I) h
    simp only [coeff_map] at this
    exact PadicInt.ext this
  have hmb : ∀ b : ℤ_[p], MvPowerSeries.map (PadicInt.Coe.ringHom (p := p))
      (padicBinomialSeries₂ (RingHom.id ℤ_[p]) b) = padicBinomialSeries₂ (PadicInt.Coe.ringHom (p := p)) b := by
    intro b
    ext I
    rw [coeff_map, coeff_padicBinomialSeries, coeff_padicBinomialSeries, RingHom.id_apply]
  apply hinj
  unfold binomialSubstPadicInt
  rw [MvPowerSeries.map_subst (hasSubst_binomialSeries_sub_one a), hmb, hmb]
  simp only [map_sub, map_one, hmb]
  exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.subst_padicBinomialSeries _ c a

end

end AbsoluteGrothendieck.SenOperatorRankOne.Inst
