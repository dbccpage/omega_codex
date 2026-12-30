import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.ResidueDegreeOne
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.InvolutionRestriction
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem fin_le_eventually (d11 : ReflectionTowerDatum d10) (L1 : Fld) [FiniteDimensional ℚ L1] :
    ∃ n0, ∀ n ≥ n0, L1 ≤ d11.Fn n := by
  let b := Module.finBasis ℚ L1
  let T : Set Qb := Set.range fun i => ((b i : L1) : Qb)
  have hT : T.Finite := Set.finite_range _
  have ev : ∀ᶠ n in Filter.atTop, ∀ t ∈ T, t ∈ d11.Fn n :=
    (Filter.eventually_all_finite hT).2 fun t _ => by
      obtain ⟨m, hm⟩ := d11.exh t
      exact Filter.eventually_atTop.2 ⟨m, fun n hn => d11.mono hn hm⟩
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 ev
  refine ⟨n0, fun n hn x hx => ?_⟩
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : L1) : Qb) := by
    have := congrArg L1.val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    exact this.symm
  rw [hx']
  exact sum_mem fun i _ => IntermediateField.smul_mem _ (hn0 n hn _ ⟨i, rfl⟩)

theorem small_eventually (d11 : ReflectionTowerDatum d10) {L : AbsGaloisRat → ℤ_[p]} {E : Fld} (hEK : E ≤ d9.K)
    (hcont : ContinuousOn L (Gal E : Set AbsGaloisRat)) (h1 : L 1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n0, ∀ n ≥ n0, ∀ u ∈ Gal (d11.Fn n), ‖L u‖ < ε := by
  have hw := hcont 1 (one_mem _)
  have hb : L ⁻¹' Metric.ball (L 1) ε ∈ nhdsWithin 1 (Gal E : Set AbsGaloisRat) := hw (Metric.ball_mem_nhds _ hε)
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hb
  obtain ⟨L1, hfd, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb V).1 hV
  obtain ⟨n0, hn0⟩ := fin_le_eventually d11 L1
  refine ⟨n0, fun n hn u hu => ?_⟩
  have huV : u ∈ V := hsub (ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti (hn0 n hn) hu)
  have huE : u ∈ Gal E := ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti (hEK.trans (K_Fn d11 n)) hu
  have := hVs ⟨huV, huE⟩
  simp only [Set.mem_preimage, Metric.mem_ball, h1, dist_zero_right] at this
  exact this

theorem residueCard_pos₉ (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) (n : ℕ) : 0 < qN d9.F (d11.q g n) := by
  obtain ⟨hmax, -, -⟩ := d11.frob g hg n
  obtain ⟨φ, hφ⟩ := exists_frob d11 hg n
  rcases Nat.eq_zero_or_pos (qN d9.F (d11.q g n)) with h | h
  · exfalso
    have h0 := hφ.2 0
    rw [h, pow_zero, smul_zero, zero_sub] at h0
    exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using neg_mem h0))
  · exact h

theorem k_le_K : d2.k ≤ d9.K := by
  have hK : d9.K = d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p := rfl
  rw [hK]; exact le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem F_le_K : d9.F ≤ d9.K := by
  have hK : d9.K = d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p := rfl
  rw [hK]; exact le_sup_right.trans le_sup_left

theorem E_le_k : d2.E ≤ d2.k := by
  have hk : d2.k = d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2) := rfl
  rw [hk]; exact le_sup_left.trans le_sup_left

section lam
variable {a : ℚ} {L : AbsGaloisRat → ℤ_[p]} (hadd : ∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), L (x * y) = L x + L y)
  (hinv : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), L (c * h * c⁻¹) = -L h)
include hadd

theorem L_one : L 1 = 0 := by
  have := hadd 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  have h2 : L 1 + L 1 - L 1 = L 1 - L 1 := by rw [← this]
  simpa using h2

theorem L_inv {e : AbsGaloisRat} (he : e ∈ Gal (sqrtF a)) : L e⁻¹ = -L e := by
  have := hadd e he e⁻¹ (inv_mem he)
  rw [mul_inv_cancel, L_one hadd] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem L_conj_fix {e h : AbsGaloisRat} (he : e ∈ Gal (sqrtF a)) (hh : h ∈ Gal (sqrtF a)) : L (e * h * e⁻¹) = L h := by
  rw [hadd _ (mul_mem he hh) _ (inv_mem he), hadd _ he _ hh, L_inv hadd he]; abel

include hinv

theorem L_conj_neg (ha : a < 0) {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') {τ : AbsGaloisRat} (hτ : τ (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a)
    {h : AbsGaloisRat} (hh : h ∈ Gal (sqrtF a)) : L (τ * h * τ⁻¹) = -L h := by
  have hc := cc_neg ha hc'
  have he : c'⁻¹ * τ ∈ Gal (sqrtF a) := by
    apply mem_Gal_sq
    rw [AlgEquiv.mul_apply, hτ, ← hc, inv_app]
  have e : τ * h * τ⁻¹ = c' * ((c'⁻¹ * τ) * h * (c'⁻¹ * τ)⁻¹) * c'⁻¹ := by group
  rw [e, hinv c' hc' _ (mul_mem (mul_mem he hh) (inv_mem he)), L_conj_fix hadd he hh]

theorem apply_conj_eq_or_eq_neg (ha : a < 0) {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') (τ : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal (sqrtF a)) :
    L (τ * h * τ⁻¹) = L h ∨ L (τ * h * τ⁻¹) = -L h := by
  rcases galois_sqrt_eq_or_eq_neg a τ with h1 | h1
  · exact Or.inl (L_conj_fix hadd (mem_Gal_sq h1) hh)
  · exact Or.inr (L_conj_neg hadd hinv ha hc' h1 hh)

end lam

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
