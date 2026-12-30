import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.LinearFactors
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.IrrationalRadius
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Uniformizer
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.PlaceComap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_monic_root_coeff_mem (k : FinitePadicSubfield l) (c : Ω) : ∃ P : Polynomial Ω, P.Monic ∧ 0 < P.natDegree ∧ P.eval c = 0 ∧
    ∀ i, b.j (P.coeff i) ∈ k.1 := by
  have halg : IsAlgebraic ℚ_[l] (b.j c) := (b.ok.2.2.2 _).1 ⟨c, rfl⟩
  have hint : IsIntegral ℚ_[l] (b.j c) := halg.isIntegral
  have hrange : ∀ a : ℚ_[l], algebraMap ℚ_[l] ℂ_[l] a ∈ b.j.range :=
    fun a => (b.ok.2.2.2 _).2 (isAlgebraic_algebraMap a)
  let e : Ω ≃+* b.j.range := RingEquiv.ofBijective b.j.rangeRestrict
    ⟨fun x y h => b.j.injective (congrArg Subtype.val h), b.j.rangeRestrict_surjective⟩
  let ψ : ℚ_[l] →+* Ω := e.symm.toRingHom.comp ((algebraMap ℚ_[l] ℂ_[l]).codRestrict b.j.range hrange)
  have hψ : ∀ a, b.j (ψ a) = algebraMap ℚ_[l] ℂ_[l] a := by
    intro a
    have := e.apply_symm_apply ((algebraMap ℚ_[l] ℂ_[l]).codRestrict b.j.range hrange a)
    exact congrArg Subtype.val this
  have hcomp : b.j.comp ψ = algebraMap ℚ_[l] ℂ_[l] := RingHom.ext hψ
  refine ⟨(minpoly ℚ_[l] (b.j c)).map ψ, (minpoly.monic hint).map ψ, ?_, ?_, ?_⟩
  · rw [(minpoly.monic hint).natDegree_map]; exact minpoly.natDegree_pos hint
  · apply b.j.injective
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, ← Polynomial.aeval_def, minpoly.aeval]
  · intro i; rw [Polynomial.coeff_map, hψ]; exact k.1.algebraMap_mem _

theorem exists_rpow_pow_eq_zpow (q : ℚ) (M : ℕ) (hM : q.den ∣ M) : ∃ z : ℤ, ((l : ℝ) ^ (q : ℝ)) ^ M = (l : ℝ) ^ z := by
  obtain ⟨t, rfl⟩ := hM
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  refine ⟨q.num * t, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl, ← Real.rpow_intCast]
  congr 1
  have h := Rat.mul_den_eq_num q
  push_cast
  have h' : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast h
  rw [← h']; ring

theorem exists_norm_eq_prime_zpow (k : FinitePadicSubfield l) (z : ℤ) : ∃ μ : Ω, μ ≠ 0 ∧ b.j μ ∈ k.1 ∧ ‖b.j μ‖ = (l : ℝ) ^ z := by
  have hc : CharZero Ω := ModelPlaceValues.charZero b
  have hl0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨(l : Ω) ^ (-z), zpow_ne_zero _ hl0, ?_, ?_⟩
  · rw [map_zpow₀, map_natCast]; exact zpow_mem (natCast_mem k.1 l) _
  · rw [map_zpow₀, map_natCast, norm_zpow, CyclotomicUniformizerNorm.norm_l l, inv_zpow', neg_neg]

theorem exists_norm_eq_pow_mem (k : FinitePadicSubfield l) (γ1 γ2 : Ω) (h1 : γ1 ≠ 0) (h2 : γ2 ≠ 0) : ∃ (N : ℕ) (μ1 μ2 : Ω), 0 < N ∧ μ1 ≠ 0 ∧
    μ2 ≠ 0 ∧ b.j μ1 ∈ k.1 ∧ b.j μ2 ∈ k.1 ∧ ‖b.j μ1‖ = ‖b.j γ1‖ ^ N ∧ ‖b.j μ2‖ = ‖b.j γ2‖ ^ N := by
  obtain ⟨q1, hq1⟩ := PadicComplexNormValues.cl_norm_rat (b.j γ1) ((_root_.map_ne_zero _).2 h1)
  obtain ⟨q2, hq2⟩ := PadicComplexNormValues.cl_norm_rat (b.j γ2) ((_root_.map_ne_zero _).2 h2)
  obtain ⟨z1, hz1⟩ := exists_rpow_pow_eq_zpow (l := l) q1 (q1.den * q2.den) (dvd_mul_right _ _)
  obtain ⟨z2, hz2⟩ := exists_rpow_pow_eq_zpow (l := l) q2 (q1.den * q2.den) (dvd_mul_left _ _)
  obtain ⟨μ1, hμ1, hk1, hn1⟩ := exists_norm_eq_prime_zpow (b := b) k z1
  obtain ⟨μ2, hμ2, hk2, hn2⟩ := exists_norm_eq_prime_zpow (b := b) k z2
  exact ⟨q1.den * q2.den, μ1, μ2, Nat.mul_pos q1.den_pos q2.den_pos, hμ1, hμ2, hk1, hk2,
    by rw [hn1, hq1, hz1], by rw [hn2, hq2, hz2]⟩

theorem ev_mem (k : FinitePadicSubfield l) (f : F) (P : Polynomial Ω) (hP : ∀ i, b.j (P.coeff i) ∈ k.1) :
    P.eval₂ (algebraMap Ω F) f ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem ?_ _)
  · exact Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨_, hP i, rfl⟩)
  · exact Subfield.subset_closure (Set.mem_insert _ _)

theorem nprod (g : Ω → Ω) (s : Multiset Ω) : ‖b.j (s.map g).prod‖ = (s.map fun a => ‖b.j (g a)‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

end GaussValuationMembership
end PadicSections.G.LocalCurveModels
