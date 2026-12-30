import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open IntegralClosureSubalgebra in
theorem reductionLiftBoundedPole_isAwayFromConstantTerms (hM1 : M1) (hFG : IntegralClosureFinitelyGenerated) (hSh : IntegralShift) (hBe : ReductionFromIntegral) (hVp : ReductionZeroSmallMultiple) : ReductionLiftBoundedPole := by
  intro l _ Ω κ F _ _ _ _ b M hG
  have ht0 : M.t ≠ 0 := t_ne M
  have hu0 : M.t⁻¹ ≠ 0 := inv_ne_zero ht0
  have m1t := (hM1 l Ω κ F b M M.t (Or.inl rfl)).1
  have m1u := (hM1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).1
  obtain ⟨N, z, hz, hzg⟩ := hFG l Ω κ F b M M.t (Or.inl rfl)
  choose e he using fun s => hSh l Ω κ F b M.t (z s) ht0 (hz s)
  refine ⟨∑ s, e s, fun m hm a ha hred => ?_⟩
  have hzm : ∀ s, M.t⁻¹ ^ m * z s ∈ IntegralOverChart b M.t⁻¹ := fun s =>
    he s m (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)) hm)
  obtain ⟨y, hy, hyr⟩ := hBe l Ω κ F b M hG m a ha hred
  have haN := ((m1t a).1 ha).1
  have hyN := ((m1u y).1 hy).1
  obtain ⟨x, hx⟩ : ∃ x, x = a - M.t ^ m * y := ⟨_, rfl⟩
  have hxN : M.IsIntegralOnAllComponents x := fun i => by rw [hx]; exact sub_mem (haN i) (mul_mem (pow_mem (t_mem i) m) (hyN i))
  have hx0 : ∀ i, M.red i x = 0 := by
    intro i
    rw [hx, red_sub (haN i) (mul_mem (pow_mem (t_mem i) m) (hyN i)), red_mul (pow_mem (t_mem i) m) (hyN i), hyr i,
      red_mul (pow_mem (u_mem i) m) (haN i), red_pow (t_mem i), red_pow (u_mem i), ← mul_assoc, ← mul_pow,
      ← red_mul (t_mem i) (u_mem i), mul_inv_cancel₀ ht0, red_one, one_pow, one_mul, sub_self]
  obtain ⟨v, c, hcN, hv0, hxc, hvc⟩ := hVp l Ω κ F b M x hxN hx0
  obtain ⟨n', hn'⟩ := hSh l Ω κ F b M.t⁻¹ y hu0 hy
  have hyn : M.t ^ (n' + 1) * y ∈ IntegralOverChart b M.t := by have h := hn' (n' + 1) (Nat.le_succ _); rwa [inv_inv] at h
  have hcn : M.t ^ (n' + 1) * c ∈ IntegralOverChart b M.t := by
    rcases hvc with hv | hc
    · refine (m1t _).2 ⟨fun i => mul_mem (pow_mem (t_mem i) _) (hcN i), fun P hP => ?_⟩
      have hv' : algebraMap Ω F v.1 ≠ 0 := (map_ne_zero (algebraMap Ω F)).2 (fun h => hv (Subtype.ext h))
      have hvP : (algebraMap Ω F v.1)⁻¹ ∈ P.1 := by rw [← map_inv₀]; exact P.2.1 _
      have e1 : M.t ^ (n' + 1) * a - M.t ^ m * (M.t ^ (n' + 1) * y) = algebraMap Ω F v.1 * (M.t ^ (n' + 1) * c) := by
        have hxt : M.t ^ (n' + 1) * x = algebraMap Ω F v.1 * (M.t ^ (n' + 1) * c) := by rw [hxc]; ring
        rw [← hxt, hx]; ring
      have e2 : M.t ^ (n' + 1) * c = (algebraMap Ω F v.1)⁻¹ * (M.t ^ (n' + 1) * a - M.t ^ m * (M.t ^ (n' + 1) * y)) := by
        rw [e1, inv_mul_cancel_left₀ hv']
      rw [e2]
      exact mul_mem hvP (sub_mem (mul_mem (pow_mem hP _) (((m1t a).1 ha).2 P hP))
        (mul_mem (pow_mem hP _) (((m1t _).1 hyn).2 P hP)))
    · rw [hc, mul_zero]; exact (I b M.t).zero_mem
  obtain ⟨p, hp⟩ := hzg _ hcn
  have hX : (Polynomial.X ^ (n' + 1) : Polynomial b.O) ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h; simp at this
  have hsp : ∃ a1 ∈ IntegralOverChart b M.t, ∃ b1 ∈ IntegralOverChart b M.t⁻¹, c = a1 + M.t ^ m * b1 := by
    refine ⟨∑ s, (Polynomial.divByMonic (p s) (Polynomial.X ^ (n' + 1))).eval₂ (ArtinSchreierPicard.up b.O) M.t * z s,
      (I b M.t).sum_mem (fun s _ => (I b M.t).mul_mem (mem_eval _ _) (hz s)),
      ∑ s, (M.t⁻¹ ^ (n' + 1) * (Polynomial.modByMonic (p s) (Polynomial.X ^ (n' + 1))).eval₂ (ArtinSchreierPicard.up b.O) M.t) * (M.t⁻¹ ^ m * z s),
      (I b M.t⁻¹).sum_mem (fun s _ => (I b M.t⁻¹).mul_mem (mem_rev ht0 _ _ (by
        have h := Polynomial.natDegree_modByMonic_lt (p s) (Polynomial.monic_X_pow (n' + 1)) hX
        rwa [Polynomial.natDegree_X_pow] at h)) (hzm s)), ?_⟩
    have hc' : c = M.t⁻¹ ^ (n' + 1) * (M.t ^ (n' + 1) * c) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_mul]
    rw [hc', hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    conv_lhs => rw [← Polynomial.modByMonic_add_div (p s) (Polynomial.X ^ (n' + 1))]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    have htN : M.t ^ (n' + 1) * M.t⁻¹ ^ (n' + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    have htu : M.t ^ m * M.t⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    linear_combination ((Polynomial.divByMonic (p s) (Polynomial.X ^ (n' + 1))).eval₂ (ArtinSchreierPicard.up b.O) M.t * z s) * htN -
      (M.t⁻¹ ^ (n' + 1) * (Polynomial.modByMonic (p s) (Polynomial.X ^ (n' + 1))).eval₂ (ArtinSchreierPicard.up b.O) M.t * z s) * htu
  obtain ⟨a1, ha1, b1, hb1, hsplit⟩ := hsp
  refine ⟨a - algebraMap Ω F v.1 * a1, fun i => sub_mem (haN i) (mul_mem (alg_mem i v) (((m1t a1).1 ha1).1 i)),
    fun i => ?_, fun P => ⟨fun hP => ?_, fun hP => ?_⟩⟩
  · rw [red_sub (haN i) (mul_mem (alg_mem i v) (((m1t a1).1 ha1).1 i)), red_mul (alg_mem i v) (((m1t a1).1 ha1).1 i),
      hv0 i, zero_mul, sub_zero]
  · exact sub_mem (((m1t a).1 ha).2 P hP) (mul_mem (P.2.1 _) (((m1t a1).1 ha1).2 P hP))
  · have huP : M.t⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem M.t).resolve_left hP
    have ea : a = algebraMap Ω F v.1 * c + M.t ^ m * y := by rw [← hxc, hx]; ring
    have e3 : M.t⁻¹ ^ m * (a - algebraMap Ω F v.1 * a1) = y + algebraMap Ω F v.1 * b1 := by
      have htu : M.t ^ m * M.t⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
      rw [ea, hsplit]; linear_combination (algebraMap Ω F v.1 * b1 + y) * htu
    rw [e3]
    exact add_mem (((m1u y).1 hy).2 P huP) (mul_mem (P.2.1 _) (((m1u b1).1 hb1).2 P huP))
end PadicSections.G.LocalCurveModels
