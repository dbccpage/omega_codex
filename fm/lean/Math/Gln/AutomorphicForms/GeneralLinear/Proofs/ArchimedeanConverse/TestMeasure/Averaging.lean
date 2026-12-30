import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.CongruenceNeighbourhoods
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.SumOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureAveraging
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.CompactAveragingTheorem (fin_idx mean_eq act_sum supp_sum near_adelicBlockEmbed)

theorem mean {H H' : Type} [Group H] [Group H'] (u : H →* H') (hu : Function.Injective u) (X N : Subgroup H)
    [Finite (X ⧸ N.subgroupOf X)] (χ : H → ℂ) (mul : ∀ x ∈ X, ∀ y ∈ X, χ (x * y) = χ x * χ y)
    (abs : ∀ x ∈ X, ‖χ x‖ = 1) (hNX : ∀ n ∈ N, n ∈ X) (hN : ∀ n ∈ N, χ n = 1) (P : (H' → ℂ) → Prop)
    (hP : ∀ F, P F → ∀ n ∈ N, ∀ g, F (g * u n) = F g) :
    ∃ μ : H' →₀ ℂ, (∀ y ∈ μ.support, ∃ x ∈ X, y = u x ∧ μ y = conj (χ x)) ∧ 1 ∈ μ.support ∧
      ∀ F, P F → ∀ x ∈ X, ∀ g, act μ F (g * u x) = χ x * act μ F g := by
  have : Fintype (X ⧸ N.subgroupOf X) := Fintype.ofFinite _
  let rep : X ⧸ N.subgroupOf X → H := fun q => if q = ((1 : X) : X ⧸ N.subgroupOf X) then 1 else ((q.out : X) : H)
  have hrX : ∀ q, rep q ∈ X := fun q => by
    by_cases h : q = ((1 : X) : X ⧸ N.subgroupOf X)
    · simp only [rep, if_pos h]; exact X.one_mem
    · simp only [rep, if_neg h]; exact q.out.2
  have hrel : ∀ q, ∃ n ∈ N, ((q.out : X) : H) = rep q * n := fun q => by
    by_cases h : q = ((1 : X) : X ⧸ N.subgroupOf X)
    · refine ⟨((q.out : X) : H), ?_, by simp only [rep, if_pos h, one_mul]⟩
      have h1 : ((1 : X) : X ⧸ N.subgroupOf X) = ((q.out : X) : X ⧸ N.subgroupOf X) := by rw [QuotientGroup.out_eq', h]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
      simpa using h1
    · exact ⟨1, N.one_mem, by simp only [rep, if_neg h, mul_one]⟩
  have hinj : Function.Injective rep := fun q q' e => by
    obtain ⟨n, hn, e1⟩ := hrel q
    obtain ⟨n', hn', e2⟩ := hrel q'
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have : (((q.out : X)⁻¹ * (q'.out : X) : X) : H) = n⁻¹ * n' := by
      push_cast; rw [e1, e2, e]; group
    rw [this]; exact N.mul_mem (N.inv_mem hn) hn'
  have hval : ∀ q, (∑ i : X ⧸ N.subgroupOf X, Finsupp.single (u (rep i)) (conj (χ (rep i)))) (u (rep q)) = conj (χ (rep q)) := fun q => by
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      exact Finsupp.single_eq_of_ne fun e => hb (hinj (hu e.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne : ∀ x ∈ X, conj (χ x) ≠ 0 := fun x hx h => by
    have := abs x hx
    rw [(map_eq_zero _).1 h] at this; simp at this
  refine ⟨∑ i : X ⧸ N.subgroupOf X, Finsupp.single (u (rep i)) (conj (χ (rep i))), fun y hy => ?_, ?_, fun F hF x hx g => ?_⟩
  · obtain ⟨q, _, rfl⟩ := supp_sum _ _ _ hy
    exact ⟨rep q, hrX q, rfl, hval q⟩
  · have h1 : rep ((1 : X) : X ⧸ N.subgroupOf X) = 1 := by simp only [rep, if_true]
    have := hval ((1 : X) : X ⧸ N.subgroupOf X)
    rw [h1, map_one] at this
    rw [Finsupp.mem_support_iff, this]
    exact hne 1 X.one_mem
  · rw [act_sum, act_sum, Finset.mul_sum]
    have hφ : ∀ z ∈ X, ∀ n ∈ N, conj (χ (z * n)) * F (g * u (z * n)) = conj (χ z) * F (g * u z) := fun z hz n hn => by
      rw [mul z hz n (hNX n hn), hN n hn, mul_one, map_mul, ← mul_assoc, hP F hF n hn]
    have hm := mean_eq X N (fun z => conj (χ z) * F (g * u z)) hφ x hx
    have e1 : ∀ q : X ⧸ N.subgroupOf X, conj (χ (x * ((q.out : X) : H))) * F (g * u (x * ((q.out : X) : H))) =
        conj (χ (x * rep q)) * F (g * u (x * rep q)) := fun q => by
      obtain ⟨n, hn, e⟩ := hrel q
      rw [e, ← mul_assoc]; exact hφ _ (X.mul_mem hx (hrX q)) n hn
    have e2 : ∀ q : X ⧸ N.subgroupOf X, conj (χ ((q.out : X) : H)) * F (g * u ((q.out : X) : H)) =
        conj (χ (rep q)) * F (g * u (rep q)) := fun q => by
      obtain ⟨n, hn, e⟩ := hrel q
      rw [e]; exact hφ _ (hrX q) n hn
    simp only [e1, e2] at hm
    have hx1 : χ x * conj (χ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, abs x hx]; simp
    calc ∑ i : X ⧸ N.subgroupOf X, conj (χ (rep i)) * F (g * u x * u (rep i))
        = χ x * ∑ q : X ⧸ N.subgroupOf X, conj (χ (x * rep q)) * F (g * u (x * rep q)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [mul x hx _ (hrX q), map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, hx1, one_mul]
      _ = _ := by rw [hm, Finset.mul_sum]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → RamifiedMeanExists := by
  intro hb _ k _ _ _ _ m S u₀ δ ϖ₀ M X χ M₁ μc M' U hX hc
  have h1 : χ 1 = 1 := by
    have h := hX.mul 1 X.one_mem 1 X.one_mem
    rw [mul_one] at h
    have h0 : χ 1 ≠ 0 := fun e => by
      have := hX.abs 1 X.one_mem
      rw [e] at this; simp at this
    exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact h)).symm
  let N : Subgroup (G k m) :=
    { carrier := {y | y ∈ X ∧ χ y = 1 ∧ ∀ F : G k (m + 1) → ℂ, Lev S M' F → ∀ g, F (g * uh y) = F g}
      one_mem' := ⟨X.one_mem, h1, fun F _ g => by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨X.mul_mem ha.1 hb.1, by rw [hX.mul a ha.1 b hb.1, ha.2.1, hb.2.1, one_mul],
        fun F hF g => by rw [map_mul, ← mul_assoc, hb.2.2 F hF, ha.2.2 F hF]⟩
      inv_mem' := fun {a} ha => ⟨X.inv_mem ha.1, by
        have := hX.mul a ha.1 a⁻¹ (X.inv_mem ha.1)
        rw [mul_inv_cancel, h1, ha.2.1, one_mul] at this
        exact this.symm, fun F hF g => by
        have := ha.2.2 F hF (g * uh a⁻¹)
        rw [← this, mul_assoc, ← map_mul]; simp⟩ }
  have c := hb.cmp k m
  have dn : ∀ (M₂ : (Ad k)ˣ) (x : G k m), x ∈ X → Near Set.univ 1 M₂ x → Near S 0 M₂ x := fun M₂ x hx h =>
    ⟨by rw [(hX.on x hx).1]; simp, (hX.on x hx).2, h.2.2⟩
  have hfin : Finite (X ⧸ N.subgroupOf X) := fin_idx X N hX.cpt (fun x h => h)
    (inter_mem (c.opn 1 M' one_pos) (c.opn 1 M₁ one_pos)) fun x hx hV =>
      ⟨hx, (hX.lev x (dn M₁ x hx hV.2)).2, fun F hF g => hF _ g (near_adelicBlockEmbed hb.mat hb.cmp (dn M' x hx hV.1))⟩
  exact mean uh GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum.uh_injective X N χ hX.mul hX.abs (fun n hn => hn.1) (fun n hn => hn.2.1) (Lev S M')
    fun F hF n hn g => hn.2.2 F hF g

end GeneralLinearForms.Proofs₂.TestMeasureAveraging
