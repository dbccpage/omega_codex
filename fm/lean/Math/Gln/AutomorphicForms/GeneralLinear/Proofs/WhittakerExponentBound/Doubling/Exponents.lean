import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem ht_unit (v : Pl k) (x y : ℂ) (hy : ‖y‖ = 1) : ht v (x * y) = ht v x := by
  unfold ht; rw [norm_mul, hy, mul_one]

theorem main : NumberFieldPlaces.St_q1 → WhittakerRays.St_o0 → WhittakerRays.St_o1 → WhittakerRays.St_mul → WhittakerRays.St_half → WhittakerExponentBound.St_full → WhittakerExponentBound.St_ex := by
  intro hq h0 h1 hmul hhalf hfull k _ _ _ _ v d τ W b α' hR hS hnd hn hW β hβ
  have hα : α' ≠ 0 := hR.1
  have hEd : Eigen d := hW.mono fun u ⟨x, _, h, _⟩ => ⟨x, h⟩
  have hEτ : Eigen τ := hW.mono fun u ⟨_, y, _, h, _⟩ => ⟨y, h⟩
  have hEW : ∀ i, Eigen (W.f i) := fun i => hW.mono fun u ⟨_, _, _, _, c, hc, _⟩ => ⟨c i, hc i⟩
  obtain ⟨L, hL, hExq⟩ := hfull k v τ b hEτ hS hnd
  obtain ⟨o, ho⟩ := h0 k v d hEd
  choose o' ho' using fun i => h0 k v (W.f i) (hEW i)
  have hb0 : ∀ z ∈ b, z ≠ 0 := fun z hz h => by have := hn z hz; rw [h, norm_zero] at this; exact zero_ne_one this
  have hz0 : α' * β ≠ 0 := mul_ne_zero hα (hb0 β hβ)
  have hsum := hmul k v d τ W L o o' hW hExq ho ho' (α' * β) hz0
  have hmemL : ∀ x, x ∈ L ↔ x ∈ b := fun x => by rw [← hL]; exact Multiset.mem_coe.symm
  have hnn : ∀ x ∈ L, 0 ≤ o (α' * β / x) := by
    intro x hx
    by_contra hneg
    have hxb := (hmemL x).1 hx
    have hne : α' * β / x ≠ 0 := div_ne_zero hz0 (hb0 x hxb)
    have h2 := (h1 k v d o hEd ho _ hne).2 (not_le.1 hneg)
    have h3 : ht v (α' * β / x) = ht v α' := by
      rw [div_eq_mul_inv, mul_assoc, ht_unit v α' (β * x⁻¹) (by rw [norm_mul, norm_inv, hn β hβ, hn x hxb]; simp)]
    have h4 := hhalf k v d α' hR
    rw [h3] at h2; linarith
  have hpos : 0 < (L.map fun x => o (α' * β / x)).sum := by
    have hβL := (hmemL β).2 hβ
    have h5 : 0 < o (α' * β / β) := by
      rw [mul_div_assoc, div_self (hb0 β hβ), mul_one]
      exact ((h1 k v d o hEd ho α' hα).1).2 hR
    have h6 : o (α' * β / β) ≤ (L.map fun x => o (α' * β / x)).sum :=
      List.single_le_sum (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hnn x hx) _ (List.mem_map.2 ⟨β, hβL, rfl⟩)
    omega
  rw [← hsum] at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ)) (by simpa using hpos)
  have hq0 : 0 < q v := by have := (hq k).1 v; linarith
  have hne : α' * β * ((q v ^ W.x i : ℝ) : ℂ) ≠ 0 := mul_ne_zero hz0 (by exact_mod_cast (Real.rpow_pos_of_pos hq0 _).ne')
  exact ⟨i, ((h1 k v (W.f i) (o' i) (hEW i) (ho' i) _ hne).1).1 hi⟩

end GeneralLinearForms.Proofs₂.DoublingExponents
