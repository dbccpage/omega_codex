import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingInequality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem card_tensor₅ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  unfold ten
  rw [Multiset.card_bind]
  simp [Multiset.map_const', Multiset.sum_replicate]

theorem ht_mul (v : Pl k) (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) : ht v (x * y) = ht v x + ht v y := by
  unfold ht
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), add_div]

theorem ht_q (hq : NumberFieldPlaces.St_q1) (v : Pl k) (x : ℝ) : ht v ((q v ^ x : ℝ) : ℂ) = x := by
  have h2 := (hq k).1 v
  have h0 : 0 < q v := by linarith
  unfold ht
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), Real.log_rpow h0, mul_div_assoc, div_self (Real.log_pos (by linarith)).ne', mul_one]

theorem main : NumberFieldPlaces.St_q1 → SaturatedPlaceSets.St_sat → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerRays.St_ml1 → WhittakerRays.St_endR → WhittakerExponentBound.SatakeModulusExponentNonneg → WhittakerExponentBound.St_nz → WhittakerExponentBound.IsobaricSumParametersRealized → WhittakerExponentBound.St_dbl := by
  intro hq hsat _ hml1 hendR hbd0 hnz haaY k _ _ _ _ hP hdeg E hE hB v c δ α h2 hb hr
  by_contra hlt
  have hlt' : E < 2 * (ht v α - δ) := not_le.1 hlt
  have hα : α ≠ 0 := hr.1
  have hfin : {u | ¬ ∃ a, Sat u c.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ}.Finite := hb
  obtain ⟨S, hSsub, hS0⟩ := hsat k (insert v hfin.toFinset)
  have hex : ∀ u, ∃ a : Multiset ℂ, u ∉ S → Sat u c.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ := by
    intro u
    by_cases h : ∃ a, Sat u c.φ a ∧ ∀ z ∈ a, ‖z‖ ≤ q u ^ δ
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hSsub (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 h))) h'⟩
  choose a ha using hex
  have hPa : Par c S a := fun u hu => (ha u hu).1
  obtain ⟨Y, hY⟩ := hP S hS0 c c a a hPa hPa
  have hδ := hbd0 k c δ hb
  have hq0 : ∀ u : Pl k, 0 < q u := fun u => by have := (hq k).1 u; linarith
  have hinf : Infinite (Pl k) := (hq k).2.1
  obtain ⟨u₀, hu₀⟩ := Infinite.exists_notMem_finset S
  have hrank : Y.rank = c.n * c.n := by
    obtain ⟨b, hb1, hb2⟩ := hY u₀ hu₀
    have e := congrArg Multiset.card hb2
    rw [card_tensor₅, (ha u₀ hu₀).1.1, Multiset.card_sum] at e
    simp only [Multiset.card_map] at e
    unfold RealIsobaricSum.rank
    rw [e]; exact Finset.sum_congr rfl fun i _ => (hb1 i).1.symm
  have hn4 : 4 ≤ c.n * c.n := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, Y.rank = m + 1 := ⟨Y.rank - 1, by omega⟩
  have hr0 : 0 < Y.r := by
    by_contra h0
    have : Y.r = 0 := by omega
    have h1 : Y.rank = 0 := by
      unfold RealIsobaricSum.rank
      haveI : IsEmpty (Fin Y.r) := by rw [this]; infer_instance
      exact Finset.sum_of_isEmpty _
    omega
  have hvS : v ∈ S := hSsub (Finset.mem_insert_self _ _)
  have hLead : Lead v (m + 1) (fun w => ten (a w) (a w)) (α * α) := by
    refine hml1 k v hP hdeg m _ S (2 * δ) E (α * α) (by omega) (fun S' hS' c' hc' => ?_) (fun u hu z hz => ?_) (by linarith) hE
      (fun f u β hf hβ => ?_) ?_ (hnz k v hP c c α α S a a m hPa hPa hr hr)
    · have := haaY k Y S' (fun w => ten (a w) (a w)) c' hr0 ⟨v, hS' hvS⟩ (fun u hu => hY u fun h => hu (hS' h)) hc'
      rw [hm] at this; exact this
    · unfold ten at hz
      obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, two_mul, Real.rpow_add (hq0 u)]
      exact mul_le_mul ((ha u hu).2 x hx) ((ha u hu).2 y hy) (norm_nonneg _) (Real.rpow_nonneg (hq0 u).le _)
    · have := hB f 0 u β (hf.mono fun w ⟨a', h1, h2⟩ => ⟨a', h1, fun z hz => by rw [h2 z hz, Real.rpow_zero]⟩) hβ
      linarith
    · rw [ht_mul v α α hα hα]; linarith
  rw [← hm] at hLead
  obtain ⟨i, hi⟩ := hendR k v Y _ (α * α) (mul_ne_zero hα hα)
    (by
      have : {u | ¬ Y.HasIsobaricSatakeParameters u (ten (a u) (a u))} ⊆ (S : Set (Pl k)) := fun u hu => by
        by_contra h; exact hu (hY u h)
      exact S.finite_toSet.subset this) hLead
  have hBi : Bdd (Y.f i) (2 * δ + Y.x i) := by
    have : {u | ¬ ∃ a', Sat u (Y.f i).φ a' ∧ ∀ z ∈ a', ‖z‖ ≤ q u ^ (2 * δ + Y.x i)} ⊆ (S : Set (Pl k)) := fun u hu => by
      by_contra h
      apply hu
      obtain ⟨b, hb1, hb2⟩ := hY u h
      refine ⟨b i, hb1 i, fun z hz => ?_⟩
      have hmem : z * ((q u ^ (-Y.x i) : ℝ) : ℂ) ∈ ten (a u) (a u) := by
        rw [hb2]
        exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩
      unfold ten at hmem
      obtain ⟨x, hx, hz'⟩ := Multiset.mem_bind.1 hmem
      obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 hz'
      have h1 : ‖z‖ * q u ^ (-Y.x i) ≤ q u ^ δ * q u ^ δ := by
        have := congrArg norm hxy
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hq0 u).le _)] at this
        rw [← this]
        exact mul_le_mul ((ha u h).2 x hx) ((ha u h).2 y hy) (norm_nonneg _) (Real.rpow_nonneg (hq0 u).le _)
      rw [Real.rpow_neg (hq0 u).le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (hq0 u) _)] at h1
      rw [Real.rpow_add (hq0 u), two_mul, Real.rpow_add (hq0 u)]
      exact h1
    exact S.finite_toSet.subset this
  have hfinal := hB (Y.f i) _ v _ hBi hi
  have hqx : ((q v ^ Y.x i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (hq0 v) _).ne'
  rw [ht_mul v _ _ (mul_ne_zero hα hα) hqx, ht_mul v α α hα hα, ht_q hq] at hfinal
  linarith

end GeneralLinearForms.Proofs₂.DoublingInequality
