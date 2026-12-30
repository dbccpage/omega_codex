import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.F8_trace
open ArtinGalois.Fam

section zp
variable {p : ℕ} [Fact p.Prime] {k : ℕ}

theorem norm_pow_smul_le (n : ℕ) (v : Fin k → ℤ_[p]) : ‖((p : ℤ_[p]) ^ n) • v‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  refine (norm_smul_le _ _).trans ?_
  rw [PadicInt.norm_p_pow]
  have h1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => PadicInt.norm_le_one _
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(n : ℤ)) := zpow_nonneg (Nat.cast_nonneg _) _
  simpa using mul_le_mul_of_nonneg_left h1 h0

theorem padicInt_pi_pow_eventually_mem (S : Set (Multiplicative (Fin k → ℤ_[p]))) (hS : S ∈ 𝓝 (1 : Multiplicative (Fin k → ℤ_[p]))) :
    ∃ N, ∀ n, N ≤ n → ∀ x, x ^ (p ^ n) ∈ S := by
  have hS' : (Multiplicative.ofAdd ⁻¹' S) ∈ 𝓝 (0 : Fin k → ℤ_[p]) :=
    continuous_ofAdd.continuousAt.preimage_mem_nhds (by simpa using hS)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨N, fun n hn x => ?_⟩
  have hx : x ^ (p ^ n) = Multiplicative.ofAdd (((p : ℤ_[p]) ^ n) • Multiplicative.toAdd x) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [hx]
  have hm : ((p : ℤ_[p]) ^ n) • Multiplicative.toAdd x ∈ Metric.ball (0 : Fin k → ℤ_[p]) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    refine (norm_pow_smul_le n _).trans_lt (lt_of_le_of_lt ?_ hN)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) hn
  exact hball hm

theorem padicInt_pi_powRange_mem_nhds (n : ℕ) :
    ((powMonoidHom (p ^ n) : Multiplicative (Fin k → ℤ_[p]) →* _).range : Set _) ∈
      𝓝 (1 : Multiplicative (Fin k → ℤ_[p])) := by
  have hb : Metric.ball (0 : Fin k → ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) ∈ 𝓝 (0 : Fin k → ℤ_[p]) :=
    Metric.ball_mem_nhds _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
  have hb' : (Multiplicative.toAdd ⁻¹' Metric.ball (0 : Fin k → ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ)))) ∈
      𝓝 (1 : Multiplicative (Fin k → ℤ_[p])) :=
    continuous_toAdd.continuousAt.preimage_mem_nhds (by simpa using hb)
  refine Filter.mem_of_superset hb' fun x hx => ?_
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
  have hi : ∀ i, ∃ w : ℤ_[p], Multiplicative.toAdd x i = (p : ℤ_[p]) ^ n * w := fun i => by
    have : ‖Multiplicative.toAdd x i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := (norm_le_pi_norm _ i).trans hx.le
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 this)
    exact ⟨w, by rw [← hw, mul_comm]⟩
  choose w hw using hi
  refine ⟨Multiplicative.ofAdd w, ?_⟩
  show (Multiplicative.ofAdd w) ^ (p ^ n) = x
  rw [← ofAdd_nsmul]
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_ofAdd, nsmul_eq_mul, Nat.cast_pow]
  exact (hw i).symm
end zp

section grp
variable {B : Base} {D : Datum B} {m : ℕ}

theorem weightDiamondGroup_powRange_le (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (V : OpenSubgroup (WeightGroup D × Dg D)) :
    ∃ N, ∀ n, N ≤ n → (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup := by
  have hV : (V : Set (WeightGroup D × Dg D)) ∈ 𝓝 (1 : WeightGroup D × Dg D) := V.isOpen.mem_nhds V.one_mem
  obtain ⟨A, hA, Bs, hB, hAB⟩ := mem_nhds_prod_iff.1 hV
  have hA' : (e.symm ⁻¹' A) ∈ 𝓝 (1 : Multiplicative (Fin m → ℤ_[B.p])) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by convert hA; exact map_one e.symm)
  obtain ⟨N1, h1⟩ := padicInt_pi_pow_eventually_mem _ hA'
  obtain ⟨N2, h2⟩ := padicInt_pi_pow_eventually_mem _ hB
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rintro _ ⟨g, rfl⟩
  have ha : g.1 ^ (B.p ^ n) ∈ A := by
    have := h1 n (le_of_max_le_left hn) (e g.1)
    simpa [← map_pow] using this
  exact hAB ⟨ha, h2 n (le_of_max_le_right hn) g.2⟩

theorem isOpen_weightDiamondGroup_powRange (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (n : ℕ) :
    IsOpen ((powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range : Set (WeightGroup D × Dg D)) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have hA : (e ⁻¹' ((powMonoidHom (B.p ^ n) : Multiplicative (Fin m → ℤ_[B.p]) →* _).range : Set _)) ∈
      𝓝 (1 : WeightGroup D) := e.continuous.continuousAt.preimage_mem_nhds (by convert padicInt_pi_powRange_mem_nhds n; exact map_one e)
  refine mem_nhds_prod_iff.2 ⟨_, hA, _, padicInt_pi_powRange_mem_nhds (k := D.r) n, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨w, hw⟩, ⟨v, hv⟩⟩
  refine ⟨(e.symm w, v), ?_⟩
  simp only [powMonoidHom_apply] at hw hv ⊢
  refine Prod.ext ?_ hv
  simp only [Prod.pow_fst]
  rw [← map_pow, hw]
  exact e.symm_apply_apply a

theorem compactSpace_weightDiamondGroup (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) : CompactSpace (WeightGroup D × Dg D) := by
  have : CompactSpace (WeightGroup D) := e.symm.toHomeomorph.compactSpace
  infer_instance

theorem finite_weightDiamondGroup_quotient (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (V : OpenSubgroup (WeightGroup D × Dg D)) :
    Finite ((WeightGroup D × Dg D) ⧸ V.toSubgroup) := by
  have := compactSpace_weightDiamondGroup e
  exact Subgroup.quotient_finite_of_isOpen _ V.isOpen
end grp

end ArtinGaloisProofs.F8_trace
