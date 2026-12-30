import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.HahnBanach
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.TraceNormsKey

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]

theorem exists_bounded_dual_functionals (K' : Subfield L) (hK'c : IsClosed (K' : Set L))
    (hdisc : ∃ π ∈ K', 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K', x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (k : ℕ) (th : Fin k → L)
    (hind : ∀ a : Fin k → L, (∀ j, a j ∈ K') → ∑ j, a j * th j = 0 → a = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ l : Fin k → L → L, ∀ j,
      (∀ z, l j z ∈ K') ∧ (∀ z w, l j (z + w) = l j z + l j w) ∧
      (∀ c ∈ K', ∀ z, l j (c * z) = c * l j z) ∧ (∀ z, ‖l j z‖ ≤ M * ‖z‖) ∧
      (∀ i, l j (th i) = if i = j then 1 else 0) := by
  classical
  obtain ⟨π, hπK, hπ0, hπ1, hπv⟩ := hdisc
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ0
  have hnt : ∃ x ∈ K', 1 < ‖x‖ := ⟨π⁻¹, K'.inv_mem hπK, by
    rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨hπ0, hπ1⟩⟩
  letI := subfieldNontriviallyNormedField K' hnt
  haveI : CompleteSpace K' := hK'c.completeSpace_coe
  letI : NormedSpace K' L :=
    { norm_smul_le := fun a b => by
        rw [Subfield.smul_def, smul_eq_mul, norm_mul]; rfl }
  have hli : LinearIndependent K' th := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hind (fun j => (g j : L)) (fun j => (g j).2) (by
      rw [← hg]; refine Finset.sum_congr rfl (fun j _ => ?_); rw [Subfield.smul_def, smul_eq_mul])
    exact Subtype.ext (congrFun this i)
  set W := Submodule.span K' (Set.range th) with hW
  set bW : Module.Basis (Fin k) K' W := Module.Basis.span hli with hbW
  haveI : FiniteDimensional K' W := Module.Basis.finiteDimensional_of_finite bW
  have hcont : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W, ‖bW.coord j w‖ ≤ C * ‖w‖ := by
    intro j
    set cj := LinearMap.toContinuousLinearMap (bW.coord j)
    exact ⟨‖cj‖, norm_nonneg _, fun w => cj.le_opNorm w⟩
  choose C hC0 hC using hcont
  set C0 : ℝ := ∑ j, C j with hyp100
  have hC0nonneg : 0 ≤ C0 := Finset.sum_nonneg (fun j _ => hC0 j)
  have hCle : ∀ j, C j ≤ C0 := fun j =>
    Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_univ j)
  have hq : 1 < ‖π‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hπ0, hπ1⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C0 hq
  set c : K' := (⟨π, hπK⟩ : K')⁻¹ ^ n with hcdef
  have hcnorm : ‖c‖ = ‖π‖⁻¹ ^ n := by
    rw [hcdef, norm_pow, norm_inv]; rfl
  have hc0 : c ≠ 0 := by
    rw [hcdef]; exact pow_ne_zero _ (inv_ne_zero (fun h => hπne (congrArg Subtype.val h)))
  have hcC : C0 ≤ ‖c‖ := by rw [hcnorm]; exact hn.le
  have hdiscK : ∀ x : K', x ≠ 0 → ∃ m : ℤ, ‖x‖ = (‖π‖⁻¹) ^ m := by
    intro x hx
    obtain ⟨m, hm⟩ := hπv x x.2 (fun h => hx (Subtype.ext h))
    exact ⟨-m, by rw [inv_zpow', neg_neg]; exact hm⟩
  have hext : ∀ j, ∃ g : L →ₗ[K'] K', (∀ w : W, g w = c⁻¹ * bW.coord j w) ∧ ∀ z, ‖g z‖ ≤ ‖z‖ := by
    intro j
    set f : L →ₗ.[K'] K' := ⟨W, c⁻¹ • bW.coord j⟩ with hf
    have hgood : partialFunctionalNormLe f := by
      intro w
      change ‖c⁻¹ * bW.coord j w‖ ≤ ‖(w : L)‖
      rw [norm_mul, norm_inv]
      calc ‖c‖⁻¹ * ‖bW.coord j w‖ ≤ ‖c‖⁻¹ * (C j * ‖w‖) :=
            mul_le_mul_of_nonneg_left (hC j w) (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ ‖c‖⁻¹ * (‖c‖ * ‖w‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
            exact mul_le_mul_of_nonneg_right ((hCle j).trans hcC) (norm_nonneg _)
        _ = ‖w‖ := by
            have : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
            field_simp
        _ = ‖(w : L)‖ := rfl
    obtain ⟨g, hg1, hg2⟩ := hahn_banach_discrete_valuation hq hdiscK f hgood
    exact ⟨g, fun w => by rw [hg1 w]; rfl, hg2⟩
  choose g hg1 hg2 using hext
  refine ⟨‖c‖, norm_nonneg _, fun j z => ((c * g j z : K') : L), fun j => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z; exact (c * g j z).2
  · intro z w; simp [map_add, mul_add]
  · intro a ha z
    have : a * z = (⟨a, ha⟩ : K') • z := by rw [Subfield.smul_def, smul_eq_mul]
    show ((c * g j (a * z) : K') : L) = a * ((c * g j z : K') : L)
    rw [this, map_smul, smul_eq_mul]
    simp only [Subfield.coe_mul]
    ring
  · intro z
    simp only [Subfield.coe_mul]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg2 j z) (norm_nonneg _)
  · intro i
    have hthW : th i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have e1 : g j (th i) = c⁻¹ * bW.coord j ⟨th i, hthW⟩ := hg1 j ⟨th i, hthW⟩
    have e2 : (⟨th i, hthW⟩ : W) = bW i := by
      rw [hbW, Module.Basis.span_apply]
    show ((c * g j (th i) : K') : L) = _
    rw [e1, e2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp [hc0]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
