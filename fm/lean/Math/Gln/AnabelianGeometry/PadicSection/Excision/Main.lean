import Gln.AnabelianGeometry.PadicSection.Excision.DoubleCover
import Gln.AnabelianGeometry.PadicSection.Excision.Eigenvalues
import Gln.AnabelianGeometry.PadicSection.Excision.Relative
import Gln.AnabelianGeometry.PadicSection.Excision.ExactSequence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z Z' : X.Cover} {v : ValuationSubring X.Ω}

theorem IsDoubleCoverAt.mem_of_forall_apply_eq (h : IsDoubleCoverAt Z Z' v) (hv : X.IsTypeTwo v)
    {y : X.Ω} (hy : y ∈ Z' ⊔ X.geometric) (hD : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, σ y = y) :
    y ∈ Z ⊔ X.geometric := by
  obtain ⟨δ, hδ, hδ'⟩ := h.inert
  have fixed σ (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup) (h' : σ ∈ Z'.fixingSubgroup) : σ y = y :=
    mem_iff_forall_fixed.1 hy σ (mem_fixingSubgroup_sup.2 ⟨h', (mem_fixingSubgroup_sup.1 hσ).2⟩)
  refine mem_iff_forall_fixed.2 fun σ hσ => ?_
  by_cases hσ' : σ ∈ Z'.fixingSubgroup
  · exact fixed σ hσ hσ'
  · simpa [hD δ hδ] using fixed _ (mul_mem hσ hδ.1) (h.mul_mem_of_notMem hv hσ hδ.1 hσ' hδ')

theorem IsDoubleCoverAt.excisionFormula (h : IsDoubleCoverAt Z Z' v) (hv : X.IsTypeTwo v) :
    X.ExcisionFormula Z Z' v := by
  intro l _ γ d hmod hγ hpro hnon hγv
  obtain ⟨x₀, rfl⟩ := BerkovichPoint.exists_ring_eq hv
  have hl : p < l := by
    have h1 := (Fact.out : l.Prime).one_lt
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h1.le).1 hmod.symm)
    omega
  have := h.isEtale.finite
  have := (h.isEtale.of_le h.le).finite
  have hγ' : γ ∈ decomposition Z' x₀.ring := ⟨hγ, hγv⟩
  replace hγ : γ ∈ decomposition Z x₀.ring := ⟨le_iff_fixingSubgroup_le.1 h.le hγ, hγv⟩
  obtain ⟨Q, hQ1, hQ⟩ := exists_annihilates hv hl hγ hpro hnon d
  obtain ⟨Q', hQ1', hQ'⟩ := exists_annihilates hv hl hγ' hpro hnon d
  have hM : ((Q ^ d) ^ 2 * Q' ^ d).eval 1 ≠ 0 := by simp [hQ1, hQ1']
  have fin : {b | b.Monic ∧ b ∣ (Q ^ d) ^ 2 * Q' ^ d}.Finite :=
    (Polynomial.fintypeSubtypeMonicDvd _ fun e => hM (by rw [e, Polynomial.eval_zero])).finite
  refine ⟨fin.toFinset, fun b hb => ne_zero_of_dvd_ne_zero hM (Polynomial.eval_dvd (fin.mem_toFinset.1 hb).2),
    fun y P P' h0 hpow hst hsplit hP hP' hd hd' => ?_⟩
  have le : Z ⊔ X.geometric ≤ Z' ⊔ X.geometric := sup_le_sup_right h.le _
  have hy : IsSplitKummer (Z ⊔ X.geometric) x₀.ring γ y := ⟨h0, hpow, hst, fun σ hσ => hsplit σ hσ.1 hσ.2⟩
  have hy' : IsSplitKummer (Z' ⊔ X.geometric) x₀.ring γ y :=
    ⟨h0, le hpow, le hst, fun σ hσ => hsplit σ (le_iff_fixingSubgroup_le.1 le hσ.1) hσ.2⟩
  obtain ⟨R, b, hb, hbQ, hR, e₁, e₂⟩ := exists_hasRelativeCharpoly hl hγ hpro hy hQ hP hd
  obtain ⟨R', b', hb', hbQ', ⟨_, T', hT', rfl⟩, e₁', e₂'⟩ :=
    exists_hasRelativeCharpoly hl hγ' hpro hy' hQ' hP' hd'
  obtain ⟨_, T, hT, e⟩ := hR.sq hv h hl hγ' hpro hy
  obtain rfl : T = T' := by ext τ x; rw [hT, hT']
  rw [e] at e₁' e₂'
  refine ⟨b ^ 2, fin.mem_toFinset.2 ⟨hb.pow 2, (pow_dvd_pow_of_dvd hbQ 2).mul_right _⟩,
    b', fin.mem_toFinset.2 ⟨hb', hbQ'.mul_left _⟩, fun hm => ?_, fun hm => ?_⟩
  · rw [← e₁ hm, ← e₁' (le hm)]
    ring
  · refine mul_left_cancel₀ (pow_ne_zero (p - 1) (Polynomial.X_sub_C_ne_zero 1)) ?_
    rw [Polynomial.C_1]
    linear_combination b' * congrArg (· ^ 2) (e₂ hm) -
      b ^ 2 * e₂' fun hm' => hm (h.mem_of_forall_apply_eq hv hm' hy.split)

end Excision

theorem excisionStep : ExcisionStep := by
  intro p _ X hp hres Z₀ z T hZ₀ hc hz hT
  obtain ⟨Z₁, v, h₀₁, hZ₁, hc₁, -, hv, hTv, hfix, hg⟩ := hres Z₀ z T hZ₀ hz hT
  obtain ⟨Z, Z', h₁, h, hc', hdeg, hfix'⟩ :=
    Excision.exists_isDoubleCoverAt hp hZ₁ (hc₁.trans hc) hv hfix hg
  exact ⟨Z, Z', v, h₀₁.trans h₁, h.le, h.isEtale, hc', hdeg, hv, hTv, hfix', h.excisionFormula hv⟩

end MainClauses.AnabelianReciprocity.PadicSection
