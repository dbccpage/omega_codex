import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.Systems
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Type} [MulAction F V]

theorem fam_sys {W : Subgroup F} [W.Normal] {R : ℕ} (r : Fin R → V)
    (hcov : ∀ v, ∃ ω, ∃ x : W, x • r ω = v) (hdist : ∀ ω ω' (x : W), x • r ω = r ω' → ω = ω')
    (h : Fin R → W → ℤ_[p]) (hh : ∀ ω, IsHom p (stabilizer W (r ω)) (h ω)) :
    ∃ H : V → F → ℤ_[p], IsEquivariantVertexHomSystem p W H ∧ ∀ ω (x : W) (a : F) (ha : a ∈ W),
      a ∈ stabilizer F ((x : F) • r ω) → H ((x : F) • r ω) a = h ω (x⁻¹ * ⟨a, ha⟩ * x) := by
  classical
  choose ωf gf hgf using hcov
  let H : V → F → ℤ_[p] := fun v b =>
    if hb : b ∈ W then h (ωf v) ((gf v)⁻¹ * ⟨b, hb⟩ * gf v) else 0
  have hE : ∀ ω (x : W) (a : F) (ha : a ∈ W), a ∈ stabilizer F ((x : F) • r ω) →
      H ((x : F) • r ω) a = h ω (x⁻¹ * ⟨a, ha⟩ * x) := by
    intro ω x a ha hst
    have e1 : ((gf ((x : F) • r ω) : W) : F) • r (ωf ((x : F) • r ω)) = (x : F) • r ω := hgf _
    have hω : ωf ((x : F) • r ω) = ω := by
      refine (hdist ω _ ((gf ((x : F) • r ω))⁻¹ * x) ?_).symm
      show (((gf ((x : F) • r ω))⁻¹ * x : W) : F) • r ω = _
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      exact inv_smul_eq_iff.2 e1.symm
    show (if hb : a ∈ W then h (ωf ((x : F) • r ω)) ((gf ((x : F) • r ω))⁻¹ * ⟨a, hb⟩ *
      gf ((x : F) • r ω)) else 0) = _
    rw [dif_pos ha]
    rw [hω] at e1 ⊢
    have hn : (gf ((x : F) • r ω))⁻¹ * x ∈ stabilizer W (r ω) := by
      rw [mem_stabilizer_iff]
      show (((gf ((x : F) • r ω))⁻¹ * x : W) : F) • r ω = r ω
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      exact inv_smul_eq_iff.2 e1.symm
    have hm : x⁻¹ * ⟨a, ha⟩ * x ∈ stabilizer W (r ω) := by
      rw [mem_stabilizer_iff]
      show ((x⁻¹ * ⟨a, ha⟩ * x : W) : F) • r ω = r ω
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      have hst' : a • (x : F) • r ω = (x : F) • r ω := hst
      rw [hst', inv_smul_smul]
    have e := additive_on_subgroup_apply_conj p (hh ω).2 hn hm
    rw [← e]
    congr 1
    group
  refine ⟨H, ⟨fun v => ⟨?_, ?_⟩, ?_⟩, hE⟩
  · rw [continuousOn_iff_continuous_restrict]
    let ψ : (stabilizer F v ⊓ W : Subgroup F) → W := fun b => (gf v)⁻¹ * ⟨b, b.2.2⟩ * gf v
    have hψ : Continuous ψ := by
      have h1 : Continuous fun b : (stabilizer F v ⊓ W : Subgroup F) => (⟨b, b.2.2⟩ : W) :=
        continuous_subtype_val.subtype_mk _
      exact (continuous_const.mul h1).mul continuous_const
    have hmaps : ∀ b, ψ b ∈ stabilizer W (r (ωf v)) := by
      intro b
      rw [mem_stabilizer_iff]
      show (((gf v)⁻¹ * ⟨b, b.2.2⟩ * gf v : W) : F) • r (ωf v) = r (ωf v)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      have hb1 : (b : F) • v = v := b.2.1
      have e1 : ((gf v : W) : F) • r (ωf v) = v := hgf v
      rw [inv_smul_eq_iff, e1, hb1]
    refine ((hh (ωf v)).1.comp_continuous hψ hmaps).congr (fun b => ?_)
    show h (ωf v) (ψ b) = (if hb : (b : F) ∈ W then h (ωf v) ((gf v)⁻¹ * ⟨b, hb⟩ * gf v) else 0)
    rw [dif_pos (show (b : F) ∈ W from b.2.2)]
  · intro b hb b' hb'
    show (if hx : b * b' ∈ W then h (ωf v) ((gf v)⁻¹ * ⟨b * b', hx⟩ * gf v) else 0) =
      (if hx : b ∈ W then h (ωf v) ((gf v)⁻¹ * ⟨b, hx⟩ * gf v) else 0) +
        (if hx : b' ∈ W then h (ωf v) ((gf v)⁻¹ * ⟨b', hx⟩ * gf v) else 0)
    rw [dif_pos (W.mul_mem (show b ∈ W from hb.2) (show b' ∈ W from hb'.2)),
      dif_pos (show b ∈ W from hb.2), dif_pos (show b' ∈ W from hb'.2)]
    have hs : ∀ (c : F) (hc : c ∈ stabilizer F v ⊓ W),
        (gf v)⁻¹ * ⟨c, hc.2⟩ * gf v ∈ stabilizer W (r (ωf v)) := by
      intro c hc
      rw [mem_stabilizer_iff]
      show (((gf v)⁻¹ * ⟨c, hc.2⟩ * gf v : W) : F) • r (ωf v) = r (ωf v)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      have hc1 : c • v = v := hc.1
      have e1 : ((gf v : W) : F) • r (ωf v) = v := hgf v
      rw [inv_smul_eq_iff, e1, hc1]
    rw [← (hh (ωf v)).2 _ (hs b hb) _ (hs b' hb')]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · intro u hu v b hb
    have hv : v = ((gf v : W) : F) • r (ωf v) := (hgf v).symm
    have huv : u • v = ((⟨u, hu⟩ * gf v : W) : F) • r (ωf v) := by
      rw [Subgroup.coe_mul, mul_smul, ← hv]
    have hb1 : b ∈ stabilizer F (((gf v : W) : F) • r (ωf v)) := hv ▸ hb.1
    have hb2 : u * b * u⁻¹ ∈ stabilizer F (((⟨u, hu⟩ * gf v : W) : F) • r (ωf v)) := by
      rw [← huv, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul]
      have hb3 : b • v = v := hb.1
      rw [hb3]
    have hubu : u * b * u⁻¹ ∈ W := W.mul_mem (W.mul_mem hu hb.2) (W.inv_mem hu)
    rw [huv, hE _ _ _ hubu hb2]
    conv_rhs => rw [hv, hE _ _ _ hb.2 hb1]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
