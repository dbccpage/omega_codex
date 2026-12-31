import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.UnitProportionality
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
variable (W : Subgroup F) [W.Normal] {k : ℕ} (c : Fin k → F)

def generatorOrderMod (s : Fin k) : ℕ := orderOf (QuotientGroup.mk' W (c s))

def canonicalEdgeGenerator (e : procyclicCosetSpace c) : F := e.2.out * c e.1 ^ generatorOrderMod W c e.1 * e.2.out⁻¹

variable {W c}

theorem pow_generatorOrderMod_mem (s : Fin k) : c s ^ generatorOrderMod W c s ∈ W := by
  have h : QuotientGroup.mk' W (c s ^ generatorOrderMod W c s) = 1 := by
    rw [map_pow]; exact pow_orderOf_eq_one _
  exact (QuotientGroup.eq_one_iff _).1 h

theorem gam_rep (s : Fin k) (q : F ⧸ Cyc (c s)) (x : F) (hx : (x : F ⧸ Cyc (c s)) = q) :
    canonicalEdgeGenerator W c ⟨s, q⟩ = x * c s ^ generatorOrderMod W c s * x⁻¹ := by
  have h1 : (q.out : F ⧸ Cyc (c s)) = (x : F ⧸ Cyc (c s)) := by rw [hx]; exact QuotientGroup.out_eq' q
  obtain ⟨d, hd, hxd⟩ : ∃ d ∈ Cyc (c s), q.out = x * d :=
    ⟨x⁻¹ * q.out, QuotientGroup.eq.1 h1.symm, by group⟩
  have hcm : d * c s ^ generatorOrderMod W c s = c s ^ generatorOrderMod W c s * d :=
    (Commute.pow_right (mul_comm_of_mem_cyc₂ hd) _).eq
  show q.out * c s ^ generatorOrderMod W c s * q.out⁻¹ = _
  rw [hxd, mul_inv_rev, mul_assoc x d, hcm]
  group

theorem canonicalEdgeGenerator_smul (z : F) (e : procyclicCosetSpace c) : canonicalEdgeGenerator W c (z • e) = z * canonicalEdgeGenerator W c e * z⁻¹ := by
  obtain ⟨s, q⟩ := e
  have h1 : ((z * q.out : F) : F ⧸ Cyc (c s)) = z • q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  show canonicalEdgeGenerator W c ⟨s, z • q⟩ = _
  rw [gam_rep s (z • q) (z * q.out) h1]
  show _ = z * (q.out * c s ^ generatorOrderMod W c s * q.out⁻¹) * z⁻¹
  group

theorem canonicalEdgeGenerator_mem (e : procyclicCosetSpace c) : canonicalEdgeGenerator W c e ∈ W :=
  ‹W.Normal›.conj_mem _ (pow_generatorOrderMod_mem e.1) _

theorem canonicalEdgeGenerator_smul_self (e : procyclicCosetSpace c) : canonicalEdgeGenerator W c e • e = e := by
  obtain ⟨s, q⟩ := e
  show (⟨s, canonicalEdgeGenerator W c ⟨s, q⟩ • q⟩ : procyclicCosetSpace c) = ⟨s, q⟩
  congr 1
  have hq : ((q.out : F) : F ⧸ Cyc (c s)) = q := QuotientGroup.out_eq' q
  rw [gam_rep s q q.out hq]
  have hmem : (q.out * c s ^ generatorOrderMod W c s * q.out⁻¹ * q.out)⁻¹ * q.out ∈ Cyc (c s) := by
    have : (q.out * c s ^ generatorOrderMod W c s * q.out⁻¹ * q.out)⁻¹ * q.out = (c s ^ generatorOrderMod W c s)⁻¹ := by group
    rw [this]
    exact (Cyc (c s)).inv_mem ((Cyc (c s)).pow_mem (cyc_self (c s)) _)
  calc (q.out * c s ^ generatorOrderMod W c s * q.out⁻¹) • q
      = (q.out * c s ^ generatorOrderMod W c s * q.out⁻¹) • ((q.out : F) : F ⧸ Cyc (c s)) := by rw [hq]
    _ = ((q.out * c s ^ generatorOrderMod W c s * q.out⁻¹ * q.out : F) : F ⧸ Cyc (c s)) := rfl
    _ = ((q.out : F) : F ⧸ Cyc (c s)) := QuotientGroup.eq.2 hmem
    _ = q := hq
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
