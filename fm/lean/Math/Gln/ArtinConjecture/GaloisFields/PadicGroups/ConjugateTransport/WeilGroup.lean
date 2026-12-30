import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Topology
noncomputable section
namespace ArtinGaloisProofs.ConjugateCompletionIso
section weil
variable {x y : LocalCorrespondence.LF} (f : x.K ≃+* y.K) (b : x.Kb ≃+* y.Kb)
  (hb : ∀ a, b (algebraMap x.K x.Kb a) = algebraMap y.K y.Kb (f a))

def cjA (g : y.Kb ≃ₐ[y.K] y.Kb) : x.Kb ≃ₐ[x.K] x.Kb :=
  AlgEquiv.ofRingEquiv (f := b.trans (g.toRingEquiv.trans b.symm)) (fun a => by
    simp only [RingEquiv.trans_apply, hb, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [← hb, RingEquiv.symm_apply_apply])

theorem conjAlgEquiv_apply₂ (g : y.Kb ≃ₐ[y.K] y.Kb) (z : x.Kb) : cjA f b hb g z = b.symm (g (b z)) := rfl

def cj : (y.Kb ≃ₐ[y.K] y.Kb) →* (x.Kb ≃ₐ[x.K] x.Kb) where
  toFun := cjA f b hb
  map_one' := AlgEquiv.ext fun z => by simp [conjAlgEquiv_apply₂]
  map_mul' g h := AlgEquiv.ext fun z => by simp [conjAlgEquiv_apply₂, AlgEquiv.mul_apply]

theorem galoisConj_apply₃ (g : y.Kb ≃ₐ[y.K] y.Kb) (z : x.Kb) : cj f b hb g z = b.symm (g (b z)) := rfl

theorem continuous_galoisConj₃ : Continuous (cj f b hb) := by
  apply continuous_of_continuousAt_one (cj f b hb)
  rw [ContinuousAt, map_one]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  let B := Module.finBasis x.K E
  have hmem : (⋂ i, (MulAction.stabilizer (y.Kb ≃ₐ[y.K] y.Kb) (b (B i : x.Kb)) : Set (y.Kb ≃ₐ[y.K] y.Kb))) ∈
      𝓝 (1 : y.Kb ≃ₐ[y.K] y.Kb) :=
    Filter.iInter_mem.2 fun i => (stabilizer_isOpen_of_isIntegral _).mem_nhds
      (MulAction.mem_stabilizer_iff.2 (one_smul _ _))
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hmem fun g hg => hEs ?_
  have hg' : ∀ i, g (b (B i : x.Kb)) = b (B i : x.Kb) := fun i =>
    MulAction.mem_stabilizer_iff.1 (Set.mem_iInter.1 hg i)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have h1 : ((∑ i, B.repr ⟨z, hz⟩ i • B i : E) : x.Kb) = z := by rw [B.sum_repr]
  change cj f b hb g z = z
  rw [← h1]
  push_cast
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, galoisConj_apply₃, hg', RingEquiv.symm_apply_apply]

theorem galoisConj_mem_weilGroup (hq : x.q = y.q) (w : (y.Kb ≃ₐ[y.K] y.Kb) × Multiplicative ℤ) (hw : w ∈ y.W) :
    (cj f b hb w.1, w.2) ∈ x.W := by
  let Φ : ((y.Kb ≃ₐ[y.K] y.Kb) × Multiplicative ℤ) →* ((x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) :=
    (cj f b hb).prodMap (MonoidHom.id _)
  have : y.W ≤ x.W.comap Φ := by
    refine (Subgroup.closure_le _).2 fun v hv => ?_
    refine Subgroup.subset_closure ⟨hv.1, fun ζ m hm hζ => ?_⟩
    have h2 := hv.2 (b ζ) m hm (by rw [← map_pow, ← hq, hζ])
    change cj f b hb v.1 ζ = ζ ^ x.q
    rw [galoisConj_apply₃, h2, map_pow, RingEquiv.symm_apply_apply, hq]
  exact this hw

include hb in
theorem symm_algebraMap_eq_algebraMap_symm₂ (a : y.K) : b.symm (algebraMap y.K y.Kb a) = algebraMap x.K x.Kb (f.symm a) := by
  apply b.injective
  rw [RingEquiv.apply_symm_apply, hb, RingEquiv.apply_symm_apply]

def phi (hq : x.q = y.q) : y.W →* x.W where
  toFun w := ⟨(cj f b hb w.1.1, w.1.2), galoisConj_mem_weilGroup f b hb hq w.1 w.2⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' v w := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)

theorem phi_fst (hq : x.q = y.q) (w : y.W) : ((phi f b hb hq w).1.1 : x.Kb ≃ₐ[x.K] x.Kb) = cj f b hb w.1.1 := rfl
theorem phi_deg (hq : x.q = y.q) (w : y.W) : LocalCorrespondence.LF.deg (phi f b hb hq w) = LocalCorrespondence.LF.deg w := rfl

theorem phi_cont (hq : x.q = y.q) : Continuous (phi f b hb hq) :=
  Continuous.subtype_mk (((continuous_galoisConj₃ f b hb).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)) _

theorem phi_surj (hq : x.q = y.q) : Function.Surjective (phi f b hb hq) := by
  intro w
  refine ⟨⟨(cj f.symm b.symm (symm_algebraMap_eq_algebraMap_symm₂ f b hb) w.1.1, w.1.2), galoisConj_mem_weilGroup f.symm b.symm (symm_algebraMap_eq_algebraMap_symm₂ f b hb) hq.symm w.1 w.2⟩, ?_⟩
  refine Subtype.ext (Prod.ext (AlgEquiv.ext fun z => ?_) rfl)
  change b.symm (b.symm.symm (w.1.1 (b.symm (b z)))) = w.1.1 z
  simp

theorem phi_im (hq : x.q = y.q) (w : y.W) (z : x.Kb) : b ((phi f b hb hq w).1.1 z) = w.1.1 (b z) := by
  change b (b.symm (w.1.1 (b z))) = _
  rw [RingEquiv.apply_symm_apply]

theorem nrm_phi (hq : x.q = y.q) (s : ℂ) (w : y.W) : LocalCorrespondence.LF.nrm s (phi f b hb hq w) = LocalCorrespondence.LF.nrm s w := by
  unfold LocalCorrespondence.LF.nrm
  rw [phi_deg, hq]
end weil
end ArtinGaloisProofs.ConjugateCompletionIso
