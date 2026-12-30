import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Obstruction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.HomomorphismExtension
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

open Classical in
def fr_ext (S : Subgroup F) (h : locallyConstantHomsZMod p S) (x : F) : ZMod p :=
  if hx : x ∈ S then (h : S → ZMod p) ⟨x, hx⟩ else 0

theorem fr_ext_mem (S : Subgroup F) (h : locallyConstantHomsZMod p S) {x : F} (hx : x ∈ S) :
    fr_ext p S h x = (h : S → ZMod p) ⟨x, hx⟩ := dif_pos hx

theorem fr_ext_hom (S : Subgroup F) (h : locallyConstantHomsZMod p S) : isLocallyConstantHomZMod p S (fr_ext p S h) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · have e : (fun x : S => fr_ext p S h x) = (h : S → ZMod p) :=
      funext fun x => fr_ext_mem p S h x.2
    rw [e]
    exact h.2.1
  · rw [fr_ext_mem p S h hx, fr_ext_mem p S h hy, fr_ext_mem p S h (S.mul_mem hx hy)]
    exact h.2.2 ⟨x, hx⟩ ⟨y, hy⟩

def fr_res (S : Subgroup F) : locallyConstantHomsZMod p F →ₗ[ZMod p] locallyConstantHomsZMod p S where
  toFun χ := ⟨fun s => (χ : F → ZMod p) s, χ.2.1.comp_continuous continuous_subtype_val,
    fun x y => χ.2.2 x y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : ℕ} (c : Fin k → F) {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V)

def flagEndTransporter (v : V) (f : Fin k × Bool) : F := by
  classical
  exact if h : ∃ x : F, x • v = baseEdgeEndpoint c o t f then h.choose else 1

theorem flagEndTransporter_smul (v : V) (f : Fin k × Bool) (h : ∃ x : F, x • v = baseEdgeEndpoint c o t f) :
    flagEndTransporter c o t v f • v = baseEdgeEndpoint c o t f := by
  unfold flagEndTransporter
  rw [dif_pos h]
  exact h.choose_spec

def fr_Phi (S : Subgroup F) (v : V) : locallyConstantHomsZMod p S →ₗ[ZMod p] (Fin k × Bool → ZMod p) where
  toFun h f := fr_ext p S h ((flagEndTransporter c o t v f)⁻¹ * c f.1 * flagEndTransporter c o t v f)
  map_add' h h' := by
    funext f
    simp only [fr_ext, Pi.add_apply]
    split_ifs <;> simp
  map_smul' s h := by
    funext f
    simp only [fr_ext, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem fr_van (hT : isProfiniteTreeModP p c V o t) (v : V) (h : locallyConstantHomsZMod p (stabilizer F v))
    (h0 : fr_Phi p c o t (stabilizer F v) v h = 0) (i : Fin k) (q : Bool) (x : F)
    (hx : x • v = baseEdgeEndpoint c o t (i, q)) :
    ∀ y ∈ Cyc (c i), fr_ext p (stabilizer F v) h (x⁻¹ * y * x) = 0 := by
  have hex : ∃ x : F, x • v = baseEdgeEndpoint c o t (i, q) := ⟨x, hx⟩
  have hxf := flagEndTransporter_smul c o t v (i, q) hex
  have hH := fr_ext_hom p (stabilizer F v) h
  have hmem : ∀ z : F, z • v = baseEdgeEndpoint c o t (i, q) → ∀ y ∈ Cyc (c i),
      z⁻¹ * y * z ∈ stabilizer F v := by
    intro z hz y hy
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hz, smul_edge_endpoint_eq_of_mem_cyc p c o t hT i q y hy, ← hz,
      inv_smul_smul]
  have hc : fr_ext p (stabilizer F v) h
      ((flagEndTransporter c o t v (i, q))⁻¹ * c i * flagEndTransporter c o t v (i, q)) = 0 := congrFun h0 (i, q)
  generalize flagEndTransporter c o t v (i, q) = xf at hxf hc
  let D : F → ZMod p := fun y => fr_ext p (stabilizer F v) h (xf⁻¹ * y * xf)
  have hD : isLocallyConstantHomZMod p ((Cyc ((MonoidHom.id F) (c i))).comap (MonoidHom.id F)) D := by
    refine ⟨?_, fun y1 hy1 y2 hy2 => ?_⟩
    · let m : ((Cyc ((MonoidHom.id F) (c i))).comap (MonoidHom.id F)) → stabilizer F v :=
        fun z => ⟨xf⁻¹ * (z : F) * xf, hmem xf hxf z z.2⟩
      have hm : Continuous m :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      have e : (fun z : ((Cyc ((MonoidHom.id F) (c i))).comap (MonoidHom.id F)) => D z) =
          (h : stabilizer F v → ZMod p) ∘ m :=
        funext fun z => fr_ext_mem p _ h _
      rw [e]
      exact h.2.1.comp_continuous hm
    · show fr_ext p _ h (xf⁻¹ * (y1 * y2) * xf) =
        fr_ext p _ h (xf⁻¹ * y1 * xf) + fr_ext p _ h (xf⁻¹ * y2 * xf)
      have e : xf⁻¹ * (y1 * y2) * xf = (xf⁻¹ * y1 * xf) * (xf⁻¹ * y2 * xf) := by group
      rw [e]
      exact hH.2 _ (hmem xf hxf y1 hy1) _ (hmem xf hxf y2 hy2)
  have hker : ∀ z, (MonoidHom.id F) z = 1 → D z = 0 := by
    intro z hz
    have hz' : z = 1 := hz
    subst hz'
    show fr_ext p _ h (xf⁻¹ * 1 * xf) = 0
    rw [mul_one, inv_mul_cancel]
    exact homP_map_one p hH
  have hdens := hom_eq_zero_on_comap_cyc p (MonoidHom.id F) continuous_id (c i) D hD hker hc
  intro y hy
  rw [hom_conj_eq_of_mem_coset p (stabilizer F v) _ hH.2 x xf y
    (by rw [mem_stabilizer_iff, mul_smul, hxf, ← hx, inv_smul_smul]) (hmem x hx y hy)]
  exact hdens y hy
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
