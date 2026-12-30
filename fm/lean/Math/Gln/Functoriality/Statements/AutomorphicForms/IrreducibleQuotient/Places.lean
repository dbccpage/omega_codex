import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev Place (K : Type) [Field K] [NumberField K] := (RP K ⊕ CP K) ⊕ Pl K
def PlaceCompactSubgroup : Place K → Subgroup (GK K n)
  | .inl (.inl w) => (UnitaryMaximalCompact ℝ (Fin n)).map (jR w)
  | .inl (.inr w) => (UnitaryMaximalCompact ℂ (Fin n)).map (jC w)
  | .inr v => (SymplecticTransfer.IntegralGLSubgroup v (Fin n)).map (finitePlaceEmbeddingGL v)
def PlaceProjectionKernel : Place K → Subgroup (GK K n)
  | .inl (.inl w) => (pRe w).ker
  | .inl (.inr w) => (complexPlaceProjection w).ker
  | .inr v => (finitePlaceProjection v).ker
theorem cross {u u' : Place K} (h : u ≠ u') : PlaceCompactSubgroup (n := n) u' ≤ PlaceProjectionKernel u := by
  intro x hx
  rcases u with (w | w) | v <;> rcases u' with (w' | w') | v' <;>
    obtain ⟨a, -, rfl⟩ := hx <;> simp only [PlaceProjectionKernel, MonoidHom.mem_ker]
  · have : w ≠ w' := fun e => h (e ▸ rfl)
    simp [pRe, jR, Pi.mulSingle_eq_of_ne this]
  · simp [pRe, jC]
  · simp [pRe, finitePlaceEmbeddingGL]
  · simp [complexPlaceProjection, jR]
  · have : w ≠ w' := fun e => h (e ▸ rfl)
    simp [complexPlaceProjection, jC, Pi.mulSingle_eq_of_ne this]
  · simp [complexPlaceProjection, finitePlaceEmbeddingGL]
  · simp [finitePlaceProjection, jR]
  · simp [finitePlaceProjection, jC]
  · have : v ≠ v' := fun e => h (e ▸ rfl)
    exact AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ this a
section plc
variable {A : Type} [CommRing A] [TopologicalSpace A] {J : ∀ n, GL (Fin n) A →* GK K n}
  {R : ∀ n, GK K n →* GL (Fin n) A} {C : ∀ n, Subgroup (GL (Fin n) A)}
theorem placeInclusion_decomp_of_mem_KA (h : PlaceInclusionData J R C) (c : GK K n) (hc : c ∈ StandardMaximalCompactAdelic K n) : J n (R n c) ∈ (C n).map (J n) ∧
    c * (J n (R n c))⁻¹ ∈ (R n).ker ∧ c * (J n (R n c))⁻¹ ∈ StandardMaximalCompactAdelic K n := by
  refine ⟨⟨R n c, h.kR n c hc, rfl⟩, ?_, (StandardMaximalCompactAdelic K n).mul_mem hc ((StandardMaximalCompactAdelic K n).inv_mem (h.kJ n _ (h.kR n c hc)))⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, h.sec, mul_inv_cancel]
theorem placeInclusion_map_comm_ker (h : PlaceInclusionData J R C) : ∀ k ∈ (C n).map (J n), ∀ d ∈ (R n).ker, d * k = k * d := by
  rintro _ ⟨a, -, rfl⟩ d hd; exact (h.commuteOfEqOne₂ n a d hd).symm
theorem placeInclusion_map_le_KA (h : PlaceInclusionData J R C) : (C n).map (J n) ≤ StandardMaximalCompactAdelic K n := by
  rintro _ ⟨a, ha, rfl⟩; exact h.kJ n a ha
end plc
theorem placeCompactSubgroup_decomp_properties (hP : PlaceStructureHolds) (u : Place K) : (∀ c ∈ StandardMaximalCompactAdelic K n, ∃ k0 ∈ PlaceCompactSubgroup (n := n) u, c * k0⁻¹ ∈ PlaceProjectionKernel u ∧ c * k0⁻¹ ∈ StandardMaximalCompactAdelic K n) ∧
    (∀ k ∈ PlaceCompactSubgroup (n := n) u, ∀ d ∈ PlaceProjectionKernel u, d * k = k * d) ∧ PlaceCompactSubgroup (n := n) u ≤ StandardMaximalCompactAdelic K n := by
  rcases u with (w | w) | v
  · have h := (hP K).1.1 w
    exact ⟨fun c hc => let q := placeInclusion_decomp_of_mem_KA h c hc; ⟨_, q.1, q.2⟩, placeInclusion_map_comm_ker h, placeInclusion_map_le_KA h⟩
  · have h := (hP K).1.2 w
    exact ⟨fun c hc => let q := placeInclusion_decomp_of_mem_KA h c hc; ⟨_, q.1, q.2⟩, placeInclusion_map_comm_ker h, placeInclusion_map_le_KA h⟩
  · have h := (hP K).2 v
    exact ⟨fun c hc => let q := placeInclusion_decomp_of_mem_KA h c hc; ⟨_, q.1, q.2⟩, placeInclusion_map_comm_ker h, placeInclusion_map_le_KA h⟩
def CompactSubgroupAwayFrom₂ (u : Place K) : Subgroup (GK K n) := StandardMaximalCompactAdelic K n ⊓ PlaceProjectionKernel u
theorem compactAwayFromPlace_decomp_of_ne (hP : PlaceStructureHolds) {u u' : Place K} (h : u ≠ u') : PlaceCompactSubgroup (n := n) u' ≤ CompactSubgroupAwayFrom₂ u ∧
    ∀ c ∈ CompactSubgroupAwayFrom₂ (n := n) u, ∃ d k0, k0 ∈ PlaceCompactSubgroup (n := n) u' ∧ c = d * k0 ∧ ∀ k ∈ PlaceCompactSubgroup (n := n) u', d * k = k * d := by
  obtain ⟨h1, h2, h3⟩ := placeCompactSubgroup_decomp_properties (n := n) hP u'
  refine ⟨fun x hx => ⟨h3 hx, cross h hx⟩, fun c hc => ?_⟩
  obtain ⟨k0, hk0, hd, -⟩ := h1 c hc.1
  exact ⟨c * k0⁻¹, k0, hk0, by group, fun k hk => h2 k hk _ hd⟩
end InducedModule.TypeSpaceFiniteDim
