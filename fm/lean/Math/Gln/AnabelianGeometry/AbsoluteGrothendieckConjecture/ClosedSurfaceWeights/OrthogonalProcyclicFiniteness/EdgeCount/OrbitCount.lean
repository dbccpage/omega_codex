import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.HomomorphismRank

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def vertexOrbitClass (F : Type) {V : Type} [Group F] [MulAction F V] (w : V) :
    MulAction.orbitRel.Quotient F V :=
  Quotient.mk (MulAction.orbitRel F V) w

theorem orbitClass_eq_iff_exists_smul (F : Type) {V : Type} [Group F] [MulAction F V] (w w' : V) :
    vertexOrbitClass F w = vertexOrbitClass F w' ↔ ∃ x : F, x • w' = w := by
  unfold vertexOrbitClass
  rw [Quotient.eq]
  exact MulAction.mem_orbit_iff

theorem orbitClass_smul (F : Type) {V : Type} [Group F] [MulAction F V] (x : F) (w : V) :
    vertexOrbitClass F (x • w) = vertexOrbitClass F w :=
  (orbitClass_eq_iff_exists_smul F _ _).mpr ⟨x, rfl⟩

theorem exists_smul_eq_orbitClass_out (F : Type) {V : Type} [Group F] [MulAction F V] (w : V) :
    ∃ x : F, x • w = (vertexOrbitClass F w).out := by
  have h : (Quotient.mk (MulAction.orbitRel F V) w).out ∈ MulAction.orbit F w :=
    Quotient.mk_out (s := MulAction.orbitRel F V) w
  exact MulAction.mem_orbit_iff.mp h

theorem stabilizerHom_conj_eq_of_smul_eq {G W : Type} [Group G] [MulAction G W] (h : G → ZMod p) (w0 w : W)
    (hadd : ∀ x ∈ MulAction.stabilizer G w0, ∀ y ∈ MulAction.stabilizer G w0,
      h (x * y) = h x + h y)
    (x x2 z : G) (hx : x • w0 = w) (hx2 : x2 • w0 = w) (hz : z • w = w) :
    h (x⁻¹ * z * x) = h (x2⁻¹ * z * x2) := by
  have hy : x⁻¹ * x2 ∈ MulAction.stabilizer G w0 := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, hx2, ← hx, inv_smul_smul]
  have hu : x⁻¹ * z * x ∈ MulAction.stabilizer G w0 := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hx, hz, ← hx, inv_smul_smul]
  have hyi : (x⁻¹ * x2)⁻¹ ∈ MulAction.stabilizer G w0 := inv_mem hy
  have h1 : h 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    linear_combination -this
  have e : x2⁻¹ * z * x2 = (x⁻¹ * x2)⁻¹ * (x⁻¹ * z * x) * (x⁻¹ * x2) := by group
  rw [e, hadd _ (mul_mem hyi hu) _ hy, hadd _ hyi _ hu]
  have h2 := hadd _ hyi _ hy
  rw [inv_mul_cancel, h1] at h2
  linear_combination h2

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V)

def baseEdgeEndpoint (s : Fin k × Bool) : V := cond s.2 (t (baseEdge c s.1)) (o (baseEdge c s.1))

theorem exists_smul_edgeEnd_eq (hT : isProfiniteTreeModP p c V o t) (w : V) :
    ∃ s : Fin k × Bool, ∃ x : F, x • baseEdgeEndpoint c o t s = w := by
  obtain ⟨-, -, heo, het, hcov, -, -⟩ := hT
  have he : ∀ e : procyclicCosetSpace c, ∃ x : F, x • baseEdge c e.1 = e := by
    rintro ⟨i, q⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨y, ?_⟩
    show (⟨i, y • (QuotientGroup.mk 1 : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = ⟨i, QuotientGroup.mk y⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  rcases hcov w with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨x, hx⟩ := he e
    refine ⟨(e.1, false), x, ?_⟩
    conv_rhs => rw [← hx]
    rw [heo]; rfl
  · obtain ⟨x, hx⟩ := he e
    refine ⟨(e.1, true), x, ?_⟩
    conv_rhs => rw [← hx]
    rw [het]; rfl

theorem exists_orbitClass_edgeEnd_eq (hT : isProfiniteTreeModP p c V o t) (ω : MulAction.orbitRel.Quotient F V) :
    ∃ s : Fin k × Bool, vertexOrbitClass F (baseEdgeEndpoint c o t s) = ω := by
  obtain ⟨w, rfl⟩ := Quotient.exists_rep ω
  obtain ⟨s, x, hx⟩ := exists_smul_edgeEnd_eq p c o t hT w
  exact ⟨s, (orbitClass_eq_iff_exists_smul F _ _).mpr ⟨x⁻¹, by rw [← hx, inv_smul_smul]⟩⟩

theorem finite_vertex_orbits_of_tree (hT : isProfiniteTreeModP p c V o t) : Finite (MulAction.orbitRel.Quotient F V) :=
  Finite.of_surjective (fun s => vertexOrbitClass F (baseEdgeEndpoint c o t s)) (exists_orbitClass_edgeEnd_eq p c o t hT)

theorem sub_smul_eq_of_invariant_edge_jumps (hT : isProfiniteTreeModP p c V o t) (a : locallyConstantModP p V)
    (ha : ∀ (g : F) e, a (t (g • e)) - a (o (g • e)) = a (t e) - a (o e)) (g : F) (w w' : V) :
    a (g⁻¹ • w) - a w = a (g⁻¹ • w') - a w' := by
  obtain ⟨-, -, heo, het, -, hker, -⟩ := hT
  let f : locallyConstantModP p V := ⟨fun w => a (g⁻¹ • w) - a w,
    (a.isLocallyConstant.comp_continuous (continuous_const_smul g⁻¹)).sub a.isLocallyConstant⟩
  obtain ⟨s, hs⟩ := hker f (fun e => by
    show a (g⁻¹ • t e) - a (t e) = a (g⁻¹ • o e) - a (o e)
    have := ha g⁻¹ e
    rw [het, heo] at this
    linear_combination this)
  exact (hs w).trans (hs w').symm

theorem locallyConstant_sum_smul_apply (l : Fin k → ZMod p) (A : Fin k → locallyConstantModP p V) (w : V) :
    (∑ i, l i • A i) w = ∑ i, l i * A i w := by
  rw [show (∑ i, l i • A i) w = LocallyConstant.evalₗ (ZMod p) w (∑ i, l i • A i) from rfl, map_sum]
  simp [LocallyConstant.evalₗ_apply, smul_eq_mul]
end

section
variable (F V : Type) [Group F] [TopologicalSpace F] [MulAction F V]

def homsVanishingOnStabilizers : Submodule (ZMod p) (F → ZMod p) where
  carrier := {χ | χ ∈ locallyConstantHomsZMod p F ∧ ∀ (w : V) (y : F), y • w = w → χ y = 0}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨(locallyConstantHomsZMod p F).add_mem hf hg, fun w y h => by simp [hf' w y h, hg' w y h]⟩
  zero_mem' := ⟨(locallyConstantHomsZMod p F).zero_mem, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro s f ⟨hf, hf'⟩
    exact ⟨(locallyConstantHomsZMod p F).smul_mem s hf, fun w y h => by simp [hf' w y h]⟩

theorem vanishingHoms_le_homs : homsVanishingOnStabilizers p F V ≤ locallyConstantHomsZMod p F := fun _ h => h.1
end

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
