import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem conj_mem_cyc_conj₅ (t : F) {x y : F} (hy : y ∈ Cyc x) : t * y * t⁻¹ ∈ Cyc (t * x * t⁻¹) :=
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem (MulAut.conj t : MulAut F).toMonoidHom
    (by
      show Continuous fun z : F => t * z * t⁻¹
      exact (continuous_const.mul continuous_id).mul continuous_const) hy

theorem mem_cyc_conj_iff₂ (t c d : F) : d ∈ Cyc (t * c * t⁻¹) ↔ t⁻¹ * d * t ∈ Cyc c := by
  constructor
  · intro h
    have := conj_mem_cyc_conj₅ t⁻¹ h
    have e : t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c := by group
    rw [e, inv_inv] at this
    exact this
  · intro h
    have := conj_mem_cyc_conj₅ t h
    have e : t * (t⁻¹ * d * t) * t⁻¹ = d := by group
    rw [e] at this
    exact this

def cosetMapOfHom (φ : F →* F) (c g : F) (h : ∀ z ∈ Cyc c, g⁻¹ * φ z * g ∈ Cyc c) :
    F ⧸ Cyc c → F ⧸ Cyc c :=
  Quotient.map' (fun x => φ x * g) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    have e : (φ x * g)⁻¹ * (φ y * g) = g⁻¹ * φ (x⁻¹ * y) * g := by
      simp [mul_assoc]
    rw [e]
    exact h _ hxy)

theorem cosetMapOfHom_mk (φ : F →* F) (c g : F) (h : ∀ z ∈ Cyc c, g⁻¹ * φ z * g ∈ Cyc c) (x : F) :
    cosetMapOfHom φ c g h (QuotientGroup.mk x) = QuotientGroup.mk (φ x * g) := rfl

theorem cosetMapOfHom_cont (φ : F →* F) (hφ : Continuous φ) (c g : F)
    (h : ∀ z ∈ Cyc c, g⁻¹ * φ z * g ∈ Cyc c) : Continuous (cosetMapOfHom φ c g h) :=
  Continuous.quotient_map' (hφ.mul continuous_const) _

variable {k : ℕ} (c : Fin k → F)

def edgeMapOfHom (φ : F →* F) (g : Fin k → F) (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c s)) :
    procyclicCosetSpace c → procyclicCosetSpace c := fun e => ⟨e.1, cosetMapOfHom φ (c e.1) (g e.1) (h e.1) e.2⟩

theorem edgeMapOfHom_mk (φ : F →* F) (g : Fin k → F)
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c s)) (s : Fin k) (x : F) :
    edgeMapOfHom c φ g h ⟨s, QuotientGroup.mk x⟩ = ⟨s, QuotientGroup.mk (φ x * g s)⟩ := rfl

theorem edgeMapOfHom_cont (φ : F →* F) (hφ : Continuous φ) (g : Fin k → F)
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c s)) : Continuous (edgeMapOfHom c φ g h) :=
  continuous_sigma fun s => continuous_sigmaMk.comp (cosetMapOfHom_cont φ hφ (c s) (g s) (h s))

theorem edgeMapOfHom_smul (φ : F →* F) (g : Fin k → F)
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c s)) (z : F) (e : procyclicCosetSpace c) :
    edgeMapOfHom c φ g h (z • e) = φ z • edgeMapOfHom c φ g h e := by
  obtain ⟨s, q⟩ := e
  induction q using QuotientGroup.induction_on with
  | H x =>
    show edgeMapOfHom c φ g h ⟨s, QuotientGroup.mk (z * x)⟩ = (⟨s, QuotientGroup.mk (φ z * (φ x * g s))⟩ : procyclicCosetSpace c)
    rw [edgeMapOfHom_mk, map_mul, mul_assoc]

theorem edgeMapOfHom_edgeMapOfHom (φ ψ : F →* F) (hψ : ∀ x, ψ (φ x) = x) (g g' : Fin k → F)
    (hg : ∀ s, ψ (g s) * g' s = 1)
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c s))
    (h' : ∀ s, ∀ z ∈ Cyc (c s), (g' s)⁻¹ * ψ z * g' s ∈ Cyc (c s)) (e : procyclicCosetSpace c) :
    edgeMapOfHom c ψ g' h' (edgeMapOfHom c φ g h e) = e := by
  obtain ⟨s, q⟩ := e
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [edgeMapOfHom_mk, edgeMapOfHom_mk, map_mul, hψ, mul_assoc, hg, mul_one]
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
