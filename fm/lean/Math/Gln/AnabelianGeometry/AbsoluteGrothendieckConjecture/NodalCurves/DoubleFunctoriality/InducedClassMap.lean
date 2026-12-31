import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.InducedEdgeMap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
noncomputable section

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']

def cyclicCosetMap (φ : F →* F') (c : F) (c' g : F') (h : ∀ z ∈ Cyc c, g⁻¹ * φ z * g ∈ Cyc c') :
    F ⧸ Cyc c → F' ⧸ Cyc c' :=
  Quotient.map' (fun x => φ x * g) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    have e : (φ x * g)⁻¹ * (φ y * g) = g⁻¹ * φ (x⁻¹ * y) * g := by
      simp [mul_assoc]
    rw [e]
    exact h _ hxy)

theorem cyclicCosetMap_cont (φ : F →* F') (hφ : Continuous φ) (c : F) (c' g : F')
    (h : ∀ z ∈ Cyc c, g⁻¹ * φ z * g ∈ Cyc c') : Continuous (cyclicCosetMap φ c c' g h) :=
  Continuous.quotient_map' (hφ.mul continuous_const) _

variable {k k' : ℕ} (c : Fin k → F) (c' : Fin k' → F')

def classSpaceMap (φ : F →* F') (ε : Fin k → Fin k') (g : Fin k → F')
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c' (ε s))) :
    procyclicCosetSpace c → procyclicCosetSpace c' := fun e => ⟨ε e.1, cyclicCosetMap φ (c e.1) (c' (ε e.1)) (g e.1) (h e.1) e.2⟩

theorem classSpaceMap_mk (φ : F →* F') (ε : Fin k → Fin k') (g : Fin k → F')
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c' (ε s))) (s : Fin k) (x : F) :
    classSpaceMap c c' φ ε g h ⟨s, QuotientGroup.mk x⟩ = ⟨ε s, QuotientGroup.mk (φ x * g s)⟩ := rfl

theorem classSpaceMap_cont (φ : F →* F') (hφ : Continuous φ) (ε : Fin k → Fin k') (g : Fin k → F')
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c' (ε s))) :
    Continuous (classSpaceMap c c' φ ε g h) :=
  continuous_sigma fun s => by
    show Continuous fun a => (⟨ε s, cyclicCosetMap φ (c s) (c' (ε s)) (g s) (h s) a⟩ : procyclicCosetSpace c')
    exact continuous_sigmaMk.comp (cyclicCosetMap_cont φ hφ (c s) (c' (ε s)) (g s) (h s))

theorem classSpaceMap_smul (φ : F →* F') (ε : Fin k → Fin k') (g : Fin k → F')
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c' (ε s))) (z : F) (e : procyclicCosetSpace c) :
    classSpaceMap c c' φ ε g h (z • e) = φ z • classSpaceMap c c' φ ε g h e := by
  obtain ⟨s, q⟩ := e
  induction q using QuotientGroup.induction_on with
  | H x =>
    show classSpaceMap c c' φ ε g h ⟨s, QuotientGroup.mk (z * x)⟩ =
      (⟨ε s, QuotientGroup.mk (φ z * (φ x * g s))⟩ : procyclicCosetSpace c')
    rw [classSpaceMap_mk, map_mul, mul_assoc]

theorem fn_sig (s₁ s : Fin k) (hs : s₁ = s) (x : F) :
    (⟨s₁, QuotientGroup.mk x⟩ : procyclicCosetSpace c) = ⟨s, QuotientGroup.mk x⟩ := by
  subst hs
  rfl

theorem classSpaceMap_classSpaceMap (φ : F →* F') (ψ : F' →* F) (hψ : ∀ x, ψ (φ x) = x) (ε : Fin k → Fin k')
    (ε' : Fin k' → Fin k) (hε : ∀ s, ε' (ε s) = s) (g : Fin k → F') (g' : Fin k' → F)
    (hg : ∀ s, ψ (g s) * g' (ε s) = 1)
    (h : ∀ s, ∀ z ∈ Cyc (c s), (g s)⁻¹ * φ z * g s ∈ Cyc (c' (ε s)))
    (h' : ∀ s, ∀ z ∈ Cyc (c' s), (g' s)⁻¹ * ψ z * g' s ∈ Cyc (c (ε' s))) (e : procyclicCosetSpace c) :
    classSpaceMap c' c ψ ε' g' h' (classSpaceMap c c' φ ε g h e) = e := by
  obtain ⟨s, q⟩ := e
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [classSpaceMap_mk, classSpaceMap_mk, map_mul, hψ, mul_assoc, hg, mul_one]
    exact fn_sig c _ _ (hε s) x
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
