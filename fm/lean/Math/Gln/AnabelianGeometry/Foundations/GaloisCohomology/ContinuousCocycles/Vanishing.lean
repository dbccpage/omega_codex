import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.GeneratorClosure

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

namespace CocycleVanishing

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
  {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)} {m : Type} [Fintype m] [DecidableEq m]

theorem z_zero (hc : ∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K))
    (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (hrs : ∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) (hker : ∀ g : X.G, rs g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X)
    (hT1 : ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) →
      IsOpen {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S | ∃ g : X.G, g.1 ∈ U ∧ g.1 ∈ HE.barPart p X.G ∧ ∀ t, rs g t = σ t})
    {d : ℕ} (x : Fin d → towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)
    (hD : Dense ((Subgroup.closure (Set.range x) : Subgroup _) : Set (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)))
    (gs : Fin d → X.G) (hgs : ∀ i t, rs (gs i) t = x i t) (hb : ∀ i, (gs i).1 ∈ HE.barPart (K := K) p X.G)
    {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} (z : GeometricCocycles p l X W) (h0 : ∀ i, z.1 (gs i) = 0) (g : X.G) : z.1 g = 0 := by
  by_cases hg : g.1 ∈ HE.barPart (K := K) p X.G
  swap
  · exact z.2.1 g hg
  by_contra hz
  have hN : ({0}ᶜ : Set (m → EllAdicAlgClosure l)) ∈ nhds (z.1 g) := isOpen_compl_singleton.mem_nhds hz
  have hw : z.1 ⁻¹' ({0}ᶜ : Set (m → EllAdicAlgClosure l)) ∈ nhdsWithin g {g : X.G | g.1 ∈ HE.barPart (K := K) p X.G} :=
    z.2.2.2.2 g hg hN
  rw [mem_nhdsWithin] at hw
  obtain ⟨u, hu, hgu, hsub⟩ := hw
  obtain ⟨O, hO, hOu⟩ := isOpen_induced_iff.mp hu
  have hgO : g.1 ∈ O := by rw [← hOu] at hgu; exact hgu
  have hnh : (fun y => g.1 * y) ⁻¹' O ∈ nhds (1 : HE.GK K) := by
    have hcont : Continuous fun y : HE.GK K => g.1 * y := continuous_const.mul continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hgO)
  obtain ⟨E, hEfin, hEsub⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).mp hnh
  have hUo : IsOpen (E.fixingSubgroup : Set (HE.GK K)) := IntermediateField.fixingSubgroup_isOpen E
  have hIo := hT1 E.fixingSubgroup hUo
  set σg := CocycleOnGenerators.sig hR hrs g hg
  have hJo : IsOpen ((fun σ => σg⁻¹ * σ) ⁻¹' {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S |
      ∃ h : X.G, h.1 ∈ E.fixingSubgroup ∧ h.1 ∈ HE.barPart p X.G ∧ ∀ t, rs h t = σ t}) :=
    hIo.preimage (continuous_const.mul continuous_id)
  have hJne : ((fun σ => σg⁻¹ * σ) ⁻¹' {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S |
      ∃ h : X.G, h.1 ∈ E.fixingSubgroup ∧ h.1 ∈ HE.barPart p X.G ∧ ∀ t, rs h t = σ t}).Nonempty :=
    ⟨σg, 1, one_mem _, CocycleOnGenerators.bar_one, fun t => by simp⟩
  obtain ⟨δ, ⟨h, hhU, hhb, hht⟩, hδD⟩ := hD.inter_open_nonempty _ hJo hJne
  obtain ⟨w, hwcl, hwt⟩ := CocycleOnGenerators.lift_closure x gs hgs δ hδD
  obtain ⟨-, hzw⟩ := CocycleOnGenerators.z_closure z gs hb h0 w hwcl
  have hgh : ∀ t, rs (g * h) t = rs w t := by
    intro t
    rw [hwt, map_mul]
    show rs g (rs h t) = δ t
    rw [hht]
    show σg ((σg⁻¹ * δ) t) = δ t
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
  have hn1 : rs ((g * h)⁻¹ * w) = 1 := by
    rw [map_mul, map_inv]
    have : rs (g * h) = rs w := RingEquiv.ext hgh
    rw [this, inv_mul_cancel]
  have hnN := (hker _).mp hn1
  have hnb : ((g * h)⁻¹ * w).1 ∈ HE.barPart (K := K) p X.G :=
    GeometricPartFixesCompositum.mem_geometricPart_of_fixes_compositum hc hrs _ (fun r => by rw [hn1]; rfl)
  have hghb : (g * h).1 ∈ HE.barPart (K := K) p X.G := CocycleOnGenerators.bar_mul hg hhb
  have e := z.2.2.2.1 (g * h) ((g * h)⁻¹ * w) hghb hnb
  rw [mul_inv_cancel_left, z.2.2.1 _ hnN, Matrix.mulVec_zero, add_zero, hzw] at e
  have hmem : g * h ∈ u := by
    rw [← hOu]; exact hEsub hhU
  exact hsub ⟨hmem, hghb⟩ e.symm

end CocycleVanishing
end AffineCurveCorrespondences
end G
end PadicSections
