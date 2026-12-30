import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.NormEstimates
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

namespace LatticeCocycleTransfer

open GeometricLiftSelection LatticeFormBounds

variable {K : Type} [Field K] {p l : ℕ} [Fact l.Prime] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
  {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {m : Type} [Fintype m] [DecidableEq m] {O : Type} [CommRing O]

theorem z1_mul {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)} (z : CurveTraceFormula.Z1 ρ)
    (g h : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) : z.1 (g * h) = z.1 g + CurveTraceFormula.dualRep ρ g (z.1 h) := z.2.1 g h

theorem z1_one {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)} (z : CurveTraceFormula.Z1 ρ) :
    z.1 1 = 0 := by
  have h := z1_mul z 1 1
  rw [mul_one, map_one] at h
  simpa using h

open Classical in
def phi (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)) (j : O →+* EllAdicAlgClosure l)
    (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)}
    (z : CurveTraceFormula.Z1 ρ) : X.G → m → EllAdicAlgClosure l := fun g =>
  if g.1 ∈ HE.barPart (K := K) p X.G then LatticeFormVector j P (z.1 (sel rs g)) else 0

theorem phi_bar (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)} (z : CurveTraceFormula.Z1 ρ) {g : X.G}
    (hg : g.1 ∈ HE.barPart (K := K) p X.G) {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S}
    (hσ : ∀ t, rs g t = σ t) : phi rs j P z g = LatticeFormVector j P (z.1 σ) := by
  unfold phi; rw [if_pos hg, towerElement_eq hσ]

theorem phi_off (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)} (z : CurveTraceFormula.Z1 ρ) {g : X.G}
    (hg : g.1 ∉ HE.barPart (K := K) p X.G) : phi rs j P z g = 0 := by
  unfold phi; rw [if_neg hg]

theorem towerElement_mul (hC : GeometricFunctionFieldClauses p l X L S rs) {g h : X.G} (hg : g.1 ∈ HE.barPart (K := K) p X.G)
    (hh : h.1 ∈ HE.barPart (K := K) p X.G) : ∀ t, rs (g * h) t = (sel rs g * sel rs h) t := by
  intro t
  rw [map_mul]
  change rs g (rs h t) = sel rs g (sel rs h t)
  rw [towerElement_spec (ex_of_bar hC hh), towerElement_spec (ex_of_bar hC hg)]

theorem latticeCocycle_pullback_cocycle (hC : GeometricFunctionFieldClauses p l X L S rs) (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)}
    (hcomp : ∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G →
      (∀ t, rs g t = σ t) → ∀ f, LatticeFormVector j P (CurveTraceFormula.dualRep ρ σ f) = (W g).val.mulVec (LatticeFormVector j P f))
    (z : CurveTraceFormula.Z1 ρ) {g h : X.G} (hg : g.1 ∈ HE.barPart (K := K) p X.G) (hh : h.1 ∈ HE.barPart (K := K) p X.G) :
    phi rs j P z (g * h) = phi rs j P z g + (W g).val.mulVec (phi rs j P z h) := by
  rw [phi_bar j P z (bar_mul hg hh) (towerElement_mul hC hg hh), phi_bar j P z hg (towerElement_spec (ex_of_bar hC hg)),
    phi_bar j P z hh (towerElement_spec (ex_of_bar hC hh)), z1_mul, latticeFormVector_add,
    hcomp g (sel rs g) hg (towerElement_spec (ex_of_bar hC hg))]

theorem phi_mem (hC : GeometricFunctionFieldClauses p l X L S rs) (hT : TowerTopologyClause p l X L S rs) (j : O →+* EllAdicAlgClosure l)
    (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (hn : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c)
    {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)}
    (hcomp : ∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G →
      (∀ t, rs g t = σ t) → ∀ f, LatticeFormVector j P (CurveTraceFormula.dualRep ρ σ f) = (W g).val.mulVec (LatticeFormVector j P f))
    (z : CurveTraceFormula.Z1 ρ) : phi rs j P z ∈ GeometricCocycles p l X W := by
  have hNn : ∀ g : X.G, rs g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X := hC.2.2.2.2.2.2.2.1
  refine ⟨fun g hg => phi_off j P z hg, fun g hg => ?_, fun g h hg hh => latticeCocycle_pullback_cocycle hC j P W hcomp z hg hh, ?_⟩
  · by_cases hb : g.1 ∈ HE.barPart (K := K) p X.G
    · have h1 : ∀ t, rs g t = (1 : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) t := by
        intro t; rw [(hNn g).mpr hg]; rfl
      rw [phi_bar j P z hb h1, z1_one, latticeFormVector_zero]
    · exact phi_off j P z hb
  · intro g hg
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := ∑ k, ∑ i, ‖((W g).val * P.val) k i‖ with hCdef
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < C + 1)) (norm_l_lt_one l)
    obtain ⟨V, hV, hVz⟩ := z.2.2 c
    obtain ⟨U, hU, hUi⟩ := hT.2 V hV
    have h1U : (1 : X.G).1 ∈ U := (hUi 1 bar_one).mp ⟨1, V.one_mem, fun t => by rw [map_one]; rfl⟩
    have hN : {x : X.G | (g⁻¹ * x).1 ∈ U} ∈ nhds g := by
      refine IsOpen.mem_nhds (hU.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id))) ?_
      change (g⁻¹ * g).1 ∈ U; rw [inv_mul_cancel]; exact h1U
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hN] with x hx hxs
    have hb := bar_mul (bar_inv hg) hxs
    obtain ⟨σ, hσV, hσ⟩ := (hUi _ hb).mpr hx
    have hco := latticeCocycle_pullback_cocycle hC j P W hcomp z hg hb
    rw [mul_inv_cancel_left] at hco
    rw [dist_eq_norm, hco, add_sub_cancel_left, phi_bar j P z hb hσ]
    unfold LatticeFormVector
    rw [Matrix.mulVec_mulVec]
    have hr : ∀ i, ‖j (z.1 σ (Pi.single i 1))‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c := fun i =>
      (hn _ c).mp (mem_smul_top _ (hVz σ hσV) _)
    refine lt_of_le_of_lt (mulVec_bound _ _ _ (pow_nonneg (norm_nonneg _) c) hr) ?_
    rw [← hCdef]
    calc C * ‖(l : EllAdicAlgClosure l)‖ ^ c ≤ (C + 1) * ‖(l : EllAdicAlgClosure l)‖ ^ c :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) c)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hc (by linarith)
      _ = ε := by field_simp

end LatticeCocycleTransfer

end AffineCurveCorrespondences
end G
end PadicSections
