import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.SmallAction

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace GeometricLatticeCocycle

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
  {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)} {m : Type} [Fintype m] [DecidableEq m]
  {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]

def zh (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (hrs : ∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t)
    (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
    (z : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S → Module.Dual O (m → O)) : X.G → m → EllAdicAlgClosure l :=
  fun g => if hg : g.1 ∈ HE.barPart (K := K) p X.G then LatticeFormVector j P (z (CocycleOnGenerators.sig hR hrs g hg)) else 0

variable (hR : (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (hrs : ∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t)
    (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))

theorem sig_eq (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)
    (h : ∀ t, rs g t = σ t) : CocycleOnGenerators.sig hR hrs g hg = σ :=
  AlgEquiv.ext fun t => by rw [CocycleOnGenerators.sig_apply]; exact h t

theorem geometricCocycle_apply_of (z : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S → Module.Dual O (m → O)) (g : X.G)
    (hg : g.1 ∈ HE.barPart (K := K) p X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (h : ∀ t, rs g t = σ t) :
    zh hR hrs j P z g = LatticeFormVector j P (z σ) := by
  unfold zh
  rw [dif_pos hg, sig_eq hR hrs g hg σ h]

theorem z_one {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)}
    {z : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S → Module.Dual O (m → O)} (hz : z ∈ CurveTraceFormula.Z1 ρ) : z 1 = 0 := by
  have h := hz.1 1 1
  rw [mul_one, map_one, Module.End.one_apply] at h
  have h2 : z 1 + z 1 - z 1 = z 1 - z 1 := by rw [← h]
  simpa using h2

theorem geometricCocycle_mul {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
    {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)}
    (hcomp : ∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G → (∀ t, rs g t = σ t) →
      ∀ f, LatticeFormVector j P (CurveTraceFormula.dualRep ρ σ f) = (W g).val.mulVec (LatticeFormVector j P f))
    {z : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S → Module.Dual O (m → O)} (hz : z ∈ CurveTraceFormula.Z1 ρ) (g h : X.G)
    (hg : g.1 ∈ HE.barPart (K := K) p X.G) (hh : h.1 ∈ HE.barPart (K := K) p X.G) :
    zh hR hrs j P z (g * h) = zh hR hrs j P z g + (W g).val.mulVec (zh hR hrs j P z h) := by
  have hgh := CocycleOnGenerators.bar_mul hg hh
  rw [geometricCocycle_apply_of hR hrs j P z (g * h) hgh (CocycleOnGenerators.sig hR hrs g hg * CocycleOnGenerators.sig hR hrs h hh)
      (fun t => by rw [map_mul]; rfl),
    geometricCocycle_apply_of hR hrs j P z g hg (CocycleOnGenerators.sig hR hrs g hg) (fun t => rfl),
    geometricCocycle_apply_of hR hrs j P z h hh (CocycleOnGenerators.sig hR hrs h hh) (fun t => rfl), hz.1, LatticeFormProjection.latticeFormVector_add,
    hcomp g _ hg (fun t => rfl)]

theorem geometricCocycle_mem
    (hker : ∀ g : X.G, rs g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X)
    (hT2 : ∀ V : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), IsOpen (V : Set (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)) →
      ∃ U : Set (HE.GK K), IsOpen U ∧ ∀ g : X.G, g.1 ∈ HE.barPart p X.G →
        ((∃ σ ∈ V, ∀ t, rs g t = σ t) ↔ g.1 ∈ U))
    (hj : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c)
    {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
    {ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O)}
    (hcomp : ∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G → (∀ t, rs g t = σ t) →
      ∀ f, LatticeFormVector j P (CurveTraceFormula.dualRep ρ σ f) = (W g).val.mulVec (LatticeFormVector j P f))
    {z : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S → Module.Dual O (m → O)} (hz : z ∈ CurveTraceFormula.Z1 ρ) :
    zh hR hrs j P z ∈ GeometricCocycles p l X W := by
  refine ⟨fun g hg => by unfold zh; rw [dif_neg hg], fun g hg => ?_,
    fun g h hg hh => geometricCocycle_mul hR hrs j P hcomp hz g h hg hh, ?_⟩
  · by_cases hb : g.1 ∈ HE.barPart (K := K) p X.G
    · have h1 : ∀ t, rs g t = (1 : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) t := by
        intro t; rw [(hker g).mpr hg]; rfl
      rw [geometricCocycle_apply_of hR hrs j P z g hb 1 h1, z_one hz]
      exact LatticeFormProjection.latticeFormVector_zero j P
    · unfold zh; rw [dif_neg hb]
  · intro g0 hg0
    have hg0' : g0.1 ∈ HE.barPart (K := K) p X.G := hg0
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := (∑ i, ∑ k, ‖(W g0).val i k‖) * (∑ i, ∑ k, ‖P.val i k‖) with hCdef
    have hC : 0 ≤ C := by positivity
    obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < C + 1)) (LatticeNormIdeal.norm_prime_lt_one_of_mem_span_iff j hj)
    obtain ⟨V, hVo, hVz⟩ := hz.2 c
    obtain ⟨U, hUo, hU⟩ := hT2 V hVo
    have hNo : IsOpen {g : X.G | (g0⁻¹ * g).1 ∈ U} :=
      hUo.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id))
    have hg0N : g0 ∈ {g : X.G | (g0⁻¹ * g).1 ∈ U} := by
      show (g0⁻¹ * g0).1 ∈ U
      rw [inv_mul_cancel]
      exact (hU 1 CocycleOnGenerators.bar_one).mp ⟨1, V.one_mem, fun t => by simp⟩
    rw [Filter.Eventually, mem_nhdsWithin]
    refine ⟨_, hNo, hg0N, ?_⟩
    rintro g ⟨hgN, hgs⟩
    have hgs' : g.1 ∈ HE.barPart (K := K) p X.G := hgs
    have hb : (g0⁻¹ * g).1 ∈ HE.barPart (K := K) p X.G := CocycleOnGenerators.bar_mul (CocycleOnGenerators.bar_inv hg0') hgs'
    obtain ⟨σ, hσV, hσ⟩ := (hU _ hb).mpr hgN
    have e : zh hR hrs j P z g = zh hR hrs j P z g0 + (W g0).val.mulVec (zh hR hrs j P z (g0⁻¹ * g)) := by
      have := geometricCocycle_mul hR hrs j P hcomp hz g0 (g0⁻¹ * g) hg0' hb
      rwa [mul_inv_cancel_left] at this
    show dist (zh hR hrs j P z g) (zh hR hrs j P z g0) < ε
    rw [dist_eq_norm, e, add_sub_cancel_left, geometricCocycle_apply_of hR hrs j P z _ hb σ hσ]
    calc ‖(W g0).val.mulVec (LatticeFormVector j P (z σ))‖ ≤ (∑ i, ∑ k, ‖(W g0).val i k‖) * ‖LatticeFormVector j P (z σ)‖ :=
          LatticeNormIdeal.mulVec_norm _ _
      _ ≤ (∑ i, ∑ k, ‖(W g0).val i k‖) * ((∑ i, ∑ k, ‖P.val i k‖) * ‖(l : EllAdicAlgClosure l)‖ ^ c) :=
          mul_le_mul_of_nonneg_left (LatticeFormProjection.latticeFormVector_norm j hj P c _ (hVz σ hσV)) (by positivity)
      _ = C * ‖(l : EllAdicAlgClosure l)‖ ^ c := by rw [hCdef]; ring
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hc.le hC
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

end GeometricLatticeCocycle
end AffineCurveCorrespondences
end G
end PadicSections
