import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.InducedVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.Density

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_CS
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → AdelicAnalysis.AdelesLocallyCompact → RecurrencesAndSeparation.ExistsUnramifiedAdditiveCharacter → LocalIntertwining.ExistsModelInDualPrincipalSeries → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → IwahoriForms.St_uni → SphericalVectors.St_S → SphericalVectors.St_cs → SphericalVectors.St_vec → SphericalVectors.SatakeParametersOfInducedRelations → ExactTransfers.St_CS := by
  intro bas q1 adl unc adjF sphX uni hS cs vec relS F _ _ v f α hα hne
  have : AdeleTopologyProperties F := adl F
  have hq : (0 : ℝ) < q v := by linarith [(q1 F).1 v]
  obtain ⟨c, hc⟩ := unc F v
  obtain ⟨t₁, t0, -, t1⟩ := GeneralLinearForms.Proofs₂.LocalTestFunctionDecomposition.small (bas F) v 1 one_pos
  obtain ⟨p, hp, hM⟩ := adjF F v f α t₁ hα t0 t1
  set L := α.map fun z => (conj z)⁻¹ with hL
  have hlen : L.length = f.n := by simp [hL, hα.1]
  have hmem : ∀ z ∈ L, ∃ x ∈ α, z = (conj x)⁻¹ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact ⟨x, hx, rfl⟩
  have hx0 : ∀ x ∈ α, x ≠ 0 := fun x hx e => hα.2.1 (e ▸ hx)
  have h0 : (0 : ℂ) ∉ L := by
    intro h
    obtain ⟨x, hx, e⟩ := hmem 0 h
    exact inv_ne_zero ((_root_.map_ne_zero _).2 (hx0 x hx)) e.symm
  obtain ⟨β, hβ⟩ : ∃ β : Fin f.n → ℂ, List.ofFn β = L :=
    ⟨fun i => L.get (i.cast hlen.symm), List.ext_getElem (by simp [hlen]) (by intros; simp)⟩
  have hβm : ∀ i, β i ∈ L := fun i => hβ ▸ (List.mem_ofFn' β (β i)).2 ⟨i, rfl⟩
  have hT : β ∈ Tor f.n := fun i e => h0 (e ▸ hβm i)
  obtain ⟨⟨hFy, -⟩, -, -⟩ := hS F v f.n
  have hI1 := hFy β hT
  rw [hβ] at hI1
  have hIL : IsInducedOfLevel v L t₁ (SphericalVectors.Sph v β) := ⟨hI1.1, fun κ hκ g => hI1.2 κ ⟨hκ.1, fun a b => (hκ.2 a b).trans (by rw [norm_one]; exact t1.le)⟩ g⟩
  obtain ⟨K₀, K0, hK⟩ := cs F v f.n c hc
  have hW : PrincipalSeriesWhittakerFunction v c (SphericalVectors.Sph v β) 1 ≠ 0 := by
    have e : PrincipalSeriesWhittakerFunction v c (SphericalVectors.Sph v β) 1 = K₀ * SphericalVectors.PositiveRootProduct (q v : ℂ) β := hK β hT
    rw [e]
    refine mul_ne_zero K0 (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    intro h
    obtain ⟨x, hx, ex⟩ := hmem _ (hβm i)
    obtain ⟨y, hy, ey⟩ := hmem _ (hβm j)
    have cx : conj x ≠ 0 := (_root_.map_ne_zero _).2 (hx0 x hx)
    have cy : conj y ≠ 0 := (_root_.map_ne_zero _).2 (hx0 y hy)
    have hqc : ((q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [ex, ey] at h
    have h2 : conj y = (q v : ℝ) * conj x := by
      field_simp at h
      linear_combination -h
    refine hne y hy x hx ?_
    have := congrArg conj h2
    simpa using this
  obtain ⟨φ, -, hCl, hrel⟩ := vec F v f c L t₁ p (SphericalVectors.Sph v β) hc.1 hlen h0 t0 t1 hp hM hIL hW
  have hSat := relS F v f.n β φ hT hrel
  obtain ⟨hcusp, hSame, -⟩ := hCl
  have hEig : Eigen (⟨f.n, f.pos, φ, hcusp⟩ : Form F) := hSame.mono fun u ⟨a, _, h⟩ => ⟨a, h⟩
  obtain ⟨α', hα', e'⟩ := sphX F v ⟨f.n, f.pos, φ, hcusp⟩ _ hEig hSat
  have e2 := uni F v f ⟨f.n, f.pos, φ, hcusp⟩ α α' hα hα' hSame
  refine ⟨⟨f.n, f.pos, φ, hcusp⟩, hSame, ?_⟩
  rw [e2, e']
  exact hSat

end GeneralLinearForms.Proofs₂.ExactTransfers_CS
