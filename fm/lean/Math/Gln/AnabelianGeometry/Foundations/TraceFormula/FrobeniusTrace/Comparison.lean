import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.LinearCombination
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.ComparisonStatement
noncomputable section
namespace PadicSections.G.AffineCurveCorrespondences
open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums GeometricLiftSelection LatticeFormBounds LatticeCocycleTransfer LatticeFormLinearCombination
theorem frobeniusTraceComparison_holds : FrobeniusTraceComparison := by
  intro p l _ _ hpl ka K _ _ _ _ _ hfun X L iL aL bL S rs hC hT hy hne m _ _ W hRp _ O _ _ _ _ _ j P hj hn ρ hcomp
    g₀ Φ hΦ T' hT' _ _ TR hTR
  classical
  let φ' : CurveTraceFormula.Z1 ρ → GeometricCocycles p l X W := fun z => ⟨phi rs j P z, phi_mem hC hT j P W hn hcomp z⟩
  have hadd : ∀ x y, φ' (x + y) = φ' x + φ' y := by
    intro x y; apply Subtype.ext; funext g
    change phi rs j P (x + y) g = phi rs j P x g + phi rs j P y g
    by_cases hg : g.1 ∈ HE.barPart (K := K) p X.G
    · have hs := towerElement_spec (ex_of_bar hC hg)
      rw [phi_bar j P _ hg hs, phi_bar j P _ hg hs, phi_bar j P _ hg hs]
      exact latticeFormVector_add j P _ _
    · rw [phi_off j P _ hg, phi_off j P _ hg, phi_off j P _ hg, add_zero]
  have hsm : ∀ (o : O) x, φ' (o • x) = j o • φ' x := by
    intro o x; apply Subtype.ext; funext g
    change phi rs j P (o • x) g = j o • phi rs j P x g
    by_cases hg : g.1 ∈ HE.barPart (K := K) p X.G
    · have hs := towerElement_spec (ex_of_bar hC hg)
      rw [phi_bar j P _ hg hs, phi_bar j P _ hg hs]
      exact latticeFormVector_smul j P _ _
    · rw [phi_off j P _ hg, phi_off j P _ hg, smul_zero]
  let b := Module.Free.chooseBasis O (CurveTraceFormula.Z1 ρ)
  have hφsum : ∀ (f : Module.Free.ChooseBasisIndex O (CurveTraceFormula.Z1 ρ) → O),
      φ' (∑ i, f i • b i) = ∑ i, j (f i) • φ' (b i) := by
    intro f
    let φa : CurveTraceFormula.Z1 ρ →+ GeometricCocycles p l X W := AddMonoidHom.mk' φ' hadd
    change φa _ = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hsm _ _
  have hli : LinearIndependent (EllAdicAlgClosure l) (fun i => φ' (b i)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    refine coeff_eq_zero_of_sum_map_eq_zero_domain j hj
      (fun i (q : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S × m) => (b i).1 q.1 (Pi.single q.2 1)) ?_ g ?_
    · intro a ha
      have h0 : ∑ i, a i • b i = 0 := by
        apply Subtype.ext; funext σ
        apply (Pi.basisFun O m).ext; intro k
        have := ha (σ, k)
        simpa [Finset.sum_apply] using this
      exact Fintype.linearIndependent_iff.mp b.linearIndependent a h0
    · rintro ⟨σ, k⟩
      obtain ⟨g', hg'⟩ := hC.2.2.2.2.2.2.2.2.1 σ
      have hb := bar_of_sigma hC hg'
      have h1 : (∑ i, g i • φ' (b i)).1 g' = 0 := by rw [hg]; rfl
      have h2 : (∑ i, g i • φ' (b i)).1 g' = ∑ i, g i • LatticeFormVector j P ((b i).1 σ) := by
        rw [Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change g i • phi rs j P (b i) g' = _
        rw [phi_bar j P _ hb hg']
      rw [h2, sum_latticeFormVector] at h1
      have h3 := congrArg (fun v => ((P⁻¹ : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)).val).mulVec v) h1
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h3
      rw [show (P⁻¹ : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)).val * P.val = 1 from Units.inv_mul P,
        Matrix.one_mulVec] at h3
      exact congrFun h3 k
  have hsp : ⊤ ≤ Submodule.span (EllAdicAlgClosure l) (Set.range fun i => φ' (b i)) := by
    rintro y -
    obtain ⟨n, c, z, hz⟩ :=
      frobeniusTraceOnCover_holds p l hpl ka K hfun X L iL aL bL S rs hC hT hy hne m W hRp O j P hj hn ρ hcomp y.1 y.2
    have hy : y = ∑ i, c i • φ' (z i) := by
      apply Subtype.ext; funext g
      rw [Submodule.coe_sum, Finset.sum_apply]
      by_cases hg : g.1 ∈ HE.barPart (K := K) p X.G
      · have hs := towerElement_spec (ex_of_bar hC hg)
        rw [hz g _ hg hs]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = c i • phi rs j P (z i) g
        rw [phi_bar j P _ hg hs]
      · obtain ⟨hy0, -, -, -⟩ := y.2
        rw [hy0 g hg]
        symm; refine Finset.sum_eq_zero fun i _ => ?_
        change c i • phi rs j P (z i) g = 0
        rw [phi_off j P _ hg, smul_zero]
    rw [hy]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← b.sum_repr (z i), hφsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let c := Module.Basis.mk hli hsp
  have heq : ∀ x, T' (φ' x) = φ' (TR x) := by
    intro z; apply Subtype.ext; funext h
    by_cases hh : h.1 ∈ HE.barPart (K := K) p X.G
    · have hg' := bar_conj g₀ hh
      rw [hT' _ h hh]
      change (W g₀).val.mulVec (phi rs j P z (g₀⁻¹ * h * g₀)) = phi rs j P (TR z) h
      have hs' := towerElement_spec (ex_of_bar hC hg')
      have hsh := towerElement_spec (ex_of_bar hC hh)
      rw [phi_bar j P _ hg' hs', phi_bar j P _ hh hsh]
      have hcj : twIsConj (rs g₀) (sel rs (g₀⁻¹ * h * g₀)) (sel rs h) := by
        intro x
        rw [← hsh x, ← hs']
        have e : rs h = rs g₀ * rs (g₀⁻¹ * h * g₀) * (rs g₀)⁻¹ := by
          rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
        rw [e]; rfl
      rw [hTR z _ _ hcj, hΦ]
    · obtain ⟨h0, -, -, -⟩ := (T' (φ' z)).2
      rw [h0 h hh]
      change 0 = phi rs j P (TR z) h
      rw [phi_off j P _ hh]
  exact trace_eq_of_semilinear_basis_intertwine j b c φ' hadd hsm (fun i => Module.Basis.mk_apply hli hsp i) T' TR heq

end PadicSections.G.AffineCurveCorrespondences
