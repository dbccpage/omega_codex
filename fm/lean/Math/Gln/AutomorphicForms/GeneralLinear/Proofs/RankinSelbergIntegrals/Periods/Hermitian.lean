import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.Conjugates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermitianPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_char → ReductionTheory.St_sl → RankinSelbergIntegrals.PairPeriodUnramifiedCharacter → RankinSelbergIntegrals.St_herm := by
  intro hadl hchar hsl hper k _ _ f v a hS
  have := hadl k
  obtain ⟨η, hη, descentField1, _⟩ := (hchar k).1 f
  obtain ⟨u', hu'⟩ := (hchar k).2 η hη
  obtain ⟨C, hC⟩ := f.cusp.bdd
  have hn : (f.n : ℂ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have hcc : Continuous fun g => conj (f.φ g) := continuous_conj.comp f.cusp.cont
  let φ : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont C hC
  let φ' : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => conj (f.φ g)) hcc C
    (fun g => by rw [RCLike.norm_conj]; exact hC g)
  have e1 : (φ : G k f.n → ℂ) = f.φ := rfl
  have e2 : (φ' : G k f.n → ℂ) = fun g => conj (f.φ g) := rfl
  have hinv : IsInvariantRationalUnipotentFromRow f.n f.φ := fun γ g _ => f.cusp.inv γ g
  have hinv' : IsInvariantRationalUnipotentFromRow f.n fun g => conj (f.φ g) := fun γ g h => by
    change conj (f.φ _) = _; rw [hinv γ g h]
  obtain ⟨B, hB⟩ := hsl k f.n f.pos
  have hpos := (hB (u' / f.n) C f.φ f.cusp.cont.measurable hinv hC (fun x g => by
    rw [descentField1, hu']; congr 2; push_cast; field_simp)).2.2.2.2 f.cusp.cont f.cusp.ne
  have h1 : IsChar (1 : (Ad k)ˣ →* ℂ) := ⟨continuous_const, fun z => by simp, fun x => rfl⟩
  have h2 : IsUnramifiedWithValueAt (1 : (Ad k)ˣ →* ℂ) v 1 := fun t j _ => by simp
  have key := hper k f.n φ φ' 1 0 v a (a.map conj) 1 f.pos (by rw [e1]; exact hinv) (by rw [e2]; exact hinv') h1 h2
    (by rw [e1]; exact hS) (by rw [e2]; exact ConjugateCuspForms.sat_conj v f.φ a hS)
    (fun y g g' => by
      rw [e1, e2]
      simp only [descentField1, map_mul, MonoidHom.one_apply, mul_one, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      have : η (zr k y) * conj (η (zr k y)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hη.abs]; simp
      linear_combination (f.φ g * conj (f.φ g')) * this)
    (fun h0 => by
      rw [e1, e2] at h0
      simp only [MonoidHom.one_apply, mul_one] at h0
      rw [h0] at hpos
      simp at hpos)
  conv_rhs => rw [key]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [qs]

end GeneralLinearForms.Proofs₂.HermitianPeriod
