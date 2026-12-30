import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.HeredityGenericInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

open InducedSectionsHeredity in
theorem whittaker_heredity [Footing] (H : Ctx L R a ε par) (J : St_induce v) : WhittakerHeredity L := by
  have k {n} {τ π : Irr v n} {s} (a : τ.Tempered) (b : τ.Twist π (absPow s)) : ∃ Λ ≠ 0, π.OneWhittaker L Λ := have ⟨_, c, _, d⟩ := Lim.generic H.set a; twist b c d
  refine ⟨fun _ _ _ _ _ _ _ _ => Ind.generic, fun n I S a => ?_, fun _ _ _ f _ a => WhittakerIrreducibility.extend L f a, fun n π l a => ?_⟩
  · suffices 0 < n ∧ (∃ c ≠ (0 : ℂ), ∀ x, I.ρ (blockScalarDiagonal n L.ϖ) x = c • x) ∧ ∃ Λ, I.OneWhittaker L Λ from this.2.2
    induction a with
    | leaf ρ s =>
      have B := H.built.bijection
      obtain ⟨-, x, i⟩ := (B.supercuspidal ρ).1 s
      obtain ⟨τ, b⟩ := ρ.exists_twist x
      exact ⟨ρ.pos, ⟨_, ρ.central_ne_zero _, ρ.scalarMatrix_action_eq_central_smul _⟩, (k ((B.tempered τ).2 (B.twist _ _ _ b ▸ i.1)) b.absPow_neg).imp fun _ c => c.2⟩
    | node h I τ τ' ℓ _ _ b _ _ i j =>
      obtain ⟨z, ⟨c, c0, hc⟩, _, i⟩ := i
      obtain ⟨z', ⟨c', c0', hc'⟩, _, j⟩ := j
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 z
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.2 z'
      exact ⟨by omega, ⟨_, mul_ne_zero (sqrtDelta_ne_zero _ _) (mul_ne_zero c0 c0'), Ind.central b hc hc'⟩, rodier_oneWhittaker_induced b c0' hc' i j⟩
  · induction a with
    | one π τ x a b => exact (k a b).imp fun Λ c => ⟨c.1, (c.2 Λ).2 ⟨1, (one_smul ..).symm⟩⟩
    | cons h π σ π' d l _ _ _ _ w i j => exact (w trivial).elim fun _ b => Ind.generic b i j

end GeneralLinearForms.LocalBijection
