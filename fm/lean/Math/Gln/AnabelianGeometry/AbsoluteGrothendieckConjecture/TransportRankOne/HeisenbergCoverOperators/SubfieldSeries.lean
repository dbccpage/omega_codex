import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def hasCoeffsInSubfield₂ {CC : Type} [Field CC] {σ : Type} (S : Subfield CC) (g : MvPowerSeries σ CC) : Prop :=
  ∀ e, MvPowerSeries.coeff e g ∈ S

theorem hasCoeffsInSubfield_mul {CC : Type} [Field CC] {σ : Type} (S : Subfield CC) {f g : MvPowerSeries σ CC}
    (hf : hasCoeffsInSubfield₂ S f) (hg : hasCoeffsInSubfield₂ S g) : hasCoeffsInSubfield₂ S (f * g) := fun e => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun q _ => mul_mem (hf _) (hg _)

theorem hasCoeffsInSubfield_one {CC : Type} [Field CC] {σ : Type} (S : Subfield CC) : hasCoeffsInSubfield₂ S (1 : MvPowerSeries σ CC) :=
  fun e => by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem S
    · exact zero_mem S

theorem hasCoeffsInSubfield_sub {CC : Type} [Field CC] {σ : Type} (S : Subfield CC) {f g : MvPowerSeries σ CC}
    (hf : hasCoeffsInSubfield₂ S f) (hg : hasCoeffsInSubfield₂ S g) : hasCoeffsInSubfield₂ S (f - g) := fun e => by
  rw [map_sub]
  exact sub_mem (hf e) (hg e)

theorem hasCoeffsInSubfield_pow {CC : Type} [Field CC] {σ : Type} (S : Subfield CC) {f : MvPowerSeries σ CC}
    (hf : hasCoeffsInSubfield₂ S f) (n : ℕ) : hasCoeffsInSubfield₂ S (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsInSubfield_one S
  | succ n ih => rw [pow_succ]; exact hasCoeffsInSubfield_mul S ih hf

theorem hasCoeffsInSubfield_prod {CC : Type} [Field CC] {σ ι : Type} (S : Subfield CC) (s : Finset ι)
    (f : ι → MvPowerSeries σ CC) (hf : ∀ i ∈ s, hasCoeffsInSubfield₂ S (f i)) : hasCoeffsInSubfield₂ S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasCoeffsInSubfield_one S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasCoeffsInSubfield_mul S (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem expSeries_coeff_mem_subfield {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (S : Subfield CC) {b : CC}
    (hb : b ∈ S) : hasCoeffsInSubfield₂ S (es b : PowerSeries CC) := fun e => by
  have he : MvPowerSeries.coeff e (es b : PowerSeries CC) = PowerSeries.coeff (e ()) (es b) := by
    rw [PowerSeries.coeff]
    exact congrArg (fun q => MvPowerSeries.coeff q (es b : PowerSeries CC)) (Finsupp.unique_single e)
  rw [he, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  exact mul_mem (pow_mem hb _) (SubfieldClass.ratCast_mem S _ |> fun h => by
    rw [eq_ratCast (algebraMap ℚ CC)]; exact h)

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
