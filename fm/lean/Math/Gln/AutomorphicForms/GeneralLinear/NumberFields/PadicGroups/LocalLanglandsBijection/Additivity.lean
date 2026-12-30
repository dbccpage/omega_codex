import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.CharacterSummands
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InducedParameterContainsFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.ContinuityInTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DiscreteSeriesParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.CasselmanCriteria
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.JacquetEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.ExponentsInStages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace ParameterAdditivity
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.UnitaryCharacterTheory BoundedParameterInverseRoots
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ} [AdeleTopologyProperties K] {L : Place v} {R : Family} {par : Map v t}

theorem factors (L : Place v) {π : Irr v n} (h : π.Tempered) (h' : ¬ π.Discrete) : ∃ (m m' : ℕ) (e : m + m' = n) (τ : Irr v m) (τ' : Irr v m'), π.Embeds e τ τ' ∧ τ.Tempered ∧ τ'.Tempered := by
  have D := s_decay L
  have pu := (D.tempered n π).1 h
  simp only [D.discrete, pu, true_and, not_forall, not_lt] at h'
  obtain ⟨k, c, k0, kn, hc, c0⟩ := h'
  have z : order v c = 0 := c0.antisymm (by simpa using (pu k c hc).1)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le kn.le
  obtain ⟨τ, τ', em, tc⟩ := s_jacquet L _ k m' rfl π c k0 (by omega) hc
  obtain ⟨s1, s2⟩ := s_stages L _ k m' rfl π τ τ' em
  refine ⟨k, m', rfl, τ, τ', em, (D.tempered _ τ).2 fun i b hb => ⟨(pu i b (s1 i b hb)).1, ?_⟩, (D.tempered _ τ').2 fun j b hb => ?_⟩
  · rintro rfl
    obtain ⟨c', -, u⟩ := ((s_exponents L).finite i τ i).2.2
    rw [(u b).1 hb, ← (u c).1 tc, z, mul_zero]
  · have := pu _ _ (s2 j c b tc hb)
    rw [order_mul (exponent_ne tc) (exponent_ne hb), z] at this
    simpa using this

theorem additive [Footing] (H : Setting t L R) (hpar : ByLimits L R par) (ih : ∀ m < n, ∀ τ : Irr v m, τ.Tempered → ∀ δ, Irred δ → Eff (par τ - δ) → Reached par δ)
    (h : m + m' = n) {π : Irr v n} {τ : Irr v m} {τ' : Irr v m'} (em : π.Embeds h τ τ') (a : τ.Tempered) (b : τ'.Tempered) : par π = par τ + par τ' := by
  have T := (s_tempered H).2 n m m' h
  have := τ.pos
  have := τ'.pos
  have ex (y : ℝ) : ∃ (σ : Irr v m) (ρ : Irr v n), τ.Twist σ (absPow (y * I)) ∧ ρ.Embeds h σ τ' ∧ (y = 0 → σ = τ ∧ ρ = π) := by
    rcases eq_or_ne y 0 with rfl | y0
    · exact ⟨τ, π, ⟨.refl _ _, by simp [absPow]⟩, em, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨σ, tw, c, -⟩ := hpar.exists_twist H a y
    exact (T σ τ' c b).1.elim fun ρ e => ⟨σ, ρ, tw, e, fun z => (y0 z).elim⟩
  choose σ ρ tw e z using ex
  obtain ⟨z₁, z₂⟩ := z 0 rfl
  have c := s_continuous H hpar n m m' h ρ σ τ' (z₁ ▸ a) b fun y => ⟨z₁ ▸ tw y, e y⟩
  have c' : Continuous fun y : ℝ => nu (y * I) * par τ + par τ' :=
    ((continuous_pi fun g => (continuous_nu_left g).comp (by fun_prop)).mul continuous_const).add continuous_const
  have := tendsto_nhds_unique_of_frequently_eq c c'.continuousAt ((mem_closure_iff_frequently.1
    ((countable_common H.place (hpar.eff a) (hpar.eff b)).dense_compl ℝ 0)).mono fun y hy => ?_)
  · simpa [z₂, nu_zero] using this
  obtain ⟨a', e'⟩ := hpar.twist H a (tw y)
  have r := ((T _ _ a' b).2 _ (e y)).1
  rw [← e']
  beta_reduce
  refine sub_eq_zero.1 (eq_zero (eff_sub (hpar.eff r) ((hpar.eff a').add (hpar.eff b)) fun δ i => ?_) (by simp [hpar.map_one, r, a', b, ← h]))
  rw [innerProduct_add_right i.1 (hpar.eff a') (hpar.eff b)]
  have k : Reached par δ → max (ip δ (par (σ y))) (ip δ (par τ')) ≤ ip δ (par (ρ y)) := by
    rintro ⟨_, ξ, x, rfl⟩
    rw [innerProduct_comm₃ i.1 (hpar.eff a'), innerProduct_comm₃ i.1 (hpar.eff b), innerProduct_comm₃ i.1 (hpar.eff r)]
    exact s_contained H hpar n m m' _ h _ _ _ ξ (e y) a' b x i
  have k₁ := fun u => k (ih m (by omega) _ a' δ i ((summand_iff i (hpar.eff a')).2 u))
  have k₂ := fun u => k (ih m' (by omega) _ b δ i ((summand_iff i (hpar.eff b)).2 u))
  have k₃ : ¬ (ip δ (par (σ y)) ≠ 0 ∧ ip δ (par τ') ≠ 0) := fun u => hy ⟨δ, i, e' ▸ u⟩
  omega
end ParameterAdditivity
open ParameterAdditivity GeneralLinearForms.Cuspidal.UnitaryCharacterTheory

theorem s_sum [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : ByLimits L R par) : St_sum par := by
  intro n
  beta_reduce
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro π h
  have add := fun m m' e τ τ' => additive (m := m) (m' := m') (τ := τ) (τ' := τ') (π := π) H hpar (fun m l τ a => (ih m l τ a).2.2) e
  refine ⟨add, fun i => by_contra fun d => ?_, fun δ i u => ?_⟩
  · obtain ⟨m, m', e, τ, τ', em, a, b⟩ := factors L h d
    rw [add m m' e τ τ' em a b] at i
    simpa [hpar.ne_zero a, hpar.ne_zero b] using ((atom i.1).1 i).2 _ (hpar.eff a) (by simpa using hpar.eff b)
  by_cases d : π.Discrete
  · exact ⟨n, π, h, ((((atom (hpar.eff h)).1 (s_discrete H hpar n π d).1).2 δ i.1 u).resolve_left (ne_zero i)).symm⟩
  obtain ⟨m, m', e, τ, τ', em, a, b⟩ := factors L h d
  have := τ.pos
  have := τ'.pos
  rw [summand_iff i (hpar.eff h), add m m' e τ τ' em a b, innerProduct_add_right i.1 (hpar.eff a) (hpar.eff b)] at u
  by_cases z : ip δ (par τ) = 0
  · exact (ih m' (by omega) τ' b).2.2 δ i ((summand_iff i (hpar.eff b)).2 (by omega))
  · exact (ih m (by omega) τ a).2.2 δ i ((summand_iff i (hpar.eff a)).2 z)

end GeneralLinearForms.LocalBijection
