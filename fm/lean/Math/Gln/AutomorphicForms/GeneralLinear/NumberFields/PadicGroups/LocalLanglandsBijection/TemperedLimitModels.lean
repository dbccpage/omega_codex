import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.ApproximatedRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.CuspidalApproximation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.TruncatedMatrixCoefficients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.CuspFormFamily
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.GeometricLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.CasselmanCriteria
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.RodierTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.GenericIrreducibility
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

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}
variable {R : Family}

namespace Lim
theorem exists_fits [Footing] (H : Setting t L R) {π : Irr v n} (h : π.Tempered) : ∃ M ∈ derived (cuspModels t L R) n, π.Fits M.toSpace := by
  obtain ⟨x, hx⟩ := have := (isIrreducible_iff.1 π.irr).1; exists_ne (0 : π.V)
  obtain ⟨e, he⟩ := π.toAdm.exists_level x
  choose M hM w a b c d using fun i : Finset (GLv v n →₀ ℂ) × ℕ => s_near H n π.pos e _ _
    (s_truncate v n π e x (i.1.filter (comb π.ρ · x = 0)) _ (Nat.one_div_pos_of_nat (n := i.2)) h hx he fun _ k => (Finset.mem_filter.1 k).2)
  obtain ⟨M', f, g⟩ := s_closed L H.place _ n _ (.of (atTop ×ˢ atTop)) M w e π x (s_cusp H).1 hx (fun i => ⟨hM i, a i, b i, c i⟩) fun ν hν => by
    refine (squeeze_zero' (.of_forall fun _ => size_nonneg _) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)).mono_left (Ultrafilter.of_le _)
    filter_upwards [tendsto_fst.eventually (eventually_finset_mem_atTop ν)] with i k
    exact (Finset.single_le_sum (f := fun ν => size L (act ν (w i))) (fun _ _ => size_nonneg _) (Finset.mem_filter.2 ⟨k, hν⟩)).trans (d i).le
  exact ⟨M', ⟨_, _, M, hM, f⟩, g⟩
theorem generic [Footing] (H : Setting t L R) {π : Irr v n} (h : π.Tempered) : ∃ Λ ≠ 0, π.Whittaker L Λ ∧ π.OneWhittaker L Λ :=
  have ⟨_, a, Λ, b⟩ := exists_fits H h; ⟨Λ, (whittaker b).1, (whittaker b).2, ((s_regular L n _ (regular (coherent_derived (s_cusp H).1) a)).2 π Λ b).2.1⟩
theorem pure_induced {m'} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {I : Adm v n} {ℓ} (hI : I.IsInduced h τ τ' ℓ) (a : τ.Pure L 0) (b : τ'.Pure L 0) : I.Pure L 0 := by
  rintro k c ⟨hk, e, x, hx⟩
  obtain ⟨i, j, c₁, c₂, rfl, rfl, d, f, -⟩ := s_geometric L n m m' h I τ τ' ℓ k c e x hI hk hx
  have o : order v (c₁ * c₂) = order v c₁ + order v c₂ := by
    rw [order, norm_mul, Real.logb_mul (norm_ne_zero_iff.2 (left_ne_zero_of_mul hx.1)) (norm_ne_zero_iff.2 (right_ne_zero_of_mul hx.1)), neg_add]; rfl
  have := d.1
  have := f.1
  exact ⟨by linarith [(a i _ d).1, (b j _ f).1], fun _ => by linarith [(a i _ d).2 (by omega), (b j _ f).2 (by omega)]⟩
end Lim

theorem s_tempered [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_tempered t L R := by
  refine ⟨⟨fun π => if h : π.Tempered then (Lim.exists_fits H h).choose.φ else 0, fun n π h => ⟨_, (Lim.exists_fits H h).choose_spec.1, (Lim.exists_fits H h).choose_spec.2, dite_eq_left h⟩⟩,
    fun n m m' h τ τ' a b => ?_⟩
  obtain ⟨⟨I, ℓ, hI⟩, api⟩ := s_induced L n m m' h τ τ'
  replace api := api I ℓ hI
  have pure := Lim.pure_induced hI (((s_decay L).tempered _ _).1 a) (((s_decay L).tempered _ _).1 b)
  obtain ⟨Λ, -, -, c⟩ := Lim.generic H a
  obtain ⟨Λ', -, -, c'⟩ := Lim.generic H b
  obtain ⟨y, hy⟩ := have := (isIrreducible_iff.1 τ.irr).1; exists_ne (0 : τ.V)
  obtain ⟨y', hy'⟩ := have := (isIrreducible_iff.1 τ'.irr).1; exists_ne (0 : τ'.V)
  obtain ⟨x, hx⟩ := api.value.2 (y ⊗ₜ y')
  have ne : ℓ x ≠ 0 := hx ▸ tmul_ne_zero hy hy'
  have pos : 0 < n := h ▸ Nat.add_pos_left τ.pos _
  have irr := s_irreducible L n I pos ⟨x, 0, fun e => ne (by simp [e])⟩ (fun l d f => (rodier_induced_whittaker L n m m' h I τ τ' ℓ Λ Λ' l hI c c' d f).1) fun σ d =>
    (Lim.generic H (((s_decay L).tempered _ _).2 fun k z f => pure k z ((s_exponents L).subquotient n _ _ k z d f))).imp fun _ g => ⟨g.1, g.2.1⟩
  refine ⟨⟨⟨I, pos, irr⟩, ℓ, fun e => ne (by simp [e]), api.value.1⟩, fun π ⟨ℓ', d, e⟩ => ?_⟩
  obtain ⟨f, hf⟩ := api.frobenius _ ℓ' e
  have := π.irr
  have bij := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right fun z => d (LinearMap.ext fun x => by simp [← hf, z])
  refine ⟨((s_decay L).tempered _ _).2 fun k z g => pure k z (g.of_injective f.toLinearMap (f.isIntertwining _ _) bij.1), ℓ', ?_⟩
  simpa only [Adm.IsInduced, ← hf, f.isIntertwining, Function.comp_def] using hI.comp (Set.bijOn_univ.2 bij)

end GeneralLinearForms.LocalBijection
