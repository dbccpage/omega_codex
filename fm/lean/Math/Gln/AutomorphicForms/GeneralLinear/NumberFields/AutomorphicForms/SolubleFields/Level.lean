import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedProductDeterminant
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.BoundedLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.TensorConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)

open Level GeneralLinearForms.Descent GeneralLinearForms.Main.Top GeneralLinearForms.Cuspidal.Mem in
theorem s_level [Footing] (Z : Scene) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] [IsTotallyComplex k] : St_level Z k := by
  rintro E r b ⟨hr, rep, hb, u, cb⟩
  have := s_Ra_adelesLocallyCompact ℚ
  have rg := (Z.rules.ring k).1
  have hc {γ} (h : Z.R k γ) : ∃ N, HasCond k γ N := let ⟨μ, N, ε, e⟩ := epsilonFactors_base_rat.2.2 _ (rg.ind _ h); ⟨N, μ, ε, e⟩
  obtain ⟨U, -, un⟩ := unS (k := ℚ) ∅
  have good := (factors (r := r) rg Z.factors hb cb {E.u}).and
    (ev_down (K := ℚ) (cb.and ((eventually_cofinite_ne E.u).and (Proofs₂.SelbergMembership_all.unr (k := ℚ) (K := k) places_over_level_properties))))
  obtain ⟨M₀, T₀, ex₀, sub⟩ := Proofs₂.LevelGammaFactors.exT numberFieldPlaces_residueCard_holds number_field_places_third_quadratic_statement ℚ (U ∪ (eventually_cofinite.1 good).toFinset)
  refine ⟨M₀, by have := ex₀.1; omega, ?_⟩
  rintro _ T ⟨c, rfl⟩ ex
  replace sub := sub.trans fun p hp => (ex.2 p).2 (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ ((ex₀.2 p).1 hp))
  have off (p) (hp : p ∉ T) := not_not.1 fun n => hp (sub (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 n)))
  obtain ⟨K, hK⟩ := test_bound E hr
  obtain ⟨N, hN⟩ := hc hb
  obtain ⟨j, j2, hj⟩ := level_bound (Proofs₂.GodementJacquetDeepTwist₂.exNe _ _ ex) ⟨un.1, fun D h p hp => un.2 D h p fun n => hp (sub (Finset.mem_union_left _ n))⟩
    ((r + 1) * r * finrank ℚ k) (N ^ (2 * r) * K ^ (2 * (r + 1)))
  refine ⟨j, j2, om (r + 1) r b, fun f τ e h => ?_⟩
  have rk : NoTransfers.IsCuspidalSystemOfRank {E.u} r τ := ⟨f, e, h.2.2⟩
  have hτ := rep _ τ rk
  have cτ := (ev_notMem _).mono fun v hv => (rk.card v hv).1
  refine ⟨?_, fun p hp => det (fun w hw => ⟨((off p hp).2 w hw).1, (rk.card w (by simpa using ((off p hp).2 w hw).2.1)).1⟩)
    (prod_one E (e ▸ hr) h p fun w hw => ((off p hp).2 w hw).2)⟩
  have hp := rg.tn _ _ hb hτ
  obtain ⟨Y, hY, rank, sat⟩ := full (rg.ind _ hp) fun p hp => (off p hp).1 τ rk hτ
  have mem (i) : NoTransfers.IsCuspidalSystemOfRank T (Y.f i).n (FunctorialLifts₂.sat (Y.f i)) := ⟨_, rfl, fun v hv => (members hY.1 (sat v hv)).1 i⟩
  have two (i) : 2 ≤ (Y.f i).n := by_contra fun n => no_char rg hb hτ u ((was k).cuspCondition₂ _ _ rk.cuspCondition₂).2 cb cτ
    ((by have := (Y.f i).pos; omega : (Y.f i).n = 1) ▸ mem i) (IsWeaklyAutomorphic.sum (Finset.univ.erase i) _ fun i _ => (mem i).cuspCondition₂.wa)
    (hY.2.mono fun v h => by rw [Finset.add_sum_erase _ (fun i => FunctorialLifts₂.sat (Y.f i)) (Finset.mem_univ i), Finset.sum_apply]; exact (members hY.1 h).2)
  obtain ⟨N', hN'⟩ := hc hτ
  obtain ⟨N'', μ, ε, eq⟩ := hc hp
  refine ⟨Y, hY, sat, fun i => ⟨two i, fun p hp => ?_⟩⟩
  rw [Nat.cast_pow]
  refine hj Y _ μ N'' ε hY rank sat two eq ((s_tensor Z k _ _ b τ N N' N'' hb hτ (cb.and cτ) hN hN' ⟨μ, ε, eq⟩).trans ?_) i p hp _
    (Proofs₂.MatrixZetaLocalNorms.nat_lt_one (adelic_analysis_basis_statement ℚ) p _ ((ex.2 p).1 hp))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN'.choose_spec.choose_spec.pos.le (hK f τ N' e h (rg.ind _ hτ) hN') _) (pow_nonneg hN.choose_spec.choose_spec.pos.le _)

end GeneralLinearForms.OneLevel
