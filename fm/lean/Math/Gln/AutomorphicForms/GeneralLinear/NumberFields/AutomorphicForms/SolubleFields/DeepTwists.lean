import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DeepTwistRationalConstants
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

open Deep GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.DeepTwists GeneralLinearForms.Main.Top GeneralLinearForms.Pairs.Twists GeneralLinearForms.Proofs₂.DeepTwistGaussSums
open GeneralLinearForms.DeepCharacters (dc)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow (ps)

theorem s_deep [Footing] : St_deep := by
  intro _ M T j χ D ω hT j2 hχ
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨N₀, a, θ, dp, off, on, -⟩ := s_lift.2 ℚ M j T χ hT (by omega) hχ
  have h := dp.ch
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : (Ad ℚ)ˣ →* ℂ, ∀ η, IsChar η → (∀ p ∉ T, ‖ω p * dc χ p ^ D‖ = 1 ∧ IsUnramifiedWithValueAt η p (ω p * dc χ p ^ D)) → η = Ω := by
    by_cases c : ∃ η, IsChar η ∧ ∀ p ∉ T, IsUnramifiedWithValueAt η p (ω p * dc χ p ^ D)
    · obtain ⟨Ω, h1, h2⟩ := c
      exact ⟨Ω, fun η h3 h4 => Proofs₂.InnerProductTranslation.char_eq adelic_analysis_weak_approximation h3 h1 (T.eventually_cofinite_notMem.mono fun p hp => ⟨_, (h4 p hp).1, (h4 p hp).2, h2 p hp⟩)⟩
    · exact ⟨1, fun η h3 h4 => (c ⟨η, h3, fun p hp => (h4 p hp).2⟩).elim⟩
  let b : ∀ p : Pl ℚ, (p.adicCompletion ℚ)ˣ := fun p => Units.mk0 _ (idele_component_ne_zero_twist p a)
  refine ⟨∏ p ∈ T, (cu Ω p (b p))⁻¹ * ps p (b p) ^ D, Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero (inv_ne_zero ((Group.isUnit _).map Ω).ne_zero)
    (pow_ne_zero _ (norm_ne_zero_iff.1 (((adelic_analysis_additive_character ℚ).2.1 _).trans_ne one_ne_zero))), ?_⟩
  rintro Y γ μ N ε m ⟨hY, sat, lev⟩ rfl hω eq hm
  have eig := Local.LocalInverseRoots.eigen hY
  choose η hη using fun i => exists_centre (twistForm (Y.f i) h)
  choose! c hc ec using fun p hp => (Local.LocalInverseRoots.sat_iff hY.1).1 (sat p hp)
  have hc' (p) (hp : p ∉ T) (i) : Sat p (twistForm (Y.f i) h).φ ((c p i).map (· * dc χ p)) := (s_IwahoriForms_St_twF ℚ _ _ θ h).2 p _ _ (hc p hp i) (off p hp)
  let X : RealIsobaricSum ℚ := ⟨Y.r, fun i => twistForm (Y.f i) h, Y.x⟩
  have sat' (p) (hp : p ∉ T) : X.HasIsobaricSatakeParameters p (tw γ (dc χ) p) := (Local.LocalInverseRoots.sat_iff (Y := X) hY.1).2 ⟨_, hc' p hp, by
    rw [tw, ec p hp]; exact map_sum (Multiset.mapAddMonoidHom _) _ _⟩
  have hX : Has X (tw γ (dc χ)) := ⟨hY.1, T.eventually_cofinite_notMem.mono sat'⟩
  obtain rfl : ∏ i, η i = Ω := hΩ _ ⟨by rw [MonoidHom.coe_finsetProd]; exact (continuous_finsetProd _ fun i _ => (hη i).1.cont).congr fun z => (Finset.prod_apply ..).symm,
      fun z => by simp [(hη _).1.abs], fun x => by rw [MonoidHom.finsetProd_apply]; exact Finset.prod_eq_one fun i _ => (hη i).1.triv x⟩ fun p hp => by
    rw [show ω p * dc χ p ^ Y.rank = ∏ i, ((c p i).map (· * dc χ p)).prod by
      simp [← hω p hp, ec p hp, Multiset.prod_sum, Multiset.prod_map_mul, Finset.prod_mul_distrib, (hc p hp _).1, Finset.prod_pow_eq_pow_sum, RealIsobaricSum.rank]]
    refine ⟨by rw [norm_prod]; exact Finset.prod_eq_one fun i _ => (centre_at (hη i) (hc' p hp i)).2, fun t j ht => ?_⟩
    rw [MonoidHom.finsetProd_apply, ← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => (centre_at (hη i) (hc' p hp i)).1 t j ht
  have H (p) (hp : p ∈ T) (i : Fin Y.r) := by
    have M1 : ‖pv p N₀.val‖ < 1 := by
      rw [(on p hp).1, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa using (NumberField.FinitePlace.norm_lt_one_iff_mem ℚ p (M : 𝓞 ℚ)).2 ((hT.2 p).1 hp)) (by omega)
    exact Deep.member (b := b p) (eig i) ((lev i).2 p hp).choose_spec.1 (by rw [(on p hp).1, ← Nat.cast_pow]; exact ((lev i).2 p hp).choose_spec.2) h
      (fun x => determinantExpansion_val_aux (adelic_analysis_basis_statement ℚ) (adelicAnalysis_aux_three_holds ℚ 1) dp p x M1) M1 (norm_pv_mul_norm_pv_sq_eq_one dp p) (hη i)
  have un (p) (hp : p ∉ T) : EpsilonFactors₂.cond X p = 0 ∧ root X p = 1 := by
    simp [EpsilonFactors₂.cond, root, X, localDataRules_and_unramified_rat.2.1 _ p _ 0 (eigen_twistForm h (eig _)) (hc' p hp _) fun D hD v => by simp [dif_one hD]]
  obtain ⟨m', e, hN, hε⟩ := (productQ X _ hX).2.2 μ N ε eq
  obtain rfl : m' = m := Int.cast_injective (e.symm.trans hm)
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v => not_imp_comm.1 fun hv => by simp [un v hv]] at hN hε
  have zs (p : Pl ℚ) (j : Fin Y.r → ℤ) : q p ^ ∑ i, j i = ∏ i, q p ^ j i :=
    (Finset.univ : Finset (Fin Y.r)).induction_on (by simp) fun i t hi ih => by rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ (one_pos.trans (Loc.q1 p)).ne', ih]
  rw [Finset.prod_congr rfl (g := fun p => ‖(M : p.adicCompletion ℚ)‖⁻¹ ^ (2 * j * Y.rank)) fun p hp => by
    have := congrArg norm (on p hp).2
    rw [norm_mul, norm_pow, norm_neg, norm_one] at this
    rw [EpsilonFactors₂.cond, zs, Finset.prod_congr rfl fun i _ => (H p hp i).2.1, Finset.prod_pow_eq_pow_sum, pow_mul _ (2 * j), inv_pow, ← eq_inv_of_mul_eq_one_left this]; rfl,
    Finset.prod_pow, prod_norm hT, Rat.numberField_discr, Int.cast_one, abs_one, one_pow, one_mul] at hN
  rw [Finset.prod_congr rfl (g := fun p => (cu (∏ i, η i) p (b p))⁻¹ * ps p (b p) ^ Y.rank) fun p hp => by
    rw [root, Finset.prod_congr rfl fun i _ => (H p hp i).2.2, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib, cu, MonoidHom.finsetProd_apply]; rfl,
    show InfinitePlace.nrComplexPlaces ℚ = 0 by simp, Nat.cast_zero, mul_zero, sub_zero] at hε
  obtain ⟨Λ, fo, fe, eu⟩ := entire hX (fun i => (lev i).1) eq
  refine ⟨Λ, fo, ⟨2, fun s hs => ?_⟩, fun s => ?_⟩
  · have := (hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ T}) fun p x hp => x (by
      simp [ind.lr_sum hX, X, (H p hp _).1, eulerFactorPolynomial])).2 (eu s hs)
    exact this.tprod_eq.symm.trans <| tprod_congr fun p => by rw [Function.comp, ((api ℚ).sat _ _ hX).2 p _ (sat' p p.2)]
  · rw [fe s, ← hε, hN, ← Nat.cast_pow, ofReal_natCast, Nat.cast_pow, ← natCast_cpow_natCast_mul]
    push_cast; rfl

end GeneralLinearForms.OneLevel
