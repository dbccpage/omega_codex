import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.WeilCharactersFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.IdeleClassGroups

open NumberField Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection.ArtinMapIndependence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.Deligne GeneralLinearForms.Deligne.LocalArtinMap₄ GeneralLinearForms.WeilForms GeneralLinearForms.WeilForms.Ideles
open GeneralLinearForms.SpinorDefinitions (kv)
open GaussianFoundations.Ideles (Adele Idele diag ev atFin fin pos pnorm)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ adeleMap_both₂ both_self ext_both adeleMap_algebraMap₆ continuous_adeleMap₄ exists_class below ev_adeleMap_eq_one_iff arch_adeleMap_eq_one)
open Module (finrank)
variable {K E M : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field M] [NumberField M]

theorem pos_inc (f : K →+* E) (c : IC K) : pos (inc f c) = finrank ℚ E / finrank ℚ K * pos c := by
  obtain ⟨B, hB⟩ := (GaussianFoundations.Ideles.isCompact_ker (K := K)).exists_bound_of_continuousOn (GaussianFoundations.Ideles.continuous_pos.comp (inc f).continuous).continuousOn
  have z (c : IC K) (h : pos c = 0) : pos (inc f c) = 0 := by_contra fun ne => by
    obtain ⟨j, hj⟩ := exists_nat_gt (B / |pos (inc f c)|)
    refine ((div_lt_iff₀ (abs_pos.2 ne)).1 hj).not_ge ?_
    simpa [GaussianFoundations.Ideles.pos_pow] using hB (c ^ j) (by simp [GaussianFoundations.Ideles.pos_pow, h])
  have := z (c / GaussianFoundations.Ideles.real K (pos c)) (by rw [GaussianFoundations.Ideles.pos_div, GaussianFoundations.Ideles.pos_real, sub_self])
  rwa [map_div, GaussianFoundations.Ideles.pos_div, show inc f _ = _ from (exists_class f).choose_spec.2.1 _, GaussianFoundations.Ideles.pos_real, sub_eq_zero] at this
theorem ev_iff (f : K →+* E) {w : Pl E} {x y : Adele K} : ev w (adeleMap₃ f x) = ev w (adeleMap₃ f y) ↔ ev (below f w) x = ev (below f w) y := SteinbergRankThree.primeUnder_eq_below f ▸ SteinbergRankThree.ev_adeleMap_eq_iff f

variable [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M] [IsGalois K M]
variable (M) in
def IsNorm (n : Idele E →* Idele K) : Prop := ∀ x, adeleMap₃ (algebraMap K M) (n x).val = ∏ σ : E →ₐ[K] M, adeleMap₃ (σ : E →+* M) x.val
omit [IsGalois K M] in
theorem exists_inverse : ∃ Ψ : Adele M → Adele K, Continuous Ψ ∧ Function.LeftInverse Ψ (adeleMap₃ (algebraMap K M)) := by
  obtain ⟨l, h⟩ := (Algebra.linearMap K M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K M).injective)
  obtain ⟨Ψ, c, e⟩ := SteinbergRankThree.exists_adeleLinear (l.restrictScalars ℚ)
  exact ⟨Ψ, c, ext_both (f := fun x => Ψ (adeleMap₃ _ x)) (g := id) (fun a b => by simp [adeleMap_both₂, e, show ∀ a, l (algebraMap K M a) = a from LinearMap.congr_fun h]) (c.comp (continuous_adeleMap₄ _)) continuous_id⟩
variable (K E M) in
omit [Algebra E M] [IsScalarTower K E M] in
theorem exists_norm : ∃ n : Idele E →* Idele K, IsNorm M n ∧ Continuous n ∧ ∀ a, ∃ b, n (diag a) = diag b := by
  obtain ⟨Ψ, c, l⟩ := exists_inverse (K := K) (M := M)
  obtain ⟨Φ, -, r, f⟩ := exists_mean (K := K) (N := M)
  let P (x : Adele E) := ∏ σ : E →ₐ[K] M, adeleMap₃ (σ : E →+* M) x
  have e x : adeleMap₃ (algebraMap K M) (Φ (P x)) = P x := f ‹_› _ fun τ => by
    rw [map_prod]
    exact Fintype.prod_equiv (AlgEquiv.arrowCongr .refl τ) _ _ fun σ => (SteinbergRankThree.adeleMap_comp₂ _ _ _).symm
  let n : Adele E →* Adele K := ⟨⟨fun x => Φ (P x), l.injective (by rw [e]; simp [P])⟩, fun x y => l.injective (by rw [e]; simp only [e, P, map_mul, Finset.prod_mul_distrib])⟩
  refine ⟨Units.map n, fun x => e _, Continuous.units_map _ ((c.comp (continuous_finsetProd _ fun σ _ => continuous_adeleMap₄ _)).congr fun x => (congrArg Ψ (e x)).symm.trans (l _)), fun a => ?_⟩
  obtain ⟨b, hb⟩ := r (∏ σ : E →ₐ[K] M, σ a)
  replace hb : (Units.map n (diag a)).val = algebraMap K _ b := by
    rw [← hb, map_prod]
    exact congrArg Φ (Finset.prod_congr rfl fun σ _ => adeleMap_algebraMap₆ _ _)
  have := (AdeleRing.algebraMap_injective (𝓞 K) K).nontrivial
  exact ⟨.mk0 b fun z => Units.ne_zero _ (hb.trans (by rw [z, map_zero])), Units.ext hb⟩
variable {n : Idele E →* Idele K} (h : IsNorm M n)
include h
theorem pos_norm (x : Idele E) : pos (n x : IC K) = pos (x : IC E) := by
  have e : inc (algebraMap K M) (n x) = ∏ σ : E →ₐ[K] M, inc (σ : E →+* M) x := by
    simp only [inc_mk, ← QuotientGroup.mk_prod]
    exact congrArg _ (Units.ext (by simp only [Units.coe_prod, im_val, h x]))
  have s (T : Finset (E →ₐ[K] M)) (c : _ → IC M) : pos (∏ σ ∈ T, c σ) = ∑ σ ∈ T, pos (c σ) := T.induction_on (by simp [GaussianFoundations.Ideles.pos_one]) fun a T k i => by simp [k, i, GaussianFoundations.Ideles.pos_mul]
  have := congrArg pos e
  simp only [s, pos_inc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Module.finrank_mul_finrank ℚ K E, Nat.cast_mul] at this
  rw [AlgHom.card_of_splits K E M fun x => by simpa [minpoly.algebraMap_eq (algebraMap E M).injective] using IsGalois.splits K (algebraMap E M x)] at this
  have a : (finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have b : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have c : (finrank ℚ M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  field_simp at this
  exact this
theorem norm_atFin (w : Pl E) (y : (kv w)ˣ) : ∃ z, n (atFin w y) = atFin (below (algebraMap K E) w) z ∧ ‖z.val‖ = ‖y.val‖ := by
  obtain ⟨Ψ, -, l⟩ := exists_inverse (K := K) (M := M)
  have e : n (atFin w y) = atFin (below (algebraMap K E) w) (fin _ (n (atFin w y))) := Units.ext (l.injective (GaussianFoundations.Ideles.Adele.ext (by
    simp only [h _, map_prod, arch_adeleMap_eq_one _ (SteinbergRankThree.arch_atFin _), Finset.prod_const_one]) fun Q => by
    by_cases c : below (algebraMap K M) Q = below (algebraMap K E) w
    · rw [ev_iff, c, SteinbergRankThree.ev_atFin, GaussianFoundations.Ideles.fin_eq_ev]
    rw [(ev_adeleMap_eq_one_iff _).2 (SteinbergRankThree.ev_atFin_ne c _), h, map_prod]
    refine Finset.prod_eq_one fun σ _ => (ev_adeleMap_eq_one_iff _).2 (SteinbergRankThree.ev_atFin_ne (fun d => c ?_) _)
    rw [← d, ← σ.comp_algebraMap]; rfl))
  refine ⟨_, e, Real.log_injOn_pos (norm_pos_iff.2 (Units.ne_zero _)) (norm_pos_iff.2 y.ne_zero) (neg_injective ?_)⟩
  rw [← SteinbergRankThree.pos_atFin, ← e, pos_norm h, SteinbergRankThree.pos_atFin]
theorem system_norm {χ : IC K →ₜ* Circle} {χ' : IC E →ₜ* Circle} (e : ∀ x : Idele E, χ' x = χ (n x)) : system (Hecke.eta χ') =ᶠ[cofinite] res E (system (Hecke.eta χ)) := by
  filter_upwards [Hecke.unram_ae χ', Proofs₂.AdelicExtensionEmbedding.under_tendsto.eventually (Hecke.unram_ae χ)] with w a b
  obtain ⟨z, c, d⟩ := norm_atFin h w (unif w)
  obtain ⟨u, f, g⟩ := SteinbergRankThree.exists_atFin_eq_pow (a := z) (n := w.asIdeal.inertiaDeg (𝓞 K)) (by
    rw [d, ← zpow_one (unif w), norm_unif, zpow_neg_one, inv_pow, ← Nat.cast_pow]
    exact congrArg (fun k : ℕ => (k : ℝ)⁻¹) (Ideal.absNorm_pow_inertiaDeg (w.asIdeal.under (𝓞 K)) w.asIdeal).symm)
  rw [res, system_eq a, system_eq b, heckeCharacterSystem, heckeCharacterSystem, ch, ch, ← loc_unif, loc_apply, e, c, g, QuotientGroup.mk_mul, map_mul, show χ (atFin (below (algebraMap K E) w) u) = 1 from b u f, mul_one, QuotientGroup.mk_pow, map_pow]
  rfl

end GeneralLinearForms.LocalBijection.ArtinMapIndependence
