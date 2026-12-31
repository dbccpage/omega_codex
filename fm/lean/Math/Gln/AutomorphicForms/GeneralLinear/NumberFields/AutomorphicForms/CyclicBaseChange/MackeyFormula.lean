import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.QuadraticCharacterFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers
open GeneralLinearForms.Descent (auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was unr fl)
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)
open GeneralLinearForms.WhittakerExponentBound (ind)
open GeneralLinearForms.Hk (gal)
open Module (finrank)

namespace Mackey
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
variable {T : Pl k → Finset (Pl K)} (hT : ∀ v w, w ∈ T v ↔ w.under (𝓞 k) = v)

theorem pn {w : Pl K} (h : HasResidueDegreeOne ℚ w) : HasResidueDegreeOne k w := by
  have e : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 k)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    have := ((numberFieldPlaces_aux_holds k K).2.2 w).2
    simp only [q] at this; exact_mod_cast this
  exact (e ▸ ((degs K).deg w).2.2 h).eq_one_of_pow

include hT in
theorem mean_sum_degree_one_fibre {φ : Pl K → ℂ} (h : Bd φ) {c : ℂ} (m : HasDirichletMean₂ φ c) : HasDirichletMean₂ (fun v => ∑ w ∈ T v, if HasResidueDegreeOne k w then φ w else 0) c := by
  have b := bounded_ite_zero (φ := -φ) (h.imp fun C hC v => by simpa using hC v) fun v => ¬ HasResidueDegreeOne k v
  have m' := hasDirichletMean_add h b m ((degs K).small _ b (.of_forall fun v hv => by simp [pn hv]))
  rw [add_zero, show φ + _ = fun w => if HasResidueDegreeOne k w then φ w else 0 from funext fun w => by by_cases hv : HasResidueDegreeOne k w <;> simp [hv]] at m'
  refine m'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [mean_eq_tsum_dirichletMeanWeight, mean_eq_tsum_dirichletMeanWeight, ← ((summable_mul_dirichletMeanWeight (bounded_ite_zero h (HasResidueDegreeOne k)) hσ).hasSum.tsum_fiberwise fun w : Pl K => w.under (𝓞 k)).tsum_eq]
  congr 2
  funext v
  have e : (fun w : Pl K => w.under (𝓞 k)) ⁻¹' {v} = (T v : Set (Pl K)) := by ext w; simp [hT]
  rw [e, Finset.tsum_subtype' (T v) fun w => (if HasResidueDegreeOne k w then φ w else 0) * (dirichletMeanWeight σ w : ℝ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs with h1
  · have := ((numberFieldPlaces_aux_holds k K).2.2 w).2
    rw [show w.asIdeal.inertiaDeg (𝓞 k) = 1 from h1, pow_one, (hT v w).1 hw] at this
    simp only [dirichletMeanWeight, this]
  · simp

include hT in
theorem ind_eq (α : Sys K) (v : Pl k) : ind K α v = ∑ w ∈ T v, (α w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) := by
  have e : {w : Pl K | w.under (𝓞 k) = v} = (T v : Set (Pl K)) := by ext w; simp [hT]
  rw [ind, e, finsum_mem_coe_finset]

include hT in
theorem tr_ind (α : Sys K) (v : Pl k) : tr (ind K α) v = ∑ w ∈ T v, if HasResidueDegreeOne k w then tr α w else 0 := by
  rw [tr, ind_eq hT, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have r : ∀ z : ℂ, (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)) z).sum = if HasResidueDegreeOne k w then z else 0 := fun z => by
    have := eisenstein_sums_aux_two _ 1 z ((numberFieldPlaces_aux_holds k K).2.2 w).1 one_pos
    simp only [pow_one, Multiset.map_id', Nat.dvd_one] at this
    rw [this]
    by_cases hv : HasResidueDegreeOne k w
    · have e : w.asIdeal.inertiaDeg (𝓞 k) = 1 := hv
      simp [hv, e]
    · rw [ite_eq_right hv]; exact ite_eq_right hv
  rw [Multiset.sum_bind]
  simp only [r]
  split_ifs <;> simp [tr]

theorem prod_test {S : Finset (Pl K)} {u m τ} (h : TestSys S u m τ) : ∃ y : ℝ, ∀ w ∉ S, (τ w).prod * qs w (y * I) ^ m = 1 := by
  have := s_Ra_adelesLocallyCompact K
  obtain ⟨-, r, α, φ, y, ⟨c, e, z, -⟩, s⟩ := h
  obtain ⟨η, -, hη, hv⟩ := (adelic_analysis_character_statement K).1 ⟨m, r.pos, φ, Arcs.LocalZetaIntegralTheory.cusp_of c e⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 e
  refine ⟨y, fun w hw => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.WhittakerRayIdentity.exUnif w
  have := (hv w _ (s w hw)).1 ϖ 1 hϖ
  rw [(mul_eq_right₀ hg).1 ((hη _ g).symm.trans (z _ g))] at this
  simpa [Multiset.prod_map_mul, (r.card w hw).1] using this.symm

variable [IsGalois k K]
theorem gal_ev (σ : Gal(K/k)) (S : Finset (Pl K)) : ∀ᶠ w in cofinite, gal σ w ∉ S :=
  have G := separating_hecke_characters_galois_statement k K
  (Function.LeftInverse.injective (g := gal σ⁻¹) fun v => by rw [← G.mul, inv_mul_cancel, G.one]).tendsto_cofinite.eventually (ev_notMem S)

theorem norm_ind {S : Finset (Pl K)} {c : Sys K} (h : IsUnimodularCuspidalOff S c) (wa : IsWeaklyAutomorphic (ind K c : Sys k)) (ne : ∀ σ : Gal(K/k), c =ᶠ[cofinite] (fun w => c (gal σ w)) → σ = 1) :
    HasMeanInnerProduct (tr (ind K c : Sys k)) (tr (ind K c)) 1 := by
  have G := separating_hecke_characters_galois_statement k K
  choose T hT _ using s_GodementJacquet_St_fib k K
  obtain ⟨C, hC⟩ := (auxiliary_assembly_step_holds K).tm c ((was K).tm c h.wa)
  have b : ∀ σ : Gal(K/k), Bd fun w => tr c w * conj (tr c (gal σ w)) := fun σ => Pair.bounded_mul_conj ⟨C, hC⟩ ⟨C, fun w => hC _⟩
  have m : ∀ σ : Gal(K/k), HasDirichletMean₂ (fun w => tr c w * conj (tr c (gal σ w))) (if σ = 1 then 1 else 0) := fun σ => by
    obtain ⟨U, hU⟩ : ∃ U : Finset (Pl K), ∀ w ∉ U, w ∉ S ∧ gal σ w ∉ S :=
      ⟨(eventually_cofinite.1 ((ev_notMem S).and (gal_ev σ S))).toFinset, fun w hw => by simpa using hw⟩
    have := (s_TraceMeans_St_mean K U).2 c _ (h.1.imp fun f hf w hw => hf w (hU w hw).1) (every_place_aux_one k K σ S U c (fun w hw => (hU w hw).2) h.1)
      fun w hw z hz => (Multiset.mem_add.1 hz).elim (h.2 _ (hU w hw).1 z) (h.2 _ (hU w hw).2 z)
    refine (auxiliary_assembly_step_holds K).off U _ _ (b σ) ?_
    rwa [← if_congr (⟨fun e => ne σ ((ev_notMem U).mono e), fun e w _ => by simp only [e, G.one]⟩ : EqOff U c (fun w => c (gal σ w)) ↔ σ = 1) rfl rfl]
  have := mean_sum_degree_one_fibre hT (Pair.bd_sum _ _ fun σ _ => b σ) ((auxiliary_assembly_step_holds K).sum _ Finset.univ _ _ fun σ _ => ⟨b σ, m σ⟩)
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at this
  obtain ⟨U, hU⟩ := number_field_places_unramified_statement k K
  have bd := (auxiliary_assembly_step_holds k).tm _ ((was k).tm _ wa)
  refine (fun e => (auxiliary_assembly_step_holds k).ae _ _ _ (bounded_congr_cofinite (Pair.bounded_mul_conj bd bd) e) e.symm this) ((ev_notMem U).mono fun v hv => ?_)
  refine (congrArg (· * _) (tr_ind hT c v)).trans ((Finset.sum_mul ..).trans (Finset.sum_congr rfl fun w hw => ?_))
  obtain rfl := (hT v w).1 hw
  split_ifs with h1
  · rw [Finset.sum_apply, ← Finset.mul_sum, ← map_sum]
    congr 2
    refine (Finset.sum_bij (fun σ _ => gal σ w) (fun σ _ => (hT _ _).2 (G.under σ w).1) (fun _ _ _ _ e => (G.split w (G.frob w (hU w hv)).1).1 h1 e)
      (fun x hx => ?_) fun σ _ => (ite_eq_left ((G.under σ w).2.1.trans h1)).symm).symm
    simpa using G.trans w x ((hT _ _).1 hx).symm
  · exact zero_mul _

end Mackey

open Mackey in
theorem s_mackey (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (_ : (finrank k K).Prime) : St_mackey k K := by
  rintro ⟨-, -, sp, -⟩ wi
  have G := separating_hecke_characters_galois_statement k K
  obtain ⟨v₀, h₀⟩ := sp.exists
  obtain ⟨w₀, rfl⟩ := (numberFieldPlaces_aux_holds k K).2.1 v₀
  obtain ⟨μ, hμ, ho⟩ := Proofs₂.HeckeCharacterExistence.main separating_hecke_characters_avoidance separating_hecke_characters_aux_one exists_form_of_unramified_character k K w₀
  have cμ : Chr μ := by simpa only [G.one] using! hμ 1
  obtain ⟨P₀, hP, -⟩ := number_field_places_third_quadratic_statement ℚ (discr K : 𝓞 ℚ) (Int.cast_ne_zero.2 (discr_ne_zero K))
  refine ⟨μ, P₀, cμ, fun P s S S' o o' u m τ h => ?_⟩
  obtain ⟨y, hy⟩ := prod_test h
  have r := h.2.1
  have cu := ((was K).tw S' τ μ cμ).2 r.cuspCondition₂
  obtain ⟨f, hf⟩ := cu.1
  obtain ⟨Y, hY⟩ := wi f S' _ hf
  have wa := LocalInverseRoots.wa (unr k) (γ := ind K (tw τ μ)) ⟨(s_ExactTransfers_St_c1F k K f Y ⟨_, (ev_notMem S').mono hf, hY⟩).1, hY⟩
  obtain ⟨U, ⟨g, hg⟩, -⟩ := exists_cuspidal_of_norm_one wa (norm_ind cu wa fun σ e => (G.split w₀ (h₀ w₀ rfl).1).1 (h₀ w₀ rfl).2 (by_contra fun n => ho σ 1 n (by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, r.pos, ?_⟩
    rw [div_eq_mul_inv, G.one]
    refine (allFieldsUnramifiedCharacterRules_holds K).ae _ ((allFieldsUnramifiedCharacterRules_holds K).pow _ m ((allFieldsUnramifiedCharacterRules_holds K).mul _ _ (hμ σ) ((allFieldsUnramifiedCharacterRules_holds K).inv _ cμ))) (((ev_notMem S').and ((gal_ev σ S').and e)).mono fun w ⟨a, b, e⟩ => ?_) w₀
    have q1 : qs (gal σ w) (y * I) = qs w (y * I) := by
      rw [qs, qs, ((numberFieldPlaces_aux_holds k K).2.2 w).2, ((numberFieldPlaces_aux_holds k K).2.2 _).2, (G.under σ w).1, show Ideal.inertiaDeg _ _ = _ from (G.under σ w).2.1]
    replace e := congrArg (·.prod * qs w (y * I) ^ m) e
    simp only [tw, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', (r.card _ a).1, (r.card _ b).1] at e
    rw [mul_right_comm, hy w a, mul_right_comm, ← q1, hy _ b, one_mul, one_mul] at e
    have : μ w ≠ 0 := norm_ne_zero_iff.1 (by rw [(allFieldsUnramifiedCharacterRules_holds K).norm _ cμ]; exact one_ne_zero)
    simp [mul_pow, ← e, this])))
  choose T hT _ using s_GodementJacquet_St_fib k K
  have off : ∀ v ∉ S, lr (ind K (tw τ μ)) v = ind K (tw τ μ) v ∧ (ind K (tw τ μ) v).card = finrank k K * m ∧ ∀ z ∈ ind K (tw τ μ) v, ‖z‖ = 1 := fun v hv => by
    have n : ∀ w : Pl K, w.under (𝓞 k) = v → w ∉ S' := fun w hw c =>
      hv (hw ▸ (o _).2 (by rw [show (w.under (𝓞 k)).under (𝓞 ℚ) = w.under (𝓞 ℚ) from HeightOneSpectrum.ext (Ideal.under_under ..)]; exact (o' w).1 c))
    refine ⟨?_, ((s_InducedParameters_St_prj k K v _).2.2.2.2 m fun w hw => by simp [tw, (r.card w (n w hw)).1]).2.2 fun c => hv ((o v).2 (s ((hP _).2 ?_))), fun z hz => ?_⟩
    · rw [PlaceOfEmbedding₆.lr_ind wi hf]
      exact (s_InducedParameters_St_prj k K v _).2.2.2.1 _ fun w hw => IsCuspidalSystemOfRank.lr ⟨f, rfl, hf⟩ w (n w hw)
    · exact Ideal.mem_comap.2 (by rwa [map_intCast])
    · rw [ind_eq hT] at hz
      obtain ⟨w, hw, hz⟩ := Multiset.mem_sum.1 hz
      obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
      have f := ((numberFieldPlaces_aux_holds k K).2.2 w).1
      have := cu.2 w (n w ((hT v w).1 hw)) x hx
      rwa [← (Polynomial.mem_nthRoots f).1 hz, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) f.ne'] at this
  obtain ⟨v, -, v1, v2⟩ := ((degs k).inf.and_eventually ((ev_notMem U).and (ev_notMem S))).exists
  have gm : g.n = finrank k K * m := (hg v v1).1.symm.trans (off v v2).2.1
  obtain ⟨c, F, e⟩ := s_unr k S _ _ (Has.congr (has_one ((ev_notMem U).mono fun v h => ⟨_, hg v h⟩)) ((ev_notMem U).mono fun v h => FunctorialLifts₂.sat_eq (hg v h)))
    fun v hv => by rw [(off v hv).1]; simpa [RealIsobaricSum.rank, gm] using (off v hv).2
  exact gm ▸ (F 0).congr fun v hv => by rw [← (off v hv).1, e v hv]; simp

end GeneralLinearForms.Cyclic
