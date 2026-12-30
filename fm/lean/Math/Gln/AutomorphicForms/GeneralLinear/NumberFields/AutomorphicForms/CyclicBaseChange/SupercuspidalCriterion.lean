import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Criterion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.TrivialCentralCharacter

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open GeneralLinearForms.Descent (degs allFieldsUnramifiedCharacterRules_holds was unr fl)
open Module (finrank)
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Steinberg
variable {k : Type} [Field k] [NumberField k]

open JacquetLanglandsSteinberg in
theorem testSys [AdeleTopologyProperties k] {n m : ℕ} (D : Data k n) {α τ} (h : U.TestOf D m α) (hτ : IsCuspidalSystemOfRank D.S m τ) (ae : τ =ᶠ[cofinite] sysOf α) : TestSys D.S D.u₀ m τ := by
  obtain ⟨_, φ, hc, h0, q1, un⟩ := h
  have hn := hτ.pos
  let f : Form k := ⟨m, hn, φ, Arcs.LocalZetaIntegralTheory.cusp_of hc h0⟩
  have par : Par f D.S (FunctorialLifts₂.sat f) := fun v hv => by
    obtain ⟨β, -, s⟩ := archimedean_converse_aux_one k v f
    exact FunctorialLifts₂.HasSatakeParameterAt.sat ⟨β, s φ (Arcs.LocalZetaIntegralTheory.cl_of hn hc _ hc h0) (un v hv)⟩
  have E := (s_lr k (unr k)).congr τ (FunctorialLifts₂.sat f) ((ae.and (Arcs.LocalZetaIntegralTheory.sat_ae hc)).mono fun v h => h.1.trans (FunctorialLifts₂.sat_eq (g := f) h.2).symm)
  obtain ⟨η, hη, e, -⟩ := (adelic_analysis_character_statement k).1 f
  obtain ⟨t, ht⟩ := (adelic_analysis_character_statement k).2 η hη
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have l := adelic_analysis_logarithm_statement k
  have hn' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : (((t / m : ℝ) : ℂ) * I).re = 0 := by rw [re_ofReal_mul, I_re, mul_zero]
  refine ⟨(Finset.mem_sdiff.1 D.sets.2.1).1, hτ, _, _, t / m, ⟨Arcs.s_class.twist m α _ φ hs hc,
    Function.ne_iff.2 ⟨g₀, mul_ne_zero (Grand.Jacquet.power_ne_zero _ _) hg⟩, fun z g => ?_, D.δ, D.ϖ, D.typ.1, D.typ.2, fun c x g hx => ?_⟩, fun v hv => ?_⟩
  · have a : η (z * zr k (-ln z)) = 1 :=
      mul_left_eq_self₀.1 ((e _ g₀).symm.trans (q1.1.1 _ g₀ (by rw [l.mul, (l.zr _).1, add_neg_cancel]))) |>.resolve_right hg
    rw [map_mul, ht] at a
    rw [power_eq_exp_logNormDet, power_eq_exp_logNormDet, Proofs₂.GodementJacquetDualZetaIntegral.logNormDet_scalar_mul l, show φ (blockScalarDiagonal m z * g) = _ from e z g, ofReal_add, mul_add, exp_add,
      show ((t / m : ℝ) : ℂ) * I * ((m * ln z : ℝ) : ℂ) = -(t * (-ln z : ℝ)) * I by push_cast; field_simp]
    linear_combination (cexp (((t / m : ℝ) : ℂ) * I * lnd g) * φ g) * a
  · simp only [power_unit _ _ ((s_converseTheoremPreliminaries_St_ty1 k m _ D.δ).2.2 c x hx).1, q1.1.2.1 c x g hx, mul_left_comm]
  · rw [← hτ.lr v hv, E, IsCuspidalSystemOfRank.lr ⟨f, rfl, par⟩ v hv]
    convert (s_ClassicalMaassForms_St_Etw k m (t / m) φ).2.2.2.2.2.2 v _ (par v hv) using 2 with g
    exacts [by rw [power_eq_exp_logNormDet, ClassicalMaassForms.tw, mul_comm, mul_right_comm], rfl]

variable (k) in
theorem split_primes : ∃ᶠ ℓ : ℕ in atTop, ℓ.Prime ∧ ∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → q v = ℓ := by
  obtain ⟨L, _, _, _, ⟨j⟩, -⟩ := fieldFamilies_clo_holds k k
  let := j.toAlgebra
  have g := separating_hecke_characters_galois_statement ℚ L
  have i : Function.Injective fun v : Pl ℚ => Ideal.absNorm v.asIdeal := Function.LeftInverse.injective Descent.inv_norm
  rw [← Nat.cofinite_eq_atTop]
  intro h
  obtain ⟨w, p, hw⟩ := ((degs L).inf.and_eventually ((degs L).up _ (i.tendsto_cofinite.eventually h))).exists
  have pr := deg_prime (w.under (𝓞 ℚ))
  refine hw ⟨pr.1, fun v hv => ?_⟩
  obtain ⟨w', rfl⟩ := (numberFieldPlaces_aux_holds k L).2.1 v
  have e := ((degs k).mem ⟨_, pr.1⟩ _ ((pr.2 _).2 dvd_rfl) _).1 hv
  obtain ⟨σ, rfl⟩ := g.trans w w' (e.symm.trans (under_under w'))
  rw [((numberFieldPlaces_aux_holds ℚ k).2.2 _).2, e, Nat.eq_one_of_mul_eq_one_right ((deg_tower (K := k) _).symm.trans ((g.under σ w).2.1.trans p)), pow_one, q]

theorem s_crit : CritAt := by
  intro k k' _ _ _ _ n e a π' π S₀ S₀' u₀ e1 ha hπ hπ' H
  have := s_Ra_adelesLocallyCompact k
  have := (numberFieldPlaces_residueCard_holds k).2.1
  obtain ⟨m, hm, cr⟩ := s_criterion k k' n e e1
  obtain ⟨M, P₀, H⟩ := H m hm
  obtain ⟨ℓ, ⟨p, dg⟩, big, far, pl⟩ := ((split_primes k).and_eventually ((eventually_ge_atTop 256).and
    ((eventually_gt_atTop (Ideal.absNorm u₀.asIdeal)).and (s_places k)))).exists
  obtain ⟨T, S₁, -, -, -, -, hT, c, un, sub, -, -, -, un₀, -⟩ := pl p
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (insert u₀ T)
  rw [Finset.mem_insert, not_or] at hu
  obtain ⟨δ, ϖ, typ⟩ := Proofs₂.AuxiliaryChoice.exists_level_and_uniformizer adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds adelic_analysis_aux_one u₀
  obtain ⟨S₂, g⟩ := s_growth k
  obtain ⟨S₂', g'⟩ := s_growth k'
  let P := P₀ ∪ (({u₀, u} ∪ S₀ ∪ S₁ ∪ S₂ ∪ (eventually_cofinite.1 ha).toFinset).image (·.under (𝓞 ℚ)) ∪ (S₀' ∪ S₂').image (·.under (𝓞 ℚ)))
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ k).1 P
  obtain ⟨S', o'⟩ := (numberFieldPlaces_aux_holds ℚ k').1 P
  have s : _ ⊆ S := fun v hv => (o v).2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))
  have s' : _ ⊆ S' := fun v hv => (o' v).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
  simp only [Finset.union_subset_iff] at s s'
  obtain ⟨⟨⟨⟨su, s0⟩, hS⟩, s2⟩, s3⟩ := s
  replace ha : ∀ v ∉ S, (a v).card = n * e ∧ ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => by_contra fun h => hv (s3 (by simpa using h))
  have ex : ∀ v, ∃ f : ℕ → ℂ, (∀ i, ‖f i‖ = if v ∈ S then 0 else 1) ∧ (v ∉ S → ((Multiset.range (n * e)).map f).map conj = a v) := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, by simp [hv], fun h => (h hv).elim⟩
    obtain ⟨l, hl⟩ := Quotient.exists_rep (a v)
    obtain ⟨h1, h2⟩ := ha v hv
    rw [← hl] at h1 h2 ⊢
    refine ⟨fun i => conj (l.getD i 1), fun i => ?_, fun _ => ?_⟩
    · by_cases h : i < l.length
      · simpa [hv, h] using h2 _ (List.getElem_mem h)
      · simp [hv, h]
    · rw [← h1, Multiset.map_map]
      exact congrArg Multiset.ofList (List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h])
  choose f nrm eq using ex
  let D : Data k (n * e) := ⟨S, T, u₀, u, δ, ϖ, ℓ, fun i v => f v i, ⟨big, c, hT, fun v hv => ⟨dg v ((hT v).1 hv), un v hv⟩⟩,
    ⟨sub.trans hS, Finset.mem_sdiff.2 ⟨su (by simp), fun x => far.not_ge (Places.le_norm p ((hT _).1 x))⟩, Finset.mem_sdiff.2 ⟨su (by simp), hu.2⟩, hu.1,
      un₀.1, fun D hD v hv => un₀.2 D hD v fun c => hv (hS c)⟩, typ, fun i v => nrm v i⟩
  obtain ⟨c, G⟩ := g S s2
  obtain ⟨c', G'⟩ := g' S' s'.2
  refine (weaklyAutomorphic_conj (cr D S' c c' π π' M G G' (hπ.mono s'.1) (hπ'.mono s0) fun α τ hα hτ ae => ?_)).congr ((ev_notMem S).mono eq)
  obtain ⟨Y, hY, E⟩ := H P Finset.subset_union_left S S' o o' τ (testSys D hα hτ ae)
  have fa : Flat S (n * e) a := fun v hv => ⟨(ha v hv).1.le, (ha v hv).2⟩
  refine ⟨Y, hY, fun Λ => (NoTransfers.s_euler _ P S' _ _ o' hY.flat Λ).trans ((euler_congr (fun p hp => (E p hp).1) Λ).trans
    (NoTransfers.s_euler _ P S _ _ o ((hπ'.mono s0).flat.tn hτ.flat) Λ).symm), fun Λ => (NoTransfers.s_euler _ P S' _ _ o' ((hπ.mono s'.1).flat.tn hY.flat) Λ).trans
    ((euler_congr (fun p hp => (E p hp).2) Λ).trans ((NoTransfers.s_euler _ P S _ _ o (fa.tn hτ.flat) Λ).symm.trans (euler_congr (fun v hv => ?_) Λ)))⟩
  exact congrArg (ten · (τ v)) (eq v hv).symm

end GeneralLinearForms.Cyclic
