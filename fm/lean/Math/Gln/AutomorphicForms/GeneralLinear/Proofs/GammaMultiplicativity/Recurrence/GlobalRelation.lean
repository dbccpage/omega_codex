import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem d_bd (hb : St_bas) (v : Pl k) (i : ℕ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (a b : Fin n) :
    ‖(dg (DiagonalPowerEntries n i ϖ 1)).val a b‖ ≤ ‖ϖ.val‖⁻¹ ∧ ‖(dg (DiagonalPowerEntries n i ϖ 1)).inv a b‖ ≤ ‖ϖ.val‖⁻¹ := by
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  have h3 : 1 ≤ ‖ϖ.val‖⁻¹ := (one_le_inv₀ w0).2 w1.le
  have h1 : (dg (DiagonalPowerEntries n i ϖ 1) : GL (Fin n) (v.adicCompletion k)).val = diagonal fun a => (DiagonalPowerEntries n i ϖ 1 a).val := rfl
  have h2 : (dg (DiagonalPowerEntries n i ϖ 1) : GL (Fin n) (v.adicCompletion k)).inv = diagonal fun a => ((DiagonalPowerEntries n i ϖ 1 a)⁻¹ : (v.adicCompletion k)ˣ).val := rfl
  rw [h1, h2, diagonal_apply, diagonal_apply]
  simp only [DiagonalPowerEntries]
  split_ifs
  · simp only [pow_one, Units.val_inv_eq_inv_val, norm_inv]; exact ⟨w1.le.trans h3, le_rfl⟩
  · simp [h3]
  · simp [w0.le]

theorem glob [TrivialFieldCondition k] [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hm : St_mat) (heM : ClassAdmissibility.St_eM) (had : WhittakerRays.LevelVectorsFiniteDimensional) (hlj : LocalZetaFunction.LevelIffLocalLevel) (v : Pl k)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (f : Form k) (φ : G k f.n → ℂ) (hCl : InCuspidalClass f φ) (i : ℕ) (F : GL (Fin f.n) (v.adicCompletion k) → ℂ)
    (rel : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0) :
    ∃ (t : v.adicCompletion k) (w : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ) (p : ℂ[X]), t ≠ 0 ∧ ‖t‖ < 1 ∧ p ≠ 0 ∧
      (∀ x ∈ w.support, ∃ κ' ∈ PrincipalCongruenceSubgroup₉ v f.n t, x = κ' * dg (DiagonalPowerEntries f.n i ϖ 1)) ∧ (w.sum fun _ a => a) = 1 ∧ (∀ κ' ∈ PrincipalCongruenceSubgroup₉ v f.n t, ∀ g, F (g * κ') = F g) ∧
      ∀ κ ∈ KO v f.n, (∀ r, ∀ κ' ∈ PrincipalCongruenceSubgroup₉ v f.n t, ∀ g, (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) (g * κ') = (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) g) ∧
        ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r • (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F) = 0 := by
  obtain ⟨_, _, M₀, hMd, hL0⟩ := id hCl
  obtain ⟨Z, hZ⟩ := exists_idele_component_eq hc hm v ϖ
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  obtain ⟨t, htd⟩ : ∃ t, t = pv v (M₀ * Z).val := ⟨_, rfl⟩
  have ht : t = pv v M₀.val * ϖ.val := by rw [htd, Units.val_mul, map_mul, hZ]
  have ht' : pv v (M₀ * Z * Z * Z).val = t * ϖ.val * ϖ.val := by rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hZ, ← htd]
  have t0 : t ≠ 0 := by rw [htd]; exact (Units.map (pv v : Ad k →* v.adicCompletion k) (M₀ * Z)).ne_zero
  have tle : ‖t‖ ≤ ‖pv v M₀.val‖ := by
    rw [ht, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) w1.le
  have t1 : ‖t‖ < 1 := by
    rw [ht, norm_mul]
    calc _ ≤ 1 * ‖ϖ.val‖ := mul_le_mul_of_nonneg_right (hMd.2.1 v) w0.le
      _ < 1 := by rw [one_mul]; exact w1
  have hS : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  have levE : ∀ (M : (Ad k)ˣ) (ψ : G k f.n → ℂ), Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ ↔ HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) ψ := by
    intro M ψ; rw [hS]; exact hlj k v f.n M ψ
  have Lj0 : HasLevelAlong v (finitePlaceEmbedding v) (pv v M₀.val) φ := (hlj k v f.n M₀ φ).1 fun y g hy => hL0 y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have Ljφ : HasLevelAlong v (finitePlaceEmbedding v) t φ := fun κ hκ g => Lj0 κ ⟨hκ.1, fun a b => (hκ.2 a b).trans tle⟩ g
  obtain ⟨ε, hε1, hε2, hε3⟩ := heM k f.n {v} (M₀ * Z) (M₀ * Z * Z * Z)
  obtain ⟨d, hd⟩ : ∃ d, d = dg (DiagonalPowerEntries f.n i ϖ 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ε.mapDomain fun y => gv v y * d := ⟨_, rfl⟩
  haveI : FiniteDimensional ℂ (Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) (M₀ * Z) ψ}) := had k f φ {v} (M₀ * Z) hCl
  have hTw : ∀ ψ, TwG (finitePlaceEmbedding v) w ψ = act ε (RightTranslationMap₂ (finitePlaceEmbedding v d) ψ) := by
    intro ψ; funext g
    rw [translateSum_along_apply, hw, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    unfold act
    refine Finsupp.sum_congr fun y hy => ?_
    rw [map_mul, ← (eq_localEmbedding_of_near hc v (hε1 y hy)).1, rightTranslationMap_apply₂, mul_assoc]
  have hspn : ∀ ψ ∈ spn {v} φ, TwG (finitePlaceEmbedding v) w ψ ∈ spn {v} φ := by
    intro ψ hψ
    simp only [TwG, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (rightTranslation_mem_span_translates hψ (localEmbedding_supported_singleton hc v x))
  have hE : ∀ ψ ∈ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) (M₀ * Z) ψ},
      TwG (finitePlaceEmbedding v) w ψ ∈ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) (M₀ * Z) ψ} := by
    intro ψ hψ
    obtain ⟨h1, h2⟩ := mem_span_and_level_of_mem_span hψ
    have l1 : HasLevelAlong v (finitePlaceEmbedding v) t ψ := by rw [htd]; exact (levE _ ψ).1 h2
    have l2 : HasLevelAlong v (finitePlaceEmbedding v) (pv v (M₀ * Z * Z * Z).val) (RightTranslationMap₂ (finitePlaceEmbedding v d) ψ) := by
      refine lev_tr hb hc v (finitePlaceEmbedding v) l1 d (B := ‖ϖ.val‖⁻¹) (by positivity) (fun a b => hd ▸ (d_bd hb v i hϖ a b).1) (fun a b => hd ▸ (d_bd hb v i hϖ a b).2) ?_ t1.le
      rw [ht', norm_mul, norm_mul]
      apply le_of_eq; field_simp
    refine Submodule.subset_span ⟨hspn ψ h1, ?_⟩
    rw [hTw]
    exact (hε2 _ ((levE _ _).2 l2)).1
  obtain ⟨p, hp0, hp⟩ := kill _ (TwG (finitePlaceEmbedding v) w) hE
  refine ⟨t, w, p, t0, t1, hp0, ?_, ?_, ?_, fun κ hκ => ?_⟩
  · intro x hx
    rw [hw] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact ⟨gv v y, htd ▸ (eq_localEmbedding_of_near hc v (hε1 y hy)).2, by rw [hd]⟩
  · rw [hw, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have := congrFun (hε3 (fun _ => 1) fun _ _ _ => rfl) 1
    simpa [act] using this
  · intro κ' hκ' g
    have := snd_eq_of_fst_eq_of_mem_PP rel (rightTranslate_pair_mem_PP (j := finitePlaceEmbedding v) (φ := φ) (F := F) κ') (rightTranslate_pair_mem_PP (j := finitePlaceEmbedding v) (φ := φ) (F := F) 1)
      (by funext g; simp only [rightTranslationMap_apply₂, map_one, mul_one]; exact Ljφ κ' hκ' g)
    simpa using congrFun this g
  · have hκE : RightTranslationMap₂ (finitePlaceEmbedding v κ) φ ∈ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) (M₀ * Z) ψ} := by
      refine Submodule.subset_span ⟨Submodule.subset_span ⟨finitePlaceEmbedding v κ, localEmbedding_supported_singleton hc v κ, rfl⟩, (levE _ _).2 ?_⟩
      rw [← htd]
      have hk := ((hc k f.n).ko v κ).1 hκ
      exact lev_tr hb hc v (finitePlaceEmbedding v) Ljφ κ zero_le_one (fun a b => (hk a b).1) (fun a b => (hk a b).2) (by simp) t1.le
    have hit : ∀ r, (TwG (finitePlaceEmbedding v) w ^ r) (RightTranslationMap₂ (finitePlaceEmbedding v κ) φ) ∈ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) (M₀ * Z) ψ} := by
      intro r
      induction r with
      | zero => simpa using hκE
      | succ r ih => rw [pow_succ']; exact hE _ ih
    have hpr := fun r => translateSum_pow_mem_pairSpan (rightTranslate_pair_mem_PP (j := finitePlaceEmbedding v) (φ := φ) (F := F) κ) w r
    constructor
    · intro r κ' hκ' g
      have l1 : HasLevelAlong v (finitePlaceEmbedding v) t ((TwG (finitePlaceEmbedding v) w ^ r) (RightTranslationMap₂ (finitePlaceEmbedding v κ) φ)) := by rw [htd]; exact (levE _ _).1 (mem_span_and_level_of_mem_span (hit r)).2
      have := snd_eq_of_fst_eq_of_mem_PP rel (rightTranslate_mem_PP_of_mem (hpr r) κ') (hpr r) (by funext g; exact l1 κ' hκ' g)
      exact congrFun this g
    · have h1 : ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r • ((TwG (finitePlaceEmbedding v) w ^ r) (RightTranslationMap₂ (finitePlaceEmbedding v κ) φ), (RightTranslateSum₂ w ^ r) (RightTranslationMap₂ κ F)) ∈ PP (finitePlaceEmbedding v) φ F :=
        Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hpr r)
      have h2 := snd_eq_zero_of_mem_pairSpan rel h1 (by rw [Prod.fst_sum]; exact hp _ hκE)
      rw [Prod.snd_sum] at h2
      exact h2

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation
