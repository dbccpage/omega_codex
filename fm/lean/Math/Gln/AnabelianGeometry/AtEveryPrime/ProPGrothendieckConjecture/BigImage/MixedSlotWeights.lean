import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.MixedSlotWeights
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05


noncomputable section

namespace ProPGrothendieck.BigImage₂
open Matrix Multiplicative Finset AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor WedgePureTensorSpan pu tn wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Kronecker Classical

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {X : FdAtEveryPrime p W}

theorem torsion_level_comp_split_map_atEveryPrime {k : ℕ} {g : G →* (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin k → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p k)} {π : Bool → padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p k} (pd : IsSecondDiscWithSplitMapsAtEveryPrime X g σ π) (b : Bool) {ev : Pt p k} {n : ℕ} (l : IsPointOfLevel ev n) : IsPointOfLevel (ev.comp (π b)) n := by
  obtain ⟨c, -, -, L, L', -, hL⟩ := pd.2 b
  exact ⟨l.1.comp c, fun a => by simpa [hL] using l.2 (L a)⟩

theorem slot_weight_at_torsion_point_atEveryPrime (n : X.LayerChainCondition) {ev : Pt p X.h} (t : Tq ev) (b : Bool) {v : (Fin X.U.g ⊕ Fin X.U.g) × (Fin X.U.g ⊕ Fin X.U.g) → ℂ_[p]} (hv : ¬ IsPointOfLevel ev 0 → v ∈ wg (ev ∘ bif b then X.ρ else X.d) '' {w | (ev ∘ bif b then X.d else X.ρ) ⬝ᵥ w = 0}) (s : (Fin X.U.g ⊕ Fin X.U.g) × (Fin X.U.g ⊕ Fin X.U.g)) :
    (fun e => ∑ t', ev ((bif b then 1 else X.u e) * ((bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) s.1 t'.1 * (bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) s.2 t'.2)) * v t') ∈ W.C ((bif b then -1 else 1) - if IsPointOfLevel ev 0 then 1 else 0) := by
  split_ifs with r
  · refine GermWeightData.sum fun t' => ?_
    simp only [mul_comm _ (v t'), map_mul]
    cases b
    exacts [GermWeightData.sm _ (GermWeightData.mul (X.u1 n r) (GermWeightData.mul (X.en r ..).2 (X.en r ..).2)), GermWeightData.sm _ (GermWeightData.sm (ev 1) (GermWeightData.mul (X.en r ..).1 (X.en r ..).1))]
  obtain ⟨w, a, rfl⟩ := hv r
  rw [sub_zero]
  simp only [map_mul]
  refine GermWeightData.cg (f := fun e => wedgeCovector (ev ∘ bif b then X.ρ else X.d) s ⬝ᵥ (bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ).map ev *ᵥ w) ?_ ((X.ad.nr t).mono fun e q => .symm ((sl_k _ ((bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ).map ev) ..).trans (.trans (congrArg (wg · _ s) (funext fun i => ?_)) (wedgeCovector_dotProduct ..).symm)))
  · revert a; cases b <;> intro a
    exacts [by simpa only [cond_false, Matrix.transpose_map, Matrix.mulVec_transpose, dotProduct_comm (wedgeCovector _ s), ← Matrix.dotProduct_mulVec] using (X.co t a (dotProduct_wedgeCovector s)).2, (X.co t (dotProduct_wedgeCovector s) a).1]
  simpa [-ite_mul, RingHom.map_mulVec, ← Function.comp_assoc, show ev ∘ X.σ e = ev from congrArg DFunLike.coe q] using congrArg (ev <| · i) (sl_e_atEveryPrime (N := fun b e => bif b then (X.J e).1 else (X.J e)⁻¹.1ᵀ) (fun _ _ => rfl) b e)

end

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {X : FdAtEveryPrime p W}

theorem exists_tangent_vectors_on_second_disc_atEveryPrime {k : ℕ} {g : G →* (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin k → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p k)} {π : Bool → padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p k} (pd : IsSecondDiscWithSplitMapsAtEveryPrime X g σ π) (b : Bool) {ev : Pt p k} (ct : Continuous ev) (l : IsPointOfLevel (ev.comp (π b)) 0) {D : CharacterVariety.DerivationFamily p k} (dr : CharacterVariety.IsInvariantDerivation D) : ∃ y : Fin X.h → Module.Dual ℤ_[p] (Fin k → ℤ_[p]), ∀ i r, ev (D (y i) (π b (X.ρ r))) = X.a i r := by
  obtain ⟨-, -, -, L, L', hLL, hL⟩ := pd.2 b
  refine ⟨fun i => LinearMap.proj i ∘ₗ L', fun i r => ?_⟩
  have h1 : ∀ a, ev (th p (L a)) = 1 := fun a => by simpa [hL] using l.2 a
  have h2 : ∀ a, L' (L a) = a := fun a => by simpa using LinearMap.congr_fun hLL a
  rw [X.hr]
  simp [X.k, hL, (dr (LinearMap.proj i ∘ₗ L')).2, continuous_eval_smul ct, h1, h2, FdAtEveryPrime.a]

theorem disc_tangent_vectors_span_atEveryPrime (n : X.LayerChainCondition) (hh : X.h = 2 * X.U.g) (v : Fin X.U.g ⊕ Fin X.U.g → ℂ_[p]) : ∃ c : Fin X.h → ℂ_[p], ∀ r, ∑ i, c i * X.a i r = v r := by
  have li : LinearIndependent ℂ_[p] X.a := X.ak (T := fun k _ _ _ _ _ _ _ _ _ _ _ a _ _ => LinearIndependent k a) (by unfold ProPGrothendieck.MonodromyTensorLemmas.K.ForAllNonisotropicChains; intros; assumption) n
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fintype_fun_eq_card]; omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (sp ▸ Submodule.mem_top : v ∈ Submodule.span ℂ_[p] (Set.range X.a))
  exact ⟨c, fun r => by simpa using congrFun hc r⟩

end

theorem weightsAndOrdersOfMixedSlots_holds_atEveryPrime : WeightsAndOrdersOfMixedSlotsAtEveryPrime := by
  intro p _ G _ _ _ W X k g σ π hh pd δ D ev dr hq t
  rcases Nat.eq_zero_or_pos X.U.g with g0 | g0
  · have : IsEmpty (Fin X.U.g ⊕ Fin X.U.g) := by rw [g0]; infer_instance
    exact ⟨fun _ _ y => isEmptyElim (y 0).1, fun _ _ y => isEmptyElim (y 0).1⟩
  have n : X.LayerChainCondition := by first | exact ni_of_genus_lt_atEveryPrime X (by omega) | exact ni_of_genus_lt_atEveryPrime X coneFrameCocycles_holds_atEveryPrime (by omega)
  have tb : ∀ b, Tq (ev.comp (π b)) := fun b => t.elim fun m l => ⟨m, torsion_level_comp_split_map_atEveryPrime pd b l⟩
  have hρd : X.ρ ⬝ᵥ X.d = 0 := by simp [dotProduct_comm X.ρ, X.hd, vecMul_J_dotProduct_eq_neg_mu, SurfaceGroupOuterActions.mu, mul_comm]
  have dr0 : (π false ∘ X.ρ) ⬝ᵥ (π false ∘ X.d) = 0 := by rw [← RingHom.map_dotProduct, hρd, map_zero]
  have dr1 : (π true ∘ X.d) ⬝ᵥ (π true ∘ X.ρ) = 0 := by rw [← RingHom.map_dotProduct, dotProduct_comm, hρd, map_zero]
  have ct : Continuous ev := t.choose_spec.1
  refine ⟨fun B l y ol jo => ?_, fun hb => ?_⟩
  · refine tensor_mem_weight_sum_of_slots ev (fun j e => ![π false (X.u e) • ((X.J e)⁻¹.1ᵀ ⊗ₖ (X.J e)⁻¹.1ᵀ).map (π false), ((X.J e).1 ⊗ₖ (X.J e).1).map (π true)] j) (fun e s t => by simp [tn, Fin.prod_univ_two, mul_assoc]) (fun j => (bif ![false, true] j then -1 else 1) - if IsPointOfLevel (ev.comp (π (![false, true] j))) 0 then 1 else 0) ?_ (fun j => {v | ¬ IsPointOfLevel (ev.comp (π (![false, true] j))) 0 → v ∈ wg (ev.comp (π (![false, true] j)) ∘ bif ![false, true] j then X.ρ else X.d) '' {w | (ev.comp (π (![false, true] j)) ∘ bif ![false, true] j then X.d else X.ρ) ⬝ᵥ w = 0}}) (fun j => ?_) y
    · rw [Fintype.sum_bool, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, cond_true, cond_false]
      by_cases h0 : IsPointOfLevel (ev.comp (π false)) 0 <;> by_cases h1 : IsPointOfLevel (ev.comp (π true)) 0 <;> simp [h0, h1] <;> norm_num
    fin_cases j
    · refine ⟨fun v hv s => GermWeightData.cg (slot_weight_at_torsion_point_atEveryPrime n (tb false) false hv s) (.of_forall fun e => sum_congr rfl fun t' _ => ?_), fun z => by intro hr; exact lowest_terms_mem_slot hq 0 dr0 ol jo (FdAtEveryPrime.d0 (tb false) fun h => hr ((FdAtEveryPrime.l0 (tb false)).2 h)) z⟩
      simp [Matrix.kroneckerMap_apply, Matrix.kronecker_apply, map_mul]
      try ring
    · refine ⟨fun v hv s => GermWeightData.cg (slot_weight_at_torsion_point_atEveryPrime n (tb true) true hv s) (.of_forall fun e => sum_congr rfl fun t' _ => ?_), fun z => by intro hr; exact lowest_terms_mem_slot hq 1 dr1 ol jo (fun h => hr ((FdAtEveryPrime.l0 (tb true)).2 h)) z⟩
      simp [Matrix.kroneckerMap_apply, Matrix.kronecker_apply, map_mul]
      try ring
  · obtain ⟨b, lb⟩ := hb
    obtain ⟨y, hy⟩ := exists_tangent_vectors_on_second_disc_atEveryPrime pd b ct lb dr
    have zρ : (ev.comp (π b)) ∘ X.ρ = 0 := (FdAtEveryPrime.l0 (tb b)).1 lb
    have zd : (ev.comp (π b)) ∘ X.d = 0 := by rw [X.hd, map_comp_vecMul_J, zρ, Matrix.zero_vecMul]
    have hj : ∀ x, (fun r => ev (D x (π b (X.d r)))) = (fun r => ev (D x (π b (X.ρ r)))) ᵥ* Matrix.J (Fin X.U.g) ℂ_[p] := fun x => by
      have h := comp_vecMul_symplectic_matrix (fun r => ev (D x r)) (fun r => by simp) (π b ∘ X.ρ)
      rw [← map_comp_vecMul_J, ← X.hd] at h
      exact h
    cases b
    · refine mixed_tensor_order_two hq 0 dr0 (fun r => congrFun zd r) (fun r => congrFun zρ r) y 1 one_ne_zero (fun x t => ?_) (fun t => (disc_tangent_vectors_span_atEveryPrime n hh (Pi.single t 1)).imp fun c hc r => by simpa [hy] using hc r)
      simpa [Matrix.vecMul, dotProduct] using congrFun (hj x) t
    · refine mixed_tensor_order_two hq 1 dr1 (fun r => congrFun zρ r) (fun r => congrFun zd r) y (-1) (by norm_num) (fun x t => ?_) (fun t => ?_)
      · have h2 := congrFun (congrArg (· ᵥ* Matrix.J (Fin X.U.g) ℂ_[p]) (hj x)) t
        simp only [Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, Matrix.vecMul_one] at h2
        simp [Matrix.vecMul, dotProduct] at h2 ⊢
        linear_combination h2
      · obtain ⟨c, hc⟩ := disc_tangent_vectors_span_atEveryPrime n hh (-(Pi.single t 1 ᵥ* Matrix.J (Fin X.U.g) ℂ_[p]))
        refine ⟨c, fun r => ?_⟩
        have e1 : ∀ i, ev (D (y i) (π true (X.d r))) = ∑ s, X.a i s * Matrix.J (Fin X.U.g) ℂ_[p] s r := fun i => by
          simpa [Matrix.vecMul, dotProduct, hy] using congrFun (hj (y i)) r
        simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Function.comp_apply, e1]
        rw [← sum_linear_combination_mul_comm]
        simp only [hc]
        have h3 := congrFun (show (-(Pi.single t (1 : ℂ_[p]) ᵥ* Matrix.J (Fin X.U.g) ℂ_[p])) ᵥ* Matrix.J (Fin X.U.g) ℂ_[p] = Pi.single t 1 by rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.J_squared, Matrix.vecMul_neg, Matrix.vecMul_one, neg_neg]) r
        exact h3

end ProPGrothendieck.BigImage₂
