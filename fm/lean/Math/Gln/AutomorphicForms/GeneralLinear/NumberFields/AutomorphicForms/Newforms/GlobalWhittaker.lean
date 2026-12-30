import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.LocalWhittaker

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong aJ LevelPartOfTranslateSpan)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint (localMeasureActionLinear localMeasureActionLinear_apply aJ_cv_eq_aJ_aJ aJ_single_eq_mul)

namespace NewformWhittakerFunction
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}
variable {n : ℕ}

open scoped Matrix.Norms.Operator in
theorem right_invariant_of_integral_off_level (L : ∀ v, Loc F v) (B : ∀ v, (L v).Base) {𝔫 φ} (hc : InCuspidalClass F.f φ) (hl : Level 𝔫 φ) {κ : G k (m + 1)} (h : glInfiniteComponent κ = 1) (hK : ∀ v, gv v κ ∈ KO v (m + 1))
    (h1 : ∀ v ∈ 𝔫.support, gv v κ = 1) (g) : φ (g * κ) = φ g := by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  refine C.lev (𝔫.support : Set (Pl k))ᶜ 1 φ hc.1.cont (fun v hv => (s_LocalZetaFunction_levelIffLocalLevel ..).2 ?_) κ g ⟨by simp [h], fun v hv => h1 v (not_not.1 hv), fun v => ⟨hK v, fun a b => ?_⟩⟩
  · have := ((B v).fix_lev _ _ (hl v)).1
    rw [Finsupp.notMem_support_iff.1 hv] at this
    simpa using this
  · rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (((adelic_analysis_basis_statement k).nrm v _).2.2 _).2.trans (max_le (by simpa using ((C.ko v _).1 (hK v) a b).1) ?_)
    rw [one_apply]; split_ifs <;> simp

theorem split (x : G k n) (S₀ : Finset (Pl k)) : ∃ S ⊇ S₀, ∃ κ : G k n, glInfiniteComponent κ = 1 ∧ (∀ v, gv v κ ∈ KO v n) ∧ (∀ v ∈ S, gv v κ = 1) ∧ ∀ v ∉ S, gv v κ = gv v x := by
  have C := adelicAnalysis_aux_three_holds k n
  have f := eventually_cofinite.1 (C.ae x)
  have K : ∀ v, (if v ∈ S₀ ∪ f.toFinset then 1 else gv v x) ∈ KO v n := fun v => by
    split_ifs with h
    · exact one_mem _
    · exact by_contra fun h' => h (Finset.mem_union_right _ (f.mem_toFinset.2 h'))
  obtain ⟨κ, h, h'⟩ := C.ex 1 _ (Eventually.of_forall K)
  exact ⟨_, Finset.subset_union_left, κ, h, fun v => h' v ▸ K v, fun v hv => (h' v).trans (ite_eq_left hv), fun v hv => (h' v).trans (ite_eq_right hv)⟩

theorem places (W : G k n → ℂ) (x Δ : G k n) (b : Pl k → ℂ) (h : ∀ v y, gv v y = 1 → W (y * finitePlaceEmbedding v (gv v x)) = b v * W (y * finitePlaceEmbedding v (gv v Δ))) (T : Finset (Pl k)) :
    ∀ z z', glInfiniteComponent z = glInfiniteComponent z' → (∀ v ∉ T, gv v z = gv v z') → (∀ v ∈ T, gv v z = gv v x ∧ gv v z' = gv v Δ) → W z = (∏ v ∈ T, b v) * W z' := by
  have C := adelicAnalysis_aux_three_holds k n
  induction T using Finset.induction with
  | empty => intro z z' h1 h2 _; rw [C.ext z z' h1 fun v => h2 v (by simp)]; simp
  | insert u T hu ih =>
    intro z z' h1 h2 h3
    have hu' := h3 u (by simp)
    have e := h u (z * (finitePlaceEmbedding u (gv u x))⁻¹) (by simp [(C.jF u _).2.1, hu'.1])
    have o : ∀ v ≠ u, gv v (z * (finitePlaceEmbedding u (gv u x))⁻¹ * finitePlaceEmbedding u (gv u Δ)) = gv v z := fun v hv => by simp [(C.jF u _).2.2 v hv]
    rw [inv_mul_cancel_right, ih (_ * _) z' (by simp [(C.jF u _).1, h1]) (fun v hv => ?_) fun v hv => ?_] at e
    · rw [e, Finset.prod_insert hu, mul_assoc]
    · rcases eq_or_ne v u with rfl | n
      · simp [(C.jF v _).2.1, hu']
      · rw [o v n, h2 v (by simp [n, hv])]
    · rw [o v fun e => hu (e ▸ hv)]; exact h3 v (by simp [hv])

theorem glob (L : ∀ v, Loc F v) (B : ∀ v, (L v).Base) {𝔫} {φ : G k (m + 1) → ℂ} (hc : InCuspidalClass F.f φ) (hl : Level 𝔫 φ) {x Δ : G k (m + 1)} (hx : glInfiniteComponent x = 1) (hΔ : glInfiniteComponent Δ = 1) (b : Pl k → ℂ)
    (h : ∀ v y, gv v y = 1 → co 1 0 φ (y * finitePlaceEmbedding v (gv v x)) = b v * co 1 0 φ (y * finitePlaceEmbedding v (gv v Δ))) (S₀ : Finset (Pl k)) :
    ∃ S ⊇ S₀, ∀ g, co 1 0 φ (jE g * x) = (∏ v ∈ S, b v) * co 1 0 φ (jE g * Δ) := by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  obtain ⟨S, hS, κ, k1, k2, k3, k4⟩ := split (Δ⁻¹ * x) (S₀ ∪ 𝔫.support)
  refine ⟨S, Finset.subset_union_left.trans hS, fun g => ?_⟩
  rw [places _ x Δ b h S _ (jE g * Δ * κ) (by simp [hx, hΔ, k1]) (fun v hv => by simp [k4 v hv]) fun v hv => by simp [k3 v hv, (C.jE g).2],
    ← (s_Rw_St_co1 k _ 1).rt 0 φ κ, funext (right_invariant_of_integral_off_level L B hc hl k1 k2 fun v hv => k3 v (hS (Finset.mem_union_right _ hv)))]

end NewformWhittakerFunction
open NewformWhittakerFunction in
theorem globalNewformWhittakerFormula₂ (hb : St_base) (hs : St_simple) (hn : St_new) (hg : St_gauss) : GlobalNewformWhittakerFormula := by
  intro k _ _ _ m F L 𝔠 h𝔠
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  have B := fun v => hb k m F v (L v)
  have lc := fun (φ : G k (m + 1) → ℂ) D (hc : InCuspidalClass F.f φ) (hl : Level 𝔠 φ) (hD : IsDif D) v =>
    loc (B v) (hs k m F v _).1 (hn k m F v _) (hg k m F v _) hc (by simpa [← h𝔠] using hl v) hD
  have hΔ : ∀ D, IsDif D → glInfiniteComponent (dg fun i => D ^ (m - i.val) : G k (m + 1)) = 1 := fun D hD => QuotientMeasureTorusModulus.infComponent_diagonalGL_of_infPart_eq_one _ fun i => by simp [hD.1]
  refine (fun h h' => ⟨h' h, h⟩) (fun φ D hc hl hD x hx => ?_) fun h φ D hc hl hD => ⟨?_, fun g t t1 ht => ?_⟩
  · choose b hb using fun v => (lc φ D hc hl hD v).1 (gv v x)
    obtain ⟨S, -, h⟩ := glob L B hc hl hx (hΔ D hD) b hb ∅
    exact ⟨_, h⟩
  · have := (numberFieldPlaces_residueCard_holds k).2.1
    by_contra! z
    refine hc.1.ne ((B (Classical.arbitrary _)).eq_zero_of_whittaker_eq_zero 1 one_ne_zero φ (Or.inr hc) (funext fun y => ?_))
    obtain ⟨b, e⟩ := h φ D hc hl hD ((jE (glInfiniteComponent y))⁻¹ * y) (by simp [(C.jE _).1])
    simpa [z] using e (glInfiniteComponent y)
  · have f := eventually_cofinite.1 (C.ae (dg t))
    obtain ⟨S, hS, e⟩ := glob L B hc hl (by rw [LocalTorusIntegral.diagonal_fun_mul, map_mul, hΔ D hD, ht, one_mul]) (hΔ D hD) _ (fun v => (lc φ D hc hl hD v).2.2 t t1) f.toFinset
    rw [e, finprod_eq_prod_of_mulSupport_subset _ fun v hv => hS (f.mem_toFinset.2 fun K => hv ?_)]
    have o : (fun i => od (pv v (t i).val)) = 0 := funext fun i => Gauss.order_eq_of_norm_eq₂ <| by
      have := (C.ko v _).1 (MirabolicFactorization.localComponent_diagonalUnits v t ▸ K) i i
      simp only [dg, diagonal_apply_eq, Units.val_inv_eq_inv_val, norm_inv] at this
      simpa using le_antisymm this.1 ((inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 this.2)
    simp only [o]
    simp [(lc φ D hc hl hD v).2.1, twoRhoPairing]

end GeneralLinearForms.Newforms
