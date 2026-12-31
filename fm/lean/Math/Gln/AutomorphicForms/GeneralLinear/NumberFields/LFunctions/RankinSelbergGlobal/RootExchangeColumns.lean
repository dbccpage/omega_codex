import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.RootExchangeStep

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)
namespace Exchange
open GeneralLinearForms.Growth.RootExchange₄ GeneralLinearForms.Proofs₂
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m j : ℕ} {u : Pl K} {B : AdelicBoundedContinuous K (n + 1) →L[ℂ] AdelicBoundedContinuous K (n + 1)} {S : Finset (Pl K)} {M M' : (Ad K)ˣ}

theorem small (L : Place u) {t : kv u} (ht : t ≠ 0) {z : Fin m → kv u} (h : ∀ x, ‖x‖ ≤ ‖t‖ → L.ψ (x ⬝ᵥ z) = 1) : ‖z‖ ≤ ‖L.δ.val‖ / ‖t‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [le_div_iff₀ (norm_pos_iff.2 ht), ← norm_mul]
  refine (L.self.ker _).1 fun x hx => ?_
  have := h (Pi.single i (x * t)) (by rw [Pi.norm_single, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hx)
  rwa [single_dotProduct, mul_assoc, mul_comm t] at this
theorem ev_dot (x : Fin m → kv u) (z : Fin m → Ad K) : (ev u ∘ x) ⬝ᵥ z = ev u (x ⬝ᵥ (pv u ∘ z)) := by
  have Bs := adelic_analysis_basis_statement K
  refine Bs.ext _ _ (by simp [dotProduct, (Bs.ev u _).1]) fun w => ?_
  by_cases e : w = u
  · subst e; simp [dotProduct, (Bs.ev w _).2.1]
  · simp [dotProduct, (Bs.ev u _).2.2 w e]
theorem psi_einf_dotProduct (x p : Fin m → EE K) {e : Fin m → Ad K} (he : pinf ∘ e = 0) : psi ((infiniteInclusion ∘ x) ⬝ᵥ (e + infiniteInclusion ∘ p)) = ee (x ⬝ᵥ p) := by
  have Bs := adelic_analysis_basis_statement K
  rw [(adelic_analysis_additive_character K).2.2.2.2 _ fun w => by simp [dotProduct, (Bs.infiniteEmbeddingComponents _).2]]
  congr 1
  simp [dotProduct, (Bs.infiniteEmbeddingComponents _).1, show ∀ i, pinf (e i) = 0 from congrFun he]
theorem cl_zero {R : Type} [CommRing R] : (el (cl j (0 : Fin m → R)) : GL (Fin n) R) = 1 := by simp [cl, onePlus_zero]

open scoped Matrix.Norms.Operator in
theorem fix_cl (hq : m ≤ j) (hM : IsModulus₂ S M) (hM' : IsModulus₂ S M') {ψ : AdelicBoundedContinuous K n} (h1 : ∀ a, (∀ u ∈ S, gv u a = 1) → Near Set.univ 0 M a → RightTranslationOperator₂ a ψ = ψ)
    (h2 : ∀ u ∈ S, ∀ b : Fin m → kv u, ‖b‖ ≤ ‖pv u M'.val‖ → RightTranslationOperator₂ (finitePlaceEmbedding u (el (cl j b))) ψ = ψ) {z : Fin m → Ad K} (h0 : pinf ∘ z = 0) (hz : ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M'.val‖) :
    RightTranslationOperator₂ (el (cl j z)) ψ = ψ := by
  have Bs := adelic_analysis_basis_statement K
  have add : ∀ a b : Fin m → Ad K, RightTranslationOperator₂ (el (cl j a)) ψ = ψ → RightTranslationOperator₂ (el (cl j b)) ψ = ψ → RightTranslationOperator₂ (el (cl j (a + b))) ψ = ψ := fun a b ha hb => by
    rw [cl_add hq, rightTranslate_mul₁₀, mul_ap, hb, ha]
  set y : Fin m → Ad K := ∑ u ∈ S, ev u ∘ pv u ∘ z with hy
  have y0 : pinf ∘ (z - y) = 0 := by funext i; simpa [hy, (Bs.ev _ _).1] using congrFun h0 i
  have y1 : ∀ u, pv u ∘ (z - y) = if u ∈ S then 0 else pv u ∘ z := fun u => by
    funext i
    simp only [hy, Function.comp, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem u h fun w _ e => (Bs.ev w _).2.2 u e.symm, (Bs.ev _ _).2.1, sub_self]; rfl
    · rw [Finset.sum_eq_zero fun w hw => (Bs.ev w _).2.2 u fun e => h (e ▸ hw), sub_zero]; rfl
  rw [← sub_add_cancel z y]
  refine add _ _ (h1 _ (fun u hu => by rw [gv_el_cl hq, y1, if_pos hu, cl_zero]) ⟨?_, fun _ h => absurd trivial h, fun u => ?_⟩)
    (Finset.sum_induction _ (fun a => RightTranslationOperator₂ (el (cl j a)) ψ = ψ) add (by rw [cl_zero, rightTranslate_one₁₆]; rfl) fun u hu => jFin_cl (n := n) hq (pv u ∘ z) ▸ h2 u hu _ (hz u))
  · rw [ginf_el_cl hq, y0, cl_zero, Units.val_one, sub_self]; exact (norm_zero (E := Matrix (Fin n) (Fin n) (EE K))).le
  · rw [gv_el_cl hq]
    refine cl_Kl hq (hM.2.1 u) ?_
    rw [y1]; split_ifs with h
    · simp
    · exact (hz u).trans_eq ((hM'.2.2 u h).trans (hM.2.2 u h).symm)

def cols (n j : ℕ) (R : ∀ u : Pl K, Finset (Fin m → kv u)) (u : Pl K) : GLv u n →₀ ℂ := ∑ b ∈ R u, Finsupp.single (el (cl j b)) 1
theorem act_cols (R : ∀ u : Pl K, Finset (Fin m → kv u)) (W : GLv u n → ℂ) (g) : act (cols n j R u) W g = ∑ b ∈ R u, W (g * el (cl j b)) := by
  rw [act, cols, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]; simp
theorem T_cols (R : ∀ u : Pl K, Finset (Fin m → kv u)) : T u (cols n j R u) = ∑ b ∈ R u, RightTranslationOperator₂ (finitePlaceEmbedding u (el (cl j b))) := by
  rw [T, cols, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]; simp

theorem step (hv : St_vector K) {L : ∀ u : Pl K, Place u} (hL : ∀ u, IsStandard (L u).μ (L u).ψ) (H : HeisenbergExchange m j B) (hq : m ≤ j) (hj : j < n) (h : m ≤ n + 1) (hS : IsUnramifiedCharacterOff (1 : K) S) (hM : IsModulus₂ S M)
    {V} (hV : Growth.Spc V) (lev : ∀ ψ ∈ V, Lev Set.univ M ψ) {φ : AdelicBoundedContinuous K (n + 1)} (hφ : φ ∈ V) (sm : IsSmoothVector₃ φ) : ∃ φ₁ ∈ V, IsSmoothVector₃ φ₁ ∧ ∀ ν M', IsModulus₂ S M' →
    (∀ u ∈ S, ∀ W, IsCongruenceRightInvariant u (pv u M.val) W → ∀ b : Fin m → kv u, ‖b‖ ≤ ‖pv u M'.val‖ → ∀ g, act (ν u) W (g * el (cl (j + 1) b)) = act (ν u) W g) →
    ∃ β₀ : Pl K → ℝ, ∀ (β : Pl K → ℝ) (R : ∀ u : Pl K, Finset (Fin m → kv u)), (∀ u, β₀ u ≤ β u) →
      (∀ u ∈ S, ∀ y, (∑ b ∈ R u, if ‖y - b‖ ≤ ‖pv u M'.val‖ then (1 : ℂ) else 0) = if ‖y‖ ≤ β u then 1 else 0) → ∀ g,
      avg (fun z : Fin m → Ad K => B (TranslationOperatorProduct S ν φ) (el (cl (j + 1) z) * up h g)) = exp (lnd g) * (((((base K m).choose * ∏ u ∈ S, ‖pv u M'.val‖) ^ m : ℝ) : ℂ) *
        avg fun x : Fin m → Ad K => B (TranslationOperatorProduct S (cols _ (j + 1) R) (TranslationOperatorProduct S ν φ₁)) (el (rw j x) * up h g)) := by
  have hq' := hq.trans j.le_succ
  have Bs := adelic_analysis_basis_statement K
  have C := adelicAnalysis_aux_three_holds K (n + 1)
  obtain ⟨φ₁, v1, s1, hφ₁⟩ := hv n m j V φ hq hj hV hφ sm
  refine ⟨φ₁, v1, s1, fun ν M' hM' fx => ?_⟩
  have lv : ∀ u, ∃ t : kv u, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ (u ∉ S → t = 1) ∧ ∀ x : Fin m → kv u, ‖x‖ ≤ ‖t‖ → RightTranslationOperator₂ (finitePlaceEmbedding u (el (rw j x))) (TranslationOperatorProduct S ν φ) = TranslationOperatorProduct S ν φ := fun u => by
    by_cases hu : u ∈ S
    · obtain ⟨t, t0, ht⟩ := exists_smoothOfLevel_act (ν u) (localComponent_unit_ne_zero₂ M u)
      obtain ⟨s, s0, s1, s2, -⟩ := exists_small t0 t0
      exact ⟨s, s0, s1.le, fun h => absurd hu h, fun x hx => rightTranslate_prodOperator_eq_self (lev φ hφ) hu fun W hW => smoothOfLevel_iff.1 (smoothOfLevel_mono (ht W hW) s2) _ (rw_Kl hq s1.le hx)⟩
    · exact ⟨1, one_ne_zero, by simp, fun _ => rfl, fun x hx => fix_Tp' (lev φ hφ) (fun w hw => (C.jF u _).2.2 w fun e => hu (e ▸ hw))
        (near_jFin (rw_Kl hq (hM.2.1 u) (by rwa [hM.2.2 u hu, ← norm_one (α := kv u)])))⟩
  choose t t0 t1 t2 ht using lv
  refine ⟨fun u => ‖(L u).δ.val‖ / ‖t u‖, fun β R hβ hR g => ?_⟩
  obtain ⟨A, -, hA⟩ := op (fun x : Fin m → Ad K => (el (rw j x) : G K (n + 1))) (fun _ => 1) (rw_cont hq) continuous_const (by simp)
  simp only [mul_one] at hA
  set l : AdelicBoundedContinuous K (n + 1) →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ (up h g)).comp (A.comp B) with hl
  have l1 : ∀ y χ, l (RightTranslationOperator₂ y χ) = A (B χ) (up h g * y) := fun y χ => by
    show A (B _) _ = _
    simp only [hA, H.rt, mul_assoc]
  set ψ := TranslationOperatorProduct S ν φ with hψ
  have iv : IsInvariantRationalUnipotentFromRow (n + 1) ψ := invariant_prodOperator (hV.2 φ hφ).1
  set F : (Fin m → Ad K) → ℂ := fun z => l (RightTranslationOperator₂ (el (cl (j + 1) z)) ψ) with hF
  have eg : ∀ x z, psi (x ⬝ᵥ z) * l (RightTranslationOperator₂ (el (cl (j + 1) z)) (RightTranslationOperator₂ (el (rw j x)) ψ)) = F z := fun x z => by
    rw [← mul_ap, ← rightTranslate_mul₁₀]; simp only [hF, l1, hA]; exact eigen H hq h iv g x z
  have sp : ∀ z, z ∉ {z | ∀ u, ‖pv u ∘ z‖ ≤ S.piecewise β (fun u => ‖pv u M'.val‖) u} → F z = 0 := fun z hz => by
    refine by_contra fun h0 => hz fun u => (small (L u) (t0 u) fun x hx => ?_).trans ?_
    · have := eg (ev u ∘ x) z
      rw [← jFin_rw hq, ht u x hx, ev_dot, ← (hL u).1] at this
      exact mul_left_eq_self₀.1 this |>.resolve_right h0
    · by_cases hu : u ∈ S
      · rw [Finset.piecewise_eq_of_mem _ _ _ hu]; exact hβ u
      · obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
        rw [Finset.piecewise_eq_of_notMem _ _ _ hu, t2 u hu, Place.norm_δ (hL u) hD, ← hS.2 D hD u hu, hM'.2.2 u hu]; simp
  have key := places (fun u => ‖pv u M'.val‖) β R S hR F
    (fun P e => ((((base K m).choose * ∏ u ∈ S, ‖pv u M'.val‖) ^ m : ℝ) : ℂ) * l (RightTranslationOperator₂ (el (cl (j + 1) e)) (TranslationOperatorProduct P (cols _ (j + 1) R) (TranslationOperatorProduct S ν φ₁)))) (fun e he => ?_) (fun P u hu e => ?_) 0 (by funext; simp)
  · simp only [zero_add, cl_zero] at key
    have i1 := key.1.integrable_of_forall_notMem_eq_zero sp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero sp, l1, mul_one, hA] at key
    simp only [hF, l1] at i1 key
    rw [swap H hq h iv _ (hA _) g i1, key.2]
  · have cm : ∀ y, TranslationOperatorProduct S ν (RightTranslationOperator₂ (jE y) φ) = RightTranslationOperator₂ (jE y) ψ := fun y => (congrArg (fun A : _ →L[ℂ] _ => A φ) (commute_rightTranslate_Tp (ν := ν) (a := jE y) fun u _ => (C.jE y).2 u)).symm
    have f1 : ∀ p : Fin m → EE K, (l.comp (RightTranslationOperator₂ (el (cl (j + 1) e)) * TranslationOperatorProduct S ν)) (RightTranslationOperator₂ (jE (el (cl (j + 1) p))) φ) = F (e + infiniteInclusion ∘ p) := fun p => by
      show l (RightTranslationOperator₂ _ (TranslationOperatorProduct S ν _)) = l _
      rw [cm, jE_el_cl hq', cl_add hq', rightTranslate_mul₁₀, mul_ap]
    obtain ⟨a1, a2⟩ := hφ₁ (l.comp (RightTranslationOperator₂ (el (cl (j + 1) e)) * TranslationOperatorProduct S ν)) fun x p => by
      rw [f1, ← eg (infiniteInclusion ∘ x), psi_einf_dotProduct _ _ he]
      show _ * l (RightTranslationOperator₂ _ (TranslationOperatorProduct S ν _)) = _
      rw [cm, map_mul, jE_el_cl hq', jE_el_rw hq, cl_add hq', rightTranslate_mul₁₀, rightTranslate_mul₁₀]; rfl
    simp only [f1] at a1 a2
    obtain ⟨b1, b2⟩ := (base K m).choose_spec.2 S M' hM' _ a1
    have eq : Set.EqOn (fun z => F (e + infiniteInclusion ∘ pinf ∘ z)) (fun z => F (e + z)) {z : Fin m → Ad K | ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M'.val‖} := fun z hz => by
      have := fix_cl (ψ := ψ) (z := z - infiniteInclusion ∘ pinf ∘ z) hq' hM hM' (fun a => fix_Tp' (lev φ hφ)) (fun u hu b hb => rightTranslate_prodOperator_eq_self (lev φ hφ) hu fun W hW => fx u hu W hW b hb)
        (by funext i; simp [(Bs.infiniteEmbeddingComponents _).1]) fun u => (congrArg norm (by funext i; simp [(Bs.infiniteEmbeddingComponents _).2])).trans_le (hz u)
      simp only [hF]
      rw [show e + z = e + infiniteInclusion ∘ pinf ∘ z + (z - infiniteInclusion ∘ pinf ∘ z) by abel, cl_add hq' (_ + _), rightTranslate_mul₁₀, mul_ap, this]
    exact ⟨b1.congr_fun eq (box_closed _).measurableSet, by rw [← setIntegral_congr_fun (box_closed _).measurableSet eq, b2, a2]; rfl⟩
  · simp only [Tp_insert_eq_mul hu, mul_ap, T_cols, _root_.sum_apply, map_sum, Finset.mul_sum, jFin_cl hq', cl_add hq', rightTranslate_mul₁₀]

end Exchange
end GeneralLinearForms.Pairs
