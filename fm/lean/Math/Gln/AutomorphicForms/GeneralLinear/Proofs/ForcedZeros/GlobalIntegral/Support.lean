import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.AutomorphicVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalIntegralSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.TestFunctionSupport GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g

theorem cut_weak {k : Type} [Field k] [NumberField k] {m : ℕ} {M M' : (Ad k)ˣ} (hM' : IsIntegralAdele₂ M'.val) {x : Fin m → Ad k}
    (h : cut (M * M') x) : cut M x := by
  intro i u
  have h1 := h i u
  have e : (M⁻¹).val * (x i - lastRow₄ 1 i) = M'.val * (((M * M')⁻¹).val * (x i - lastRow₄ 1 i)) := by
    rw [← mul_assoc, ← Units.val_mul]; congr 2; rw [mul_inv, mul_comm M⁻¹, mul_inv_cancel_left]
  rw [e, map_mul, norm_mul]
  exact mul_le_one₀ (hM' u) (norm_nonneg _) h1

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → RankinSelbergIntegrals.WhittakerSupportOfMean →
    ForcedZeros.St_gSupp := by
  intro hup hb hc hm h1 _ he _ hS k _ _ _ m n d c hd hcc g hg
  have hbase := base_placesOver hd
  have htr := fun i => t_triv hup (S := d.PlacesWithChosenPlace) d.t d.t' (ht hd) hbase i
  have h1' : ∀ i, pinf (d.t i).val = 1 := fun i => (htr i).1
  have h2' : ∀ u ∈ (d.S : Set (Pl k)), ∀ i, pv u (d.t i).val = 1 := fun u hu i => (htr i).2 u (places_subset_enlarged_places hu)
  obtain ⟨hoffv, hoff1⟩ := off_diagonalGL_of_base hm d.t' hbase
  have hoff : Off (d.S : Set (Pl k)) (dg d.t' : G k n) := fun w hw => hoffv w (by
    rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas] at hw ⊢; exact places_subset_enlarged_places hw)
  have hAF := fun (g' : G k m) (hg' : IsTrivialOff (d.S : Set (Pl k)) g') =>
    testFamily_zero_diagonalGL_mul_eq_ite hc hm d.X d.h c.T c.vv c.P d.S d.t d.t' (ht hd) h1' h2' hg'
  have hVV := hV hd hcc
  have hLv := hLev hd hcc
  show cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 (dg d.t * g) = 0 ∨ ∃ u σ, ∃ r : ℝ, Uni u ∧ Near d.S c.ε c.M σ ∧ g = u * σ ∧ 0 ≤ r ∧
    cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 (dg d.t * σ) = r * co 1 0 d.φ (dg d.t')
  rw [← hd.c1]
  rcases hcc.cs with ⟨_, hl, hP, htl⟩ | ⟨_, hl, hP⟩
  · rw [hP] at hAF ⊢
    by_cases hcut : cut (c.M ^ c.e * d.Mv) (lastRow₄ (dg d.t * g))
    · rw [lastRow_dg_mul_of_last_eq_one hm d.t htl] at hcut
      have hcut' : cut (c.M ^ c.e) (lastRow₄ g) := cut_weak hd.mdv.2.1 hcut
      have hMd := hcc.compatibleChoice.md
      have hMle : ∀ u, ‖pv u (c.M ^ c.e).val‖ ≤ ‖pv u c.M.val‖ := fun u => by
        rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
        exact pow_le_of_le_one (norm_nonneg _) (hMd.2.1 u) hcc.pos.ne'
      have hMe2 : ∀ u, ‖pv u (c.M ^ c.e).val‖ ≤ 1 := fun u => (hMle u).trans (hMd.2.1 u)
      have hMe1 : ∀ u ∈ (d.S : Set (Pl k)), ‖pv u (c.M ^ c.e).val‖ < 1 := fun u hu =>
        (hMle u).trans_lt ((hcc.compatibleChoice.lt u hu).trans_le (pow_le_one₀ (norm_nonneg _) (nat_le_one' hb u 1)))
      obtain ⟨κ, hκ, hq⟩ := kappa hb hc hm hd.pos hMe1 hMe2 hg hcut'
      have hgk : IsTrivialOff (d.S : Set (Pl k)) (g * κ⁻¹) := fun u hu => by
        rw [map_mul, map_inv, hg u hu, hκ.2.1 u hu, inv_one, one_mul]
      have hκj := (he k k d.X.toExt m n d.h).near d.S 0 (c.M ^ c.e) κ hκ
      have hcomm : d.X.j d.h κ * dg d.t' = dg d.t' * d.X.j d.h κ := comm_off hc hκj hoff hoff1
      have hl' : c.l = m - 1 := by omega
      have hkf := hcc.kf
      rw [hl'] at hkf
      rcases hS k k m n d.X d.h d.V d.φ c.ε c.vv d.S c.M c.e (m - 1) c.T hcc.eps hcc.ki hkf hVV (g * κ⁻¹) hgk hq with
        hA | ⟨u, σ, r', hu, hσ, hgσ, hr, hB⟩
      · left
        rw [hAF g hg, if_pos (by rwa [lastRow_dg_mul_of_last_eq_one hm d.t htl])]
        have e1 : glInfiniteComponent (g * κ⁻¹) = glInfiniteComponent g := by
          rw [map_mul, map_inv, TestVectorSupport.near_inf hκ, inv_one, mul_one]
        have e2 : d.X.j d.h g * dg d.t' = (d.X.j d.h (g * κ⁻¹) * dg d.t') * d.X.j d.h κ := by
          rw [mul_assoc, ← hcomm, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
        rw [e2, co_lev h1 d.X.c _ (hLv _) hκj, ← e1, hA _ hoff hoff1]
      · right
        have hg' : g = u * (σ * κ) := by rw [← mul_assoc, ← hgσ, inv_mul_cancel_right]
        refine ⟨u, σ * κ, r', hu, near_mul_r (hc k m) hσ hκ hMle, hg', hr, ?_⟩
        have hAt : IsTrivialOff (d.S : Set (Pl k)) (σ * κ) := fun w hw => by
          rw [map_mul, hσ.2.1 w hw, hκ.2.1 w hw, mul_one]
        have hlr : lastRow₄ (dg d.t * (σ * κ)) = lastRow₄ g := by
          rw [lastRow_dg_mul_of_last_eq_one hm d.t htl, hg', TestVectorSupport.lastRow_unipotent_mul₁₀ hm hu]
        rw [hAF _ hAt, if_pos (by rw [hlr]; exact hcut)]
        have e1 : glInfiniteComponent (σ * κ) = glInfiniteComponent σ := by rw [map_mul, TestVectorSupport.near_inf hκ, mul_one]
        rw [e1, map_mul, mul_assoc, hcomm, ← mul_assoc, co_lev h1 d.X.c _ (hLv _) hκj, hB _ hoff hoff1]
    · left
      rw [hAF g hg, if_neg hcut]
  · rw [hP] at hAF ⊢
    have hq : IsUnipotentFromRow c.l ((jE (glInfiniteComponent g))⁻¹ * g) := by rw [hl]; exact ((hm (Ad k) m).z0 _).2.2.2.2.1
    rcases hS k k m n d.X d.h d.V d.φ c.ε c.vv d.S c.M c.e c.l c.T hcc.eps hcc.ki hcc.kf hVV g hg hq with
      hA | ⟨u, σ, r', hu, hσ, hgσ, hr, hB⟩
    · left
      rw [hAF g hg, if_pos trivial, hA _ hoff hoff1]
    · right
      exact ⟨u, σ, r', hu, hσ, hgσ, hr, by rw [hAF σ hσ.2.1, if_pos trivial, hB _ hoff hoff1]⟩

end GeneralLinearForms.Proofs₂.GlobalIntegralSupport
