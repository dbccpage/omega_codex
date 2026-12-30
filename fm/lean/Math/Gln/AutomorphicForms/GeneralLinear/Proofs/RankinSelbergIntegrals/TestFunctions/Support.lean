import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.LastRowNormalisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem nat_le_one' {k : Type} [Field k] [NumberField k] (hb : St_bas) (v : Pl k) (r : ℕ) :
    ‖(r : v.adicCompletion k)‖ ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    exact (((hb k).nrm v _).2.2 1).2.trans (max_le ih (by simp))

theorem norm_pv_le_of_integral_mul_inv {k : Type} [Field k] [NumberField k] (u : Pl k) (M M₁ : (Ad k)ˣ) (h : IsIntegralAdele₂ (M * M₁⁻¹).val) :
    ‖pv u M.val‖ ≤ ‖pv u M₁.val‖ := by
  have h1 := h u
  rw [Units.val_mul, map_mul, norm_mul] at h1
  have hu : ‖pv u (M₁⁻¹).val‖ * ‖pv u M₁.val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.inv_mul, map_one, norm_one]
  have hpos : 0 < ‖pv u M₁.val‖ := by
    rcases (norm_nonneg (pv u M₁.val)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hu; exact absurd hu zero_ne_one
  rw [eq_inv_of_mul_eq_one_left hu] at h1
  rwa [mul_inv_le_iff₀ hpos, one_mul] at h1

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → ExtensionEmbeddingPropertiesHold → TranslateMeanProperties → WhittakerSupportOfMean →
    St_fSupp := by
  intro hup hb hc hm h1 _ he _ hS k k' _ _ _ _ _ _ _ m n X h η S₁ A M₁ φ V ε v t t' D D' S r M e l T P hst hss g hg
  have htr := fun i => t_triv hup t t' hst.ht hss.base i
  have h1' : ∀ i, pinf (t i).val = 1 := fun i => (htr i).1
  have h2' : ∀ u ∈ (S : Set (Pl k)), ∀ i, pv u (t i).val = 1 := fun u hu i => (htr i).2 u hu
  obtain ⟨hoff, hoff1⟩ := off_diagonalGL_of_base hm t' hss.base
  have hAF := fun (g' : G k m) (hg' : IsTrivialOff (S : Set (Pl k)) g') => testFamily_zero_diagonalGL_mul_eq_ite hc hm X h T v P S t t' hst.ht h1' h2' hg'
  have hle : ∀ u, ‖pv u M.val‖ ≤ ‖pv u M₁.val‖ := fun u => norm_pv_le_of_integral_mul_inv u M M₁ (by
    rw [Units.val_mul]; exact hss.compatibleData.le)
  have hV : ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu M) w := by
    intro w hw
    obtain ⟨hin, hlev⟩ := (hst.mem w).1 hw
    refine ⟨hin.1.1, fun y g' hy => hlev y g' ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu,
      fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans ?_⟩⟩⟩
    exact ((he k k' X.toExt m n h).le u _ _).2 (hle _)
  have hLev : ∀ x, Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu (M ^ e)) (T (v x)) := fun x =>
    (hss.kf.2 _ (hV _ (hst.ki.mem x).1).1 (hV _ (hst.ki.mem x).1).2).1
  rcases hss.cs with ⟨_, hl, hP, htl⟩ | ⟨_, hl, hP⟩
  · subst hP
    by_cases hcut : cut (M ^ e) (lastRow₄ (dg t * g))
    · rw [lastRow_dg_mul_of_last_eq_one hm t htl] at hcut
      have hMd := hss.compatibleData.md
      have hMle : ∀ u, ‖pv u (M ^ e).val‖ ≤ ‖pv u M.val‖ := fun u => by
        rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
        exact pow_le_of_le_one (norm_nonneg _) (hMd.2.1 u) hss.pos.ne'
      have hMe2 : ∀ u, ‖pv u (M ^ e).val‖ ≤ 1 := fun u => (hMle u).trans (hMd.2.1 u)
      have hMe1 : ∀ u ∈ (S : Set (Pl k)), ‖pv u (M ^ e).val‖ < 1 := fun u hu =>
        (hMle u).trans_lt ((hss.compatibleData.lt u hu).trans_le (pow_le_one₀ (norm_nonneg _) (nat_le_one' hb u r)))
      obtain ⟨κ, hκ, hq⟩ := kappa hb hc hm hst.pos hMe1 hMe2 hg hcut
      have hgk : IsTrivialOff (S : Set (Pl k)) (g * κ⁻¹) := fun u hu => by
        rw [map_mul, map_inv, hg u hu, hκ.2.1 u hu, inv_one, one_mul]
      have hκj := (he k k' X.toExt m n h).near S 0 (M ^ e) κ hκ
      have hcomm : X.j h κ * dg t' = dg t' * X.j h κ := comm_off hc hκj hoff hoff1
      have hl' : l = m - 1 := by omega
      subst hl'
      rcases hS k k' m n X h V φ ε v S M e (m - 1) T hst.eps hst.ki hss.kf hV (g * κ⁻¹) hgk hq with
        hA | ⟨u, σ, r', hu, hσ, hgσ, hr, hB⟩
      · left
        rw [hAF g hg, if_pos (by rwa [lastRow_dg_mul_of_last_eq_one hm t htl])]
        have e1 : glInfiniteComponent (g * κ⁻¹) = glInfiniteComponent g := by
          rw [map_mul, map_inv, TestVectorSupport.near_inf hκ, inv_one, mul_one]
        have e2 : X.j h g * dg t' = (X.j h (g * κ⁻¹) * dg t') * X.j h κ := by
          rw [mul_assoc, ← hcomm, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
        rw [e2, co_lev h1 X.c _ (hLev _) hκj, ← e1, hA _ hoff hoff1]
      · right
        have hg' : g = u * (σ * κ) := by rw [← mul_assoc, ← hgσ, inv_mul_cancel_right]
        refine ⟨u, σ * κ, r', hu, near_mul_r (hc k m) hσ hκ hMle, hg', hr, ?_⟩
        have hAt : IsTrivialOff (S : Set (Pl k)) (σ * κ) := fun w hw => by
          rw [map_mul, hσ.2.1 w hw, hκ.2.1 w hw, mul_one]
        have hlr : lastRow₄ (dg t * (σ * κ)) = lastRow₄ g := by
          rw [lastRow_dg_mul_of_last_eq_one hm t htl, hg', TestVectorSupport.lastRow_unipotent_mul₁₀ hm hu]
        rw [hAF _ hAt, if_pos (by rw [hlr]; exact hcut)]
        have e1 : glInfiniteComponent (σ * κ) = glInfiniteComponent σ := by rw [map_mul, TestVectorSupport.near_inf hκ, mul_one]
        rw [e1, map_mul, mul_assoc, hcomm, ← mul_assoc, co_lev h1 X.c _ (hLev _) hκj, hB _ hoff hoff1]
    · left
      rw [hAF g hg, if_neg hcut]
  · subst hP
    have hq : IsUnipotentFromRow l ((jE (glInfiniteComponent g))⁻¹ * g) := by rw [hl]; exact ((hm (Ad k) m).z0 _).2.2.2.2.1
    rcases hS k k' m n X h V φ ε v S M e l T hst.eps hst.ki hss.kf hV g hg hq with
      hA | ⟨u, σ, r', hu, hσ, hgσ, hr, hB⟩
    · left
      rw [hAF g hg, if_pos trivial, hA _ hoff hoff1]
    · right
      exact ⟨u, σ, r', hu, hσ, hgσ, hr, by rw [hAF σ hσ.2.1, if_pos trivial, hB _ hoff hoff1]⟩

end GeneralLinearForms.Proofs₂.TestFunctionSupport
