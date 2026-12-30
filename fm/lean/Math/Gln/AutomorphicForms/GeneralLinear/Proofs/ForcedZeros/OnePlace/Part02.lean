import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.UnipotentComponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroOnePlaceSecond
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v2 GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem exists_idele_trivial_at_place (hb : AdeleComponentProperties k) (v : Pl k) (a : (Ad k)ˣ) : ∃ a' : (Ad k)ˣ, pinf a'.val = pinf a.val ∧ pv v a'.val = 1 ∧ ∀ u, u ≠ v → pv u a'.val = pv u a.val := by
  have hα : pv v a.val * pv v (a⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hα' : pv v (a⁻¹).val * pv v a.val = 1 := by rw [mul_comm]; exact hα
  have key : ∀ x y : v.adicCompletion k, x * y = 1 → (1 + ev v (x - 1)) * (1 + ev v (y - 1)) = (1 : Ad k) := by
    intro x y hxy
    apply hb.ext
    · simp [(hb.ev v _).1]
    · intro u
      by_cases hu : u = v
      · subst hu; simp [(hb.ev u _).2.1, hxy]
      · simp [(hb.ev v _).2.2 u hu]
  let w : (Ad k)ˣ := ⟨1 + ev v (pv v (a⁻¹).val - 1), 1 + ev v (pv v a.val - 1), key _ _ hα', key _ _ hα⟩
  refine ⟨a * w, ?_, ?_, fun u hu => ?_⟩
  · show pinf (a.val * (1 + ev v (pv v (a⁻¹).val - 1))) = _
    simp [(hb.ev v _).1]
  · show pv v (a.val * (1 + ev v (pv v (a⁻¹).val - 1))) = _
    rw [map_mul, map_add, map_one, (hb.ev v _).2.1, add_sub_cancel, hα]
  · show pv u (a.val * (1 + ev v (pv v (a⁻¹).val - 1))) = _
    simp [(hb.ev v _).2.2 u hu]

theorem map_root_val {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (t : Fin m → Rˣ) (i : Fin m) :
    f (rt t i).val = (rt (fun j => Units.map f.toMonoidHom (t j)) i).val := by
  unfold rt
  split_ifs with h
  · rw [Units.val_mul, Units.val_mul, map_mul, ← map_inv]; rfl
  · simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ForcedZeros.CompactMeanFamily := by
  intro hb _ hc hm hom k _ _ _ m v S t ε ε' M M' M₀ K W₀ A c B r₁ hv hF hC
  have hCm := hc k m
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hC.bd 1)
  have hgt : gv v (dg t : G k m) = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hm v t hF.tv
  have h1 : ∀ g : G k m, gv v g = 1 → factoredIntegrandTerm v A c 0 g = A g * r₁ := fun g hg => by
    unfold factoredIntegrandTerm; rw [if_pos rfl, awayFromPlace_eq_self_of_component_eq_one hCm v g hg, hg, hC.one.2]
  have ga0 : ∀ N, Ga 0 N M₀ (B * K N) (factoredIntegrandTerm v A c 0) := by
    intro N y s o hy ho
    have hK := (hF.ga N).1
    have nn : 0 ≤ B * K N * ∏ i : Fin m with 0 ≤ i.val ∧ i.val < m, gz N M₀ (rt s i).val :=
      mul_nonneg (mul_nonneg hB0 hK) (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _)
    choose s' hs1 hs2 hs3 using fun i => exists_idele_trivial_at_place (hb k) v (s i)
    set σ : Fin m → (v.adicCompletion k)ˣ := fun i => Units.map (pv v).toMonoidHom (s i) with hσ
    have hgv : gv v (y * dg s * o) = gv v y * dg σ * gv v o := by
      rw [map_mul, map_mul]; congr 2
      exact ((hm (Ad k) m).map _ (pv v)).2.2.1 s
    have hcv : c (gv v (y * dg s * o)) = c (dg σ) := by
      rw [hgv, hC.inK _ _ ((hom k m).ko _ o ho v), hC.inN _ _ (unipotent_localComponent_of_unipotent₂ v y hy)]
    unfold factoredIntegrandTerm
    rw [if_pos rfl, hcv, norm_mul]
    by_cases hc0 : c (dg σ) = 0
    · rw [hc0, norm_zero, mul_zero]; exact nn
    have hroot := hC.sup σ hc0
    have hdg : awayFromPlace v (dg s : G k m) = dg s' := by
      apply hCm.ext
      · rw [archComponent_ofv hCm]
        show GeneralLinearGroup.map pinf (dg s) = GeneralLinearGroup.map pinf (dg s')
        rw [((hm (Ad k) m).map _ pinf).2.2.1, ((hm (Ad k) m).map _ pinf).2.2.1]
        congr 1; funext i; exact Units.ext (hs1 i).symm
      · intro u
        by_cases hu : u = v
        · subst hu; rw [localComponent_ofv_eq_one hCm, TestFunctionSupport.localComponent_diagonalGL_eq_one hm u s' hs2]
        · rw [localComponent_awayFromPlace_of_ne hCm v u hu]
          show GeneralLinearGroup.map (pv u) (dg s) = GeneralLinearGroup.map (pv u) (dg s')
          rw [((hm (Ad k) m).map _ (pv u)).2.2.1, ((hm (Ad k) m).map _ (pv u)).2.2.1]
          congr 1; funext i; exact Units.ext (hs3 i u hu).symm
    have hoo : awayFromPlace v o ∈ BoundedEntriesSet₂ (cR k m) := by
      have hone : ∀ (x : G k m) (a b : Fin m), x.val a b ∈ box (cR k m) → (awayFromPlace v x).val a b ∈ box (cR k m) := by
        intro x a b hx
        refine ⟨?_, fun u => ?_⟩
        · show ‖(glInfiniteComponent (awayFromPlace v x)).val a b‖ ≤ _
          rw [archComponent_ofv hCm]; exact hx.1
        · show ‖(gv u (awayFromPlace v x)).val a b‖ ≤ 1
          by_cases hu : u = v
          · subst hu; rw [localComponent_ofv_eq_one hCm, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
          · rw [localComponent_awayFromPlace_of_ne hCm v u hu]; exact hx.2 u
      intro a b
      refine ⟨hone o a b (ho a b).1, ?_⟩
      have e : (awayFromPlace v o).inv = (awayFromPlace v o⁻¹).val := by
        have : (awayFromPlace v o)⁻¹ = awayFromPlace v o⁻¹ := by
          rw [inv_eq_iff_mul_eq_one, ← awayFromPlace_mul hCm, mul_inv_cancel]; exact awayFromPlace_eq_self_of_component_eq_one hCm v 1 (map_one _)
        rw [← this]; rfl
      rw [e]; exact hone o⁻¹ a b (ho a b).2
    have hb1 := (hF.ga N).2 (awayFromPlace v y) s' (awayFromPlace v o) (unipotent_awayFromPlace (hb k) hCm v y hy) hoo
    rw [awayFromPlace_mul hCm, awayFromPlace_mul hCm, hdg]
    have hle : ∏ i : Fin m with 0 ≤ i.val ∧ i.val < m, gz N M₀ (rt s' i).val ≤ ∏ i : Fin m with 0 ≤ i.val ∧ i.val < m, gz N M₀ (rt s i).val := by
      refine Finset.prod_le_prod₀ (fun _ _ => decayWeight_nonneg₃ _ _ _) fun i _ => ?_
      have ep : pinf (rt s' i).val = pinf (rt s i).val := by
        rw [map_root_val pinf, map_root_val pinf]; congr 3; funext j; exact Units.ext (hs1 j)
      have eu : ∀ u, u ≠ v → pv u (rt s' i).val = pv u (rt s i).val := fun u hu => by
        rw [map_root_val (pv u), map_root_val (pv u)]; congr 3; funext j; exact Units.ext (hs3 j u hu)
      have ev1 : pv v (rt s' i).val = 1 := by
        rw [map_root_val (pv v)]
        have : (fun j => Units.map (pv v).toMonoidHom (s' j)) = fun _ => 1 := funext fun j => Units.ext (hs2 j)
        rw [this]; unfold rt; split_ifs <;> simp
      unfold gz
      by_cases hI : IsIntegralAdele₂ (M₀.val * (rt s' i).val)
      · have hI' : IsIntegralAdele₂ (M₀.val * (rt s i).val) := by
          intro u
          by_cases hu : u = v
          · subst hu
            have h2 := hI u
            rw [map_mul, ev1, mul_one] at h2
            rw [map_mul, norm_mul, map_root_val (pv u)]
            exact mul_le_one₀ h2 (norm_nonneg _) (hroot i)
          · have h2 := hI u
            rwa [map_mul, eu u hu, ← map_mul] at h2
        rw [if_pos hI, if_pos hI', ep]
      · rw [if_neg hI]; split_ifs
        · positivity
        · exact le_rfl
    calc ‖A (awayFromPlace v y * dg s' * awayFromPlace v o)‖ * ‖c (dg σ)‖ ≤ (K N * ∏ i : Fin m with 0 ≤ i.val ∧ i.val < m, gz N M₀ (rt s' i).val) * B :=
          mul_le_mul hb1 (hC.bd _) (norm_nonneg _) ((norm_nonneg _).trans hb1)
      _ ≤ (K N * ∏ i : Fin m with 0 ≤ i.val ∧ i.val < m, gz N M₀ (rt s i).val) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK) hB0
      _ = _ := by ring
  refine ⟨fun p hp N => ?_, ga0, fun y g hy => ?_, fun g hg => ?_, fun σ hσ => ?_⟩
  · by_cases hp0 : p = 0
    · subst hp0; exact ⟨_, _, ga0 N⟩
    · refine ⟨1, 0, fun y s o _ _ => ?_⟩
      unfold factoredIntegrandTerm; rw [if_neg hp0]; simp
  · unfold factoredIntegrandTerm
    rw [if_pos rfl, if_pos rfl, awayFromPlace_mul hCm, map_mul, hC.inK _ _ (hy.2.2 v).1]
    congr 1
    refine hF.kin _ _ ⟨by rw [archComponent_ofv hCm]; exact hy.1, fun u hu => ?_, fun u => ?_⟩
    · by_cases huv : u = v
      · subst huv; exact localComponent_ofv_eq_one hCm u y
      · rw [localComponent_awayFromPlace_of_ne hCm v u huv]
        refine hy.2.1 u fun h => hu fun h' => h ?_
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 h') with h'' | h''
        · exact absurd h'' huv
        · exact h''
    · by_cases huv : u = v
      · subst huv; rw [localComponent_ofv_eq_one hCm]; exact ⟨one_mem _, fun a b => by simp⟩
      · rw [localComponent_awayFromPlace_of_ne hCm v u huv]; exact hy.2.2 u
  · have e : gv v (dg t * g) = 1 := by rw [map_mul, hgt, one_mul]; exact hg v hv
    rcases hF.supp g hg with h0 | ⟨u, σ, r, hu, hσ, hgσ, hr, hval⟩
    · left; rw [h1 _ e, h0, zero_mul]
    · right
      refine ⟨u, σ, r, hu, hσ, hgσ, hr, ?_⟩
      have e' : gv v (dg t * σ) = 1 := by rw [map_mul, hgt, one_mul]; exact hσ.2.1 v hv
      rw [h1 _ e', hval]; ring
  · have e' : gv v (dg t * σ) = 1 := by rw [map_mul, hgt, one_mul]; exact hσ.2.1 v hv
    rw [h1 _ e', norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.one.1.le]
    have := hF.low σ hσ
    have hr := hC.one.1
    nlinarith

end GeneralLinearForms.Proofs₂.ForcedZeroOnePlaceSecond
