import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Centraliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
theorem BM_of_AN_RP : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FunctionsLinearOnLine := by
  intro an rp p _ X σ n _ _ _ _ ρ u M w w' D h
  obtain ⟨m, md⟩ := integralFamily_mem_evM rp u
  have i : ∀ q, IsUnit (ρ q) := fun q => (Group.isUnit q).map ρ
  obtain ⟨-, -, -, ln, gz, -⟩ := genusZero_CZ_holds _ n _ (ρ ∘ M.z) (cw (ev w) ρ ∘ M.z) (cw (ev w') ρ ∘ M.z) fun _ => i _
  have a : ∀ (w : WordCombination X) (c : PS p σ), ∀ D ∈ evM X σ n (evS X), ∀ D' ∈ evM X σ n (evS X), cw (ev w) (D + c • D') = cw (ev w) D + c • cw (ev w) D' := fun w c D s D' t => by
    obtain ⟨L, e⟩ := (ev_ev an w).exists_linearMap_cw_eq_evL (σ := σ) (n := n)
    rw [(e _ s).1, (e _ t).1, (e _ (add_mem s (Submodule.smul_mem _ c t))).1, map_add, map_smul]
  let t : (X.Q → Matrix n n (PS p σ)) → Fin 3 → _ := fun D => ![D ∘ M.z, cw (ev w) D ∘ M.z, cw (ev w') D ∘ M.z]
  refine ⟨fun ⟨s, Z, s0, e⟩ => ?_, fun D' c h' => ⟨⟨fun k l I => ?_, fun x y => ?_⟩, ?_⟩⟩
  · let b : Fin M.k ⊕ _ → X.Q := Sum.elim 1 (M.z ∘ .inr)
    let W : _ → Matrix n n (PS p σ) := fun j => ρ (b j)⁻¹ * (Z * ρ (b j) - s • D (b j))
    have d1 : D 1 = 0 := by simpa using h.2 1 1
    have z : ∀ j, M.z j * (b j)⁻¹ ∈ M.f.range := by
      rintro (c | c)
      · exact ⟨_, ((M.gen.1 c).1).trans (by simp [b])⟩
      · simp [b]
    have v : ∀ j q, q * (b j)⁻¹ ∈ M.f.range → s • D q = Z * ρ q - ρ q * W j := fun j q ⟨y, f⟩ => by
      have := e y
      simp only [Function.comp_apply, MonoidHom.comp_apply] at this
      rw [← mul_assoc, ← map_mul, ← f, eq_mul_inv_iff_mul_eq.1 f |>.symm, h.2, map_mul, smul_add, ← smul_mul_assoc, this, ← mul_smul_comm]
      noncomm_ring
    have st : ∀ j a q, q * (b j)⁻¹ ∈ M.f.range → X.κ a q * (b j)⁻¹ ∈ M.f.range := fun j a q ⟨y, f⟩ => by
      rw [eq_mul_inv_iff_mul_eq.1 f |>.symm, map_mul, mul_assoc]
      refine mul_mem ⟨_, M.auxiliaryFullCondition.2.1 a y⟩ ?_
      rcases j with c | c
      · simp [b]
      · exact (M.lop a none).2 c
    have g : ∀ (w : WordCombination X) j, s • cw (ev w) D (M.z j) = Z * cw (ev w) ρ (M.z j) - cw (ev w) ρ (M.z j) * W j := fun w j => by
      have m1 := ev_m_mul m Z 1
      have m2 := ev_m_mul m 1 (W j)
      have m3 := add_mem m2 (Submodule.smul_mem _ (-1) m1)
      have : cw (ev w) _ (M.z j) = 0 := Matrix.ext fun k l => funext fun I => ((ev_ev an w).cop Empty (fun x _ => x) (fun x _ => x * (b j)⁻¹ ∈ M.f.range)
        (fun a x _ r => ⟨rfl, st j a x r⟩) 0 0 _ (·.elim) (add_mem m3 (Submodule.smul_mem _ s (md D h)) k l I) (fun x _ r => congrArg (fun N : Matrix n n (PS p σ) => N k l I) (show 1 * ρ x * W j + (-1 : PS p σ) • (Z * ρ x * 1) + s • D x = 0 by simp [v j x r, ← sub_eq_add_neg])) _ 1 (z j)).trans (by simp; rfl)
      rw [a _ _ _ m3 _ (md D h), a _ _ _ m2 _ m1] at this
      simp only [Pi.add_apply, Pi.smul_apply, (ev_ev an w).cw_mul_left_right m] at this
      rw [eq_neg_of_add_eq_zero_right this]; simp [sub_eq_add_neg]
    refine (mul_eq_zero.1 ((ln.map_smul s (t D)).symm.trans (.trans ?_ (gz Z W fun c => by simp [W, b, d1])))).resolve_left s0
    congr 3
    exacts [funext fun j => v j _ (z j), funext (g w), funext (g w')]
  · exact let ⟨_, _, _, r⟩ := add_mem (md D h) (Submodule.smul_mem _ c (md D' h')) k l I; r.1
  · simp only [Pi.add_apply, Pi.smul_apply, h.2, h'.2, smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; abel
  · refine .trans ?_ ((ln.map_add (t D) (c • t D')).trans (congrArg _ (ln.map_smul c _)))
    simp only [MarkedLineFrame.dF, a _ c _ (md D h) _ (md D' h')]; rfl
theorem BL_of_AN_RP : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FramingIndependence := fun an rp p _ X σ n _ _ _ _ ρ u M D w w' h _ => (BM_of_AN_RP an rp p X σ n ρ u M w w' D h).1
end ProPGrothendieck.SurfaceGroupOuterActions.K
