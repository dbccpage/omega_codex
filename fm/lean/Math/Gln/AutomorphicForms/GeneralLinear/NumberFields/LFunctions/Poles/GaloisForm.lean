import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.LabelledModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Main

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds InHalfPlane fixed mat)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace Gal
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {m : ℕ}

theorem entry_le (B : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : ‖B i j‖ ≤ √(B * Bᴴ).trace.re := by
  refine Real.le_sqrt_of_sq_le ?_
  have : (B * Bᴴ).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    simp only [trace, diag, mul_apply, conjTranspose_apply, re_sum, RCLike.star_def, mul_conj', ← ofReal_pow, ofReal_re]
  rw [this]
  exact (Finset.single_le_sum (f := fun j => ‖B i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖B i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))

theorem continuous_of_trace (ρ : Γ →* unitaryGroup (Fin m) ℂ) (h : Continuous fun g => (ρ g).1.trace) : Continuous ρ := by
  refine continuous_of_continuousAt_one ρ (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_))
  have c : Continuous fun g => √(((ρ g).1 - (1 : ℂ) • 1) * ((ρ g).1 - (1 : ℂ) • 1)ᴴ).trace.re := by
    simp only [ST.trace_sub_scalar]
    have := Complex.continuous_conj.comp h
    fun_prop
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) (c.tendsto' 1 0 (by simp)))
  exact (le_of_eq (by simp)).trans (entry_le ((ρ g).1 - (1 : ℂ) • 1) i j)

variable {K : Type} [Field K] [NumberField K] (F : Flowing K Γ)

omit [IsTopologicalGroup Γ] in
theorem z_zero : F.z 0 = 1 := by simpa using F.z_add 0 0
def ph : Γ →ₜ* Γ where
  toMonoidHom := MonoidHom.mk' (fun w => F.z (-F.pos w) * w) fun w w' => by
    rw [F.pos_mul, neg_add, F.z_add, mul_assoc, mul_assoc, ← mul_assoc (F.z (-F.pos w')), (F.comm _ w).eq, mul_assoc]
  continuous_toFun := (F.z.continuous.comp F.pos.continuous.neg).mul continuous_id
theorem normOnePart_apply (w : Γ) : ph F w = F.z (-F.pos w) * w := rfl
theorem central_mul_normOnePart (w : Γ) : F.z (F.pos w) * ph F w = w := by rw [normOnePart_apply, ← mul_assoc, ← F.z_add, add_neg_cancel, z_zero, one_mul]
theorem normOnePart_central (y : ℝ) : ph F (F.z y) = 1 := by rw [normOnePart_apply, F.pos_z, ← F.z_add, neg_add_cancel, z_zero]
theorem pos_normOnePart (w : Γ) : F.pos (ph F w) = 0 := by rw [normOnePart_apply, F.pos_mul, F.pos_z, neg_add_cancel]

theorem fixed_range {B C : Type} [Group B] [Group C] (P : B →* C) (r : C →* unitaryGroup (Fin m) ℂ) : (fixed fun h : P.range => (r h).1) = fixed fun w => (r (P w)).1 :=
  congrArg (Set.finrank ℂ) (Set.ext fun _ => ⟨fun h w => h ⟨_, w, rfl⟩, fun h ⟨_, w, e⟩ => by subst e; exact h w⟩)

theorem weight_eq {C : Type} [Group C] (P : Γ →* C) (r : C →* unitaryGroup (Fin m) ℂ) (u : ℝ) :
    Set.finrank ℂ {x : Fin m → ℂ | ∀ w, (r (P w)).1 *ᵥ x = expImaginary u (F.pos w) • x} = weight r (P.comp (ph F).toMonoidHom).range (fun y => P (F.z y)) u := by
  refine congrArg _ (Set.ext fun x => ⟨fun h => ⟨?_, fun y => by simpa [F.pos_z] using h (F.z y)⟩, fun h w => ?_⟩)
  · rintro _ ⟨w, rfl⟩
    simpa [pos_normOnePart] using h (ph F w)
  · rw [← h.2, ← congrArg ((r (P (F.z (F.pos w)))).1 *ᵥ ·) (h.1 _ ⟨w, rfl⟩), mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul]
    exact congrArg (fun w => (r w).1 *ᵥ x) ((congrArg P (central_mul_normOnePart F w).symm).trans (map_mul ..))

theorem lift_eq {N : Type} [Field N] [NumberField N] [Algebra K N] [IsGalois K N] {D : Twisted.Datum K N} (cl : D.Classes) {r : D.L →* Twisted.UnitaryMatrixGroup₂ m} {Y Y' : RealIsobaricSum K} {γ γ' : Sys K}
    (h : Has Y γ) (s : D.SatLift r Y) (h' : Has Y' γ') (s' : D.SatLift r Y') : γ =ᶠ[cofinite] γ' := by
  filter_upwards [cl.ae, h.2, h'.2] with v ae a a'
  obtain ⟨Q, rfl⟩ := (s_fr K N).onto v
  obtain ⟨σ, hσ⟩ := (s_fr K N).ex Q
  obtain ⟨G, cls, -⟩ := cl.ex Q _ 1 σ (ae Q rfl).1 (by rwa [pow_one])
  exact ((s Q _ G (ae Q rfl).1 cls _).1 a).1.trans ((s' Q _ G (ae Q rfl).1 cls _).1 a').1.symm
end Gal
open Gal Twisted

theorem s_gal : St_gal := by
  intro kits whole tr K N _ _ _ _ _ _ D
  obtain ⟨M, -, L, _, _, Θ, C, -, hA, -, lab⟩ := labelled tr
  obtain ⟨Λ, c, -, hc⟩ := lab K
  have kit := kits K L Θ _ C Λ hA
  obtain ⟨F, pos, -, fr⟩ := kit.flow
  have fd := liftingCondition M
  obtain ⟨br, cl⟩ := Twisted.s_cls wreathRulesAndCycleRepresentatives_holds s_dec M fd (Twisted.s_par wreathRulesAndCycleRepresentatives_holds M fd)
  obtain ⟨Gl⟩ := Par.exists_global M fd.rules D
  let P : Λ.group →* D.L := Gl.P.comp c.toMulEquiv.toMonoidHom
  refine ⟨(P.comp (ph F).toMonoidHom).range, fun y => P (F.z y), fun v => ⟨_, F.Fr v, rfl⟩, fun y y' => (congrArg P (F.z_add y y')).trans (map_mul ..),
    fun y _ ⟨w, e⟩ => e ▸ (F.comm y _).map P, fun m r cr => ?_⟩
  obtain ⟨φ, γ₀, t, e⟩ := Gl.sys m r cr
  let ρ : Rep Λ.group m := ⟨r.comp P, continuous_of_trace _ ((φ.continuous.comp c.continuous).congr fun w => e _)⟩
  refine ⟨?_, fun Y γ h s => ?_⟩
  · rw [fixed_range]
    exact F.sharp m (ContinuousMonoidHom.comp ρ (ph F)) fun y => (congrArg ρ (normOnePart_central F y)).trans (map_one _)
  obtain ⟨Y₀, h₀, s₀⟩ := Twisted.s_sat s_dec M fd br K N D m r γ₀ ((M.aut K γ₀).2 ⟨φ, t⟩) (Gl.exact wreathRulesAndCycleRepresentatives_holds fd.well r t e)
  have k : Corresponds Λ ρ γ := corresponds_iff.2 <| (t.2.and (lift_eq (cl K N D) h₀ s₀ h s)).mono fun v a w f j => by
    rw [← a.2, ← a.1 _ ((hc v w).1 f), e, ← map_pow]; rfl
  obtain ⟨T, p, n⟩ := kit.part m ρ γ k
  refine ⟨(fr.and k).mono fun v a => ?_, T, whole K tr γ T ((fd.rules K).1.sat Y γ h).1 p, fun u => ?_⟩
  · rw [← a.2.2 _ a.1, ← F.pos_Fr]
    exact congrArg (fun w => (r w).1.charpoly.roots) ((map_mul ..).symm.trans (congrArg P (central_mul_normOnePart F _)))
  · rw [(n u).2, ← weight_eq]
    simp only [pos]; rfl

end GeneralLinearForms.Link.LFunctionPoles₂
