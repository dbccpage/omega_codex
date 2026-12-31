import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Unconditional

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.GaussFieldBase

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def gl_act (H0 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (n : ℕ) : OpenInertiaAction p n where
  G := H0
  G_open := hH
  hom := (DistribMulAction.toModuleAut ℚ_[p] (padicRationalSpace p n)).comp
    ((Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).comp ((inertiaCyclotomicChar p).comp H0.subtype))

open Classical in
theorem gl_act_apply (H0 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (n : ℕ)
    (σ : padicInertiaSubgroup p) (a : padicRationalSpace p n) :
    gl_act H0 hH n σ a = (((if σ ∈ H0 then inertiaCyclotomicCharVal p σ else 1 : ℤ_[p]) : ℚ_[p])) • a := by
  show (gl_act H0 hH n).fn σ a = _
  unfold OpenInertiaAction.fn
  by_cases h : σ ∈ H0
  · rw [dif_pos (show σ ∈ (gl_act H0 hH n).G from h), if_pos h]; rfl
  · rw [dif_neg (show σ ∉ (gl_act H0 hH n).G from h), if_neg h]; simp

def gl_c (d : ℕ) (j : Fin (d + 1)) : padicRationalSpace p (d + 1 + 0) →+ ℂ_[p] where
  toFun a := algebraMap ℚ_[p] ℂ_[p] (a (Fin.castAdd 0 j))
  map_zero' := by simp
  map_add' a b := by simp

theorem gl_c_apply (d : ℕ) (j : Fin (d + 1)) (a : padicRationalSpace p (d + 1 + 0)) :
    gl_c d j a = algebraMap ℚ_[p] ℂ_[p] (a (Fin.castAdd 0 j)) := rfl

theorem gl_HT (H0 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (d : ℕ) :
    openActionHodgeTateData p d 0 (gl_act H0 hH (d + 1 + 0)) (gl_c d) Fin.elim0 := by
  classical
  refine ⟨fun σ a ha i => ?_, fun a => ?_, fun j => ?_, fun l => l.elim0, fun a ha => ?_,
    fun σ hσ j a => ?_, fun σ _ l => l.elim0, fun lc lu h => ⟨?_, funext fun l => l.elim0⟩⟩
  · rw [gl_act_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (ha i)
  · simp_rw [gl_act_apply]
    suffices h : Continuous fun σ : padicInertiaSubgroup p => (if σ ∈ H0 then inertiaCyclotomicCharVal p σ else 1 : ℤ_[p]) from
      (continuous_subtype_val.comp h).smul continuous_const
    refine Continuous.if (fun x hx => ?_) inertiaCyclotomicChar_cont continuous_const
    have hc : IsClopen (H0 : Set (padicInertiaSubgroup p)) := ⟨H0.isClosed_of_isOpen hH, hH⟩
    have : frontier {x : padicInertiaSubgroup p | x ∈ H0} = ∅ := hc.frontier_eq
    rw [this] at hx
    exact hx.elim
  · exact (continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_apply _)
  · funext i
    have h := ha i
    rw [gl_c_apply] at h
    exact (algebraMap ℚ_[p] ℂ_[p]).injective (h.trans (map_zero _).symm)
  · rw [gl_act_apply, if_pos (show σ ∈ H0 from hσ), gl_c_apply, gl_c_apply, Pi.smul_apply, smul_eq_mul,
      map_mul]
    congr 1
    exact (padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) _).symm
  · funext j
    have h1 := h (Pi.single (Fin.castAdd 0 j) 1)
    rw [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero, Finset.sum_eq_single j] at h1
    · simpa [gl_c_apply] using h1
    · intro i _ hi
      rw [gl_c_apply, Pi.single_eq_of_ne (fun e => hi (Fin.castAdd_injective _ _ e)), map_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj

theorem gl_base (H0 : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (d : ℕ)
    (G : GaussField₂ p (d + 1)) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : MulSemiringAction Γ G.CC)
      (S : W4Base p G.CC Γ) (O : openImageBaseOver d 0 (gl_act H0 hH (d + 1 + 0)) (gl_c d) Fin.elim0 S),
      O.io = G.io ∧ S.F' = G.FF ∧
      (∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = G.θ j / G.θ 0) ∧
      (∀ (γ : Γ) k, γ • G.θ k = G.θ k) ∧ ∀ γ : Γ, (∀ x : G.CC, γ • x = x) → γ = 1 := by
  have hHT := gl_HT H0 hH d
  obtain ⟨Q⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.fld_exists (gl_act H0 hH (d + 1 + 0)) 1
  obtain ⟨⟨res, hR⟩, -, hHc, hD, -⟩ :=
    AbsoluteGrothendieck.GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (gaussFieldSettingZero G) (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open)
  exact ⟨isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open), inferInstance, isometricAutKrullTopology _, isTopologicalGroup_isometricAutFixing _, isometricAutFixingMulSemiringAction _,
    gaussFieldLeafBase G (Function.Embedding.refl _) le_rfl hHT Q res hR 0 0 one_pos hHc hD,
    gaussBaseOver G (Function.Embedding.refl _) le_rfl hHT Q res hR 0 0 one_pos hHc hD, rfl, rfl,
    fun j => rfl, fun γ k => γ.2.2 _ (gaussVariable_mem_gaussArithmeticForm G _ Q.fix_open k),
    fun γ h => Subtype.ext (RingEquiv.ext h)⟩

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
