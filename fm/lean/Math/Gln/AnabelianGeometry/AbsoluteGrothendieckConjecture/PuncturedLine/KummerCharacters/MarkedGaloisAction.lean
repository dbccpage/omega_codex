import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.LineGroupProjective

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_ratFunc_preimage_of_semilinear_lift (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p) (σ : padicAbsGaloisGroup p) (h1 : T (tt p) = tt p) (h2 : ∀ c, T (cst p c) = cst p (σ c))
    (f : RatFunc (Qb p)) : ∃ g : RatFunc (Qb p), T (algebraMap _ (RatFuncAlgClosure p) g) = algebraMap _ (RatFuncAlgClosure p) f := by
  have hP : ∀ P : Polynomial (Qb p), ∃ g : RatFunc (Qb p), T (algebraMap _ (RatFuncAlgClosure p) g) = polynomialToAlgebraicClosure p P := fun P => by
    induction P using Polynomial.induction_on with
    | C c => exact ⟨RatFunc.C (σ.symm c), by rw [polynomialToAlgebraicClosure_C]; exact (h2 _).trans (by rw [AlgEquiv.apply_symm_apply])⟩
    | add P Q hP hQ =>
      obtain ⟨a, ha⟩ := hP
      obtain ⟨b, hb⟩ := hQ
      exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩
    | monomial n c ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a * RatFunc.X, by
        rw [map_mul, map_mul, ha, pow_succ, ← mul_assoc, map_mul (polynomialToAlgebraicClosure p) _ Polynomial.X, polynomialToAlgebraicClosure_X]
        exact congrArg _ h1⟩
  obtain ⟨a, ha⟩ := hP f.num
  obtain ⟨b, hb⟩ := hP f.denom
  refine ⟨a / b, ?_⟩
  rw [map_div₀, map_div₀, ha, hb, ← RatFunc.num_div_denom f, map_div₀, RatFunc.num_div_denom]
  rfl

theorem exists_galois_conj_of_semilinear_lift (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p) (σ : padicAbsGaloisGroup p) (h1 : T (tt p) = tt p) (h2 : ∀ c, T (cst p c) = cst p (σ c))
    (γ : RatFuncAbsGaloisGroup p) : ∃ γ' : RatFuncAbsGaloisGroup p, ∀ z, γ' (T z) = T (γ z) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := T.symm.trans (γ.toRingEquiv.trans T)) fun f => ?_, fun z => ?_⟩
  · obtain ⟨g, hg⟩ := exists_ratFunc_preimage_of_semilinear_lift p T σ h1 h2 f
    show T (γ (T.symm _)) = _
    rw [← hg, T.symm_apply_apply, γ.commutes]
  · show T (γ (T.symm (T z))) = _
    rw [T.symm_apply_apply]

variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {n : ℕ} {x : Fin n → F}

theorem act1_of_ext (h : Ext p ρ1 ρ x) : Act1 p ρ1 ρ := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem marked_of_ext (h : Ext p ρ1 ρ x) : Marked p ρ x := fun c => by
  obtain ⟨e, h1, h2, h3⟩ := h.2.2.2.2 c
  refine ⟨e, h1, h2, fun σ => ?_⟩
  obtain ⟨t, ht⟩ := h3 ⟨_, (h.2.2.1 σ).1 σ.2⟩
  exact ⟨t, by rw [← h.2.2.2.1 σ ⟨_, (h.2.2.1 σ).1 σ.2⟩ rfl]; exact ht⟩

theorem isOpen_inertia_subgroup_of_act1 (h : Act1 p ρ1 ρ) : IsOpen (H0 : Set (padicInertiaSubgroup p)) := by
  have : (H0 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := Set.ext h.2.2.1
  rw [this]
  exact h.1.preimage continuous_subtype_val

theorem markedAction_of_act1 (h : Act1 p ρ1 ρ) : isJointlyContinuousAction p H0 F ρ := by
  have hc : Continuous fun σ : H0 => (⟨_, (h.2.2.1 σ).1 σ.2⟩ : G1) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine (h.2.1.comp ((hc.comp continuous_fst).prodMk continuous_snd)).congr fun q => ?_
  exact congrArg (fun f : MulAut F => f q.2) (h.2.2.2 q.1 _ rfl)

theorem ns1_of_noStableNoncuspidalClass (h : Act1 p ρ1 ρ) (hN : NoStableNoncuspidalClass p ρ x) : NoStableNoncuspidalProcyclic p ρ1 x := by
  rintro c hc hx ⟨H, h1, h2⟩
  refine hN c hc hx ⟨H.subgroupOf (padicInertiaSubgroup p) ⊓ H0, (h1.preimage continuous_subtype_val).inter (isOpen_inertia_subgroup_of_act1 p h),
    inf_le_right, fun σ hσ => ?_⟩
  rw [← h.2.2.2 σ ⟨_, (h.2.2.1 σ).1 σ.2⟩ rfl]
  exact h2 _ hσ.1

theorem puncturedLineGroupMarked_of_puncturedLineGroupType (hPi : PuncturedLineGroupType p) (hMk : Mk_Cut p) (hZ : ProPPadicPowers p) : PuncturedLineGroupMarked p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ n α β x hn hA hL
  obtain ⟨d, π, ε, h, hσ⟩ := (isLine1_iff p ρ1 x).1 hL
  obtain ⟨hP, hF, x', h1, h2⟩ := hPi F n α β x d π ε hn h
  have h' := isPi_conj p h h1
  have hE : Ext p ρ1 ρ x' := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun c => by
    obtain ⟨O, γ, hγ, hc⟩ := h'.2.2.2.2.2 c
    obtain ⟨s, hs⟩ := isConj_iff.1 hc
    obtain ⟨e, e1, e2⟩ := hZ F (π γ) hP
    refine ⟨(MulAut.conj s).toMonoidHom.comp e, (continuous_const.mul e1).mul continuous_const, by
      show s * e _ * s⁻¹ = _
      rw [e2, hs], fun σ => ?_⟩
    obtain ⟨hd, T, t1, t2, t3⟩ := hσ σ
    obtain ⟨γ', hγ'⟩ := exists_galois_conj_of_semilinear_lift p T σ t1 t2 γ
    obtain ⟨t, ht⟩ := hMk F π ε O (d c) γ γ' σ T e hP h.2.1 h.2.2.2.2.1 hγ (hd c) t1 t2 hγ' e1 e2
    refine ⟨ρ1 σ s * t * s⁻¹, ?_⟩
    rw [← hs, map_mul, map_mul, ← t3 γ γ' hγ', ht, map_inv]
    show _ = ρ1 σ s * t * s⁻¹ * (s * e _ * s⁻¹) * (ρ1 σ s * t * s⁻¹)⁻¹
    group⟩
  exact ⟨hP, hF, x', h1, h2, marked_of_ext p hE, hE, (isLine1_iff p ρ1 x').2 ⟨d, π, ε, h', hσ⟩⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
