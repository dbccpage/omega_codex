import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CoordinateChange

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

variable {A : Arith X} (T : Pre A) (f : CrossedProductGroup A)

def placeToConjugate (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omS f c)
    rw [show algebraMap (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) (omS f c) =
      (algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem mem_conjBarePretower_geomGroup_iff (d : X.F) : d ∈ (conjBarePretower T.toPre0 f).D ↔ (omK A f).symm d ∈ T.D := by
  show CrossedProductTowers.CrossedProductGroup.inl d ∈ omE T.toPre0 f ↔ CrossedProductTowers.CrossedProductGroup.inl _ ∈ T.E
  rw [mem_conjActingGroup_iff, inv_conj_inl_eq_inl_kernelConjAut_symm]

theorem extendedAction_eq_act_of_inl_mem {T : Pre0 A} {d : X.F} (h : CrossedProductTowers.CrossedProductGroup.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := dif_pos h

theorem extendedAction_eq_self_of_inl_not_mem {T : Pre0 A} {d : X.F} (h : CrossedProductTowers.CrossedProductGroup.inl d ∉ T.E) (z : T.KK) :
    T.a d z = z := dif_neg h

theorem conjBarePretower_extendedAction (d : X.F) (z : T.KK) : (conjBarePretower T.toPre0 f).a d z = T.a ((omK A f).symm d) z := by
  by_cases h : CrossedProductTowers.CrossedProductGroup.inl d ∈ omE T.toPre0 f
  · have h' : CrossedProductTowers.CrossedProductGroup.inl ((omK A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjAut_symm, ← mem_conjActingGroup_iff]; exact h
    have e1 : ((conjSubgroupEquiv T.toPre0 f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm]
      exact inv_conj_inl_eq_inl_kernelConjAut_symm A f d
    exact (extendedAction_eq_act_of_inl_mem (T := conjBarePretower T.toPre0 f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (extendedAction_eq_act_of_inl_mem h' z).symm)
  · have h' : CrossedProductTowers.CrossedProductGroup.inl ((omK A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjAut_symm, ← mem_conjActingGroup_iff]; exact h
    exact (extendedAction_eq_self_of_inl_not_mem (T := conjBarePretower T.toPre0 f) h z).trans (extendedAction_eq_self_of_inl_not_mem h' z).symm

theorem conjSubgroupAction_place_mem_orbit : ∃ S : Finset (Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) (e : omE T.toPre0 f), (e : CrossedProductGroup A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupAction T.toPre0 f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omE T.toPre0 f,
      (d : CrossedProductGroup A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupAction T.toPre0 f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToConjugate T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : CrossedProductGroup A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he1]
  have k2 : (conjSubgroupEquiv T.toPre0 f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquiv T.toPre0 f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfConjugate T f O) _ k1 k2 he3
  refine ⟨placeToConjugate T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquiv T.toPre0 f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply]; simp [hd1]
  · have e2 := conjSubgroupAction_iso T.toPre0 f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre A) (f : CrossedProductGroup A)

theorem conjSubgroup_eq_inl_conj_left (e : omE T.toPre0 f) (he : (e : CrossedProductGroup A).right = 1) :
    (e : CrossedProductGroup A) = CrossedProductTowers.CrossedProductGroup.inl (omK A f (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : CrossedProductGroup A).left) := by
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : CrossedProductGroup A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he]
  have k2 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : CrossedProductGroup A) =
      CrossedProductTowers.CrossedProductGroup.inl (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : CrossedProductGroup A).left :=
    CrossedProductTowers.CrossedProductGroup.ext rfl (by rw [k1]; rfl)
  rw [← conj_inl_eq_inl_kernelConjAut, ← k2, conjSubgroupEquiv_symm]
  group

theorem conjSubgroupAction_stabiliser_mem_cusp_group (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : ∃ (c : Fin X.n) (t : X.F),
    ∀ e : omE T.toPre0 f, (e : CrossedProductGroup A).right = 1 → (∀ z, z ∈ O.1 ↔ conjSubgroupAction T.toPre0 f e z ∈ O.1) →
      (e : CrossedProductGroup A).left ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, ht⟩ := T.cusp (placeOfConjugate T f O)
  obtain ⟨e0, he0, he1, he2⟩ := A.marked c
  obtain ⟨t1, ht1⟩ := he2 f.right
  refine ⟨c, omK A f t * f.left * t1, fun e he hst => ?_⟩
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : CrossedProductGroup A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he]
  have k2 := ht _ k1 hst
  rw [conjSubgroup_eq_inl_conj_left T f e he, CrossedProductTowers.CrossedProductGroup.left_inl]
  have k4 := continuous_hom_map_mem_procyclic (omK A f).toMonoidHom (continuous_kernelConjAut A f) _ _ k2
  have k5 : (omK A f).toMonoidHom (t * X.x c * t⁻¹) = (omK A f t * f.left * t1) *
      e0 (Multiplicative.ofAdd ((A.u f.right : ℤ_[p]ˣ) : ℤ_[p])) *
      (omK A f t * f.left * t1)⁻¹ := by
    simp only [MulEquiv.coe_toMonoidHom, kernelConjAut_apply, map_mul, map_inv, ht1]
    group
  rw [k5] at k4
  have k6 := continuous_hom_map_mem_procyclic (MulAut.conj (omK A f t * f.left * t1)).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) _ _ (padicHom_mem_procyclic_apply_one e0 he0
      ((A.u f.right : ℤ_[p]ˣ) : ℤ_[p]))
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, he1] at k6
  exact mem_procyclic_trans₃ _ _ _ k6 k4

def conjugatePretower₂ : Pre A where
  toPre0 := conjBarePretower T.toPre0 f
  ram := conjSubgroupAction_place_mem_orbit T f
  cusp := conjSubgroupAction_stabiliser_mem_cusp_group T f

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (A : Arith X)

def ConjugateCharacterRel (f : CrossedProductGroup A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v, (omK A f v ∈ V' ↔ v ∈ V) ∧ w' (omK A f v) = chi p (omS f) * omS f • w v

theorem mem_weightOneHoms_of_conjugateCharacterRel₄ (f : CrossedProductGroup A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hVo : IsOpen (V : Set X.F)) (hw : w ∈ WeightOneHoms₃ A V) : w' ∈ WeightOneHoms₃ A V' := by
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  have hw' : ∀ v', w' v' = chi p (omS f) * omS f • w ((omK A f).symm v') := fun v' => by
    rw [← (hr _).2, MulEquiv.apply_symm_apply]
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p (omS f) * omS f • y :=
      continuous_const.mul (galoisExtendCompletion_continuous (omS f))
    refine ContinuousOn.congr (f := fun v' => chi p (omS f) * omS f • w ((omK A f).symm v')) ?_
      fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp (continuous_kernelConjAut_symm A f).continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · obtain ⟨W, hW, hW1⟩ := om_openSubgroupConj A f⁻¹ V hVo
    refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W,
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun u hu v' hv' => ?_⟩
    have hv : (omK A f).symm v' ∈ V := (hV' v').1 hv'
    have hu0 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by
      have h := hu.1
      have h' : (omS f)⁻¹ * (u : padicAbsGaloisGroup p) * (omS f)⁻¹⁻¹ ∈ U := h
      rw [inv_inv] at h'
      simpa [omS] using h'
    obtain ⟨k1, k2⟩ := hU1 _ hu0 _ hv
    have hj : (f⁻¹ * CrossedProductTowers.CrossedProductGroup.inr u * f⁻¹⁻¹).left ∈ V := hW1 u hu.2
    have key0 : (omK A f).symm (A.ρ1 u v') =
        omK A (f⁻¹ * CrossedProductTowers.CrossedProductGroup.inr u * f⁻¹⁻¹) ((omK A f).symm v') := by
      apply CrossedProductTowers.CrossedProductGroup.inl_injective (A := A)
      rw [← inv_conj_inl_eq_inl_kernelConjAut_symm, ← conj_inl_eq_inl_kernelConjAut, ← inv_conj_inl_eq_inl_kernelConjAut_symm, CrossedProductTowers.CrossedProductGroup.inl_aut]
      group
    have hr : (f⁻¹ * CrossedProductTowers.CrossedProductGroup.inr u * f⁻¹⁻¹).right = f.right⁻¹ * u * f.right := by simp
    have key : (omK A f).symm (A.ρ1 u v') = (f⁻¹ * CrossedProductTowers.CrossedProductGroup.inr u * f⁻¹⁻¹).left *
        A.ρ1 (f.right⁻¹ * u * f.right) ((omK A f).symm v') * ((f⁻¹ * CrossedProductTowers.CrossedProductGroup.inr u * f⁻¹⁻¹).left)⁻¹ := by
      rw [key0, kernelConjAut_apply, hr]
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k1) (V.inv_mem hj)
    · rw [hw', key, additive_conj_eq₃ V w ha _ _ hj k1, k2, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul]
      have e2 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) = (omS f)⁻¹ * u * omS f := by simp [omS]
      rw [e2, chi_inv_mul_mul_conj, show omS f * ((omS f)⁻¹ * (u : padicAbsGaloisGroup p) * omS f) = u * omS f by group]
      ring

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (A : Arith X)

theorem conjConstantsAut_inv (f : CrossedProductGroup A) : omS f⁻¹ = (omS f)⁻¹ := by simp [omS]

theorem conjAut_inv_apply (f : CrossedProductGroup A) (x : X.F) : omK A f⁻¹ x = (omK A f).symm x := by
  apply CrossedProductTowers.CrossedProductGroup.inl_injective (A := A)
  rw [← conj_inl_eq_inl_kernelConjAut, inv_inv, inv_conj_inl_eq_inl_kernelConjAut_symm]

theorem conjugateCharacterRel_inv₅ (f : CrossedProductGroup A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w') :
    ConjugateCharacterRel A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omK A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [conjAut_inv_apply, conjConstantsAut_inv, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel₅ (f : CrossedProductGroup A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omK A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omK A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_kernelConjAut_symm A f)

theorem mem_weightOneHoms_iff_of_conjugateCharacterRel₄ (f : CrossedProductGroup A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ WeightOneHoms₃ A V' ↔ w ∈ WeightOneHoms₃ A V :=
  ⟨mem_weightOneHoms_of_conjugateCharacterRel₄ A f⁻¹ V' V w' w (conjugateCharacterRel_inv₅ A f V V' w w' hr) (isOpen_of_conjugateCharacterRel₅ A f V V' w w' hr hV),
    mem_weightOneHoms_of_conjugateCharacterRel₄ A f V V' w w' hr hV⟩

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre A) (f : CrossedProductGroup A)

theorem conjugatePretower_coordinate₂ : ((conjugatePretower₂ T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_conjAut_symm₂ (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omK A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omK A f).symm v') :=
  ⟨hl.1.comp (continuous_kernelConjAut_symm A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omK A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omK A f v) :=
  ⟨hl.1.comp (continuous_kernelConjAut A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem conjugatePretower_extendedAction (d : X.F) (z : T.KK) : (conjugatePretower₂ T f).a d z = T.a ((omK A f).symm d) z := conjBarePretower_extendedAction T f d z

theorem isDifferential_conjugatePretower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : T.IsFormOfHom₃ V w g) : (conjugatePretower₂ T f).IsFormOfHom₃ V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omS f) * omS f • c i, fun v' => P ((omK A f).symm v'),
    fun i => isHom_comp_conjAut_symm₂ f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjugatePretower₂ T f).KK) (iF' := (conjugatePretower₂ T f).iF) (iK' := (conjugatePretower₂ T f).iK) hE hN (omS f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjugatePretower₂ T f).x (conjugatePretower_coordinate₂ T f).symm T.a (conjugatePretower₂ T f).a (T.D ⊓ V) ((conjugatePretower₂ T f).D ⊓ V') (omK A f).symm
      (fun d hd => ⟨(mem_conjBarePretower_geomGroup_iff T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_extendedAction T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem isDifferential_of_conjugatePretower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : (conjugatePretower₂ T f).IsFormOfHom₃ V' w' g) : T.IsFormOfHom₃ V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omS f)⁻¹ * (omS f)⁻¹ • c i, fun v => P (omK A f v),
    fun i => om_isHomComp f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjugatePretower₂ T f).KK) (KK' := T.KK) (iF := (conjugatePretower₂ T f).iF) (iK := (conjugatePretower₂ T f).iK) hE hN (omS f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjugatePretower₂ T f).x T.x (conjugatePretower_coordinate₂ T f) (conjugatePretower₂ T f).a T.a ((conjugatePretower₂ T f).D ⊓ V') (T.D ⊓ V) (omK A f)
      (fun d hd => ⟨(mem_conjBarePretower_geomGroup_iff T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjugatePretower_extendedAction T f (omK A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omK A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugatePretower_tower₂ (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : Ctx p} {A : Arith X} (T : Pre A) (f : CrossedProductGroup A)
    (hT : T.Tower) : (conjugatePretower₂ T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omK A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRel A f V V' w fun v' => chi p (omS f) * omS f • w ((omK A f).symm v') :=
    fun w v => ⟨by
      show (omK A f).symm (omK A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omS f) * omS f • w ((omK A f).symm (omK A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel₅ A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (conjugatePretower₂ T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (mem_weightOneHoms_iff_of_conjugateCharacterRel₄ A f V V' w _ (hr w) hV).2 hw, isDifferential_conjugatePretower T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omS f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem conjugate_tower_branch_property {X : Ctx p} {A : Arith X} (T : Pre A) (f : CrossedProductGroup A) (hT : T.Br) : (conjugatePretower₂ T f).Br := by
  obtain ⟨O, d, hd, h1, h2⟩ := hT
  refine ⟨placeToConjugate T f O, omK A f d, fun h => hd ((omK A f).injective (h.trans (map_one _).symm)),
    (mem_conjBarePretower_geomGroup_iff T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact h1), fun z => (h2 z).trans ?_⟩
  exact iff_of_eq (congrArg (fun y => y ∈ O.1) ((conjugatePretower_extendedAction T f (omK A f d) z).trans
    (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omK A f) d))).symm)

theorem conj_main (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : ConjugationStatement p := by
  intro X A T f
  refine ⟨conjugatePretower₂ T f, (RingEquiv.refl T.KK : T.KK ≃+* (conjugatePretower₂ T f).KK), fun s => ?_, (conjugatePretower_coordinate₂ T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, conjugatePretower_tower₂ hE hN T f, conjugate_tower_branch_property T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omE T.toPre0 f ↔ _
    rw [mem_conjActingGroup_iff, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm T.toPre0 f e'
    have h2 : f⁻¹ * (e' : CrossedProductGroup A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquiv T.toPre0 f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRel A f V V' w w' := fun v => hrel v (omK A f v) (conj_inl_eq_inl_kernelConjAut A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel₅ A f V V' w w' hr hV, mem_weightOneHoms_iff_of_conjugateCharacterRel₄ A f V V' w w' hr hV,
      fun g => ⟨isDifferential_of_conjugatePretower T f hE hN V V' w w' hr g, isDifferential_conjugatePretower T f hE hN V V' w w' hr g⟩⟩

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem logFormPullback_sums_eq_at_embedding (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g g' : Fin m → T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g') :
    ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC), (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK),
      LinearIndependent (Qb p) g → ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∑ i, G.io (a i) * io (g i) = ∑ i, G.io (a' i) * io (g' i) := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, hEv⟩ := (hP X A T).1 V hV
  obtain ⟨h1, h2⟩ := (hP X A T).2 n G io hs hx
  obtain ⟨k, hk⟩ := (h2 L x0 F hL D hxL hD).1
  refine ⟨n, G, io, h1, mul_right_cancel₀ hk ?_⟩
  rw [← (H n G io q L x0 F hL D hs hx hxL hD hEv).2 k, ← (H' n G io q L x0 F hL D hs hx hxL hD hEv).2 k]

theorem logFormPullbackAt_function_unique₃ (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {g g' : T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g])
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g']) : g = g' := by
  obtain ⟨n, G, io, -, h⟩ := logFormPullback_sums_eq_at_embedding hP T hV H H'
  exact io.injective (by simpa using h)

theorem logFormPullbackAt_coeff_unique₄ (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g)
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g) : a = a' := by
  obtain ⟨n, G, io, h1, h⟩ := logFormPullback_sums_eq_at_embedding hP T hV H H'
  exact sub_eq_zero.1 (h1 m (a - a') g hg (by simp [sub_mul, Finset.sum_sub_distrib, h]))

theorem derivation_eq_zero_of_coordinate_eq_zero₃ (hP : Pnt_Cut p) (T : Pre0 A) (Dx δ : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1)
    (h0 : δ T.x = 0) (z : T.KK) : δ z = 0 := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, -⟩ := (hP X A T).1 ⊤ isOpen_univ
  have h2 := ((hP X A T).2 n G io hs hx).2
  obtain ⟨L', x1, F', hL', D', hLL, hB, hD', -⟩ := (h2 L x0 F hL D hxL hD).2.1 {z}
  obtain ⟨⟨k, hk⟩, -, -, hch⟩ := h2 L' x1 F' hL' D' (hLL hxL) hD'
  have hz := hB z (Finset.mem_singleton_self z)
  have e := (hch Dx h1 z hz k).symm.trans (hch (Dx + δ) (by simp [h1, h0]) z hz k)
  simpa using io.injective (mul_right_cancel₀ hk e)

theorem derivation_act_coordinate_ne_zero₃ (hP : Pnt_Cut p) (T : Pre0 A) (Dx : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1) (e : T.E) :
    Dx (T.act e T.x) ≠ 0 := by
  let φ : T.KK ≃+* T.KK := T.act e
  have hφ : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK ((omS (e : CrossedProductGroup A)).symm s)) = algebraMap (Qb p) T.KK s :=
    fun s => (T.semi e _).trans (congrArg _ ((omS (e : CrossedProductGroup A)).apply_symm_apply s))
  let l : T.KK →ₗ[Qb p] T.KK :=
    { toFun := fun z => φ (Dx (φ.symm z))
      map_add' := fun a b => by simp
      map_smul' := fun s z => by
        rw [Algebra.smul_def, map_mul, ← hφ s, φ.symm_apply_apply, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hφ, RingHom.id_apply, Algebra.smul_def] }
  let D' : Derivation (Qb p) T.KK T.KK := Derivation.mk' l fun a b => by simp [l]
  have h2 : D' (φ T.x) = 1 := by simp [D', l, h1]
  have h3 := derivation_eq_zero_of_coordinate_eq_zero₃ hP T Dx (D' - D' T.x • Dx) h1 (by simp [h1]) (φ T.x)
  intro h
  have h4 : Dx (φ T.x) = 0 := h
  simp [h2, h4] at h3

theorem conjAut_symm_mem_geomGroup_iff (T : Pre0 A) (e : T.E) (d : X.F) : (omK A e).symm d ∈ T.D ↔ d ∈ T.D := by
  show CrossedProductTowers.CrossedProductGroup.inl _ ∈ T.E ↔ CrossedProductTowers.CrossedProductGroup.inl d ∈ T.E
  rw [← inv_conj_inl_eq_inl_kernelConjAut_symm, T.E.mul_mem_cancel_right e.2, T.E.mul_mem_cancel_left (T.E.inv_mem e.2)]

theorem extendedAction_act_comm (T : Pre0 A) (e : T.E) (d : X.F) (z : T.KK) :
    T.a d (T.act e z) = T.act e (T.a ((omK A e).symm d) z) := by
  by_cases h : CrossedProductTowers.CrossedProductGroup.inl d ∈ T.E
  · have h' : CrossedProductTowers.CrossedProductGroup.inl ((omK A e).symm d) ∈ T.E := (conjAut_symm_mem_geomGroup_iff T e d).2 h
    rw [extendedAction_eq_act_of_inl_mem h, extendedAction_eq_act_of_inl_mem h', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← inv_conj_inl_eq_inl_kernelConjAut_symm]; group
  · rw [extendedAction_eq_self_of_inl_not_mem h, extendedAction_eq_self_of_inl_not_mem fun h' => h ((conjAut_symm_mem_geomGroup_iff T e d).1 h')]

theorem om_logFormPullbackAt_E (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (T : Pre0 A) (e : T.E) {V V' : Subgroup X.F}
    (hV : ∀ v ∈ V', (omK A e).symm v ∈ V) {h m : ℕ} {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]}
    {a : Fin m → ℂ_[p]} {g : Fin m → T.KK} (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) :
    LogFormPullbackAt p (T.act e T.x) T.a (T.D ⊓ V' : Subgroup X.F) (fun i => chi p (omS (e : CrossedProductGroup A)) * omS (e : CrossedProductGroup A) • c i)
      (fun d => P ((omK A e).symm d)) (fun i => omS (e : CrossedProductGroup A) • a i) fun i => T.act e (g i) :=
  logFormPullbackAt_semilinear_transport hE hN (omS (e : CrossedProductGroup A)) (T.act e) (T.semi e) T.x T.a T.a (T.D ⊓ V : Subgroup X.F)
    (T.D ⊓ V' : Subgroup X.F) (omK A e).symm
    (fun d hd => ⟨(conjAut_symm_mem_geomGroup_iff T e d).2 hd.1, hV d hd.2⟩) (extendedAction_act_comm T e) c P a g H

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.OM
end
