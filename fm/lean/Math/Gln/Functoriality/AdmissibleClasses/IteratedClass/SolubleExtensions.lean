import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.Q
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts TPw IsTensorAt PrimeCyclicTowerLe HasFiniteLevel₅ MatchesAlmostEverywhere₂ Sol)
open SolubleTowers.N (wS IsExactInduction IsExactBaseChange₂ IsExactTensor AIx BCx TPx)
namespace A
theorem solubleStep_sup (F L X : Fld) [NumberField F] (S : SolStep F L) (T : SolStep Q0 X) : SolStep F (L ⊔ X) := by
  obtain ⟨le, fd, nm, hs⟩ := S
  obtain ⟨-, fX, nX, hX⟩ := T
  let f : Gal F →* (Gal F ⧸ (Gal L).subgroupOf (Gal F)) × (Gal Q0 ⧸ (Gal X).subgroupOf (Gal Q0)) :=
    MonoidHom.prod (QuotientGroup.mk' _) ((QuotientGroup.mk' _).comp (Subgroup.inclusion (Gal_anti (rationals_le F))))
  have hk : (Gal (L ⊔ X)).subgroupOf (Gal F) = f.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, mem_Gal_sup, MonoidHom.mem_ker]
    simp only [f, MonoidHom.prod_apply, Prod.mk_eq_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf, MonoidHom.comp_apply]
    rfl
  refine ⟨le.trans le_sup_left, fd_sup fd fX, hk ▸ inferInstance, ?_⟩
  have : ((Gal (L ⊔ X)).subgroupOf (Gal F)).Normal := hk ▸ inferInstance
  exact Group.isSolvable_of_isSolvable_injective (f := (QuotientGroup.kerLift f).comp
    (QuotientGroup.quotientMulEquivOfEq hk).toMonoidHom)
    ((QuotientGroup.kerLift_injective f).comp (QuotientGroup.quotientMulEquivOfEq hk).injective)
end A
theorem sol_refl (k : Fld) [NumberField k] : SolStep k k := by
  have e : (Gal k).subgroupOf (Gal k) = ⊤ := Subgroup.subgroupOf_self _
  refine ⟨le_rfl, inferInstance, ⟨by rw [e]; infer_instance, ?_⟩⟩
  have : Subsingleton (Gal k ⧸ (Gal k).subgroupOf (Gal k)) := by
    rw [e]; exact QuotientGroup.subsingleton_quotient_top
  infer_instance
theorem solQ : SolubleRationalExtensionFacts := by
  refine ⟨sol_refl Q0, fun X Y a b => A.solubleStep_sup Q0 X Y a b, fun k X _ S => ?_, fun F L X _ => A.solubleStep_sup F L X⟩
  have fX : FiniteDimensional ℚ X := S.2.1
  have fk : FiniteDimensional ℚ k := inferInstance
  have h1 := (SolubleTowers.twF.2.2.2.1 Q0 X k fk (rationals_le k) S).1
  rw [sup_comm] at h1
  have : FiniteDimensional ℚ (k ⊔ X : Fld) := fd_sup fk fX
  exact ⟨CharactersWithLocalConditions.nf _, SolubleTowers.twF.2.1 k _ fk h1⟩
theorem SolubleTensorProduct.tp {F k : Fld} [NumberField F] [NumberField k] (t : SolubleTensorProduct F k) : HasTensorProducts t.1 :=
  t.2 Q0 k t.1 solQ.1 (sup_eq_left.2 (rationals_le k)).symm
theorem weakTensorProductReduction_holds : WeakTensorProductReduction := fun _ k _ ⟨F, _, t⟩ => SolubleTowers.NonUnitaryCyclicLifts.weak_tensor_of_tensor SolubleTowers.M.I t.1 t.tp
theorem admissibleInClassReduction_holds : AdmissibleInClassReduction := by
  rintro s k _ a
  refine ⟨?_, fun π => CyclicBaseChange.t4A k a π⟩
  obtain ⟨F, L, _, tr, hF, hL, S⟩ := a
  refine ⟨F, inferInstance, hF, fun X K _ h sX e => SolubleTowers.M.second_assembled_auxiliary_statement F K h tr ⟨h, L ⊔ X, ?_, s.2.2.2 F L X S sX⟩⟩
  rw [e]; exact sup_le_sup_right hL _
theorem tGqUp : FieldClassAscentReduction := by
  intro sc tu k K _ n g t
  induction t with
  | refl n k => exact g
  | step n k k' k'' d s σ η C t hd ih =>
    obtain ⟨F, _, x⟩ := ih g
    exact ⟨F, inferInstance, tu F k' k'' d x (sc k' k'' d s σ η C hd)⟩
namespace A
open SolubleTowers.Tc
variable {F k K : Fld} [NumberField F] [NumberField k] [NumberField K]
theorem gal_of {N : ℕ} (p : Prim k K N) : GalOver k K := by
  obtain ⟨h, -, A, _, ξ, e, -⟩ := p
  exact SolubleTowers.ImaginaryQuadraticFields.gal_ker h ξ e
theorem inert (I : AutomorphicTensorProduct.In) (SM : StrongMultiplicityOneCoprime) (BC : TowerBaseChange) (SQ : SolubleRationalExtensionFacts) (S1 : Step1G) (A2 : AuxiliarySolubleField) {N : ℕ} (hk : F ≤ k) (c : k ≤ K) (p : Prim k K N)
    (up : ∀ (Y M K' : Fld) [NumberField M] [NumberField K'] (h : F ≤ M) (b : M ≤ K'), SolStep Q0 Y → M = k ⊔ Y → K' = K ⊔ Y →
      HasTensorProducts h ∧ IsPrimitiveLiftingStep b N)
    {X Z B : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (tB : IsTensorAt (hk.trans c) (fun w => SplitIn c (und c w)) X Z B) {w : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd (hk.trans c) (X + Z) w) (hs : SphI B w)
    (sp : ¬ SplitIn c (und c w)) : satI B w = tens (satI X w) (satI Z w) := by
  have hF : F ≤ K := hk.trans c
  have unr : UnrIn c (und c w) := by
    obtain ⟨P, hP, e⟩ := ex_pt w
    have g1 := (g P hP (by rw [← e]; exact (placeBelow_primePoint hF P hP).symm)).1
    have := ((CMBaseChange.f1 k K (gal_of p)).2.1 P hP).2 (fun x hx => g1 ⟨hx.1, Gal_anti hk hx.2⟩)
    rw [← e, placeBelow_primePoint]; exact this
  obtain ⟨Y, M, K', _, _, a, b, rfl, rfl, sY, hIne, ⟨x, ex, f1, sx⟩, ae⟩ := A2 k K c N p w unr sp
  obtain ⟨-, n₀, twK⟩ := SQ.2.2.1 K Y sY
  have hFM : F ≤ k ⊔ Y := hk.trans le_sup_left
  obtain ⟨T, st⟩ := up Y _ _ hFM b sY rfl rfl
  have hFK' : F ≤ K ⊔ Y := hF.trans a
  obtain ⟨X', -, uX', pX⟩ := BC n₀ K (K ⊔ Y) a twK X
  obtain ⟨Z', -, uZ', pZ⟩ := BC n₀ K (K ⊔ Y) a twK Z
  obtain ⟨B', -, -, pB⟩ := BC n₀ K (K ⊔ Y) a twK B
  replace uX' := (uX' uX).1
  replace uZ' := (uZ' uZ).1
  obtain ⟨B'', tB'', -⟩ := S1 F _ _ hFM b N st T X' Z' uX' uZ'
  have EQ : B' = B'' := by
    refine SM (K ⊔ Y) N p.2.1 B' B'' ?_
    filter_upwards [ae, eventually_goodPlace₂ I hFK' (X' + Z'), eventually_placeBelow₂ a (eventually_goodPlace₂ I hF (X + Z)), eventually_placeBelow₂ a (AutomorphicTensorProduct.sph_ev I B)] with x h1 h2 h3 h4 hn
    obtain ⟨s1, f1', s2⟩ := h1 hn
    have q := tB (und a x) s1 h3
    have sXZ := SolubleTowers.Tc.sph_add.1 (spherical_of_goodPlace hF h3)
    rw [(pB x q.1).2, q.2, f1', (tB'' x s2 h2).2, (pX x sXZ.1).2, (pZ x sXZ.2).2, f1', multiset_map_pow_one, multiset_map_pow_one, multiset_map_pow_one]
  subst EQ
  have gx : SolubleTowers.Gd hFK' (X' + Z') x := fun P hP e => by
    have e' : (PolarisedDeformation.pt F P hP).v = und hF w := by
      rw [e, ← ex]; exact BaseChangeAndInduction.placeUnder_trans₂ hF a x
    obtain ⟨g1, g2⟩ := g P hP e'
    have i : Ine P ≤ Gal Y := hIne P hP (by
      rw [← placeBelow_primePoint (rationals_le F) P hP, e']; exact (BaseChangeAndInduction.placeUnder_trans₂ (rationals_le F) hF w).symm)
    have sXZ := SolubleTowers.Tc.sph_add.1 g2
    have pk : und a (PolarisedDeformation.pt (K ⊔ Y) P hP).v = (PolarisedDeformation.pt K P hP).v := placeBelow_primePoint a P hP
    refine ⟨fun y hy => ?_, SolubleTowers.Tc.sph_add.2 ⟨(pX _ (by rw [pk]; exact sXZ.1)).1, (pZ _ (by rw [pk]; exact sXZ.2)).1⟩⟩
    rw [show Gal (K ⊔ Y) = Gal K ⊓ Gal Y from IntermediateField.fixingSubgroup_sup]
    exact ⟨g1 hy, i hy.1⟩
  have r := (tB'' x sx gx).2
  have sXZ := SolubleTowers.Tc.sph_add.1 (spherical_of_goodPlace hF g)
  rw [(pB x (ex ▸ hs)).2, (pX x (ex ▸ sXZ.1)).2, (pZ x (ex ▸ sXZ.2)).2, f1, multiset_map_pow_one, multiset_map_pow_one, multiset_map_pow_one, ex] at r
  exact r
end A
theorem tensorProductAscentReduction_holds : TensorProductAscentReduction := by
  intro SM BC SQ S1 A2 F k K _ _ _ N t s
  refine ⟨t.1.trans s.1, fun X K₁ _ h sX e => ?_⟩
  obtain ⟨_, -⟩ := SQ.2.2.1 k X sX
  have hk : F ≤ k ⊔ X := t.1.trans le_sup_left
  have c : k ⊔ X ≤ K₁ := by rw [e]; exact sup_le_sup_right s.1 _
  have st : IsPrimitiveLiftingStep c N := s.2 X _ _ c sX rfl e
  intro X₁ Z uX uZ
  obtain ⟨B, tB, sB⟩ := S1 F _ _ hk c N st (t.2 X _ hk sX rfl) X₁ Z uX uZ
  refine ⟨B, fun w _ g => ⟨sB w g, ?_⟩⟩
  by_cases sp : SplitIn c (und c w)
  · exact (tB w sp g).2
  · refine A.inert SolubleTowers.M.I SM BC SQ S1 A2 hk c st.1 (fun Y M K' _ _ h' b sY eM eK => ?_) uX uZ tB g (sB w g) sp
    have sXY := SQ.2.1 X Y sX sY
    exact ⟨t.2 (X ⊔ Y) M h' sXY (by rw [eM, sup_assoc]), s.2 (X ⊔ Y) M K' b sXY (by rw [eM, sup_assoc]) (by rw [eK, e, sup_assoc])⟩
end AdmissibleClasses.Q
