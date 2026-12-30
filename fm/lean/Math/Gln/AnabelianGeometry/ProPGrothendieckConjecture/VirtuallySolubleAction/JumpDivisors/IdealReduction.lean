import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.StableIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U O W : Subgroup Q}
theorem h6_a2 {M : Fa p O} (h : A2 G U M) (l : W ≤ U) (l' : O ≤ W) (o : IsOpen (W : Set Q)) : A2 G W M := ev_mono₃ h fun N t => holdsOffThinSubset_mono t fun ψ _ _ r S' S s c => by
  obtain ⟨l₁, l₂, h1, h2, k⟩ := r S' S s c
  obtain ⟨m₁, g1, e1⟩ := exists_extension_of_additive_on_open o (fun y : W => l₁ y) (h1.1.comp continuous_subtype_val) fun s t => h1.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨m₂, g2, e2⟩ := exists_extension_of_additive_on_open o (fun y : W => l₂ y) (h2.1.comp continuous_subtype_val) fun s t => h2.2.2 _ (l s.2) _ (l t.2)
  exact ⟨m₁, m₂, g1, g2, fun x y w => k x y (by rwa [show (x • l₁ + y • l₂) ∘ ((↑) : O → Q) = (x • m₁ + y • m₂) ∘ (↑) from funext fun z => by simp [e1 ⟨z, l' z.2⟩, e2 ⟨z, l' z.2⟩]])⟩
variable [CompactSpace Q]
theorem h6_tr [IsDomain (Br p U)] (tr : ∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ R, HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (ψ * ζ)) (h : IsOpenAbelianQuotient O U) {R : Pt p U → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion h.2.1) = 1 → R (ψ * ζ) := by
  have : Finite (charactersTrivialOnSubgroup p h.2.1) := Nat.finite_of_card_ne_zero ((card_characters_eq_relIndex_and_separate h).1.trans_ne (relIndex_ne_zero_of_isOpen₃ h.1))
  refine holdsOffThinSet_forall_finite (T := {ζ : Pt p U | ζ.comp (Subgroup.inclusion h.2.1) = 1}) this fun ζ z => tr ζ ((IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨{y | x.1⁻¹ * y.1 ∈ O}, h.1.preimage (show Continuous fun y : U => x.1⁻¹ * y.1 by fun_prop), by simp, fun y m => ?_⟩) R t
  have : ζ (x⁻¹ * y) = 1 := DFunLike.congr_fun z ⟨_, m⟩
  rw [← mul_inv_cancel_left x y, map_mul, this, mul_one]
theorem isRisingFamily_saturation {F : ∀ U : Subgroup Q, Fa p U} (na : IsNaturalFamily W F (W.map MulAut.conj)) (h : ∀ U ≤ W, IsOpen (U : Set Q) → IsDomain (Br p U) ∧ (∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ R, HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (ψ * ζ)) ∧ IsRationalStableFamily G (sat (F U)) ∧
    HoldsOffThinSet (fun ψ => sat (F U) ψ = F U ψ) ∧ ∀ O (a : IsOpenAbelianQuotient O U), HoldsOffThinSet fun ψ => (∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion a.2.1) = 1 → Continuous (ψ * ζ : Pt p U)) → up a.2.1 (F U) ψ ≤ sat (F O) (ψ.comp (Subgroup.inclusion a.2.1))) :
    IsRisingFamily G W fun U => sat (F U) := by
  refine ⟨fun U l o k m ψ _ c n => (h6_inv o m).elim fun _ i => h6_sat i (na U l o k m) ψ n, fun U l o => ?_⟩
  obtain ⟨_, tr, r, t, u⟩ := h U l o
  exact ⟨r, fun O a => holdsOffThinSubset_mono (Th_and_of_isDomain (h6_tr tr a (Th_and_of_isDomain t (Th_of_forall_continuous fun _ c => c))) (u O a)) fun ψ _ _ k => (iSup₂_mono fun ζ z => map_mono (k.1 ζ z).1.le).trans (k.2 fun ζ z => (k.1 ζ z).2)⟩
end
theorem h6_core (pe : RisingFamiliesPersist) (yi : StableFamilyInclusion) (il : SplittingsLinearSymmetric) (tv : TrivialStepCharacterConstant) (i1 : I1) (i3 : I3) (hb : NoIsotropicMovingPart) (ho : NoOrthogonalSplitting) : H6 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 P l1 l2 l3 l4 a2
  have st := h6_stab yi il i1 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 a2
  replace pe := fun U => pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  replace il := fun U => il p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  replace i3 := fun U => i3 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  replace hb := fun U => hb p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  replace ho := fun U c => ho p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8 c P l1 l2 l3 l4
  replace tv := tv p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  obtain ⟨r, en⟩ := sat_inf_sup_and_double_dual_env p Q g a b G₀ h1 h2 h3 h4 h5
  generalize κ.range = G at *
  by_contra! n
  obtain ⟨F, f1, f2⟩ := exists_isOpen_layer_of_surfaceGroup (p := p) h3
  obtain ⟨U₁, u1, c1⟩ := exists_cr_le_of_sf h2 h3 (O := U₀ ⊓ F) (h9.1.inter f1)
  have ph : ∀ O ≤ U₁, LiesInFrattiniSubgroup p O := fun O l f c => ((l.trans u1).trans inf_le_right).trans (f2 f c)
  replace u1 := u1.trans inf_le_left
  have az : ∀ W ≤ U₀, IsOpenCharacteristicSubgroup W → ∀ U ≤ W, IsOpen (U : Set Q) → A2 (p := p) (U := U) G W ContinuousTwistedCocycles := fun W l c U m o => h6_a2 (a2 U (m.trans l) o) l m c.1
  obtain ⟨U₂, u2, M, m, c2, pm, m0, mz⟩ := i3 U₁ c1 (az _ u1 c1) fun O l c => (n O (l.trans u1) c (ph O l)).elim fun J j => st O (l.trans u1) c U₁ (ph _ le_rfl) J j.1 j.2.1 j.2.2
  replace u2 := u2.trans u1
  obtain ⟨m', pm'⟩ := ((pe U₂ c2 M).2 m pm).1
  have i0 := fun U l o => (il U₀ h9 a2 U l o).2.2
  obtain ⟨U₃, u3, c3, w, pw⟩ := (pe U₂ c2 _).1 (isRisingFamily_saturation (F := fun U => M U ⊔ pp (M U)) (fun U l o k u ψ c => (sup_le (fun d v => mem_sup_left (pm.1.1 U l o k u ψ c d v)) fun d v => mem_sup_right (pm'.1.1 U l o k u ψ c d v) :
      _ ≤ transportFamily k (M U ⊔ pp (M U)) ψ)) fun U l o => by
    obtain ⟨_, -, -, -, -, tr, ks⟩ := en U o
    obtain ⟨r1, s1⟩ := pm.1.2 U l o
    obtain ⟨r2, s2⟩ := pm'.1.2 U l o
    refine ⟨‹_›, tr, (i0 U (l.trans u2) o _ _ _ _ _ r1 r1 r1 r2 r2).2.1, holdsOffThinSubset_mono (ks _ _ r1.1 r2.1).2.1 fun _ _ _ k => k.2.1, fun O c => holdsOffThinSubset_mono (Th_and_of_isDomain (s1 O c) (s2 O c)) fun ψ _ _ k _ => iSup₂_le fun ζ z => ?_⟩
    rw [Pi.sup_apply, Submodule.map_sup]
    exact sup_le (((le_iSup₂_of_le ζ z le_rfl).trans k.1).trans (((pm.1.2 O (c.2.1.trans l) c.1).1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_left)) _))
      (((le_iSup₂_of_le ζ z le_rfl).trans k.2).trans (((pm'.1.2 O (c.2.1.trans l) c.1).1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_right)) _)))
  have u4 := u3.trans u2
  have tz : ∀ U : Subgroup Q, IsOpen (U : Set Q) → HoldsOffThinSet fun ψ : Pt p U => sat ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles ψ := fun U o => holdsOffThinSubset_mono (en U o).2.2.2.1 fun ψ _ c k => (en U o).2.2.2.2.1 ψ c k.1
  have py : IsPersistentOfRank G U₃ (fun U => (sat ContinuousTwistedCocycles : Fa p U)) (r * U₃.index) := ⟨isRisingFamily_saturation (F := fun _ => ContinuousTwistedCocycles) (fun U l o k u ψ _ c => (h6_inv o u).elim fun _ i => comp_hom_mem_cocycles₃ i.1) fun U l o => by
    obtain ⟨_, -, -, t, -, tr, -⟩ := en U o
    refine ⟨‹_›, tr, (il U₀ h9 a2 U (l.trans u4) o).1, tz U o, fun O c => holdsOffThinSubset_mono (h6_tr tr c t) fun ψ _ d k e => ?_⟩
    have j : Continuous (Subgroup.inclusion c.2.1) := continuous_inclusion c.2.1
    rw [(en O c.1).2.2.2.2.1 _ (d.comp j) fun z => (k (invCharacter ψ) (MonoidHom.ext fun y => DFunLike.congr_fun z y⁻¹)).1 (by rw [mul_comm, invCharacter_mul_self])]
    refine iSup₂_le fun ζ z => map_le_iff_le_comap.2 fun v s => ?_
    have := comp_hom_mem_cocycles₃ j s
    rwa [MonoidHom.mul_comp, z, mul_one] at this, fun U l o => by
    obtain ⟨_, -, -, t, -⟩ := en U o
    exact holdsOffThinSubset_mono (Th_and_of_isDomain t (tz U o)) fun ψ _ _ k => by beta_reduce; rw [k.2, k.1.2.1, mul_assoc, mul_comm U₃.index, Subgroup.relIndex_mul_index l]⟩
  have ym : IsCommutatorFamily G U₃ fun U => (sat ContinuousTwistedCocycles : Fa p U) := fun U l o => by
    obtain ⟨_, fd, -⟩ := en U o
    have : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ : Pt p U => yk N ψ (ContinuousTwistedCocycles ψ) = ContinuousTwistedCocycles ψ ∧ sat ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles ψ := ev_mono₃ (ev_and₂ (ev_and₂ (a2 U (l.trans u4) o) (tv U (l.trans u4) o)) (py.1.2 U l o).1.2) fun N k =>
      holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain k.1.1 k.1.2) (tz U o)) fun ψ _ c t => ⟨by_contra fun n => by
        have s : IsStableCocycleSubmodule N ψ (ContinuousTwistedCocycles ψ) := t.2 ▸ k.2 ψ c
        obtain ⟨T, x, y⟩ := c0_co (X := yk N ψ (ContinuousTwistedCocycles ψ)) ⟨le_sup_left, movingPart_le_of_stable s, fun u v d z => by
          simpa using add_mem z (mem_sup_right (subset_span ⟨u, v, d, movingPart_le_of_stable s z, rfl⟩))⟩ s ((movingPart_le_of_stable s).lt_of_ne n)
        exact not_r2_of_kw U₀ (t.1.2 _ _ y x) (t.1.1 _ _ le_rfl y), t.2⟩
    exact ⟨ev_mono₃ this fun N k => holdsOffThinSubset_mono k fun ψ _ _ t => by beta_reduce; rw [t.2, t.1], ev_mono₃ this fun N k => holdsOffThinSubset_mono k fun ψ _ _ t => t.1.trans t.2.symm⟩
  have tt : ∀ U ≤ U₃, IsOpen (U : Set Q) → ∀ C : Fa p U, IsRationalStableFamily G C → HoldsForSimpleQuotients G U₃ C := fun U l o C c => ((il U₃ c3 (az _ u4 c3) U l o).2.2 _ _ _ _ _ c c c c c).2.2.2.1
  obtain ⟨x, px⟩ := ((pe U₃ c3 _).2 w pw).1
  have s1 := fun U (l : U ≤ U₃) o => (pm.1.2 U (l.trans u3) o).1
  have s2 := fun U (l : U ≤ U₃) o => (pm'.1.2 U (l.trans u3) o).1
  obtain rfl := hb U₃ c3 _ _ py ym (fun U l o => tt U l o _ (py.1.2 U l o).1) _ x px fun U l o => ⟨tt U l o _ (px.1.2 U l o).1,
    ((annihilatorFamily_anti ((s1 U l o).1.ge.trans (i1_sat fun _ _ _ => mem_sup_left))).trans ((s2 U l o).1.ge.trans (i1_sat fun _ _ _ => mem_sup_right))).trans
      ((en U o).2.2.2.2.2.2 _ _ (pw.1.2 U l o).1.1 (pw.1.2 U l o).1.1).2.2.ge⟩
  have ri := relIndex_ne_zero_of_isOpen₃ (U := U₂) c3.1
  obtain e | e := ho U₃ c3 _ _ py ym (fun U l o => tt U l o _ (py.1.2 U l o).1) M _ (isPersistentOfRank_mul_relIndex pm u3) (fun U l o => by
    obtain ⟨_, -, -, t, -, -, ks⟩ := en U o
    refine ⟨ev_mono₃ (az _ u4 c3 U l o) fun N k => holdsOffThinSubset_mono (Th_and_of_isDomain k (tz U o)) fun ψ _ _ v S' S s => v.1 S' S (v.2 ▸ s), ?_⟩
    have r1 := s1 U l o
    have r2 := s2 U l o
    have r3 := (i0 U (l.trans u4) o _ _ _ _ _ r1 r1 r1 r2 r2).2.2.1
    have le : sat (M U ⊓ pp (M U)) ≤ pp (sat (M U ⊔ pp (M U))) := (ks _ _ r3.1 r3.1).2.2.ge.trans (annihilatorFamily_anti ((i1_sat fun χ _ _ o => sup_le
      ((ks _ _ r1.1 r1.1).2.2.ge.trans (annihilatorFamily_anti ((i1_sat (M := M U ⊓ pp (M U)) fun _ _ _ c => c.2).trans r2.1.le))) (annihilatorFamily_anti ((i1_sat (M := M U ⊓ pp (M U)) fun _ _ _ c => c.1).trans r1.1.le)) χ o).trans
      (i0 U (l.trans u4) o _ _ _ _ _ r3 r3 r3 r3 r3).1.1.le))
    refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain t (ks _ _ r1.1 r2.1).2.1) (px.2 U l o)) fun ψ _ _ k => k.1.2.1.symm.trans (le_antisymm ((le ψ).trans_eq ?_) le_sup_left)
    have := Module.finite_of_finrank_eq_succ k.2
    refine (eq_of_le_of_finrank_eq le_sup_left ((finrank_span_singleton fun z => k.1.1.1 (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun z y))).trans ?_)).symm
    simpa using k.2.symm) (.inr (tz U₃ c3.1))
  · exact mul_ne_zero m0 ri e
  obtain ⟨_, -, -, t, -⟩ := en U₃ c3.1
  obtain ⟨ψ, -, -, ⟨e1, e2⟩, e3⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain (Th_and_of_isDomain e t) (pm.2 U₃ u3 c3.1))
  rw [e1, e2.2.1, ← Subgroup.relIndex_mul_index u3, mul_comm (U₃.relIndex U₂), ← mul_assoc, add_left_inj, mul_left_inj' ri] at e3
  obtain ⟨_, fd, -, t, -⟩ := en U₂ c2.1
  obtain ⟨O, d, co, s⟩ := (pm.1.2 U₂ le_rfl c2.1).1.2
  exact mz (holdsOffThinSubset_mono (Th_and_of_isDomain t (pm.2 U₂ le_rfl c2.1)) fun χ _ c k => eq_of_le_of_finrank_eq (s O le_rfl d le_rfl co χ c).2.1 (by rw [k.2, k.1.2.1, e3, Subgroup.relIndex_self, mul_one]))
theorem h6_of (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (il : SplittingsLinearSymmetric) (i1 : I1) (_ : I2) (i3 : I3) (hb : NoIsotropicMovingPart) (ho : NoOrthogonalSplitting) : H6 := h6_core h.2.2.2.1 h.2.2.2.2.2.2 il trivialStepCharacterConstant_holds i1 i3 hb ho
end ProPGrothendieck.VirtuallySolubleAction
