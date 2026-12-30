import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.JetComponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.BoundedSections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.PersistentFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.ExponentialSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.BoundedSeriesOnDisc

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule Module MonoidHom
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical commutatorElement
theorem exists_isCupProductPrimitive_of_mul_ne_one : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∀ ψ χ : Pt p U, Continuous ψ → Continuous χ → ψ * χ ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∃ b, IsCupProductPrimitive₂ ψ χ v c b := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o ψ χ c1 c2 n v m c m'
  obtain ⟨h, x, θ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨t, e⟩ := exists_monoidHom_vl_eq_apply (p := p) (inl U U)
  obtain ⟨t', e'⟩ := exists_monoidHom_vl_eq_apply (p := p) (inr U U)
  obtain ⟨κ, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U h x θ (U × U) u (kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o).2.1 t t' ⟨inl U U, 1, .prodMk_left 1, .const 1, fun _ _ => (e _ _).trans (mul_one _).symm⟩
    ⟨inr U U, 1, .prodMk_right 1, .const 1, fun _ _ => (e' _ _).trans (mul_one _).symm⟩
  replace k := (k ⟨ψ.coprod χ, (c1.comp continuous_fst).mul (c2.comp continuous_snd)⟩ ψ χ (MonoidHom.ext fun y => ((e _ y).trans (by simp)).symm) (MonoidHom.ext fun y => ((e' _ y).trans (by simp)).symm)).1 v m c m'
  simp only [mu_eq_elim_dotProduct] at k
  obtain ⟨i, w⟩ := Function.ne_iff.1 fun w : (⇑(ψ * χ) - 1) ∘ x = 0 => n (DFunLike.ext' (sub_eq_zero.1 (cocycle_eq_zero_of_comp_eq_zero (ub_of_uv h2 u) _ (coboundaries_le_cocycles_of_continuous₂ (c1.mul c2) (sub_one_mem_coboundaries _)) w)))
  refine ((k (Pi.single i.swap (_ / _))).2 ((dotProduct_single ..).trans (mul_div_cancel₀ _ ?_))).imp fun _ => And.left
  cases i
  exacts [w, neg_ne_zero.2 w]
theorem p1_pt (bf : BoundedFunctionRingProperties) (un : SpansStabiliseUniformly) (pe : RisingFamiliesPersist) : ForAllGroupsAndSublayers fun p _ Q _ _ _ G U₀ U => ∀ (M : ∀ U : Subgroup Q, Fa p U) m, IsPersistentOfRank G U₀ M m → HoldsForDeepGroups p G U fun N => ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ≠ 1 → ∀ R : Pt p U → Prop, HoldsOffThinSet R →
    (∀ χ, R χ → yk N χ (M U χ) = M U χ ∧ OnlyTrivialCommonConstituent N χ (χ * ψ)) → ∃ χ : Pt p U, Continuous χ ∧ R χ ∧ HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (M U χ) (M U (ψ * χ)) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op M m pm
  have il := holdsOffThinSet_saturation_inf_sup_annihilator p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace un := un p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  replace pe := ((pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 M).2 m pm).2 U le
  have pr := exists_isCupProductPrimitive_of_mul_ne_one p Q g a b G₀ h1 h2 h3 h4 h5 U op
  generalize κ.range = G at *
  obtain ⟨fv, -, ne, -⟩ := il U le op
  have := (boundedRingNoetherianFactorial_holds p U fv).2.1.1
  have := fv.1
  have B : boundedStableUnderTwistedPullback p U := (boundedRingNoetherianFactorial_holds p U fv).2.2.2.2.2 U
  obtain ⟨_, _, f3, _, x, θ, f4, f5, f6⟩ := fv
  have ra := (pm.1.2 U le op).1
  obtain ⟨O₀, d₀, c₀, H₀⟩ := ev_and₂ un ra.2
  obtain ⟨O₁, l₁, c₁⟩ := exists_cr_le_of_sf h2 h3 op
  refine ⟨_, d₀, cr_inf₂ c₀ c₁, fun O' l d hd c' ψ ch n R th hR => ?_⟩
  obtain ⟨un, st⟩ := H₀ O' (l.trans inf_le_left) d hd c'
  obtain ⟨k1, k2, k3⟩ := (ke U le op).2 O' (l.trans (inf_le_right.trans l₁)) c'
  replace k1 := (dr_le_self d).trans k1
  obtain ⟨r, e, hr⟩ := k3 _ k1
  let O := ψ.ker.map U.subtype
  have ko : IsOpen (ψ.ker : Set U) := ch.isOpen_fiber 1
  have h : IsOpenAbelianQuotient O U := ⟨op.isOpenMap_subtype_val _ ko, Subgroup.map_subtype_le _, Subgroup.commutator_le.2 fun s u t w => ⟨⁅(⟨s, u⟩ : U), ⟨t, w⟩⁆, by
    rw [SetLike.mem_coe, mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, mul_assoc, mul_mul_mul_comm, ← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, mul_one], rfl⟩⟩
  have lO := h.2.1.trans le
  have rO := (pm.1.2 O lO h.1).1
  obtain ⟨O₂, d₂, c₂, H₂⟩ := ev_and₂ un ra.2
  obtain ⟨O₃, d₃, c₃, H₃⟩ := rO.2
  obtain ⟨O₄, l₄, c₄⟩ := exists_cr_le_of_sf h2 h3 h.1
  have c₅ := cr_inf₂ (cr_inf₂ c₂ c₃) c₄
  obtain ⟨un', st'⟩ := H₂ _ (inf_le_left.trans inf_le_left) (d₂ + d₃ + 1) (by omega) c₅
  replace H₃ := H₃ _ (inf_le_left.trans inf_le_right) (d₂ + d₃ + 1) (by omega) c₅
  obtain ⟨m1, m2, -⟩ := (ke U le op).2 _ (inf_le_right.trans (l₄.trans h.2.1)) c₅
  have m3 := (dr_le_self (d₂ + d₃)).trans ((ke O lO h.1).2 _ (inf_le_right.trans l₄) c₅).1
  obtain ⟨r', -, hr'⟩ := k3 _ ((dr_le_self (d₂ + d₃)).trans m1)
  replace m2 := (m2 (d₂ + d₃ + 1)).1
  rw [dr_succ] at un' st' H₃ m2
  generalize dr (HomologyTrivialStabilizer p G (O₂ ⊓ O₃ ⊓ O₄)) (d₂ + d₃) = K' at un' st' H₃ m2 m3 r' hr'
  have := finite_characters_trivial_on_subgroup (p := p) h
  obtain ⟨χ, cχ, ⟨⟨⟨t1, t2⟩, t3, t4⟩, t5⟩, -⟩ := exists_finiteOrderCharacter_and (R' := fun _ => True) ((bf p U _ x θ f3 f4 f5 f6).2.1 _ (Th_and_of_isDomain (Th_and_of_isDomain (Th_and_of_isDomain th (ne O h.2.1 h.1)) (Th_and_of_isDomain
    (holdsOffThinSet_forall_finite Set.finite_univ fun (ζ : charactersTrivialOnSubgroup p h.2.1) _ => th_mul_of_mem_ch B (trivialOn_mem_finiteOrderCharacters h ζ) (pm.2 U le op)) (pe O h).2)) (un' (Fin 2) ![1, ψ] (Fin.forall_fin_two.2 ⟨one_mem_finiteOrderCharacters_point, ch⟩)))) ⟨∅, by simp⟩
  have c := cχ.continuous
  have cj : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have hj : ∀ y : O, Subgroup.inclusion h.2.1 y ∈ ψ.ker := fun ⟨_, _, m, rfl⟩ => m
  have := i1_fd x f6 (ψ * χ)
  have := Subgroup.quotient_finite_of_isOpen _ ko
  have := ψ.ker.finiteIndex_of_finite_quotient
  have : (Subgroup.inclusion h.2.1).range.FiniteIndex := ⟨by rw [Subgroup.inclusion_range]; exact relIndex_ne_zero_of_isOpen₃ h.1⟩
  refine ⟨χ, c, t1, p1_sq (N' := rs ⁅K', K'⁆ U) n (st χ c) (st _ (ch.continuous.mul c)) (hR χ t1).1 (mul_comm ψ χ ▸ (hR χ t1).2) ?_ ?_ fun v mv => ?_⟩
  · convert t5 using 1
    funext i
    fin_cases i
    exacts [(mul_one χ).symm, mul_comm ψ χ]
  · rw [e]
    rintro _ ⟨k, rfl⟩
    refine ⟨r k, rfl, ⟨k⁻¹, by simp⟩, (hr k).1, fun y => ⟨(hr k).2.2 ψ ch.continuous y, (hr k).2.2 χ c y⟩, fun k' ⟨s, s1, s2⟩ => ⟨k * s * k.1⁻¹, (Subgroup.mem_normalizer_iff.1 (m2 (k1 k.2).1) s).1 s1, fun y => ?_⟩⟩
    rw [Function.comp_apply, (hr k).2.1, Function.comp_apply, s2, ← map_inv, (hr k⁻¹).2.1]
    rfl
  have q : ψ.comp (Subgroup.inclusion h.2.1) = 1 := MonoidHom.ext hj
  have lv : v ∘ Subgroup.inclusion h.2.1 ∈ ContinuousTwistedCocycles (1 : Pt p O) := comp_mem_cocycles_of_eq (ψ := ψ) (ψ' := 1) _ cj (fun y => mem_ker.1 (hj y)) mv
  obtain ⟨T, r1, r2, r3, r4, r5⟩ := p1_R (expansionsAndFreeLinesDense_of boundedRingNoetherianFactorial_holds leafTranslationRingHom_holds) (il O lO h.1).1 rO.1 (fun _ c => (coboundaries_le_and_le_cocycles_of_sat_eq rO.1 c).2) (pm.2 O lO h.1) (χ := χ.comp (Subgroup.inclusion h.2.1))
    (IsLocallyConstant.comp_continuous (g := χ) cχ cj) (by
      rw [← t4, finrank_sup_up_eq_mul_relIndex_add_one h t2 fun ζ => have w := coboundaries_le_and_le_cocycles_of_sat_eq ra.1 (c.mul (trivialOn_mem_finiteOrderCharacters h ζ).continuous); ⟨w.1, w.2, t3 ζ trivial⟩, mul_assoc, mul_comm (U.relIndex U₀), Subgroup.relIndex_mul_relIndex O U U₀ h.2.1 le]) lv
  have mO : ∀ k ∈ K', ∀ y : O, k y ∈ O := fun k m y => ((mem_nn_iff.1 (m3 m)).2.1 y).2 y.2
  have fx := comp_eq_self_of_mem_commutator r' (fun k => (hr' k).2.2 ψ ch.continuous) (v := v) fun k => mem_coboundaries_of_comp_eq_zero_of_finiteIndex (Subgroup.inclusion h.2.1) _ (sub_mem (comp_mem_cocycles_of_eq (r' k).toMonoidHom (hr' k).1 ((hr' k).2.2 ψ ch.continuous) mv) mv)
    (funext fun y => sub_eq_zero.2 ((congrArg v (Subtype.ext ((hr' k).2.1 _))).trans (cocycle_one_apply_eq_of_mem_nn h.1 (m3 k.2) lv y ⟨_, mO k k.2 y⟩ rfl)))
  refine p1_dn hj ((U.subtype.comp ψ.ker.subtype).codRestrict O fun y => ⟨y, y.2, rfl⟩) (fun _ => rfl) ko (fun s t => (h.2.2 (Subgroup.commutator_mem_commutator s.2 t.2)).elim fun y w => (show y = s * t * s⁻¹ * t⁻¹ from Subtype.ext w.2) ▸ w.1) c rfl t2
    (fun _ c => coboundaries_le_and_le_cocycles_of_sat_eq ra.1 c) cj ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) (fun _ => rfl) q mv (pr ψ χ ch.continuous c (fun w => t2 ?_) v mv) t4 r1 r2 r3 r4 ?_
  · rw [← one_mul (χ.comp _), ← q, ← MonoidHom.mul_comp, w, q]
    rfl
  rintro k ⟨s, s1, s2⟩
  obtain ⟨s, s3, rfl⟩ := (Subgroup.map_subtype_commutator K').ge s1
  obtain rfl : k = r' s := funext fun y => Subtype.ext ((s2 y).trans ((hr' s).2.1 y).symm)
  exact ⟨⟨(r' s).toMonoidHom, rfl⟩, (hr' s).1, (hr' s).2.2, fx s s3, (st' χ c).2.2 _ ⟨_, s1, s2⟩, fun y => ⟨_, mO s s.2 y⟩, funext fun y => Subtype.ext (s2 (Subgroup.inclusion h.2.1 y)).symm,
    r5 _ fun ω c => (H₃ ω c).2.2 _ ⟨_, s1, fun _ => rfl⟩⟩
theorem p1_of (bf : BoundedFunctionRingProperties) (un : SpansStabiliseUniformly) (ul : CommonConstituentsAreRare) (pe : RisingFamiliesPersist) : P1 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op M m pm tm
  obtain ⟨f1, f2, ne, sz, -⟩ := holdsOffThinSet_saturation_inf_sup_annihilator p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  obtain ⟨m', pz⟩ := exists_persistent_sat_cocycles p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  have yk := stableFamilies_of_noetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op U U U le_rfl le_rfl le_rfl
  have pt := p1_pt bf un pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op M m pm
  replace ul := ul p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op
  generalize κ.range = G at *
  have := (boundedRingNoetherianFactorial_holds p U f1).2.1.1
  have := (boundedRingNoetherianFactorial_holds p _ f2).2.1.1
  have := f1.1
  have tg : ∀ {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V], HasFreeFiniteRankHomology p V → ∀ R : Pt p V → Prop, HoldsOffThinSet R → HoldsAtGeneralFiniteOrderPoints R := fun ⟨_, _, a3, _, x, χ, a4, a5, a6⟩ => (bf p _ _ x χ a3 a4 a5 a6).2.1
  have ra := (pm.1.2 U le op).1
  have rz := (pz.1.2 U le op).1
  replace ne : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1 := holdsOffThinSubset_mono (ne U le_rfl op) fun ψ _ _ n e => n (by rw [e]; rfl)
  obtain ⟨O₀, d₀, c₀, H₀⟩ := ev_and₂ (ev_and₂ ra.2 rz.2) (ev_and₂ pt (ev_and₂ tm ul))
  obtain ⟨O₁, l₁, c₁⟩ := exists_cr_le_of_sf h2 h3 op
  refine ⟨_, d₀ + 1, cr_inf₂ c₀ c₁, fun O' l d hd c' => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨⟨s1, s2⟩, -⟩ := H₀ O' (l.trans inf_le_left) d (by omega) c'
  obtain ⟨-, pt, tm, ul, -⟩ := H₀ O' (l.trans inf_le_left) (d + 1) (by omega) c'
  obtain ⟨k1, -, k3⟩ := ke.2 O' (l.trans (inf_le_right.trans l₁)) c'
  replace k1 := (dr_le_self d).trans k1
  obtain ⟨r, e, hr⟩ := k3 _ k1
  rw [dr_succ] at pt tm ul ⊢
  generalize dr (HomologyTrivialStabilizer p G O') d = K at *
  let ω : Pt p (U × U) → Pt p U := (·.comp (inl U U))
  let χ : Pt p (U × U) → Pt p U := (·.comp (inr U U))
  have cc : ∀ {s t : Pt p U}, Continuous s → Continuous t → Continuous (s.coprod t) := fun s t => (s.comp continuous_fst).mul (t.comp continuous_snd)
  have ci : Continuous (inl U U) := .prodMk_left 1
  have cr : Continuous (inr U U) := .prodMk_right 1
  have cd : Continuous fun y : U => (y, y) := continuous_id.prodMk continuous_id
  have ed : ∀ (Ψ : Pt p (U × U)) y, (ω * χ) Ψ y = Ψ (y, y) := fun Ψ y => (map_mul Ψ _ _).symm.trans (by simp)
  have b1 := fun {R} => th_pullback_of_surjective₂ f2 ci ω (fun _ _ => rfl) (fun ψ c => ⟨ψ.coprod 1, cc c continuous_const, coprod_comp_inl _ _⟩) (R := R)
  have b2 := fun {R} => th_pullback_of_surjective₂ f2 cr χ (fun _ _ => rfl) (fun ψ c => ⟨coprod 1 ψ, cc continuous_const c, coprod_comp_inr _ _⟩) (R := R)
  have b3 := fun {R} => th_pullback_of_surjective₂ f2 cd (ω * χ) ed (fun ψ c => ⟨ψ.coprod 1, cc c continuous_const, MonoidHom.ext fun y => (ed _ y).trans (mul_one _)⟩) (R := R)
  obtain s | ⟨φ, mφ, n, s⟩ := (yk K ω ω χ (fun Ψ => sat ContinuousTwistedCocycles (ω Ψ)) (fun Ψ => sat ContinuousTwistedCocycles (ω Ψ)) (fun Ψ => TwistedCoboundaries (χ Ψ)) (fun Ψ => M U (χ Ψ)) (fun Ψ => M U ((ω * χ) Ψ))
    ![m' * U.relIndex U₀ + 1, 1, m * U.relIndex U₀ + 1, m * U.relIndex U₀ + 1] _ _ _ (le_inf k1 k1) (fun Ψ => ⟨fun _ => rfl, fun _ => rfl, rfl, (map_id _).symm, .rfl, .rfl, .rfl⟩)
    (sb_pullback_of_sat f2 (inl U U) one_mem_finiteOrderCharacters_point ci (fun _ _ => (mul_one _).symm) rz.1 s2) ⟨∅, by simp, fun Ψ c => ⟨by simp, le_rfl, coboundaries_le_cocycles_of_continuous₂ (c.comp cr), by
      rw [e]; rintro _ ⟨k, rfl⟩ w o; exact (p1_b ((hr k).2.2 _ (c.comp cr)) o).symm ▸ o⟩⟩
    (sb_pullback_of_sat f2 (inr U U) one_mem_finiteOrderCharacters_point cr (fun _ _ => (mul_one _).symm) ra.1 s1) (sb_pullback_of_sat f2 _ one_mem_finiteOrderCharacters_point cd (fun _ _ => (ed _ _).trans (mul_one _).symm) ra.1 s1) (fun Ψ => ra.1 ▸ le_sup_left)
    (holdsOffThinSubset_mono (Th_and_of_isDomain (b1 (Th_and_of_isDomain ne (pz.2 U le op))) (Th_and_of_isDomain (b2 (Th_and_of_isDomain ne (pm.2 U le op))) (b3 (Th_and_of_isDomain ne (pm.2 U le op))))) fun Ψ _ _ w =>
      ⟨w.1.1, w.2.1.1, w.2.2.1, w.1.2, fun i => by fin_cases i; exacts [finrank_coboundaries_of_ne_one w.2.1.1, w.2.1.2, w.2.2.2]⟩)).1
  · refine holdsOffThinSubset_mono (Th_and_of_isDomain s (b1 ne)) ?_
    rintro Ψ - c ⟨s, n⟩ _ _ rfl rfl
    rwa [sz _ (c.comp ci) n] at s
  obtain ⟨Ψ, c1, n1, -⟩ := exists_finiteOrderCharacter_and (R' := fun _ => True) (tg f2 (φ · ≠ 0) ⟨φ, mφ, n, fun _ _ _ => id⟩) ⟨∅, by simp⟩
  have kr := (boundedRingNoetherianFactorial_holds p U f1).2.2.2.2.2 (U × U)
  obtain ⟨ψ, c2, ⟨n2, n3⟩, dj⟩ := exists_finiteOrderCharacter_and (tg f1 _ (Th_and_of_isDomain (R := fun ψ => φ (ψ.coprod (χ Ψ)) ≠ 0) ⟨_, kr Prod.fst (·.coprod (χ Ψ)) ((χ Ψ).comp (snd U U))
    (IsLocallyConstant.comp_continuous (g := Ψ) (f := inr U U ∘ Prod.snd) c1 (cr.comp continuous_snd)) continuous_fst (fun _ _ => rfl) φ mφ, ⟨ω Ψ, trivial, c1.continuous.comp ci, by rwa [Function.comp_apply, coprod_unique]⟩, fun _ _ _ => id⟩ ne)) ul
  obtain ⟨t, c3, ⟨n4, -⟩, w⟩ := pt ψ c2 n3 _ (Th_and_of_isDomain (R := fun t => φ (ψ.coprod t) ≠ 0) ⟨_, kr Prod.snd ψ.coprod (ψ.comp (fst U U)) (IsLocallyConstant.comp_continuous (g := ψ) (f := Prod.fst) c2 continuous_fst) continuous_snd
    (fun _ _ => mul_comm _ _) φ mφ, ⟨χ Ψ, trivial, c1.continuous.comp cr, n2⟩, fun _ _ _ => id⟩ (Th_and_of_isDomain tm dj)) fun _ => And.right
  refine absurd ?_ (s _ trivial (cc c2.continuous c3) n4)
  simpa only [ω, χ, Pi.mul_apply, coprod_comp_inl, coprod_comp_inr, sz ψ c2.continuous n3] using w
end ProPGrothendieck.VirtuallySolubleAction
