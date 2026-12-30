import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Transitivity.CoveringSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.SeparatingElement.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.GoodPair
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.DeepGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Action
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.CosetAverage

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Matrix
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {U O : Type} [Group U] [TopologicalSpace U] [Group O] [TopologicalSpace O] {N N₁ : Set (U → U)} {I I' : Fa p U}
theorem stable_map_funLeft {j : O →* U} (cj : Continuous j) {N' : Set (O → O)} (h : ∀ k ∈ N', (∃ l ∈ N, ∀ y, j (k y) = l (j y)) ∨ ∃ u, ∀ y, j (k y) = u * j y * u⁻¹) {ω : Pt p U} {D} (s : IsStableCocycleSubmodule N ω D) :
    IsStableCocycleSubmodule N' (ω.comp j) (D.map (LinearMap.funLeft _ _ j)) := by
  refine ⟨(span_singleton_le_iff_mem _ _).2 ⟨_, s.1 (sub_one_mem_coboundaries₂ ω), rfl⟩, by rintro _ ⟨d, m, rfl⟩; exact cocycle_comp_hom_mem cj (s.2.1 m), ?_⟩
  rintro k a _ ⟨d, m, rfl⟩
  rcases h k a with ⟨l, b, e⟩ | ⟨u, e⟩
  · exact ⟨_, s.2.2 l b d m, funext fun y => congrArg d (e y).symm⟩
  refine ⟨_, sub_mem (smul_mem _ (ω u) m) (smul_mem _ (d u) (s.1 (sub_one_mem_coboundaries₂ ω))), funext fun y => ?_⟩
  have z := (mem_continuousTwistedCocycles_iff₂.1 (s.2.1 m)).2
  have a := z (u * j y * u⁻¹) u
  rw [inv_mul_cancel_right, z, map_mul, map_mul, mul_right_comm (ω u), ← map_mul, mul_inv_cancel, map_one, one_mul] at a
  show ω u * d (j y) - d u * (ω (j y) - 1) = d (j (k y))
  rw [e]
  linear_combination a
theorem stable_and_genericPairCondition_mono (l : N₁ ⊆ N) : (psR N I → ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N₁ ψ (I ψ)) ∧ (genericPairCondition N I I' → genericPairCondition N₁ I I') :=
  ⟨fun h ψ c => ⟨(h.2 ψ c).1, (h.2 ψ c).2.1, fun k m => (h.2 ψ c).2.2 k (l m)⟩, fun h => holdsOffThinSubset_mono h fun _ _ _ q ψ χ a b => (q ψ χ a b).imp fun _ s v m c n =>
    ⟨(s v m c n).1, (s v m c n).2.1, (s v m c n).2.2.1, fun k o => (s v m c n).2.2.2 k (l o)⟩⟩
omit [TopologicalSpace O] in
theorem ps_e {J : Type} [Fintype J] {n : ℕ} {j : O →* U} {o : O} {κ : U → O} {t : Fin n → Pt p (U × U) → End ℂ_[p] (O → ℂ_[p])} {φ} (h : φ ∈ BoundedCharacterFunctions p (U × U)) {x : Fin n → O} {σ : Fin n → Fin n → Pt p (U × U) → O → ℂ_[p]}
    (F : ∀ i, (∀ a y, (σ i a · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ Ψ c, t i Ψ c = ∑ a, c (x a) • σ i a Ψ) (X : J → U) : ∃ σ : Fin n → J ⊕ Fin n → Pt p (U × U) → U → ℂ_[p], (∀ i a y, (σ i a · y) ∈ BoundedCharacterFunctions p _) ∧
      ∀ i π ω c, psU j o κ t φ i π ω c = ∑ a, c (Sum.elim X (j ∘ x) a) • σ i a (psD π ω) := by
  refine ⟨fun i => Sum.elim 0 fun a Ψ => φ Ψ • psX o κ (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) (σ i a Ψ), ?_, fun i π ω c => ?_⟩
  · rintro i (a | a) y
    exacts [zero_mem _, mem_boundedFunctions_congr (mul_mem_boundedFunctions h (sub_mem (mul_mem_boundedFunctions (mul_mem_boundedFunctions (character_apply_mem_boundedFunctions (y, 1)) (character_apply_mem_boundedFunctions (1, y))) ((F i).1 a (κ y))) ((F i).1 a o))) fun _ _ => rfl]
  have : (psD π ω).comp (.inl _ _) * (psD π ω).comp (.inr _ _) = ω := by rw [psD, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, ps_i']
  simp [psU, (F i).2, this, Finset.smul_sum, smul_comm (φ _)]
end
theorem psp_main (bf : BoundedFunctionRingProperties) (yi : StableFamilyInclusion) (cy : BoundedStepsSpanAndReadSplittings) : PS' := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 cr O le mem a2
  obtain ⟨hU, xU, χU, uU⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U cr.1
  have cO : IsOpenCharacteristicSubgroup O := by
    obtain ⟨O', m, c, -⟩ := exists_frattini_sublayer (p := p) xU cr (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ uU)) le_rfl
    rw [pow_one] at m
    rwa [show O = O' from Subgroup.ext fun y => (mem y).trans (m y).symm]
  have ab : IsOpenAbelianQuotient O U := ⟨cO.1, le, Subgroup.commutator_le.2 fun y u z v => (mem _).2 ⟨mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v), fun f o => by
    let T : U →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (f x)) fun s t => congrArg Multiplicative.ofAdd (o.2.2 _ s.2 _ t.2)
    exact (map_commutatorElement T ⟨y, u⟩ ⟨z, v⟩).trans (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))⟩⟩
  obtain ⟨fU, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U cr.1 cr.1
  have := fU.1
  have := ps_dom f2
  obtain ⟨O₁, d₁, c₁, F⟩ := cy p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr O le mem a2
  refine ⟨O₁ ⊓ O, d₁, cr_inf₂ c₁ cO, fun W l d o c sI => ?_⟩
  obtain ⟨n, x, v, σ, t, F1, F2⟩ := F W (l.trans inf_le_left) d o c
  clear F
  have ke := deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr
  have lU := (l.trans inf_le_right).trans le
  obtain ⟨k1, -, k2⟩ := (ke U le_rfl cr.1).2 W lU c
  obtain ⟨r, er, hr⟩ := k2 _ ((dr_le_self d).trans k1)
  obtain ⟨k1', -, k2⟩ := (ke O le cO.1).2 W (l.trans inf_le_right) c
  obtain ⟨r', er', hr'⟩ := k2 _ ((dr_le_self d).trans k1')
  have sa := sa_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr U le_rfl cr.1 O ab (Subgroup.inclusion le) _ ((dr_le_self d).trans (le_inf k1' k1))
  have ev : HoldsForDeepGroups p κ.range U (· ⊆ Set.range fun k => ⇑(r k)) := ⟨W, d, c, fun W' l' d' o' c' k ⟨u, m, e⟩ => er.le ⟨u, dr_le_dr_of_le ((ke W lU c.1).2 W' l' c').1 o' m, e⟩⟩
  have ra : ∀ I : Fa p U, psR (Set.range fun k => ⇑(r k)) I → IsRationalStableFamily κ.range I := fun I h => ⟨h.1, ev_mono₃ ev fun _ q => (stable_and_genericPairCondition_mono (I' := I) q).1 h⟩
  have sg : ∀ I I' : Fa p U, genericPairCondition (Set.range fun k => ⇑(r k)) I I' → SplitsOffThinSet κ.range ContinuousTwistedCocycles TwistedCoboundaries I I' := fun I I' h => ev_mono₃ ev fun _ q => (stable_and_genericPairCondition_mono q).2 h
  obtain ⟨ψ₀, -, c₀, n₀⟩ := exists_point_of_holdsOffThinSubset (Th_restriction_ne_one ab fU (th_ne uU.2.1))
  obtain ⟨y₀, n₀⟩ := DFunLike.ne_iff.1 n₀
  clear ke k2
  have cj : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  have o1 : HoldsOffThinSet fun ω : Pt p U => ω (Subgroup.inclusion le y₀) ≠ 1 := ⟨_, ps_s1.1 (Subgroup.inclusion le y₀), ⟨ψ₀, trivial, c₀, sub_ne_zero.2 n₀⟩, fun _ _ _ q => sub_ne_zero.1 q⟩
  have e : ∀ k y, Subgroup.inclusion le (r' k y) = r k (Subgroup.inclusion le y) := fun k y => Subtype.ext (((hr' k).2.1 y).trans ((hr k).2.1 (Subgroup.inclusion le y)).symm)
  have a1 := affineCharMap_comp (p := p) (.inl U U) (.prodMk_left 1)
  have a2' := affineCharMap_comp (p := p) (.inr U U) (.prodMk_right 1)
  have s : ∀ ψ : Pt p U, Continuous ψ → Continuous ((1 : Pt p U).coprod ψ) := fun ψ c => continuous_const.mul c.snd'
  obtain ⟨φ, φ1, φ2, φ3⟩ := Th_and_of_isDomain F2 (Th_and_of_isDomain (holdsOffThinSet_comp_of_exists_lift f2 a1 (fun ψ c => ⟨ψ.coprod 1, c.fst'.mul continuous_const, by simp⟩) o1)
    (Th_and_of_isDomain (holdsOffThinSet_comp_of_exists_lift f2 a2' (fun ψ c => ⟨_, s ψ c, by simp⟩) o1) (holdsOffThinSet_comp_of_exists_lift f2 (affineCharMap_mul a1 a2') (fun ψ c => ⟨_, s ψ c, by simp⟩) o1)))
  let cn : U → O := fun y => ⟨y.1⁻¹ * y₀ * y, by simpa using cO.2 (MulAut.conj y.1⁻¹) (show Continuous fun z => y.1⁻¹ * z * y.1⁻¹⁻¹ by fun_prop) _ y₀.2⟩
  rw [er'] at φ3 ⊢
  rw [er, er'] at sa
  have B : psB (Subgroup.inclusion le) r r' y₀ cn t φ := by
    refine ⟨fun _ => rfl, e, fun k => ⟨(hr k).1, (hr k).2.2⟩, fun k => (hr' k).1, cj, exists_isCupProductPrimitive_of_mul_ne_one p Q g a b G₀ p2 hQ h3 h4 h5 U cr.1, ⟨φ, φ1, φ2, fun _ _ _ q => q⟩, ?_⟩
    rintro Ψ q h _ _ rfl rfl
    obtain ⟨u, w⟩ := φ3 Ψ trivial q h
    obtain ⟨u1, u2, u3⟩ := u _ _ rfl rfl
    have q1 := (continuous_and_mem_Ch_of_affineFamily a1).1 q
    have m : ∀ k ∈ (Set.range fun k => ⇑(r' k)) ∪ rs (U.map MulAut.conj) O, (∃ l ∈ Set.range fun k => ⇑(r k), ∀ y, Subgroup.inclusion le (k y) = l (Subgroup.inclusion le y)) ∨
        ∃ u, ∀ y, Subgroup.inclusion le (k y) = u * Subgroup.inclusion le y * u⁻¹ := by
      rintro k (⟨k, rfl⟩ | ⟨_, ⟨u, m, rfl⟩, f⟩)
      exacts [.inl ⟨_, ⟨k, rfl⟩, e k⟩, .inr ⟨⟨u, m⟩, fun y => Subtype.ext (f y)⟩]
    refine ⟨w, fun i => ⟨_, u1 i⟩, u2, fun C D s s' z => ?_⟩
    refine sa _ _ _ C _ rfl q1 ((continuous_and_mem_Ch_of_affineFamily a2').1 q) (fun f => w.1 (DFunLike.congr_fun f y₀)) (fun f => w.2.1 (DFunLike.congr_fun f y₀)) (fun f => w.2.2 (DFunLike.congr_fun f y₀)) ⟨coboundary_le_cocycle q1, le_rfl, ?_⟩ s (stable_map_funLeft cj m s')
      (u3 _ _ (stable_map_funLeft cj (fun k o => m k (.inl o)) s) ?_ z)
    · rintro _ ⟨k, rfl⟩ _
      exact ps_zk' (hr k).1 (map_mul _) ((hr k).2.2 _ q1)
    rw [← MonoidHom.mul_comp]
    exact stable_map_funLeft cj (fun k o => m k (.inl o)) s'
  have H : psH (Set.range fun k => ⇑(r k)) (Sum.elim xU (Subgroup.inclusion le ∘ x)) (psU (Subgroup.inclusion le) y₀ cn t φ) (Subgroup.inclusion le y₀) := by
    refine ⟨bf, fU, f2, fun ψ c m q => cocycle_eq_zero_of_comp_eq_zero (ub_of_uv hQ uU) c m (funext fun i => congrFun q (.inl i)), fun ψ q h => ?_, o1, ps_e φ1 (fun i => (F1 i).2) _, ?_, fun i π ω u w => ps_bz' B u w i, coveringStep_product_condition B,
      fun I I' u w z => ?_, fun I u z => sI I ⟨ra I u, sg I I z⟩⟩
    · have kz := (sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ h3 h4 h5 U hU xU χU U uU fU (uc p U) ⟨id, 1, continuous_id, .const 1, fun _ _ => (mul_one _).symm⟩).2.2
      rw [((kz ⟨ψ, q⟩ ψ rfl).2.1 (by rintro rfl; exact h rfl)).1]
      refine span_mono ?_
      rintro _ ⟨s, m, rfl⟩
      choose f f1 f2 using fun y => exists_boundedFunction_eq_value (s y)
      refine ⟨fun ω y => f y ω, ⟨f1, fun ω w => ?_⟩, funext fun y => f2 y ⟨ψ, q⟩⟩
      beta_reduce
      rw [show (fun y => f y ω) = vl ⟨ω, w⟩ ∘ s from funext fun y => f2 y ⟨ω, w⟩]
      exact (kz ⟨ω, w⟩ ω rfl).1 s m
    · rintro _ ⟨k, rfl⟩
      exact ⟨(hr k).1, map_mul _, (hr k).2.2⟩
    exact yi p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr U le_rfl cr.1 I I' (ra I u) (ra I' w) (ev_mono₃ a2 fun _ t => holdsOffThinSubset_mono t fun _ _ _ o S' c => o S' _ c.2.1.2.1 c) (sg I I' z)
  obtain ⟨R, R1, R2⟩ := ps_all H
  refine ⟨_, h3_up fU ab R1, fun χ u ω w q q' ζ z c m m' c' k => ?_⟩
  have f : ζ ∈ FiniteOrderCharacters₂ p U := mem_finiteOrderCharacters_of_isOpen_le_ker (U := O.subgroupOf U) (cO.1.preimage continuous_subtype_val) fun y m => (DFunLike.congr_fun z (⟨y, m⟩ : O) :)
  exact ps_pa' B H u w f z m c' (R2 _ (IsLocallyConstant.mul u f) _ (IsLocallyConstant.mul w f) (q ζ z).1 (q' ζ z).1 c m m' k)
theorem psp_of (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (cy : BoundedStepsSpanAndReadSplittings) : PS' := psp_main h.1 h.2.2.2.2.2.2 cy
end ProPGrothendieck.VirtuallySolubleAction
