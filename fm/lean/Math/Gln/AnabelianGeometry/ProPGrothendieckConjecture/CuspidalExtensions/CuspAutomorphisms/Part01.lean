import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.Part02

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [TopologicalSpace G] [Pf G]

theorem character_condition_subgroupOf_of_finiteIndex {χ : G →* ℤ_[p]ˣ} {J : W → Subgroup G} (hA : ArithmeticCharacterCondition χ J) (w₀ : W) (H N : Subgroup G) [N.Normal] (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G))
    (hJ : ∀ w, N ≤ J w) (hf : (H ⊔ N).FiniteIndex) (hi : ∀ w, ∃ x ∈ H, x ∈ J w ∧ ¬ IsOfFinOrder (χ x)) :
    ArithmeticCharacterCondition (χ.comp H.subtype) fun w => (J w).subgroupOf H := by
  have := profinite_of_isClosed_subgroup H hH
  refine ⟨hA.1.comp continuous_subtype_val, fun w => ?_, fun U ψ hψ h => ?_⟩
  · obtain ⟨x, a, b, c⟩ := hi w
    exact ⟨⟨x, a⟩, b, c⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  let f := (QuotientGroup.mk' N).comp H.subtype
  let V := (U.toSubgroup.map f).comap (QuotientGroup.mk' N)
  have hV : ∀ x, x ∈ V ↔ ∃ u : U, (u.1.1)⁻¹ * x ∈ N := fun x =>
    ⟨fun ⟨u, a, b⟩ => ⟨⟨u, a⟩, QuotientGroup.eq.1 b⟩, fun ⟨u, b⟩ => ⟨u.1, u.2, QuotientGroup.eq.2 b⟩⟩
  have : V.FiniteIndex := ⟨by
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.index_map]
    refine mul_ne_zero (Subgroup.finiteIndex_of_le le_sup_left).index_ne_zero ?_
    rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.index_map, QuotientGroup.ker_mk', QuotientGroup.range_mk', Subgroup.index_top, mul_one]
    exact hf.index_ne_zero⟩
  have cl : ∀ C : Set (Multiplicative ℤ_[p]), IsClosed C → IsClosed {x : G | ∃ u : U, (u.1.1)⁻¹ * x ∈ N ∧ ψ u ∈ C} := fun C hC => by
    convert isClosedMap_fst_of_compactSpace (X := G) (Y := U) _
      ((hN.preimage (f := fun z : G × U => (z.2.1.1)⁻¹ * z.1) (by fun_prop)).inter (hC.preimage (hψ.comp continuous_snd))) using 1
    ext x
    exact ⟨fun ⟨u, a⟩ => ⟨(x, u), a, rfl⟩, by rintro ⟨z, a, rfl⟩; exact ⟨z.2, a⟩⟩
  have hO : IsOpen (V : Set G) := V.isOpen_of_isClosed_of_finiteIndex (by
    convert cl _ isClosed_univ using 1
    ext x
    simpa using hV x)
  choose r hr using fun x : V => (hV x.1).1 x.2
  have key : ∀ (x : V) (u : U), (u.1.1)⁻¹ * x.1 ∈ N → ψ (r x) = ψ u := fun x u a => by
    have := h w₀ (u⁻¹ * r x) (hJ w₀ (by
      convert mul_mem a (inv_mem (hr x)) using 1
      show (u.1.1)⁻¹ * (r x).1.1 = _
      group))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  let θ : V →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x => ψ (r x)) fun x y => by
    rw [← map_mul]
    refine key _ _ ?_
    convert mul_mem (‹N.Normal›.conj_mem _ (hr x) ((r y).1.1)⁻¹) (hr y) using 1
    show ((r x).1.1 * (r y).1.1)⁻¹ * (x.1 * y.1) = _
    group
  have := hA.2.2 ⟨V, hO⟩ θ (continuous_iff_isClosed.2 fun C hC => by
    have e : θ ⁻¹' C = Subtype.val ⁻¹' {x : G | ∃ u : U, (u.1.1)⁻¹ * x ∈ N ∧ ψ u ∈ C} :=
      Set.ext fun x => ⟨fun a => ⟨r x, hr x, a⟩, fun ⟨u, a, b⟩ => by rwa [← key x u a] at b⟩
    exact (e ▸ (cl C hC).preimage continuous_subtype_val : IsClosed (θ ⁻¹' C))) fun w x a => h w (r x) (by
      have := mul_mem a (inv_mem (hJ w (hr x)))
      simpa [Subgroup.mem_subgroupOf] using this)
  ext u
  have e := DFunLike.congr_fun this ⟨u.1.1, (hV _).2 ⟨u, by simp⟩⟩
  exact congrArg toAdd ((key _ u (by simp)).symm.trans e)
end

theorem HC_of : LF → ObstructionMeasureOnOrbits → ProfiniteActionLemma1 → CompactSpaceProfiniteGroupLemma → HyperbolicSurfaceCuspLemma → SurfaceGroupBasicProperties → MarkedAutomorphismMainLemma := by
  intro hL hO hW hQ hC hK p _ g n F _ _ _ S j G W _ _ _ χ ac N J w₀ o hg hA hF hJ ho hl hm hw h0
  have hN := le_character_ker_of_hyperbolic hF hC hK hg
  have := hF.2.2.2.1
  have s1 : ∀ i, ∀ x ∈ cuspStabilizer (S.c i) χ ac, ∀ k (φ : LocallyConstant _ (ZMod (p ^ k))), (∀ t, φ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = φ t) →
      o x (S.c i (ofAdd 1)) k φ = 0 := fun i x hx k φ e => by
    have := profinite_of_isClosed_subgroup _ (isClosed_cuspStabilizer hF i)
    let _ := tupleMulAction (ac.comp (cuspStabilizer (S.c i) χ ac).subtype) (j + 1)
    have := continuousSMul_tuples_of_continuous_action (j := j + 1) (ac.comp (cuspStabilizer (S.c i) χ ac).subtype) (hF.2.1.comp (f := fun z : cuspStabilizer (S.c i) χ ac × F => (z.1.1, z.2)) (by fun_prop))
    have mq : ∀ q : F → TestFunctionFunctional p (Fin (j + 1) → F), Zce q → IsMeasureOnAdaptedFunctions (fun x : N.subgroupOf (cuspStabilizer (S.c i) χ ac) => (x.1 • ·)) {1} (q (S.c i (ofAdd 1))) := fun q hq =>
      ⟨fun k φ ψ _ _ => (hq.1.1 _).1 k φ ψ, fun k k' θ φ ψ _ => (hq.1.1 _).2 k k' θ φ ψ⟩
    refine functional_eq_zero_of_sub_const ((ho x).2 _) φ (hQ p _ _ (χ.comp (cuspStabilizer (S.c i) χ ac).subtype) (N.subgroupOf _) {1} j W _ w₀ (fun x => o x.1 (S.c i (ofAdd 1)))
      (character_condition_subgroupOf_of_finiteIndex hA w₀ _ N (isClosed_cuspStabilizer hF i) hF.2.2.2.2.1 hJ (finiteIndex_cuspStabilizer_sup hF hN i) fun w => ?_) inferInstance
      (hF.2.2.2.2.1.preimage continuous_subtype_val) (fun b hb => hN hb) isClosed_singleton (by rintro b _ rfl; funext a; exact map_one (ac b.1))
      (fun b t ht hb => isOfFinOrder_character_of_fixed_tuple hF hL hg b.1 t ht hb) (fun b => mq _ (ho _)) (fun k φ _ => (hl _ k φ).comp_continuous continuous_subtype_val)
      (fun a b k φ ψ f1 f2 => ?_) (fun w => ?_) (fun a ha k φ f1 => Kc_of_vanishesOnCuspGroups (vanishesOnCuspGroups_of_Bc (h0 a.1 ha)) i k φ ((invariant_cuspStabilizer_iff hF hC hg hN i φ).1 f1.1))
      ⟨x, hx⟩ k _ ⟨(invariant_cuspStabilizer_iff hF hC hg hN i _).2 fun t => congrArg (· - φ 1) (e t), by rintro _ rfl; exact sub_self (φ 1)⟩)
    · obtain ⟨y, a, b⟩ := hA.2.1 w
      obtain ⟨l, c, H⟩ := exists_pow_eq_cuspStabilizer_mul hF hN y
      obtain ⟨u, hu, z, hz, e'⟩ := H i
      refine ⟨u, hu, by simpa [← e'] using mul_mem (pow_mem a l) (inv_mem (hJ w hz)), fun f => b ?_⟩
      have : χ u = χ y ^ l := by rw [← map_pow, ← e', map_mul, show χ z = 1 from hN hz, mul_one]
      exact (show IsOfFinOrder (χ y ^ l) from this ▸ f).of_pow c.ne'
    · exact sub_eq_iff_eq_add'.1 (key_eq_of_isScaledPullback_conj_invariant hF (ho _) a.2 (hm a.1 b.1) φ ψ ((invariant_cuspStabilizer_iff hF hC hg hN i φ).1 f1.1) f2)
    · obtain ⟨δ, d1, d2⟩ := hw w
      refine ⟨_, mq δ d1, fun a ha k φ ψ f1 f2 => ?_⟩
      obtain ⟨δ', d3, d4⟩ := d2 a.1 ha
      have f3 := (invariant_cuspStabilizer_iff hF hC hg hN i φ).1 f1.1
      rw [← key_eq_of_isScaledPullback_conj_invariant hF d1 a.2 d3 φ ψ f3 f2]
      exact sub_eq_zero.1 (Kc_of_vanishesOnCuspGroups (vanishesOnCuspGroups_of_Bc d4) i k φ f3)
  have s2 : ∀ x, IsCoboundaryOnCusps S (o x) := fun x => by
    obtain ⟨y, a, b⟩ := hA.2.1 w₀
    obtain ⟨l, c, H⟩ := exists_pow_eq_cuspStabilizer_mul hF hN (x⁻¹ * y * x⁻¹⁻¹)
    rw [conj_pow] at H
    have k1 : IsCoboundaryOnCusps S (o (x⁻¹ * y ^ l * x⁻¹⁻¹)) := fun i k φ e => by
      obtain ⟨u, hu, z, hz, e'⟩ := H i
      have := Kc_of_vanishesOnCuspGroups (vanishesOnCuspGroups_of_Mv hF (hm u z) (vanishesOnCuspGroups_of_Bc (h0 z (hJ _ hz)))) i k φ e
      rw [e'] at this
      exact (sub_eq_zero.1 this).trans (s1 i u hu k φ e)
    have k2 := vanishesOnCuspGroups_of_Mv hF (hm x _) (vanishesOnCuspGroups_of_Kc (ho _) k1)
    rw [show x * (x⁻¹ * y ^ l * x⁻¹⁻¹) = y ^ l * x by group] at k2
    refine hi_k hF hL hW hC hK hg (ho x) (x := y ^ l) (fun f => b ((map_pow χ y l ▸ f : IsOfFinOrder (χ y ^ l)).of_pow c.ne')) (hm _ x) ?_
    convert vanishesOnCuspGroups_sub (vanishesOnCuspGroups_of_Bc (h0 _ (pow_mem a l))) k2 using 1
    abel
  intro x
  obtain ⟨μ, h1, h2⟩ := hO p g n F S j hg
  refine h2 _ (ho x) (s2 x) fun V => ?_
  obtain ⟨U, u1, u2, u3, u4⟩ := hi_u hF V
  refine ⟨U, u1, u2, u3, fun k φ e => ?_⟩
  let _ := tupleMulAction ac (j + 1)
  have := continuousSMul_tuples_of_continuous_action (j := j + 1) ac hF.2.1
  refine hQ p G _ χ N (SubgroupOrCuspTuples S U _) j W J w₀ (fun x => μ U (o x)) hA hF.2.2.2.1 hF.2.2.2.2.1 hN (isClosed_subgroupOrCuspTuples U u2) (comp_mem_subgroupOrCuspTuples hF U u4)
    (fun b t ht hb => isOfFinOrder_character_of_fixed_tuple hF hL hg b t (by rintro rfl; exact ht (Or.inl fun _ => one_mem U)) hb)
    (fun x => isMeasureOnAdaptedFunctions_of_conj hF _ ((h1 U u2 u3).1 _ (ho x) (s2 x))) (fun k φ f1 => ?_) (fun a b k φ ψ f1 f2 => ?_) (fun w => ?_) (fun a ha k φ f1 => ?_)
    x k φ ((Ok_action_iff_Ok_conj hF _ _).2 e)
  · obtain ⟨⟨l, z, ξ, -, a2⟩, -⟩ := (h1 U u2 u3).2 k φ ((Ok_action_iff_Ok_conj hF _ _).1 f1)
    simp only [a2]
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [Filter.eventually_all.2 fun i => (hl (z i) k (ξ i)).eventually_eq a] with b hb
    simp only [hb]
  · obtain ⟨⟨l, z, ξ, -, a2⟩, a3⟩ := (h1 U u2 u3).2 k φ ((Ok_action_iff_Ok_conj hF _ _).1 f1)
    simp only [← a3 _ _ _ _ ψ (continuous_action_apply₂ hF a) (hF.2.2.1 a) (u4 a) (ho b) (s2 b) (hm a b) f2, a2, Pi.sub_apply, Finset.sum_sub_distrib, add_sub_cancel]
  · obtain ⟨δ, d1, d2⟩ := hw w
    have dk : IsCoboundaryOnCusps S δ := by
      obtain ⟨y, a, b⟩ := hA.2.1 w
      obtain ⟨δ', d3, d4⟩ := d2 y a
      exact hi_k hF hL hW hC hK hg d1 b d3 (by simpa using vanishesOnCuspGroups_sub (vanishesOnCuspGroups_of_Kc (ho y) (s2 y)) (vanishesOnCuspGroups_of_Bc d4))
    refine ⟨_, isMeasureOnAdaptedFunctions_of_conj hF _ ((h1 U u2 u3).1 _ d1 dk), fun a ha k φ ψ f1 f2 => ?_⟩
    obtain ⟨δ', d3, d4⟩ := d2 a ha
    obtain ⟨⟨l, z, ξ, a1, a2⟩, a3⟩ := (h1 U u2 u3).2 k φ ((Ok_action_iff_Ok_conj hF _ _).1 f1)
    have := Bc_sum_eq_zero_of_cycle d4 z ξ a1
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at this
    simp only [← a3 _ _ _ _ ψ (continuous_action_apply₂ hF a) (hF.2.2.1 a) (u4 a) d1 dk d3 f2, a2, this]
  · obtain ⟨⟨l, z, ξ, a1, a2⟩, -⟩ := (h1 U u2 u3).2 k φ ((Ok_action_iff_Ok_conj hF _ _).1 f1)
    exact (a2 _).trans (Bc_sum_eq_zero_of_cycle (h0 a ha) z ξ a1)
end ProPGrothendieck.CuspidalExtension
