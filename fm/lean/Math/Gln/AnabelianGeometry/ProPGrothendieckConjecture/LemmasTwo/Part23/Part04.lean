import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} {κ : E →* MulAut Q} {r : E →* padicAbsGaloisGroup p}
  (ax : IsFiniteIndexLocalAction j κ r) {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) {i : Fin (n + 1)} (mn : ∀ᶠ e in 𝓝 (1 : E), ∀ k, ∃ t, d1R κ r (S.c k) e t) {m : Q → ℂ_[p]} (hm : m ∈ cuspKillingSubmodule S)
def d1s (σ : padicAbsGaloisGroup p) : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom _ ℂ_[p] σ
theorem d1_s (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • x = d1s σ x := rfl
theorem d1_sc (σ : padicAbsGaloisGroup p) : Continuous (d1s σ) := (continuous_const (y := σ)).smul continuous_id
include ax mn hm
theorem d1_b0 (sh : ShrinkingClaim) (nl : DifferenceIsCoboundary j r m (AssociatedSubgroup j (S.c 0 (ofAdd 1))) (AssociatedSubgroup j (S.c i (ofAdd 1)))) :
    ∃ b, ∀ᶠ e in 𝓝 (1 : E), ∃ s t, d1R κ r (S.c i) e s ∧ d1R κ r (S.c 0) e t ∧ m s - m t = b - r e • b := by
  obtain ⟨b, hb⟩ := nl
  obtain ⟨A, a1, B, b1, w⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := (1 : E)) (y := (1 : Q)) ▸ hb)
  have s1 := d1_sh ax sh (mn.mono fun _ o => o i) ((continuous_inv.tendsto' 1 1 inv_one).eventually b1) univ_mem
  refine ⟨b, (d1_sh ax sh (mn.mono fun _ o => o 0) univ_mem (a1.and s1)).mono ?_⟩
  rintro _ ⟨q₀, -, _, ⟨a, q, y, e, -, z, rfl⟩, x, rfl⟩
  have := w a y (d1_nz ax x) (by simpa using d1_nz ax z)
  refine ⟨q₀ * q, q₀, by simpa [mul_assoc] using d1_RN ax (q₀ * q) z, d1_RN ax q₀ x, ?_⟩
  rw [d1_i hm.1] at this
  rw [d1_m hm.1, map_mul, galois_map_image_eq_one ax, one_mul]
  linear_combination -this
theorem d1_b1 (hf : SecondStepRelation) (ta : TA) (i0 : i ≠ 0) (wm : SubgroupFunctionCondition κ r ⊤ 1 m) :
    ∃ b, ∀ᶠ e in 𝓝 (1 : E), ∃ s t, d1R κ r (S.c i) e s ∧ d1R κ r (S.c 0) e t ∧ m s - m t = b - zC p (d1x r e) * r e • b := by
  obtain ⟨l, hl, rs⟩ := d1_res S i 0
  have rc := ax.2.2.2.2.1
  obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 (mn.and (wm.2.and ax.2.2.2.2.2.2.2.2.1))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
  obtain ⟨U, oU, hU⟩ : ∃ U : Subgroup E, IsOpen (U : Set E) ∧ (U : Set E) ⊆ T := ⟨N.toSubgroup, N.isOpen, hN⟩
  have f := fun e : U => sT (hU e.2)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have : Pf U := {}
  choose t ht using fun e : U => (f e).1
  have k := fun (e : U) {s u} => d1_hf ax hf S i0 hl rs hm (f e).1 (s := s) (t := u)
  have uq : ∀ (e : U) {s u}, d1R κ r (S.c i) e s → d1R κ r (S.c 0) e u → m (t e i) - m (t e 0) = m s - m u := fun e s u a b =>
    sub_right_injective (mul_left_cancel₀ (d1_x0 r e.1) ((k e (ht e i) (ht e 0)).symm.trans (k e a b)))
  have fd := d1_fd S hm
  obtain ⟨b, hb⟩ := ta p U (r.comp U.subtype) (fun e => m (t e i) - m (t e 0)) ax.1 (rc.comp continuous_subtype_val)
    (by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
      exact MarkedSurfaceGroups.wd_open r rc ax.2.2.2.2.2.1 _ oU)
    (by
      have c1 : ∀ q, Continuous fun e : U => m (κ e q) := fun q => hm.1.1.comp ((d1_k2 ax q).comp continuous_subtype_val)
      have c2 : ∀ q, Continuous fun e : U => l (κ e q) := fun q => hl.1.comp ((d1_k2 ax q).comp continuous_subtype_val)
      have c3 : Continuous fun e : U => MarkedSurfaceGroups.rvB S.a S.b (m ∘ κ e) (l ∘ κ e) := by
        simp only [MarkedSurfaceGroups.handle_bilinForm_eq_sum, Function.comp_apply]
        exact continuous_finsetSum _ fun _ _ => ((c1 _).mul (c2 _)).sub ((c1 _).mul (c2 _))
      refine ((continuous_const (y := MarkedSurfaceGroups.rvB S.a S.b m l)).sub (c3.div (continuous_padicInt_to_padicComplex₄.comp ((continuous_scaling_character r rc).comp continuous_subtype_val)) fun e => d1_x0 r e.1)).congr fun e => ?_
      show MarkedSurfaceGroups.rvB S.a S.b m l - MarkedSurfaceGroups.rvB S.a S.b (m ∘ κ e) (l ∘ κ e) / zC p (d1x r e.1) = _
      rw [k e (ht e i) (ht e 0), mul_div_cancel_left₀ _ (d1_x0 r e.1), sub_sub_cancel])
    (fun e o => by
      obtain ⟨q, x⟩ := (f e).2.2 o
      exact (uq e (x ▸ scaling_relation_image ax q) (x ▸ scaling_relation_image ax q)).trans (sub_self _))
    (fun e e' => by
      refine (uq (e * e') (scaling_relation_mul ax (ht e i) (ht e' i)) (scaling_relation_mul ax (ht e 0) (ht e' 0))).trans ?_
      rw [d1_m hm.1, d1_m hm.1, (f e).2.1, (f e).2.1, pow_one]
      show _ = _ + zC p (d1x r e.1) * d1s (r e.1) _
      rw [map_sub, d1_s, d1_s]
      ring)
    (Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ_[p] (Set.range m)) (Submodule.span_le.2 (by
      rintro _ ⟨e, rfl⟩
      exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))))
  refine ⟨-b, mem_of_superset (oU.isOpenMap_subtype_val.image_mem_nhds hb) ?_⟩
  rintro _ ⟨e, x, rfl⟩
  refine ⟨_, _, ht e i, ht e 0, Eq.trans x ?_⟩
  show zC p (d1x r e.1) * r e.1 • b - b = _
  rw [d1_s, d1_s, map_neg]
  ring
end ProPGrothendieck.MotivicMarkedExtensions.W
