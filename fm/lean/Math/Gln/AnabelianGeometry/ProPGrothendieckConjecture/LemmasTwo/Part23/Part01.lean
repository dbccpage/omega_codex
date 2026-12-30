import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} {κ : E →* MulAut Q} {r : E →* padicAbsGaloisGroup p}
  {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q)
theorem form_perfect_on_cuspKilling_maps : (∀ φ : (Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∃ h ∈ cuspKillingSubmodule S, ∀ m ∈ cuspKillingSubmodule S, MarkedSurfaceGroups.rvB S.a S.b m h = φ m) ∧ (∀ d ∈ cuspKillingSubmodule S, (∀ m ∈ cuspKillingSubmodule S, MarkedSurfaceGroups.rvB S.a S.b m d = 0) → d = 0) ∧
    ∀ s : Set (Q → ℂ_[p]), LinearIndependent ℂ_[p] ((↑) : s → Q → ℂ_[p]) → (∀ m : s, m.1 ∈ cuspKillingSubmodule S) → Finite s := by
  obtain ⟨A, B, v, ex⟩ := d1_dual S
  have v1 := fun k i => ((v k).2.2.2 i).1
  have v2 := fun k i => ((v k).2.2.2 i).2.1
  have v3 := fun k i => ((v k).2.2.2 i).2.2.1
  have v4 := fun k i => ((v k).2.2.2 i).2.2.2
  refine ⟨fun φ => ⟨∑ k, ((-φ (B k)) • A k + φ (A k) • B k), sum_mem fun k _ => add_mem (Submodule.smul_mem _ _ (v k).1) (Submodule.smul_mem _ _ (v k).2.1), fun m hm => ?_⟩,
    fun d hd o => d1_ext S hd (fun k => ?_) fun k => ?_, fun s li sc => ?_⟩
  · rw [congrArg φ (ex m hm), MarkedSurfaceGroups.handle_bilinForm_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [v1, v2, v3, v4]
  · simpa [MarkedSurfaceGroups.handle_bilinForm_eq_sum, v3, v4] using o _ (v k).2.1
  · simpa [MarkedSurfaceGroups.handle_bilinForm_eq_sum, v1, v2] using o _ (v k).1
  · have : Finite ↥(Set.range A ∪ Set.range B) := (Set.finite_range _).union (Set.finite_range _)
    refine LinearIndependent.finite_of_le_span_finite _ li (Set.range A ∪ Set.range B) ?_
    rintro _ ⟨m, rfl⟩
    rw [ex _ (sc m)]
    exact sum_mem fun k _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨k, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨k, rfl⟩)))
theorem d1_one (sh : ShrinkingClaim) (hf : SecondStepRelation) (ta : TA) (ax : IsFiniteIndexLocalAction j κ r) (mn : ∀ᶠ e in 𝓝 (1 : E), ∀ k, ∃ t, d1R κ r (S.c k) e t) (wl : HasWeightsZeroOneKilling κ r ⊤ (⋃₀ CuspGroups₄ S)) (i : Fin (n + 1))
    (nl : ∀ ψ, SubgroupFunctionCondition κ r ⊤ 0 ψ → DifferenceIsCoboundary j r ψ (AssociatedSubgroup j (S.c 0 (ofAdd 1))) (AssociatedSubgroup j (S.c i (ofAdd 1)))) :
    ∃ l, SubgroupFunctionCondition κ r ⊤ 1 l ∧ ∀ k, l (S.c k (ofAdd 1)) = (if k = i then 1 else 0) - if k = 0 then 1 else 0 := by
  obtain rfl | i0 := eq_or_ne i 0
  · exact ⟨0, ⟨(d1H p Q).zero_mem, .of_forall fun e y => by simp [d1_s]⟩, fun _ => (sub_self _).symm⟩
  obtain ⟨p1, p2, p3⟩ := form_perfect_on_cuspKilling_maps S
  obtain ⟨s, s1, s2, s3⟩ := exists_linearIndependent ℂ_[p] {ψ : Q → ℂ_[p] | (∀ x ∈ ⋃₀ CuspGroups₄ S, ψ x = 0) ∧ ∃ m ≤ 1, SubgroupFunctionCondition κ r ⊤ m ψ}
  choose w w1 wm using fun m : s => (s1 m.2).2
  have sc : ∀ m : s, m.1 ∈ cuspKillingSubmodule S := fun m => ⟨(wm m).1, fun k => (s1 m.2).1 _ (d1_mem S k)⟩
  have := p3 s s3 sc
  have : ∀ m : s, ∃ b, ∀ᶠ e in 𝓝 (1 : E), ∃ u t, d1R κ r (S.c i) e u ∧ d1R κ r (S.c 0) e t ∧ m.1 u - m.1 t = b - zC p (d1x r e) ^ w m * r e • b := fun m => by
    have a := wm m
    obtain o | o := Nat.le_one_iff_eq_zero_or_eq_one.1 (w1 m) <;> rw [o] at a ⊢
    · simpa only [pow_zero, one_mul] using d1_b0 ax S mn (sc m) sh (nl _ a)
    · simpa only [pow_one] using d1_b1 ax S mn (sc m) hf ta i0 a
  choose b hb using this
  obtain ⟨l, hl, rs, ol⟩ : ∃ l, IsZeroExtendedHom ⊤ l ∧ (∀ k, l (S.c k (ofAdd 1)) = (if k = i then 1 else 0) - if k = 0 then 1 else 0) ∧ ∀ m : s, MarkedSurfaceGroups.rvB S.a S.b m.1 l = b m := by
    obtain ⟨l, hl, rs⟩ := d1_res S i 0
    obtain ⟨φ, hφ⟩ := (Finsupp.linearCombination ℂ_[p] (fun m : s => b m - MarkedSurfaceGroups.rvB S.a S.b m.1 l) ∘ₗ s3.repr).exists_extend
    obtain ⟨h, h1, h2⟩ := p1 φ
    refine ⟨l + h, (d1H p Q).add_mem hl h1.1, fun k => by rw [Pi.add_apply, h1.2, add_zero, rs], fun m => ?_⟩
    have := DFunLike.congr_fun hφ ⟨m.1, Submodule.subset_span ⟨m, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, s3.repr_eq_single m _ rfl, Finsupp.linearCombination_single, one_smul] at this
    rw [map_add, h2 _ (sc m), show φ m.1 = _ from this, add_sub_cancel]
  have ck : ∀ {F : Q → ℂ_[p]} (e : E), IsZeroExtendedHom ⊤ F → IsZeroExtendedHom ⊤ (F ∘ κ e) := fun e h => d1_mk (h.1.comp (d1_k1 ax e)) fun x y => by simp [d1_m h]
  have cr : ∀ {F : Q → ℂ_[p]} {e : E} {k t}, IsZeroExtendedHom ⊤ F → d1R κ r (S.c k) e t → F (κ e (S.c k (ofAdd 1))) = zC p (d1x r e) * F (S.c k (ofAdd 1)) := fun h o => by
    rw [o, d1_c h, d1_z h]
  refine ⟨l, ⟨hl, ?_⟩, rs⟩
  filter_upwards [mn, (continuous_inv.tendsto' 1 1 inv_one).eventually mn, eventually_all.2 hb, eventually_all.2 fun m => (wm m).2] with e e1 e2 e3 e4 y
  have hs : IsZeroExtendedHom ⊤ (d1s (r e) ∘ l) := d1_mk ((d1_sc _).comp hl.1) fun x y => by simp [d1_m hl]
  have := p2 (l ∘ κ e - zC p (d1x r e) • d1s (r e) ∘ l) ⟨(d1H p Q).sub_mem (ck e hl) ((d1H p Q).smul_mem _ hs), fun k => by
    obtain ⟨t, o⟩ := e1 k
    simp [cr hl o, rs, apply_ite (d1s (r e))]⟩ fun m hm => by
      have c : m ∘ κ e⁻¹ ∈ cuspKillingSubmodule S := ⟨ck _ hm.1, fun k => (e2 k).elim fun t o => (cr hm.1 o).trans (by rw [hm.2, mul_zero])⟩
      have z := (Submodule.span_le (p := LinearMap.ker ((MarkedSurfaceGroups.rvB S.a S.b).flip (l ∘ κ e - zC p (d1x r e) • d1s (r e) ∘ l) ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] (κ e)))).2 (fun f o => by
        obtain ⟨u, t, a1, a2, a3⟩ := e3 ⟨f, o⟩
        have a4 : f ∘ κ e = zC p (d1x r e) ^ w ⟨f, o⟩ • d1s (r e) ∘ f := funext (e4 ⟨f, o⟩)
        have a5 : MarkedSurfaceGroups.rvB S.a S.b (d1s (r e) ∘ f) (d1s (r e) ∘ l) = d1s (r e) (b ⟨f, o⟩) := by rw [← ol]; simp [MarkedSurfaceGroups.handle_bilinForm_eq_sum]
        show MarkedSurfaceGroups.rvB S.a S.b (f ∘ κ e) _ = 0
        rw [map_sub, d1_hf ax hf S i0 hl rs (sc ⟨f, o⟩) e1 a1 a2, ol ⟨f, o⟩, a3, a4, map_smul, map_smul, LinearMap.smul_apply, a5, d1_s, smul_eq_mul, smul_eq_mul]
        ring) (s2.ge (wl _ c.1 (d1_kill S c)))
      rw [show m = (m ∘ κ e⁻¹) ∘ κ e from funext fun x => by simp]
      exact z
  rw [pow_one]
  exact sub_eq_zero.1 (congrFun this y)
end
theorem d1_of (sh : ShrinkingClaim) (hf : SecondStepRelation) (ta : TA) : D1 := by
  intro p _ Q E _ _ _ _ _ _ j κ r ax g n S mn wl nl F hF _
  choose l l1 l2 using fun i => d1_one S sh hf ta ax (mn.2.mono fun e o k => (isConj_iff.1 (o k)).imp fun t a => a.symm) wl i fun ψ => nl ψ i
  have c : F - ∑ i, F (S.c i (ofAdd 1)) • l i ∈ cuspKillingSubmodule S := ⟨(d1H p Q).sub_mem hF (sum_mem fun i _ => (d1H p Q).smul_mem _ (l1 i).1), fun k => by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, l2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, d1_sum S hF]
    simp⟩
  rw [← sub_add_cancel F (∑ i, F (S.c i (ofAdd 1)) • l i)]
  refine add_mem (Submodule.span_mono ?_ (wl _ c.1 (d1_kill S c))) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  · exact fun _ o => ⟨fun _ h => h.elim, o.2⟩
  · exact ⟨fun _ h => h.elim, 1, le_rfl, l1 i⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
