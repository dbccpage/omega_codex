import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p)
  (c : Multiplicative ℤ_[p] →ₜ* Q)
abbrev d1x (e : E) : ℤ_[p] := (padicCyclotomicChar (r e) : ℤ_[p]ˣ)
def d1R (e : E) (t : Q) : Prop := κ e (c (ofAdd 1)) = t * c (ofAdd (d1x r e)) * t⁻¹
def exactElementsSubgroup : Subgroup E where
  carrier := {e | ∀ t, κ e (c (ofAdd t)) = c (ofAdd (d1x r e * t))}
  one_mem' t := by simp [d1x]
  mul_mem' {a b} x y t := by rw [map_mul, MulAut.mul_apply, y, x]; simp [d1x, mul_assoc]
  inv_mem' {a} x t := (κ a).injective (by
    rw [x, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]; simp [d1x])
theorem d1_cyc : Cyc (c (ofAdd 1)) = c.toMonoidHom.range := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range c.continuous).isClosed) ?_
  rintro _ ⟨t, rfl⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun u => c (ofAdd u) ∈ Cyc (c (ofAdd 1))) t.toAdd
    ((Subgroup.isClosed_topologicalClosure _).preimage (c.continuous.comp continuous_ofAdd)) fun k => Subgroup.le_topologicalClosure _ ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow]
  exact pow_mem (Subgroup.mem_zpowers _) k
omit [Pf E] in
theorem continuous_scaling_character (rc : Continuous r) : Continuous (d1x r) := padicCyclotomicChar_cont.comp rc
omit [TopologicalSpace E] [Pf E] in
theorem d1_x0 (e : E) : zC p (d1x r e) ≠ 0 := ((padicCyclotomicChar (r e)).isUnit.map (zC p)).ne_zero
variable {κ r c} (ax : IsFiniteIndexLocalAction j κ r)
include ax
theorem continuous_conj_action_uncurry : Continuous fun z : E × Q => κ z.1 z.2 := by
  obtain ⟨-, -, cj, ij, -, -, -, k, -⟩ := ax
  exact (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (((continuous_fst.mul (cj.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (k _ _).symm)
theorem d1_k1 (e : E) : Continuous (κ e) := (continuous_conj_action_uncurry ax).comp (Continuous.prodMk_right e)
theorem d1_k2 (q : Q) : Continuous (κ · q) := (continuous_conj_action_uncurry ax).comp (Continuous.prodMk_left q)
omit [Pf Q] [Pf E] in
theorem conj_action_image_apply (q x : Q) : κ (j q) x = q * x * q⁻¹ := ax.2.2.2.1 (by rw [ax.2.2.2.2.2.2.2.1]; simp)
omit [Pf Q] [Pf E] in
theorem galois_map_image_eq_one (q : Q) : r (j q) = 1 := DFunLike.congr_fun ax.2.2.2.2.2.2.1 q
theorem conj_action_apply_ofAdd_of_scaling {e : E} {t : Q} (h : d1R κ r c e t) (u : ℤ_[p]) : κ e (c (ofAdd u)) = t * c (ofAdd (d1x r e * u)) * t⁻¹ :=
  MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one c c (κ e).toMonoidHom (d1_k1 ax e) _ t h u
theorem scaling_relation_mul {e e' : E} {t t' : Q} (h : d1R κ r c e t) (h' : d1R κ r c e' t') : d1R κ r c (e * e') (κ e t' * t) := by
  rw [d1R, map_mul, MulAut.mul_apply, h', map_mul, map_mul, conj_action_apply_ofAdd_of_scaling ax h, map_inv]
  simp [d1x, mul_assoc]
omit [Pf Q] [Pf E] in
theorem scaling_relation_image (q : Q) : d1R κ r c (j q) q := by rw [d1R, conj_action_image_apply ax]; simp [d1x, galois_map_image_eq_one ax]
theorem d1_RN (q : Q) {e : E} (h : e ∈ exactElementsSubgroup κ r c) : d1R κ r c (j q * e) q := by
  simpa using scaling_relation_mul ax (scaling_relation_image (c := c) ax q) (show d1R κ r c e 1 by simpa [d1R] using h 1)
omit [Pf E] in
theorem d1_nz : exactElementsSubgroup κ r c ≤ AssociatedSubgroup j (c (ofAdd 1)) := fun e he => by
  have k := ax.2.2.2.2.2.2.2.1
  have f : ∀ e ∈ exactElementsSubgroup κ r c, ∀ h ∈ (Cyc (c (ofAdd 1))).map j, e * h * e⁻¹ ∈ (Cyc (c (ofAdd 1))).map j := by
    rw [d1_cyc]
    rintro e he _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (he t.toAdd).symm⟩, k _ _⟩
  exact Subgroup.mem_normalizer_iff.2 fun h => ⟨f e he h, fun o => by simpa [mul_assoc] using f _ (inv_mem he) _ o⟩
theorem d1_sh (sh : ShrinkingClaim) (h : ∀ᶠ e in 𝓝 (1 : E), ∃ t, d1R κ r c e t) {W : Set Q} {V : Set E} (w : W ∈ 𝓝 1) (v : V ∈ 𝓝 1) :
    ∀ᶠ e in 𝓝 (1 : E), ∃ q ∈ W, ∃ e' ∈ V, e' ∈ exactElementsSubgroup κ r c ∧ e = j q * e' := by
  have cj := ax.2.2.1
  rw [(cj.isClosedEmbedding ax.2.2.2.1).isInducing.nhds_eq_comap, map_one] at w
  obtain ⟨V', v', s⟩ := w
  have cl : IsClosed (exactElementsSubgroup κ r c : Set E) := by
    have : (exactElementsSubgroup κ r c : Set E) = ⋂ t, {e | κ e (c (ofAdd t)) = c (ofAdd (d1x r e * t))} := Set.ext fun _ => by rw [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun t => isClosed_eq (d1_k2 ax _) (c.continuous.comp (continuous_ofAdd.comp ((continuous_scaling_character r ax.2.2.2.2.1).mul continuous_const)))
  filter_upwards [sh E (exactElementsSubgroup κ r c) j.range (V' ∩ V) cl (isCompact_range cj).isClosed ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, ax.2.2.2.2.2.2.2.1 e q⟩⟩ (inter_mem v' v) (mem_of_superset h (by
    rintro e ⟨t, ht⟩
    refine ⟨j t, ⟨t, rfl⟩, j t⁻¹ * e, fun u => ?_, by simp⟩
    simpa [conj_action_image_apply ax, -map_inv, -map_mul] using conj_action_apply_ofAdd_of_scaling ax (scaling_relation_mul ax (scaling_relation_image (c := c) ax t⁻¹) ht) u))] with e he
  obtain ⟨_, ⟨⟨q, rfl⟩, a⟩, e', b, rfl⟩ := he
  exact ⟨q, s a.1, e', b.2.2, b.1, rfl⟩
theorem d1_hf (hf : SecondStepRelation) {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) {i : Fin (n + 1)} (i0 : i ≠ 0) {l m : Q → ℂ_[p]} (hl : IsZeroExtendedHom ⊤ l)
    (rs : ∀ k, l (S.c k (ofAdd 1)) = (if k = i then 1 else 0) - if k = 0 then 1 else 0) (hm : m ∈ cuspKillingSubmodule S) {e : E} (mn : ∀ k, ∃ t, d1R κ r (S.c k) e t) {s t : Q}
    (hs : d1R κ r (S.c i) e s) (ht : d1R κ r (S.c 0) e t) : MarkedSurfaceGroups.rvB S.a S.b (m ∘ κ e) (l ∘ κ e) = zC p (d1x r e) * (MarkedSurfaceGroups.rvB S.a S.b m l - (m s - m t)) := by
  have : ∀ k, ∃ u, d1R κ r (S.c k) e u ∧ (k = i → u = s) ∧ (k = 0 → u = t) := fun k => by
    obtain rfl | a := eq_or_ne k i
    · exact ⟨s, hs, fun _ => rfl, fun o => (i0 o).elim⟩
    obtain rfl | b := eq_or_ne k 0
    · exact ⟨t, ht, fun o => (a o).elim, fun _ => rfl⟩
    exact (mn k).imp fun u o => ⟨o, fun o => (a o).elim, fun o => (b o).elim⟩
  choose u u1 u2 u3 using this
  refine (hf p g n Q S (κ e).toMonoidHom (d1x r e) u l m (d1_k1 ax e) u1 hl hm.1 hm.2).trans ?_
  simp [MarkedSurfaceGroups.handle_bilinForm_eq_sum, rs, mul_sub, Finset.sum_sub_distrib, u2 i rfl, u3 0 rfl]
end ProPGrothendieck.MotivicMarkedExtensions.W
