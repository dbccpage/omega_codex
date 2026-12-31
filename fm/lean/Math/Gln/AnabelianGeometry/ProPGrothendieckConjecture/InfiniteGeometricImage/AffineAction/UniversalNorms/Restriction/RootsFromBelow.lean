import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.Restriction.RootTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootTower.RootEquivariance

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (eventually_pow_prime_pow_apply_mul_inv_mem form_apply_inv log_comp_conj)
open ProPGrothendieck.SO.C (IsOpenInvariant continuous_coe_pow normal_of_Cr Ke_of_Cr isForm_comp_of_isOpenInvariant hasMultiplier_conj_one)
open MulAut (conj)
open ProPGrothendieck.SO.U (IsIntersectionPairingFamily Kb u_n)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {U O : Subgroup Y.Q} {k : ℕ} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}

theorem map_conj_eq_of_normal {S : Subgroup Y.Q} (h : ∀ g, ∀ y ∈ S, g * y * g⁻¹ ∈ S) (g : Y.Q) : S.map (conj g).toMonoidHom = S :=
  le_antisymm (by rintro _ ⟨y, m, rfl⟩; exact h g y m) fun y m => ⟨g⁻¹ * y * g, by simpa using h g⁻¹ y m, by simp [mul_assoc]⟩

theorem liesOverRationalPointOutside_transport {O' B B' : Subgroup Y.Q} {u : MulAut Y.Q} (e : O' = O) (e' : B' = B) {r} {c : Fin r → O'} (k : Kb O' u B') (h : SO.U.HasRootsOnCharacters O' u B' c) :
    Kb O u B ∧ ∃ c'' : Fin r → O, SO.U.HasRootsOnCharacters O u B c'' ∧ ∀ a, (c'' a : Y.Q) = c a := by
  subst e e'
  exact ⟨k, c, h, fun _ => rfl⟩

variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1)
include hD

theorem conj_mem_Bn (c : IsOpenCharacteristicSubgroup O) (g : Y.Q) : ∀ y ∈ SaturatedLogarithmImage D O, g * y * g⁻¹ ∈ SaturatedLogarithmImage D O := fun y m =>
  mem_saturatedLogarithmImage_iff.2 ⟨(normal_of_Cr c).conj_mem y (mem_saturatedLogarithmImage_iff.1 m).1 g, fun l hl z => (mem_saturatedLogarithmImage_iff.1 m).2 (l ∘ conj g) (isForm_comp_of_isOpenInvariant hl (hasMultiplier_conj_one g).1 (Ke_of_Cr c (hasMultiplier_conj_one g).1)) fun t mt => by
    rw [log_comp_conj (hD t mt).1 c.1 hl, z t mt]; rfl⟩

theorem liesOverRationalPointOutside_conj (c : IsOpenCharacteristicSubgroup O) {u : MulAut Y.Q} {r : ℕ} {c' : Fin r → O} (g : Y.Q) (kb : Kb O u (SaturatedLogarithmImage D O)) (R : SO.U.HasRootsOnCharacters O u (SaturatedLogarithmImage D O) c') (id : ∀ y, u y * y⁻¹ ∈ O) :
    ∃ c'' : Fin r → O, SO.U.HasRootsOnCharacters O u (SaturatedLogarithmImage D O) c'' ∧ ∀ a b, (c'' a : Y.Q) * (c'' b : Y.Q)⁻¹ = g * (c' a * (c' b : Y.Q)⁻¹) * g⁻¹ := by
  obtain ⟨k1, c1, R1, e1⟩ := liesOverRationalPointOutside_transport (map_conj_eq_of_normal (fun g y m => (normal_of_Cr c).conj_mem y m g) g) (map_conj_eq_of_normal (conj_mem_Bn hD c) g) (trivialMod_map_conj (conj g) (hasMultiplier_conj_one g).1 kb) (tw_tr (conj g) (hasMultiplier_conj_one g).1 R)
  have mq : g * (u⁻¹ g)⁻¹ ∈ O := by simpa using id (u⁻¹ g)
  have eu : (conj g * u * (conj g)⁻¹) ^ 1 * conj (g * (u⁻¹ g)⁻¹) = u := MulEquiv.ext fun x => by
    simp [mul_assoc]
  have R2 := liesOverRationalPointOutside_pow_mul_conj c.1 k1 R1 1 ⟨_, mq⟩
  rw [eu] at R2
  exact ⟨_, R2, fun a b => by simp [e1, mul_assoc]⟩

theorem exists_rootDifference_from_below (hI : IsIntersectionPairingFamily I) (rt : SO.U.UnipotentRoots) (ro : RootsMapOntoRoots) (vu : IsVirtuallyUnipotentOnLayers D) (mx : Mx D k) (o : IsOpen (U : Set Y.Q)) (c : IsOpenCharacteristicSubgroup O) (le : O ≤ U) :
    ∀ y, IsRootDifference D U y → (∀ w : List D, w.length = k → w.foldr (lg ·.1) (zC p ∘ I U y) = 0) ∨ ∃ n : ℕ, n ≠ 0 ∧ ∃ y' ∈ O, ∃ b ∈ U, y ^ n = y' * b ∧
      (∀ w : List D, w.length = k → w.foldr (lg ·.1) (zC p ∘ I U b) = 0) ∧ ∀ g ∈ U, IsRootDifference D O (g * y' * g⁻¹) := by
  intro y r
  obtain ⟨t, mt, r, cc, i, j, g, kb, R, rfl⟩ := r
  have my : (cc i : Y.Q) * (cc j : Y.Q)⁻¹ ∈ U := mul_mem (cc i).2 (inv_mem (cc j).2)
  by_cases eB : SaturatedLogarithmImage D U = U
  · exact .inl fun w e => rk_b0 hD o hI mx (eB.symm ▸ my) e
  right
  obtain ⟨N, ⟨ke, lg'⟩, id⟩ := ((eventually_prime_pow_stabilizes_and_unipotent hD c.1 vu mt).and (eventually_pow_prime_pow_apply_mul_inv_mem (hD t mt).1 c)).exists
  have M0 : p ^ N ≠ 0 := (pow_pos hp.1.pos N).ne'
  generalize p ^ N = M at ke lg' id M0
  have mu : t ^ M ∈ D := pow_mem mt M
  have keU : IsOpenInvariant (t ^ M) U := IsOpenInvariant.pow (k := t) ⟨o, fun y => (kb.2 y).1⟩ M
  have RU : SO.U.HasRootsOnCharacters U (t ^ M) (SaturatedLogarithmImage D U) fun i => cc i ^ M := by simpa using liesOverRationalPointOutside_pow_mul_conj o kb R M 1
  obtain ⟨⟨r', c', R'⟩, -, H⟩ := rk_tr hD c.1 vu rt ro le mu ke keU lg'
  obtain ⟨a, ha⟩ := (H _ _ _ _ RU R' eB).1 i
  obtain ⟨b, hb⟩ := (H _ _ _ _ RU R' eB).1 j
  have my' : (c' a : Y.Q) * (c' b : Y.Q)⁻¹ ∈ O := mul_mem (c' a).2 (inv_mem (c' b).2)
  have mb : ((c' a : Y.Q) * (c' b : Y.Q)⁻¹)⁻¹ * ((cc i : Y.Q) * (cc j : Y.Q)⁻¹) ^ M ∈ U := mul_mem (inv_mem (le my')) (pow_mem my M)
  refine ⟨M, M0, _, my', _, mb, (mul_inv_cancel_left _ _).symm, fun w e => rk_b0 hD o hI mx (mem_saturatedLogarithmImage_iff.2 ⟨mb, fun l hl z => ?_⟩) e, fun g mg => ?_⟩
  · have e1 : l (((cc i : Y.Q) ^ M)⁻¹ * c' a) = 0 := by simpa using (mem_saturatedLogarithmImage_iff.1 ha).2 l hl z
    have e2 : l (((cc j : Y.Q) ^ M)⁻¹ * c' b) = 0 := by simpa using (mem_saturatedLogarithmImage_iff.1 hb).2 l hl z
    rw [hl.2.2 _ (inv_mem (pow_mem (cc i).2 M)) _ (le (c' a).2), form_apply_inv hl (pow_mem (cc i).2 M), u_n hl (cc i).2] at e1
    rw [hl.2.2 _ (inv_mem (pow_mem (cc j).2 M)) _ (le (c' b).2), form_apply_inv hl (pow_mem (cc j).2 M), u_n hl (cc j).2] at e2
    rw [hl.2.2 _ (inv_mem (le my')) _ (pow_mem my M), form_apply_inv hl (le my'), u_n hl my, hl.2.2 _ (le (c' a).2) _ (inv_mem (le (c' b).2)), form_apply_inv hl (le (c' b).2),
      hl.2.2 _ (cc i).2 _ (inv_mem (cc j).2), form_apply_inv hl (cc j).2]
    simp only [nsmul_eq_mul] at e1 e2 ⊢
    linear_combination e2 - e1
  · have kO := trivialMod_saturatedLogarithmImage mu (continuous_coe_pow kb.1 M) ke lg'
    obtain ⟨c'', R'', e⟩ := liesOverRationalPointOutside_conj hD c g kO R' id
    exact ⟨_, mu, _, c'', a, b, lg', kO, R'', (e a b).symm⟩

omit hD in
theorem restriction_to_layer_of_roots (rt : SO.U.UnipotentRoots) (ro : RootsMapOntoRoots) : LongestWordsRestrictToLayer := fun _ _ Y _ hD vu _ _ mx _ _ oV cO le =>
  let ⟨_, hI⟩ := SO.U.exists_isIntersectionPairingFamily SO.C.intersection_numbers_exist Y
  ⟨fun _ hf => ⟨indicator_mem_Fa hD cO.1 le hf, fun hb _ hy => eq_zero_on_Xb_of_mem_Fa hD oV hf hb hy⟩, fun _ hf => indicator_mem_Fb hD hI oV cO le (exists_rootDifference_from_below hD hI rt ro vu mx oV cO le) hf⟩

end ProPGrothendieck.SO.A
