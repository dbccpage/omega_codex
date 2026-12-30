import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Obstruction.ConjugationCocycles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
variable {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F : Type} [Group F]
def failingIndex (P : Fin (j + 1) → Prop) : Fin (j + 1) := if h : ∃ a, ¬ P a then h.choose else 0
def coordinateOffSubgroup (U : Subgroup F) (t : Fin (j + 1) → F) : F := t (failingIndex fun a => t a ∈ U)
def indicatorComplSubgroupPower (U : Subgroup F) (R : Type) [Zero R] [One R] (t : Fin (j + 1) → F) : R := if ∀ a, t a ∈ U then 0 else 1
theorem coordinateOffSubgroup_notMem (U : Subgroup F) {t : Fin (j + 1) → F} (h : ¬ ∀ a, t a ∈ U) : coordinateOffSubgroup U t ∉ U := by
  have h' := not_forall.1 h
  unfold coordinateOffSubgroup failingIndex
  rw [dif_pos h']
  exact h'.choose_spec
theorem coordinateOffSubgroup_comp (U : Subgroup F) (σ : F → F) (h : ∀ x, σ x ∈ U ↔ x ∈ U) (t : Fin (j + 1) → F) : coordinateOffSubgroup U (σ ∘ t) = σ (coordinateOffSubgroup U t) := by
  unfold coordinateOffSubgroup
  simp only [Function.comp, h]
theorem indicatorComplSubgroupPower_comp (U : Subgroup F) (R : Type) [Zero R] [One R] (σ : F → F) (h : ∀ x, σ x ∈ U ↔ x ∈ U) (t : Fin (j + 1) → F) :
    indicatorComplSubgroupPower U R (σ ∘ t) = indicatorComplSubgroupPower U R t := by
  unfold indicatorComplSubgroupPower
  simp only [Function.comp, h]
theorem conj_mem_iff_of_normal {U : Subgroup F} (h : U.Normal) (y x : F) : MulAut.conj y x ∈ U ↔ x ∈ U := by
  refine ⟨fun e => ?_, fun e => h.conj_mem _ e y⟩
  simpa [mul_assoc] using h.conj_mem _ e y⁻¹
variable [TopologicalSpace F] [Pf F]
theorem isLocallyConstant_mem_pattern {U : Subgroup F} (hU : IsOpen (U : Set F)) : IsLocallyConstant fun (t : Fin j → F) a => t a ∈ U := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  simp only [funext_iff, Filter.eventually_all]
  intro a
  by_cases h : t a ∈ U
  · filter_upwards [(continuous_apply a).continuousAt.preimage_mem_nhds (hU.mem_nhds h)] with s hs
    exact propext ⟨fun _ => h, fun _ => hs⟩
  · filter_upwards [(continuous_apply a).continuousAt.preimage_mem_nhds ((U.isClosed_of_isOpen hU).isOpen_compl.mem_nhds h)] with s hs
    exact propext ⟨fun e => absurd e hs, fun e => absurd e h⟩
theorem isLocallyConstant_indicatorComplSubgroupPower {U : Subgroup F} (hU : IsOpen (U : Set F)) (R : Type) [Zero R] [One R] : IsLocallyConstant (indicatorComplSubgroupPower (j := j) U R) :=
  (isLocallyConstant_mem_pattern hU).comp fun P => if ∀ a, P a then 0 else 1
theorem continuous_coordinateOffSubgroup {U : Subgroup F} (hU : IsOpen (U : Set F)) : Continuous (coordinateOffSubgroup (j := j) U) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine (continuous_apply (failingIndex fun a => t a ∈ U)).continuousAt.congr ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_mem_pattern hU) t] with s hs
  unfold coordinateOffSubgroup
  rw [hs]
theorem exists_isConjCocycle_coordinateOffSubgroup_eq_pow (hX : X0) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) (U : Subgroup F) : ∃ (a : ℕ) (ξ : F × (Fin (j + 1) → F) → ℤ_[p]),
    IsOpen (U : Set F) → U.Normal → Continuous ξ ∧ isConjCocycle ξ ∧ ∀ t, (¬ ∀ a, t a ∈ U) → ξ (coordinateOffSubgroup U t, t) = (p : ℤ_[p]) ^ a := by
  by_cases H : IsOpen (U : Set F) ∧ U.Normal
  · obtain ⟨a, z, h1, h2, h3⟩ := hX p g n F S ⟨U, H.1⟩ h H.2
    refine ⟨a, fun y => z (y.1, coordinateOffSubgroup U y.2), fun _ _ => ⟨h1.comp (continuous_fst.prodMk ((continuous_coordinateOffSubgroup H.1).comp continuous_snd)),
      fun x y t => ?_, fun t ht => h3 _ (coordinateOffSubgroup_notMem U ht)⟩⟩
    simp only [coordinateOffSubgroup_comp U _ (conj_mem_iff_of_normal H.2 y)]
    exact h2 _ _ _
  · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ H⟩
theorem isConjCocycle_eq_on_stabiliser_of_eq_coordinate (hZ : CentralisersProcyclicMalnormal) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) {ξ ξ' : F × (Fin j → F) → ℤ_[p]} (c : Continuous ξ) (c' : Continuous ξ')
    (o : isConjCocycle ξ) (o' : isConjCocycle ξ') {t : Fin j → F} {a} (ha : t a ≠ 1) (e : ξ (t a, t) = ξ' (t a, t)) {x : F} (hx : MulAut.conj x ∘ t = t) :
    ξ (x, t) = ξ' (x, t) := by
  by_cases h1 : x = 1
  · rw [h1, isConjCocycle_apply_one o, isConjCocycle_apply_one o']
  obtain ⟨w, ⟨s, rfl⟩, hw⟩ := exists_oneParameter_of_conj_comp_eq_self hZ S h h1 hx
  obtain ⟨s', e'⟩ := hw a
  have l := isConjCocycle_oneParameter_linear (RingHom.id _) continuous_id c o w t (conj_comp_eq_self_of_mem_oneParameter w t hw)
  have l' := isConjCocycle_oneParameter_linear (RingHom.id _) continuous_id c' o' w t (conj_comp_eq_self_of_mem_oneParameter w t hw)
  rw [e', ← ofAdd_toAdd s', l, l'] at e
  rw [l, l', mul_left_cancel₀ (fun f => ha (by rw [e', ← ofAdd_toAdd s', show toAdd s' = 0 from f]; simp)) e]
theorem comp_mem_Zu (S : ProPSurfaceGroup p g n F) {U : Subgroup F} {σ : MulAut F} {u : ℤ_[p]} (c : Continuous σ) (e : S.HasCuspExponent σ u) (h : ∀ x, σ x ∈ U ↔ x ∈ U)
    {t : Fin j → F} (ht : t ∈ SubgroupOrCuspTuples S U j) : σ ∘ t ∈ SubgroupOrCuspTuples S U j := by
  rcases ht with ht | ⟨i, y, ht⟩
  · exact Or.inl fun a => (h _).2 (ht a)
  obtain ⟨i', e'⟩ := e.1 i
  obtain ⟨q, e'⟩ := isConj_iff.1 e'
  refine Or.inr ⟨i', σ y * q, fun a => ?_⟩
  obtain ⟨s, hs⟩ := ht a
  have := map_apply_ofAdd_eq_conj_of_one (S.c i) (S.c i') σ.toMonoidHom c u q e'.symm (toAdd s)
  refine ⟨ofAdd (u * toAdd s), ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, ofAdd_toAdd] at this
  simp only [Function.comp, hs, map_mul, map_inv, this]
  group
omit [Pf F] in
theorem isParabolicFunctionCocycle_invariant_mul (S : ProPSurfaceGroup p g n F) {R : Type} [CommRing R] {z : F × (Fin j → F) → R} (hz : IsParabolicFunctionCocycle S z) {e : (Fin j → F) → R} (c : IsLocallyConstant e)
    (h : ∀ (x : F) t, e (MulAut.conj x ∘ t) = e t) : IsParabolicFunctionCocycle S fun y => e y.2 * z y := by
  refine ⟨(c.comp_continuous continuous_snd).mul hz.1, fun x y t => by simp only [h, hz.2.1, mul_add], fun i => ?_⟩
  obtain ⟨ξ, h1, h2⟩ := hz.2.2 i
  exact ⟨fun t => e t * ξ t, c.mul h1, fun t => by simp only [h, h2, mul_sub]⟩
theorem Zp_mul_toZModPow_of_isConjCocycle (hG : CocycleZeroOnStabilisersBounds) (hZ : CentralisersProcyclicMalnormal) (hU : HyperbolicSurfaceCuspLemma) (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) {U : Subgroup F} {k : ℕ} {φ : (Fin j → F) → ZMod (p ^ k)}
    (l : IsLocallyConstant φ) (hφ : IsInvariantVanishingOn (fun x : F => (MulAut.conj x ∘ ·)) (SubgroupOrCuspTuples S U _) φ) {ξ : F × (Fin j → F) → ℤ_[p]} (c : Continuous ξ) (o : isConjCocycle ξ) :
    IsParabolicFunctionCocycle S fun y => φ y.2 * PadicInt.toZModPow k (ξ y) :=
  Zp_of_isConjCocycle_vanishing_on_Zu hG hZ hU hK S h U ((l.comp_continuous continuous_snd).mul ((isLocallyConstant_toZModPow₉ k).comp_continuous c))
    (fun x y t => by simp only [o x y t, hφ.1 y t, map_add, mul_add]) fun x t ht => by simp only [hφ.2 t ht, zero_mul]
theorem exists_cocycle_eq_mul_on_fixed_tuples (hZ : CentralisersProcyclicMalnormal) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) {U : Subgroup F} (hU : IsOpen (U : Set F)) (hN : U.Normal) {k : ℕ} {b : ℤ_[p]}
    {ξ : F × (Fin (j + 1) → F) → ℤ_[p]} (c : Continuous ξ) (o : isConjCocycle ξ) (hξ : ∀ t, (¬ ∀ a, t a ∈ U) → ξ (coordinateOffSubgroup U t, t) = b)
    {z : F × (Fin (j + 1) → F) → ZMod (p ^ k)} (hz : IsParabolicFunctionCocycle S z) :
    ∃ φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)), IsInvariantVanishingOn (fun x : F => (MulAut.conj x ∘ ·)) (SubgroupOrCuspTuples S U _) φ ∧ ∀ (x : F) t, MulAut.conj x ∘ t = t →
      PadicInt.toZModPow k b * indicatorComplSubgroupPower U _ t * z (x, t) = φ t * PadicInt.toZModPow k (ξ (x, t)) := by
  let f : (Fin (j + 1) → F) → ZMod (p ^ k) := fun t => indicatorComplSubgroupPower U _ t * z (coordinateOffSubgroup U t, t)
  have fl : IsLocallyConstant f := (isLocallyConstant_indicatorComplSubgroupPower hU _).mul (hz.1.comp_continuous ((continuous_coordinateOffSubgroup hU).prodMk continuous_id))
  have fi : ∀ (y : F) t, MulAut.conj (coordinateOffSubgroup U t) ∘ t = t → f (MulAut.conj y ∘ t) = f t := fun y t e => by
    simp only [f, indicatorComplSubgroupPower_comp U _ _ (conj_mem_iff_of_normal hN y), coordinateOffSubgroup_comp U _ (conj_mem_iff_of_normal hN y)]
    rw [MulAut.conj_apply, isConjCocycle_conj_of_fixed hz.2.1 _ _ _ e]
  have e1 : ∀ t : Fin (j + 1) → F, MulAut.conj (1 : F) ∘ t = t := fun t => by ext; simp
  let φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) := ⟨_, (gr_lc _ (fl.comp_continuous continuous_conj_comp_tuple)).comp fun v => if ∀ x, v x = v 1 then v 1 else 0⟩
  have φe : ∀ t, φ t = if ∀ x : F, f (MulAut.conj x ∘ t) = f t then f t else 0 := fun t => by
    change (if ∀ x : F, f (MulAut.conj x ∘ t) = f (MulAut.conj (1 : F) ∘ t) then f (MulAut.conj (1 : F) ∘ t) else 0) = _
    rw [e1]
  have zc : Continuous z := hz.1.continuous
  have φ0 : ∀ t, (∀ a, t a ∈ U) → φ t = 0 := fun t ht => by simp [φe, f, indicatorComplSubgroupPower, ht]
  refine ⟨φ, ⟨fun y t => ?_, fun t ht => ?_⟩, fun x t e => ?_⟩
  · simp only [φe, conj_comp_conj_comp_tuple]
    by_cases H : ∀ x : F, f (MulAut.conj x ∘ t) = f t
    · simp only [H, implies_true]
    · rw [if_neg H, if_neg fun H' => H fun x => ?_]
      have a := H' (x * y⁻¹)
      have b := H' y⁻¹
      rw [inv_mul_cancel, e1] at b
      rw [inv_mul_cancel_right] at a
      rw [a, b]
  · rcases ht with ht | ⟨i, y, ht⟩
    · exact φ0 t ht
    choose s hs using ht
    have et : t = MulAut.conj y ∘ fun a => S.c i (s a) := funext hs
    have st := conj_comp_eq_self_of_mem_oneParameter (S.c i) (fun a => S.c i (s a)) fun a => ⟨_, rfl⟩
    have : f t = 0 := by
      rw [et, fi _ _ (st _)]
      obtain ⟨η, -, hη⟩ := hz.2.2 i
      have := isConjCocycle_oneParameter_linear _ (isLocallyConstant_toZModPow₉ k).continuous zc hz.2.1 _ _ st (toAdd (s (failingIndex fun a => S.c i (s a) ∈ U)))
      rw [hη, st, sub_self, mul_zero] at this
      exact mul_eq_zero_of_right _ this
    simp [φe, this]
  · by_cases ht : ∀ a, t a ∈ U
    · simp [φ0 t ht, indicatorComplSubgroupPower, ht]
    by_cases h1 : x = 1
    · rw [h1, isConjCocycle_apply_one o, isConjCocycle_apply_one hz.2.1]; simp
    obtain ⟨w, ⟨s, rfl⟩, hw⟩ := exists_oneParameter_of_conj_comp_eq_self hZ S h h1 e
    obtain ⟨s', e'⟩ : ∃ s', coordinateOffSubgroup U t = w (ofAdd s') := hw _
    have l := isConjCocycle_oneParameter_linear (RingHom.id _) continuous_id c o w t (conj_comp_eq_self_of_mem_oneParameter w t hw)
    have l' := isConjCocycle_oneParameter_linear _ (isLocallyConstant_toZModPow₉ k).continuous zc hz.2.1 w t (conj_comp_eq_self_of_mem_oneParameter w t hw)
    rw [φe, if_pos fun y => fi y t (by rw [e']; exact conj_comp_eq_self_of_mem_oneParameter w t hw _), ← hξ t ht]
    simp only [f]
    rw [e', l s, l s', l' s, l' s']
    simp only [map_mul, RingHom.id_apply]
    ring
end ProPGrothendieck.CuspidalExtension
