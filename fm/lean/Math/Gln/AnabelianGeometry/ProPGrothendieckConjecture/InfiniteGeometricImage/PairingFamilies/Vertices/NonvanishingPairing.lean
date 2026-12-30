import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (F U : Subgroup Y.Q)
def PairingNonvanishingOn : Prop := ∃ a ∈ F, ∃ b ∈ F, ¬ PairingVanishesOn U a b
def HasFinitelyManyVertexClasses : Prop := ∃ T : Finset (Subgroup Y.Q), ∀ F, IsVertexSubgroup G F → ∃ q, F.map (conj q).toMonoidHom ∈ T
end
def V4A : Prop := ForallNondegenerateNodeGroups fun _ _ _ G => ∀ F, IsVertexSubgroup G F → ∀ O', IsOpenCharacteristicSubgroup O' → ∃ O ≤ O', IsOpenCharacteristicSubgroup O ∧ PairingNonvanishingOn F O
def V4B : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => ∀ F (U O : Subgroup Y.Q), IsVertexSubgroup G F → IsOpen (O : Set Y.Q) → O ≤ U → PairingNonvanishingOn F U → PairingNonvanishingOn F O
def V4C : Prop := ForallSurfaceGroups fun _ _ Y => ∀ F U : Subgroup Y.Q, IsOpenCharacteristicSubgroup U → PairingNonvanishingOn F U → ∃ O ≤ U, IsOpenCharacteristicSubgroup O ∧ IsLargeOn₂ F O
def V4L : Prop := ForallSurfaceGroups fun _ _ Y => ∀ F U O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → O ≤ U → IsLargeOn₂ F U → IsLargeOn₂ F O
def V4K : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (F U : Subgroup Y.Q) q, IsOpenCharacteristicSubgroup U → (PairingNonvanishingOn F U → PairingNonvanishingOn (F.map (conj q).toMonoidHom) U) ∧ (IsLargeOn₂ F U → IsLargeOn₂ (F.map (conj q).toMonoidHom) U)
def V4D : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => ∀ F (U : Subgroup Y.Q), IsVertexSubgroup G F → IsOpen (U : Set Y.Q) → PairingNonvanishingOn F U → IsLargeOn₂ F U → ¬ VertexPerpFamily F U ≤ pp (VertexPerpFamily F U)
def V4E : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => ∃ d : ℕ, ∀ O, IsOpenCharacteristicSubgroup O → ∀ s : Finset (Subgroup Y.Q), (∀ F ∈ s, IsVertexSubgroup G F ∧ ¬ VertexPerpFamily F O ≤ pp (VertexPerpFamily F O)) → (∀ F ∈ s, ∀ F' ∈ s, ∀ q, F' = F.map (conj q).toMonoidHom → F' = F) → s.card ≤ d
def V4F : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => ∀ U₀, IsOpenCharacteristicSubgroup U₀ → HasFinitelyManyVertexClasses G → (∀ F, IsVertexSubgroup G F → PairingNonvanishingOn F U₀) → IsRisingFamily (In Y) U₀ (VertexKilledPerp G)
def V4G : Prop := ForallNondegenerateNodeGroups fun _ _ Y G => ∃ U₀ : Subgroup Y.Q, IsOpenCharacteristicSubgroup U₀ ∧ ∀ O ≤ U₀, ∀ F, IsVertexSubgroup G F → ∃ F', IsVertexSubgroup G F' ∧ ∀ q ∈ O, F' ≠ F.map (conj q).toMonoidHom
theorem exists_subgroup_condition_le_finset {Q ι : Type} [Group Q] [TopologicalSpace Q] (s : Finset ι) (f : ι → Subgroup Q) (h : ∀ i ∈ s, IsOpenCharacteristicSubgroup (f i)) : ∃ O, IsOpenCharacteristicSubgroup O ∧ ∀ i ∈ s, O ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨O, c, l⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    have d := h a (Finset.mem_insert_self a s)
    exact ⟨f a ⊓ O, ⟨d.1.inter c.1, fun k u y m => ⟨d.2 k u y m.1, c.2 k u y m.2⟩⟩, fun i m => by
      rcases Finset.mem_insert.1 m with rfl | m
      exacts [inf_le_left, inf_le_right.trans (l i m)]⟩
theorem v4_m1 {Q : Type} [Group Q] (F : Subgroup Q) : F.map (conj (1 : Q)).toMonoidHom = F := by ext; simp
theorem map_conj_map_conj_eq_map_conj_mul {Q : Type} [Group Q] (F : Subgroup Q) (q q' : Q) : (F.map (conj q).toMonoidHom).map (conj q').toMonoidHom = F.map (conj (q' * q)).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1; ext; simp [mul_assoc]
theorem v4_in {p : ℕ} [Fact p.Prime] {T} (H : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : T p Y.Q (In Y) :=
  u_as' H Y Y.Q conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop) fun g => ⟨(hasMultiplier_conj_one g).1, by simp, fun u _ => ⟨1, trivial, fun l a => by
    have := fun s t => (a.2.2.2 s trivial t trivial).2
    have t := this g g⁻¹
    have s := this 1 1
    simp only [MulAut.conj_apply, this, Pi.one_apply, one_mul, mul_inv_cancel] at s t ⊢
    linear_combination (p - 1 : ℂ_[p]) * s - t⟩⟩
theorem v4_join (pe : VirtuallySolubleAction.RisingFamiliesPersist) (a : V4A) (b : V4B) (c : V4C) (c' : V4L) (k : V4K) (d : V4D) (e : V4E) (f : V4F) (g : V4G) : V4 := by
  intro p _ Y G cG inf fo nr
  have A := a p Y G cG inf fo nr
  have B := b p Y G cG inf fo nr
  have D := d p Y G cG inf fo nr
  obtain ⟨n, E⟩ := e p Y G cG inf fo nr
  have lv : ∀ F, IsVertexSubgroup G F → ∃ O, IsOpenCharacteristicSubgroup O ∧ PairingNonvanishingOn F O ∧ IsLargeOn₂ F O := fun F v => by
    obtain ⟨O, -, o, x⟩ := A F v ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
    obtain ⟨O', l, o', y⟩ := c p Y F O o x
    exact ⟨O', o', B F O O' v o'.1 l x, y⟩
  classical
  choose! L l1 l2 l3 using lv
  have cj : ∀ q F, IsVertexSubgroup G F → IsVertexSubgroup G (F.map (conj q).toMonoidHom) := fun q F v => vertex_map_mulAut (Subgroup.le_normalizer (cG.1 ⟨q, rfl⟩)) v
  let Gd : Finset (Subgroup Y.Q) → Prop := fun s => (∀ F ∈ s, IsVertexSubgroup G F) ∧ ∀ F ∈ s, ∀ F' ∈ s, ∀ q, F' = F.map (conj q).toMonoidHom → F' = F
  have bd : ∀ s, Gd s → s.card ≤ n := fun s w => by
    obtain ⟨O, o, l⟩ := exists_subgroup_condition_le_finset s L fun F m => l1 F (w.1 F m)
    exact E O o s (fun F m => ⟨w.1 F m, D F O (w.1 F m) o.1 (B F _ O (w.1 F m) o.1 (l F m) (l2 F (w.1 F m))) (c' p Y F _ O o.1 (l F m) (l3 F (w.1 F m)))⟩) w.2
  have fc : HasFinitelyManyVertexClasses G := by
    let P : ℕ → Prop := fun m => ∃ s, Gd s ∧ s.card = m
    obtain ⟨s, gs, cs⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) ⟨∅, ⟨by simp, by simp⟩, rfl⟩
    refine ⟨s, fun F v => by_contra fun h => ?_⟩
    push Not at h
    have ns : F ∉ s := fun m => h 1 (by rwa [v4_m1])
    have gi : Gd (insert F s) := ⟨fun A m => (Finset.mem_insert.1 m).elim (fun z => z ▸ v) (gs.1 A), fun A m A' m' q z => by
      rcases Finset.mem_insert.1 m with rfl | m1 <;> rcases Finset.mem_insert.1 m' with rfl | m2
      · rfl
      · exact absurd (z ▸ m2) (h q)
      · exact absurd (by rw [z, map_conj_map_conj_eq_map_conj_mul, inv_mul_cancel, v4_m1]; exact m1) (h q⁻¹)
      · exact gs.2 A m1 A' m2 q z⟩
    have := Nat.le_findGreatest (bd _ gi) (show P _ from ⟨_, gi, rfl⟩)
    rw [Finset.card_insert_of_notMem ns, cs] at this
    omega
  obtain ⟨T, hT⟩ := fc
  obtain ⟨U₀, u0, G'⟩ := g p Y G cG inf fo nr
  obtain ⟨O, o, l⟩ := exists_subgroup_condition_le_finset (T.filter (IsVertexSubgroup G)) L fun F m => l1 F (Finset.mem_filter.1 m).2
  have c1 : IsOpenCharacteristicSubgroup (O ⊓ U₀) := ⟨o.1.inter u0.1, fun k u y m => ⟨o.2 k u y m.1, u0.2 k u y m.2⟩⟩
  have al : ∀ F, IsVertexSubgroup G F → PairingNonvanishingOn F (O ⊓ U₀) ∧ IsLargeOn₂ F (O ⊓ U₀) := fun F v => by
    obtain ⟨q, m⟩ := hT F v
    have v' := cj q F v
    have le : O ⊓ U₀ ≤ L _ := inf_le_left.trans (l _ (Finset.mem_filter.2 ⟨m, v'⟩))
    have := k p Y (F.map (conj q).toMonoidHom) (O ⊓ U₀) q⁻¹ c1
    rw [map_conj_map_conj_eq_map_conj_mul, inv_mul_cancel, v4_m1] at this
    exact ⟨this.1 (B _ _ _ v' c1.1 le (l2 _ v')), this.2 (c' p Y _ _ _ c1.1 le (l3 _ v'))⟩
  unfold VirtuallySolubleAction.RisingFamiliesPersist VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at pe
  obtain ⟨U₂, le2, c2, m, P⟩ := (v4_in pe Y (O ⊓ U₀) le_rfl c1 (VertexKilledPerp G)).1 (f p Y G cG inf fo nr _ c1 ⟨T, hT⟩ fun F v => (al F v).1)
  exact ⟨⟨T, hT⟩, U₂, c2, ⟨m, P⟩, fun W le w F v => ⟨c' p Y F _ W w (le.trans le2) (al F v).2, D F W v w (B F _ W v w (le.trans le2) (al F v).1) (c' p Y F _ W w (le.trans le2) (al F v).2),
    G' W (le.trans (le2.trans inf_le_right)) F v⟩⟩
end ProPGrothendieck.SO.U
