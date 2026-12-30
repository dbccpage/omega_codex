import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open scoped commutatorElement

namespace Surface

variable {g : ℕ} {H H' : Type*} [Group H] [Group H']

theorem prod_ofFn_eq_mul_of_central {f f' : Fin g → H} {c : H} (hc : ∀ x, x * c = c * x) (i : Fin g)
    (hi : f' i = f i * c) (h : ∀ j ≠ i, f' j = f j) :
    (List.ofFn f').prod = (List.ofFn f).prod * c := by
  induction g with
  | zero => exact i.elim0
  | succ g ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero => simp only [hi, h _ (Fin.succ_ne_zero _), mul_assoc, ← hc]
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm, mul_assoc,
        ih (f := fun j => f j.succ) i hi fun j hj => h _ (by simpa)]

def relatorValues (y : Fin g ⊕ Fin g → H) : Set H :=
  {w | ∃ t : Fin g ⊕ Fin g → H, (∀ i, t i ∈ commutator H) ∧ surfaceRelator (y * t) = w}

variable {y : Fin g ⊕ Fin g → H}

theorem image_relatorValues (f : H →* H') (hf : Function.Surjective f) :
    f '' relatorValues y = relatorValues fun i => f (y i) := by
  have hc : (commutator H).map f = commutator H' := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.2 hf, commutator_def]
  ext w
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨fun i => f (t i), fun i => hc.le ⟨_, ht i, rfl⟩, by simp [map_surfaceRelator, Pi.mul_def]⟩
  · rintro ⟨t, ht, rfl⟩
    choose s hs hst using fun i => hc.ge (ht i)
    exact ⟨_, ⟨s, hs, rfl⟩, by simp [map_surfaceRelator, Pi.mul_def, hst]⟩

section Central

variable {s : H} (hs : ∀ x z : H, z * ⁅s, x⁆ = ⁅s, x⁆ * z)
include hs

def centralCommutator : H →* H :=
  .mk' (⁅s, ·⁆) fun a b => by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ a, hs b a]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

theorem commutatorElement_mul_of_mem_commutator (x : H) {t : H} (ht : t ∈ commutator H) :
    ⁅s, x * t⁆ = ⁅s, x⁆ := by
  have : commutator H ≤ (centralCommutator hs).ker := Subgroup.commutator_le.2 fun a _ b _ => by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hs _ _
  exact ((centralCommutator hs).map_mul x t).trans (mul_eq_left.2 (this ht))

theorem mul_commutatorElement_mem_relatorValues (hs' : s ∈ commutator H) (j : Fin g ⊕ Fin g) {w : H}
    (hw : w ∈ relatorValues y) : w * ⁅s, y j⁆ ∈ relatorValues y := by
  obtain ⟨t, ht, rfl⟩ := hw
  have hmem {r : H} (hr : r ∈ commutator H) (k i : Fin g ⊕ Fin g) :
      Function.update t k (t k * r) i ∈ commutator H := by
    rcases eq_or_ne i k with rfl | h
    · simpa using mul_mem (ht i) hr
    · simpa [h] using ht i
  rw [← commutatorElement_mul_of_mem_commutator hs _ (ht j)]
  rcases j with j | j
  · have key (a b : H) : ⁅a, b * s⁻¹⁆ = ⁅a, b⁆ * ⁅s, a⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_inv_right, hs a s⁻¹,
        inv_mul_cancel_right, mul_assoc _ b, hs a b]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨_, hmem (inv_mem hs') (.inr j),
      prod_ofFn_eq_mul_of_central (hs _) j (.trans ?_ (key _ _)) fun i hi => by simp [hi]⟩
    simp [commutatorElement_def, mul_assoc]
  · have key (a b : H) : ⁅a * s, b⁆ = ⁅a, b⁆ * ⁅s, b⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, hs b a, mul_inv_cancel_right, hs b]
    refine ⟨_, hmem hs' (.inl j),
      prod_ofFn_eq_mul_of_central (hs _) j (.trans ?_ (key _ _)) fun i hi => by simp [hi]⟩
    simp [commutatorElement_def, mul_assoc]

end Central

theorem mul_mem_relatorValues (hy : Subgroup.closure (Set.range y) = ⊤) {K : Subgroup H}
    (hK : K ≤ commutator H) (hcentral : ⁅K, ⊤⁆ ≤ Subgroup.center H) {c w : H}
    (hc : c ∈ ⁅K, (⊤ : Subgroup H)⁆) (hw : w ∈ relatorValues y) : w * c ∈ relatorValues y := by
  let S : Subgroup H :=
    { carrier := {c | ∀ w, w * c ∈ relatorValues y ↔ w ∈ relatorValues y}
      one_mem' := by simp
      mul_mem' := fun ha hb w => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun ha w => by rw [← ha, inv_mul_cancel_right] }
  have hcomm {s : H} (hs : s ∈ K) (x z : H) : z * ⁅s, x⁆ = ⁅s, x⁆ * z :=
    Subgroup.mem_center_iff.1 (hcentral (Subgroup.commutator_mem_commutator hs trivial)) z
  suffices ⁅K, ⊤⁆ ≤ S from (this hc w).2 hw
  refine Subgroup.commutator_le.2 fun s hs => ?_
  change ⊤ ≤ S.comap (centralCommutator (hcomm hs))
  rw [← hy, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩ w
  refine ⟨fun (h : w * ⁅s, y j⁆ ∈ _) => ?_,
    mul_commutatorElement_mem_relatorValues (hcomm hs) (hK hs) j⟩
  have inverse : ⁅s⁻¹, y j⁆ = ⁅s, y j⁆⁻¹ := by
    rw [← mul_left_inj s, ← hcomm (inv_mem hs)]
    group
  simpa only [inverse, mul_inv_cancel_right] using
    mul_commutatorElement_mem_relatorValues (hcomm (inv_mem hs)) (hK (inv_mem hs)) j h

theorem exists_mem_relatorValues (hy : Subgroup.closure (Set.range y) = ⊤) {w : H}
    (hw : (surfaceRelator y)⁻¹ * w ∈ (⊤ : Subgroup H).lowerCentralSeries 2) (n : ℕ) :
    ∃ u ∈ relatorValues y, u⁻¹ * w ∈ (⊤ : Subgroup H).lowerCentralSeries (n + 2) := by
  induction n with
  | zero => exact ⟨_, ⟨1, fun _ => one_mem _, by rw [mul_one]⟩, hw⟩
  | succ n ih =>
    obtain ⟨u, hu, huw⟩ := ih
    let f := QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries (n + 3))
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
    have htop := Subgroup.map_top_of_surjective f hf
    have hmap (m : ℕ) := Subgroup.map_lowerCentralSeries ⊤ f m
    rw [htop] at hmap
    have := mul_mem_relatorValues (y := fun i => f (y i))
      (by rw [Set.range_comp' f y, ← f.map_closure, hy, htop])
      (Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_add_left 1 n))
      (Subgroup.commutator_top_right_eq_bot_iff_le_center.1
        ((hmap (n + 3)).symm.trans (QuotientGroup.map_mk'_self _)))
      ((hmap (n + 2)).le ⟨_, huw, rfl⟩) ((image_relatorValues f hf).le ⟨u, hu, rfl⟩)
    rw [← map_mul, mul_inv_cancel_left, ← image_relatorValues f hf] at this
    exact this.imp fun v hv => ⟨hv.1, QuotientGroup.eq.1 hv.2⟩

theorem mem_relatorValues [Group.IsNilpotent H] (hy : Subgroup.closure (Set.range y) = ⊤) {w : H}
    (hw : (surfaceRelator y)⁻¹ * w ∈ (⊤ : Subgroup H).lowerCentralSeries 2) :
    w ∈ relatorValues y := by
  obtain ⟨u, hu, h⟩ := exists_mem_relatorValues hy hw (Group.nilpotencyClass H)
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (Nat.le_add_right _ _)] at h
  rwa [← inv_mul_eq_one.1 h]

theorem exists_surfaceRelator_mul_eq (p : ℕ) [Fact p.Prime] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [IsProP p H]
    (hy : TopologicallyGenerates (Set.range y)) {w : H}
    (hw : (surfaceRelator y)⁻¹ * w ∈ Subgroup.topologicalClosure ⁅commutator H, ⊤⁆) :
    ∃ t : Fin g ⊕ Fin g → H, (∀ i, t i ∈ derived ⊤ 1) ∧ surfaceRelator (y * t) = w := by
  have hcont : Continuous fun t => surfaceRelator (y * t) := by
    simp only [surfaceRelator, List.ofFn_eq_map, Pi.mul_apply]
    exact continuous_list_prod _ fun i _ => by fun_prop
  refine ((isCompact_pi_infinite fun _ => (commutator H).isClosed_topologicalClosure.isCompact).image
    hcont).isClosed.closure_subset (mem_closure_iff_nhds.2 fun s hs => ?_)
  obtain ⟨N, hN⟩ := Profinite.exists_openNormal_subset
    ((continuous_const_mul w).tendsto' 1 w (mul_one w) hs)
  let f := Profinite.quotientMap N.toSubgroup
  have hf : Function.Surjective f.toMonoidHom := Profinite.quotientMap_surjective _
  have := (IsProP.isPGroup_quotient p N.toSubgroup N.isOpen).isNilpotent
  have hle : ((⊤ : Subgroup H).lowerCentralSeries 2).topologicalClosure ≤
      (Subgroup.lowerCentralSeries ⊤ 2).comap f.toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (by rw [Subgroup.coe_comap]; exact (isClosed_discrete _).preimage (map_continuous f))
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ hf]
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := (image_relatorValues f.toMonoidHom hf).ge <|
    mem_relatorValues (w := f w)
      ((hy.range_comp f hf).eq_top (isClosed_discrete _) Subgroup.subset_closure)
      (by rw [← map_surfaceRelator]; exact hle hw)
  exact ⟨_, by simpa using hN (QuotientGroup.eq.1 h.symm), t,
    fun i => Subgroup.le_topologicalClosure _ (ht i), rfl⟩

end Surface

end MainClauses.AnabelianReciprocity.Tower
