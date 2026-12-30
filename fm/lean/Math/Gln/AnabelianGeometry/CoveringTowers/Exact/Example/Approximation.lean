import Gln.AnabelianGeometry.CoveringTowers.Surface.Approximation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open scoped commutatorElement
open Surface Subgroup

variable {g : ℕ} {H : Type*} [Group H] {y : Fin g ⊕ Fin g → H} {K : Subgroup H}

theorem exists_surfaceRelator_mul_zpow {s : H} (hs : ∀ x z : H, z * ⁅s, x⁆ = ⁅s, x⁆ * z)
    (y : Fin g ⊕ Fin g → H) (j : Fin g ⊕ Fin g) : ∃ ε : Fin g ⊕ Fin g → ℤ,
      (surfaceRelator fun i => y i * s ^ ε i) = surfaceRelator y * ⁅s, y j⁆ := by
  rcases j with j | j
  · have key (a b : H) : ⁅a, b * s⁻¹⁆ = ⁅a, b⁆ * ⁅s, a⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_inv_right, hs a s⁻¹,
        inv_mul_cancel_right, mul_assoc _ b, hs a b]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨Pi.single (.inr j) (-1),
      prod_ofFn_eq_mul_of_central (hs _) j (.trans ?_ (key _ _)) fun i hi => by simp [hi]⟩
    simp [commutatorElement_def, mul_assoc]
  · have key (a b : H) : ⁅a * s, b⁆ = ⁅a, b⁆ * ⁅s, b⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, hs b a, mul_inv_cancel_right, hs b]
    refine ⟨Pi.single (.inl j) 1,
      prod_ofFn_eq_mul_of_central (hs _) j (.trans ?_ (key _ _)) fun i hi => by simp [hi]⟩
    simp [commutatorElement_def, mul_assoc]

variable (y K) in
def relatorChanges [Finite H] : Subgroup H :=
  let S : Submonoid H :=
    { carrier := {c | ∀ t, (∀ i, t i ∈ K) →
        ∃ t', (∀ i, t' i ∈ K) ∧ surfaceRelator (y * (t' : _ → H)) = surfaceRelator (y * (t : _ → H)) * c}
      one_mem' := fun t ht => ⟨t, ht, (mul_one _).symm⟩
      mul_mem' := fun ha hb t ht => by
        obtain ⟨t', ht', h⟩ := ha t ht
        simpa only [h, mul_assoc] using hb t' ht' }
  ⟨S, fun {c} hc => Submonoid.powers_le.2 hc (mem_powers_iff_mem_zpowers.2 (inv_mem (mem_zpowers c)))⟩

theorem commutator_le_relatorChanges [Finite H] (hy : closure (Set.range y) = ⊤) (hK : K ≤ _root_.commutator H)
    {L : Subgroup H} [L.Normal] (hL : L ≤ K) (h : ⁅⁅L, (⊤ : Subgroup H)⁆, ⊤⁆ ≤ relatorChanges y K) :
    ⁅L, ⊤⁆ ≤ relatorChanges y K := by
  obtain ⟨H', _, f, hf, hker⟩ : ∃ (H' : Type _) (_ : Group H') (f : H →* H'), Function.Surjective f ∧
      f.ker = ⁅⁅L, (⊤ : Subgroup H)⁆, ⊤⁆ :=
    ⟨_, _, QuotientGroup.mk' ⁅⁅L, (⊤ : Subgroup H)⁆, ⊤⁆, QuotientGroup.mk'_surjective _,
      QuotientGroup.ker_mk' _⟩
  rw [← hker] at h
  refine commutator_le.2 fun s hs => ?_
  have hc : ∀ x z : H', z * ⁅f s, x⁆ = ⁅f s, x⁆ * z := hf.forall₂.2 fun x z => by
    rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      ← map_commutatorElement]
    exact hker.ge (commutator_mem_commutator (commutator_mem_commutator hs trivial) trivial)
  suffices ⊤ ≤ ((relatorChanges y K).map f).comap ((centralCommutator hc).comp f) from fun x hx => by
    rw [← comap_map_eq_self h, mem_comap, map_commutatorElement]
    exact this hx
  rw [← hy, closure_le]
  rintro _ ⟨j, rfl⟩
  refine ⟨⁅s, y j⁆, fun t ht => ?_, map_commutatorElement ..⟩
  obtain ⟨ε, hε⟩ := exists_surfaceRelator_mul_zpow hc (fun i => f (y i) * f (t i)) j
  rw [commutatorElement_mul_of_mem_commutator hc _ (t := f (t j)) <|
    commutator_mono le_top le_top ((map_commutator ⊤ ⊤ f).le ⟨_, hK (ht j), rfl⟩)] at hε
  have : (surfaceRelator (y * fun i => t i * s ^ ε i))⁻¹ * (surfaceRelator (y * t) * ⁅s, y j⁆) ∈ f.ker := by
    rw [← f.eq_iff]
    simpa [map_surfaceRelator, mul_assoc, map_commutatorElement] using hε.symm
  simpa using h this (fun i => t i * s ^ ε i) fun i => mul_mem (ht i) (zpow_mem (hL hs) _)

theorem commutator_le_relatorChanges_self [Finite H] [Group.IsNilpotent H] [K.Normal]
    (hy : closure (Set.range y) = ⊤) (hK : K ≤ _root_.commutator H) : ⁅K, ⊤⁆ ≤ relatorChanges y K := by
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent H
  suffices ∀ (L : Subgroup H) [L.Normal], L ≤ K → L ≤ Subgroup.upperCentralSeries H n →
    ⁅L, ⊤⁆ ≤ relatorChanges y K from this K le_rfl (hn ▸ le_top)
  clear hn
  induction n with
  | zero => exact fun L _ _ h => ((commutator_le_left L ⊤).trans h).trans bot_le
  | succ n ih =>
    exact fun L _ hL h => commutator_le_relatorChanges hy hK hL <| ih _ ((commutator_le_left L ⊤).trans hL) <|
      commutator_le.2 fun s hs x _ => Subgroup.mem_upperCentralSeries_succ_iff.1 (h hs) x

theorem exists_surfaceRelator_mul_eq_one (p : ℕ) [Fact p.Prime] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [IsProP p H] [K.Normal]
    (hy : TopologicallyGenerates (Set.range y)) (hc : IsClosed (K : Set H)) (hK : K ≤ derived ⊤ 1)
    (h : surfaceRelator y ∈ topologicalClosure ⁅K, ⊤⁆) :
    ∃ t : Fin g ⊕ Fin g → H, (∀ i, t i ∈ K) ∧ surfaceRelator (y * t) = 1 := by
  refine ((isCompact_pi_infinite fun _ => hc.isCompact).image (continuous_surfaceRelator.comp
    (continuous_const_mul y))).isClosed.closure_subset (mem_closure_iff_nhds.2 fun s hs => ?_)
  obtain ⟨N, hN⟩ := Profinite.exists_openNormal_subset hs
  let f := Profinite.quotientMap N.toSubgroup
  have hf : Function.Surjective f.toMonoidHom := Profinite.quotientMap_surjective _
  have := (IsProP.isPGroup_quotient p N.toSubgroup N.isOpen).isNilpotent
  have := ‹K.Normal›.map _ hf
  have hle (A : Subgroup H) :
      (topologicalClosure ⁅A, ⊤⁆).map f.toMonoidHom ≤ ⁅A.map f.toMonoidHom, ⊤⁆ := by
    rw [Profinite.map_topologicalClosure, map_commutator]
    exact topologicalClosure_minimal _ (commutator_mono le_rfl le_top) (isClosed_discrete _)
  obtain ⟨t, ht, h⟩ := commutator_le_relatorChanges_self (K := K.map f.toMonoidHom)
    ((hy.range_comp f hf).eq_top (isClosed_discrete _) subset_closure)
    (((map_mono hK).trans (hle ⊤)).trans (commutator_mono le_top le_rfl))
    (inv_mem (hle K ⟨_, h, map_surfaceRelator f y⟩)) 1 fun _ => one_mem _
  choose u hu hut using ht
  obtain rfl := funext hut
  rw [mul_one, mul_inv_cancel] at h
  exact ⟨_, hN ((QuotientGroup.eq_one_iff _).1 ((map_surfaceRelator f (y * u)).trans h)), u, hu, rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
