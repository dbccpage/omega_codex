import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CharacterKernels.CyclicPrimePowerCharacters

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F]

theorem exists_open_pPower_relIndex_avoiding {p : ℕ} (hp : p.Prime) (N0 : Subgroup F) (h0 : IsOpen (N0 : Set F)) (T : Finset F)
    (hT : ∀ t ∈ T, ¬ MemProPResidual p N0 t) : ∃ U : Subgroup F, IsOpen (U : Set F) ∧ U ≤ N0 ∧ N0 ≤ SubgroupNormaliser U ∧
      (∃ a : ℕ, U.relIndex N0 = p ^ a) ∧ ∀ t ∈ T, t ∉ U := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨N0, h0, le_rfl, Subgroup.le_normalizer, ⟨0, by simp⟩, by simp⟩
  | insert t s _ ih =>
    obtain ⟨U, a1, a2, a3, ⟨a, a4⟩, a5⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have h := hT t (Finset.mem_insert_self t s)
    unfold MemProPResidual at h
    push Not at h
    obtain ⟨W, b1, b2, b3, ⟨b, b4⟩, b5⟩ := h
    have := (Subgroup.normal_subgroupOf_iff_le_normalizer b2).2 b3
    obtain ⟨c, hc⟩ := gr_inf hp (U.subgroupOf N0) (W.subgroupOf N0) a4 b4
    refine ⟨U ⊓ W, a1.inter b1, inf_le_left.trans a2, le_normalizer_of_forall_conj_mem fun g hg m hm =>
      ⟨conj_mem_of_mem_normalizer (a3 hg) hm.1, conj_mem_of_mem_normalizer (b3 hg) hm.2⟩, ⟨c, hc⟩, fun x hx hm => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact b5 hm.2
    · exact a5 x hx hm.1

theorem exists_finset_conjugacy_representatives {N N0 : Subgroup F} (hN : IsOpen (N : Set F)) (h1 : N ≤ N0) (h2 : N0 ≤ SubgroupNormaliser N) (T : Finset F)
    (hT : ∀ t ∈ T, t ∈ N0 ∧ t ∉ N) : ∃ S : Finset F, (∀ w ∈ S, w ∈ N0 ∧ w ∉ N) ∧
      ∀ t ∈ T, ∀ m ∈ N0, ∃ w ∈ S, ∃ n ∈ N, m * t * m⁻¹ = n * w * n⁻¹ := by
  classical
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : Fintype (F ⧸ N) := Fintype.ofFinite _
  refine ⟨((T ×ˢ (Finset.univ : Finset (F ⧸ N))).filter fun z : F × (F ⧸ N) => z.2.out ∈ N0).image
    fun z : F × (F ⧸ N) => z.2.out⁻¹ * z.1 * z.2.out, fun w hw => ?_, fun t ht m hm => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have ht := hT z.1 (Finset.mem_product.1 hz1).1
    refine ⟨N0.mul_mem (N0.mul_mem (N0.inv_mem hz2) ht.1) hz2, fun h => ht.2 ?_⟩
    have := conj_mem_of_mem_normalizer (h2 hz2) h
    simpa [mul_assoc] using this
  · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N m⁻¹
    refine ⟨_, Finset.mem_image.2 ⟨(t, (m⁻¹ : F)), Finset.mem_filter.2 ⟨by simpa using ht, ?_⟩, rfl⟩, n, n.2, ?_⟩
    · show ((m⁻¹ : F) : F ⧸ N).out ∈ N0
      rw [hn]
      exact N0.mul_mem (N0.inv_mem hm) (h1 n.2)
    · show _ = n * (((m⁻¹ : F) : F ⧸ N).out⁻¹ * t * ((m⁻¹ : F) : F ⧸ N).out) * (n : F)⁻¹
      rw [hn]
      group

variable (N : Subgroup F) (C : Type) [CommGroup C]

def characterEval (f : N) : gr_H N C →* C where
  toFun χ := χ.1 f
  map_one' := rfl
  map_mul' _ _ := rfl

def allCharactersHom : N →* (gr_H N C → C) where
  toFun f χ := χ.1 f
  map_one' := funext fun χ => χ.1.map_one
  map_mul' f g := funext fun χ => χ.1.map_mul f g

theorem mem_kernel_allCharactersHom_iff (f : F) : f ∈ QuotientKernel (allCharactersHom N C) ↔ ∀ χ : gr_H N C, f ∈ QuotientKernel χ.1 := by
  simp only [mem_characterKernel_iff]
  exact ⟨fun ⟨h, h1⟩ χ => ⟨h, congrFun h1 χ⟩, fun h => ⟨(h 1).1, funext fun χ => (h χ).2⟩⟩

theorem finite_characters_of_free [Finite C] {r : ℕ} {e : Fin (r + 1) → F} (he : FreeAll e) (hN : IsOpen (N : Set F)) :
    Finite (gr_H N C) := by
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : Finite (gr_Z N C) := Nat.finite_of_card_ne_zero (by rw [gr_card_Z N C e he hN]; exact Nat.card_pos.ne')
  exact Finite.of_surjective _ (gr_R_surj N C hN)

theorem all_open [Finite (gr_H N C)] (hN : IsOpen (N : Set F)) : IsOpen (QuotientKernel (allCharactersHom N C) : Set F) := by
  have : (QuotientKernel (allCharactersHom N C) : Set F) = ⋂ χ : gr_H N C, (QuotientKernel χ.1 : Set F) := by
    ext f
    simp only [SetLike.mem_coe, Set.mem_iInter, mem_kernel_allCharactersHom_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun χ => isOpen_characterKernel hN χ.1 χ.2

theorem all_norm (g : F) (hg : g ∈ SubgroupNormaliser N) (m : F) (hm : m ∈ QuotientKernel (allCharactersHom N C)) :
    g * m * g⁻¹ ∈ QuotientKernel (allCharactersHom N C) := by
  let κ : N →* N :=
    { toFun := fun n => ⟨g * n * g⁻¹, conj_mem_of_mem_normalizer hg n.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have hκ : Continuous κ :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  rw [mem_kernel_allCharactersHom_iff] at hm ⊢
  intro χ
  obtain ⟨h, h1⟩ := (mem_characterKernel_iff _ _).1 (hm ⟨χ.1.comp κ, IsLocallyConstant.comp_continuous (g := χ.1) χ.2 hκ⟩)
  exact (mem_characterKernel_iff _ _).2 ⟨conj_mem_of_mem_normalizer hg h, h1⟩

theorem commutator_mem_characterKernel (ψ : N →* C) (s : F) (hs : s ∈ N) (t : F) (ht : t ∈ N) : s * t * s⁻¹ * t⁻¹ ∈ QuotientKernel ψ := by
  have h : s * t * s⁻¹ * t⁻¹ ∈ N := N.mul_mem (N.mul_mem (N.mul_mem hs ht) (N.inv_mem hs)) (N.inv_mem ht)
  refine (mem_characterKernel_iff _ _).2 ⟨h, ?_⟩
  have : (⟨_, h⟩ : N) = ⟨s, hs⟩ * ⟨t, ht⟩ * (⟨s, hs⟩ : N)⁻¹ * (⟨t, ht⟩ : N)⁻¹ := rfl
  rw [this]
  simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]

theorem exists_zpowers_sup_characterKernel_eq [IsCyclic C] (ψ : N →* C) : ∃ c : F, Subgroup.zpowers c ⊔ QuotientKernel ψ = N := by
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := IsCyclic.exists_generator (α := ψ.range)
  refine ⟨c, le_antisymm (sup_le ((Subgroup.zpowers_le).2 c.2) (characterKernel_le₂ ψ)) fun f hf => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨_, ⟨f, hf⟩, rfl⟩)
  have hk : ψ c ^ k = ψ ⟨f, hf⟩ := congrArg Subtype.val hk
  have h1 : ((c ^ k)⁻¹ * ⟨f, hf⟩ : N).1 ∈ QuotientKernel ψ := (mem_characterKernel_iff _ _).2 ⟨Subtype.property _, by
    show ψ ((c ^ k)⁻¹ * ⟨f, hf⟩) = 1
    rw [map_mul, map_inv, map_zpow, hk, inv_mul_cancel]⟩
  have h2 : f = (c : F) ^ k * ((c ^ k)⁻¹ * ⟨f, hf⟩ : N).1 := by simp
  rw [h2]
  exact Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers _ k) h1

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
