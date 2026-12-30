import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.DensityStatement

noncomputable section

namespace PadicSections
namespace G
namespace Nf0SL2D

open Nf0SL2A Nf0SL2B

theorem exists_pow_mul_mem_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {X : Type} (DD : Set (G × X))
    (Kr : Subgroup G) [Kr.Normal] (G0 : Subgroup G) (hG0 : IsOpen (G0 : Set G))
    (hDen : ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → ∀ g ∈ G0, ∃ t ∈ DD, ∃ j : ℕ, 1 ≤ j ∧
      ∃ i ∈ Kr, g⁻¹ * t.1 ^ j * i ∈ N)
    {g : G} (hg : g ∈ G0 ⊔ Kr) {U : Set G} (hU : IsOpen U) (hgU : g ∈ U) :
    ∃ t ∈ DD, ∃ j : ℕ, 1 ≤ j ∧ ∃ i ∈ Kr, t.1 ^ j * i ∈ U ∧ t.1 ^ j * i ∈ G0 ⊔ Kr := by
  let W : Set G := {y | g * y ∈ U} ∩ (G0 : Set G)
  have hW : IsOpen W := (hU.preimage (continuous_const.mul continuous_id)).inter hG0
  have h1W : (1 : G) ∈ W := ⟨by simpa using hgU, G0.one_mem⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1W
  obtain ⟨g0, hg0, i0, hi0, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨t, ht, j, hj, i, hi, hm⟩ :=
    hDen N.toSubgroup N.toOpenSubgroup.isOpen N.isNormal' g0 hg0
  have hn : (g0 * i0)⁻¹ * (t.1 ^ j * (i * i0)) ∈ N.toSubgroup := by
    have := N.isNormal'.conj_mem _ hm i0⁻¹
    convert this using 1; group
  have hnW := hN hn
  refine ⟨t, ht, j, hj, i * i0, Kr.mul_mem hi hi0, ?_, ?_⟩
  · have := hnW.1; simp only [Set.mem_ofPred_eq, mul_inv_cancel_left] at this; exact this
  · have h2 : (g0 * i0)⁻¹ * (t.1 ^ j * (i * i0)) ∈ G0 ⊔ Kr := le_sup_left (α := Subgroup G) hnW.2
    have := (G0 ⊔ Kr).mul_mem hg h2
    simpa only [mul_inv_cancel_left] using this

theorem fibreProductDensity_holds : PowerProductsDenseInFibreProduct := by
  intro G _ _ _ _ _ _ E _ _ _ _ _ E' _ _ _ _ _ π π' hc hs hc' hs' DD P hDD G0 hG0o hG0n hDen
  have hKn := krSubgroup_normal hs hs'
  have hKo : IsOpen ((G0 ⊔ krSubgroup π π' : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_left hG0o
  have hKc : IsClosed ((G0 ⊔ krSubgroup π π' : Subgroup G) : Set G) := Subgroup.isClosed_of_isOpen _ hKo
  have hfc := fib_closed (π := π) (π' := π') hc hc' hKc
  have : CompactSpace (fib π π' (G0 ⊔ krSubgroup π π')) := isCompact_iff_compactSpace.mp hfc.isCompact
  set S := {y : fib π π' (G0 ⊔ krSubgroup π π') | ∃ t ∈ DD, ∃ k : ℕ, 1 ≤ k ∧ ∃ (e : E) (e' : E'),
      π e = t.1 ∧ π' e' = t.1 ∧ P t e e' ∧ ∃ (a : E) (a' : E'), π a = π' a' ∧ π a ∈ GenusZeroNumberField.CentralisingLiftSet π π' ∧
        (y : E × E') = (e ^ k * a, e' ^ k * a')} with hS
  let ρ : fib π π' (G0 ⊔ krSubgroup π π') → G := fun y => π (y : E × E').1
  have hρ : Continuous ρ := hc.comp (continuous_fst.comp continuous_subtype_val)
  have hCc : IsClosed (ρ '' closure S) := ((isClosed_closure.isCompact).image hρ).isClosed
  have hsub : ((G0 ⊔ krSubgroup π π' : Subgroup G) : Set G) ⊆ ρ '' closure S := by
    intro g hg
    have hgc : g ∈ closure (ρ '' S) := by
      rw [mem_closure_iff]
      intro U hU hgU
      obtain ⟨t, ht, j, hj, i, hi, hU', hK'⟩ :=
        exists_pow_mul_mem_of_isOpen DD (krSubgroup π π') G0 hG0o (fun N hN hNn g hg => hDen N hN hNn g hg) hg hU hgU
      obtain ⟨e, e', he, he', hP⟩ := hDD t ht
      obtain ⟨a, ha⟩ := hs i
      obtain ⟨a', ha'⟩ := hs' i
      have hmem : (e ^ j * a, e' ^ j * a') ∈ fib π π' (G0 ⊔ krSubgroup π π') := by
        refine mem_fib.2 ⟨?_, ?_⟩
        · simp [he, he', ha, ha']
        · simpa [he, ha] using hK'
      refine ⟨t.1 ^ j * i, hU', ⟨⟨_, hmem⟩, ⟨t, ht, j, hj, e, e', he, he', hP, a, a', by rw [ha, ha'],
        by rw [ha]; exact hi, rfl⟩, ?_⟩⟩
      simp [ρ, he, ha]
    exact closure_minimal (Set.image_mono subset_closure) hCc hgc
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨p, hp, hpq⟩ := hsub (mem_fib.1 q.2).2
  have hpf := mem_fib.1 p.2
  have hqf := mem_fib.1 q.2
  set κ := p⁻¹ * q with hκ
  have hκ1 : π (κ : E × E').1 = 1 := by
    have : π (p : E × E').1 = π (q : E × E').1 := hpq
    simp [hκ, this]
  have hκ2 : π' (κ : E × E').2 = 1 := by
    have : π (p : E × E').1 = π (q : E × E').1 := hpq
    simp [hκ, ← hpf.1, ← hqf.1, this]
  have hmap : Set.MapsTo (fun y => y * κ) S S := by
    rintro y ⟨t, ht, k, hk, e, e', he, he', hP, a, a', haa, hai, hy⟩
    refine ⟨t, ht, k, hk, e, e', he, he', hP, a * (κ : E × E').1, a' * (κ : E × E').2, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hκ1, hκ2, haa]
    · rw [map_mul, hκ1, mul_one]; exact hai
    · show (y : E × E') * (κ : E × E') = _
      rw [hy]; ext <;> simp [mul_assoc]
  have := map_mem_closure (continuous_mul_const κ) hp hmap
  simpa [hκ] using this

end Nf0SL2D
end G
end PadicSections
