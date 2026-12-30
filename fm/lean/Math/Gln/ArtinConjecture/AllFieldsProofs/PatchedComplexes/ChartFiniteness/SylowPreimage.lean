import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem exists_isProP_coprime_relIndex_of_normal {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)}
    {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) (hJ₀ : IsCompactOpenSubgroupAt T J₀) (sub : J₀ ≤ J) (nor : ∀ g ∈ J, ∀ h ∈ J₀, g * h * g⁻¹ ∈ J₀)
    (pp : IsProP p J₀) :
    ∃ J' : Subgroup (GA K M), J₀ ≤ J' ∧ J' ≤ J ∧ IsCompactOpenSubgroupAt T J' ∧ IsProP p J' ∧ Nat.Coprime p (J'.relIndex J) := by
  classical
  set N : Subgroup J := J₀.subgroupOf J with hNdef
  have hNn : N.Normal := ⟨fun n hn g => by
    rw [hNdef, Subgroup.mem_subgroupOf] at hn ⊢
    have := nor g g.2 n hn
    simpa using this⟩
  have hNo : IsOpen (N : Set J) := by
    have hset : (N : Set J) = Subtype.val ⁻¹' ((ArtinAllFields.Cx.part T) ⁻¹' (J₀ : Set (GA K M))) := by
      ext j
      simp only [hNdef, SetLike.mem_coe, Subgroup.mem_subgroupOf, Set.mem_preimage, hJ.at_ j j.2]
    rw [hset]
    exact hJ₀.isOpen.preimage continuous_subtype_val
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ.compact
  have : Finite (J ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let P : Sylow p (J ⧸ N) := Classical.choice inferInstance
  set Q : Subgroup J := (P : Subgroup (J ⧸ N)).comap (QuotientGroup.mk' N) with hQdef
  have hNQ : N ≤ Q := by
    intro n hn
    rw [hQdef, Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn]
    exact one_mem _
  have hQo : IsOpen (Q : Set J) := Subgroup.isOpen_mono hNQ hNo
  have hQc : IsCompact (Q : Set J) := (Subgroup.isClosed_of_isOpen Q hQo).isCompact
  refine ⟨Q.map J.subtype, ?_, Subgroup.map_subtype_le Q, ?_, ?_, ?_⟩
  · intro x hx
    refine Subgroup.mem_map.mpr ⟨⟨x, sub hx⟩, hNQ ?_, rfl⟩
    rw [hNdef, Subgroup.mem_subgroupOf]
    exact hx
  · have h1 : J₀ ≤ Q.map J.subtype := by
      intro x hx
      refine Subgroup.mem_map.mpr ⟨⟨x, sub hx⟩, hNQ ?_, rfl⟩
      rw [hNdef, Subgroup.mem_subgroupOf]
      exact hx
    refine ⟨?_, ?_, ?_⟩
    · rw [Subgroup.coe_map]
      exact hQc.image continuous_subtype_val
    · have h0 : IsOpen ((Subgroup.comap (ArtinAllFields.Cx.part T) J₀ : Subgroup (GA K M)) : Set (GA K M)) := by
        rw [Subgroup.coe_comap]; exact hJ₀.isOpen
      have := Subgroup.isOpen_mono (Subgroup.comap_mono (f := ArtinAllFields.Cx.part T) h1) h0
      rwa [Subgroup.coe_comap] at this
    · intro j hj
      exact hJ.at_ j (Subgroup.map_subtype_le Q hj)
  · intro H hH hHo x
    obtain ⟨y, hyQ, hyx⟩ := Subgroup.mem_map.mp x.2
    have hyP : QuotientGroup.mk' N y ∈ (P : Subgroup (J ⧸ N)) := hyQ
    obtain ⟨a, ha⟩ := P.isPGroup' ⟨QuotientGroup.mk' N y, hyP⟩
    have hyN : y ^ p ^ a ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
      exact congrArg Subtype.val ha
    have hJ₀mem : ((x : GA K M)) ^ p ^ a ∈ J₀ := by
      rw [hNdef, Subgroup.mem_subgroupOf] at hyN
      rw [← hyx]
      simpa using hyN
    have hle : J₀ ≤ Q.map J.subtype := by
      intro z hz
      refine Subgroup.mem_map.mpr ⟨⟨z, sub hz⟩, hNQ ?_, rfl⟩
      rw [hNdef, Subgroup.mem_subgroupOf]
      exact hz
    let H' : Subgroup J₀ := H.comap (Subgroup.inclusion hle)
    have hH'n : H'.Normal := hH.comap _
    have hH'o : IsOpen (H' : Set J₀) := by
      rw [Subgroup.coe_comap]
      exact hHo.preimage (continuous_inclusion hle)
    obtain ⟨k, hk⟩ := pp H' hH'n hH'o ⟨_, hJ₀mem⟩
    refine ⟨a + k, ?_⟩
    have heq : x ^ p ^ (a + k) = Subgroup.inclusion hle (⟨_, hJ₀mem⟩ ^ p ^ k) := by
      apply Subtype.ext
      simp [pow_add, pow_mul]
    rw [heq]
    exact hk
  · have hsub : (Q.map J.subtype).subgroupOf J = Q := by
      ext y
      rw [Subgroup.mem_subgroupOf]
      exact Subgroup.mem_map_iff_mem J.subtype_injective
    have hidx : (Q.map J.subtype).relIndex J = (P : Subgroup (J ⧸ N)).index := by
      rw [Subgroup.relIndex, hsub, hQdef]
      exact Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
    rw [hidx, Nat.Prime.coprime_iff_not_dvd (Fact.out)]
    exact Sylow.not_dvd_index P

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
