import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

include X in
theorem exists_neat_normal_finiteIndex {S : Set (Pl K)} (lev : IsLev p S) {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) :
    ∃ J' : Subgroup (GA K N), J' ≤ J ∧ IsCompactOpenSubgroupAt S J' ∧ IsNeatAtPlaces X S J' ∧ (J'.subgroupOf J).Normal ∧ (J'.subgroupOf J).FiniteIndex := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have ne : (wild p K).Nonempty := X.nonempty.1.mono X.nonempty.2.1
  have : CompactSpace J := isCompact_iff_compactSpace.1 h.compact
  set H₀ : Subgroup J := (cong p K N).subgroupOf J with hH₀
  have : H₀.FiniteIndex := ⟨EpsilonCharacter.relIndex_ne Lc.isOpen_cong h.compact⟩
  have cl₀ : IsClosed (H₀ : Set J) :=
    ((cong p K N).isClosed_of_isOpen Lc.isOpen_cong).preimage continuous_subtype_val
  have cl : IsClosed (H₀.normalCore : Set J) := by
    have e : (H₀.normalCore : Set J) = ⋂ b : J, (fun a : J => b * a * b⁻¹) ⁻¹' (H₀ : Set J) := by
      ext a; rw [Set.mem_iInter]; rfl
    rw [e]
    exact isClosed_iInter fun b => cl₀.preimage (by fun_prop)
  have := Subgroup.finiteIndex_normalCore H₀
  have op : IsOpen (H₀.normalCore : Set J) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ cl
  obtain ⟨O, hO, eO⟩ := isOpen_induced_iff.1 op
  have sub : (H₀.normalCore.map J.subtype).subgroupOf J = H₀.normalCore :=
    Subgroup.comap_map_eq_self_of_injective J.subtype_injective _
  refine ⟨H₀.normalCore.map J.subtype, Subgroup.map_subtype_le _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact cl.isCompact.image continuous_subtype_val
  · have e : ((H₀.normalCore.map J.subtype : Subgroup (GA K N)) : Set (GA K N)) = (J : Set (GA K N)) ∩ O := by
      rw [Subgroup.coe_map, ← eO]
      exact Subtype.image_preimage_coe _ _
    rw [e, Set.preimage_inter]
    exact h.isOpen.inter (hO.preimage (Lc.continuous_part (T := S)))
  · intro j hj
    exact h.at_ j (Subgroup.map_subtype_le _ hj)
  · intro a γ m fin
    have le : H₀.normalCore.map J.subtype ⊔ (cong p K N).map (part Sᶜ) ≤ cong p K N := by
      refine sup_le ?_ ?_
      · exact Subgroup.map_le_iff_le_comap.2 H₀.normalCore_le
      · exact Subgroup.map_le_iff_le_comap.2 fun x hx => Lc.part_mem_cong _ hx
    obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have e : X.nat (a⁻¹ * X.emb γ * a) = (X.nat a)⁻¹ * rat γ * X.nat a := by simp [Side.emb, X.nat_nat]
    have mem : (X.nat a)⁻¹ * rat γ * X.nat a ∈ cong p K N := e ▸ EpsilonCharacter.nat_mem X (le m)
    have fix (x : Fin N → K) : γ.val.mulVec x = x :=
      EpsilonCharacter.mulVec_eq_self_of_pow_mulVec_eq_self ne X.odd mem (Nat.pos_iff_ne_zero.1 n0) (by simp [hn])
    exact Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using fix x))
  · rw [sub]; exact Subgroup.normalCore_normal _
  · rw [sub]; infer_instance

end ArtinAllFieldsProofs.NeatLevelResolution
