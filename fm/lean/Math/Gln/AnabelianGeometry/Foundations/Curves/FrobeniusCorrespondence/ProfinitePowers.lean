import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ClosedPairs
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G

def OpenNormalSubgroupBasis : Prop := ∀ (E : Type) [Field E] (U : Set (HE.GK E)), U ∈ nhds (1 : HE.GK E) →
  ∃ N : Subgroup (HE.GK E), IsOpenNormalSubgroup N ∧ 0 < N.index ∧ (N : Set (HE.GK E)) ⊆ U

namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

theorem pow_mem_partnerGeneratingSet (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om)
    (S : Set (ValuationSubring K)) (k : ℕ) (hk : 1 ≤ k) (q : GK K × RatFuncZModGaloisGroup p)
    (hq : q ∈ partnerGeneratingSet p D e1 t H k0 S) :
    (q.1 ^ k, q.2 ^ k) ∈ partnerGeneratingSet p D e1 t H k0 S := by
  obtain ⟨h1, h2, u, hu, hS, n, hF, i, hti, hki, W, hW, cv, hcv, hv, j, hj, hjr, hje, hjc⟩ := hq
  exact ⟨H.pow_mem h1 k, (ConstantsFixingSubgroup₂ p D e1 k0).pow_mem h2 k, u, hu, hS, n * k,
    frobenius_pow_degree_mul p hF k hk, i, hti, hki, W, frobenius_pow_degree_mul p hW k hk, cv, hcv, hv, j, hj,
    hjr, hje, hjc⟩

theorem group_pow_eq_pow_mod_of_pow_eq_one {G : Type} [Group G] (x : G) (n k : ℕ) (h : x ^ n = 1) :
    x ^ k = x ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, h, one_pow, one_mul]

theorem inv_mul_pow_mem_of_index_congr {G : Type} [Group G] [TopologicalSpace G] {x y : G} {a : ProfiniteInteger}
    (h : IsProfinitePow x a y) (N : Subgroup G) (hN : IsOpenNormalSubgroup N) (hi : 0 < N.index) (k : ℕ)
    (hk : (k : ZMod N.index) = a.1 ⟨N.index, hi⟩) : y⁻¹ * x ^ k ∈ N := by
  obtain ⟨k1, hk1, hm⟩ := h N hN hi
  have := hN.2
  have hq : ((x : G ⧸ N)) ^ N.index = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.pow_index_mem N x
  have hmod : k % N.index = k1 % N.index := by
    have := hk.trans hk1.symm
    exact (ZMod.natCast_eq_natCast_iff' k k1 N.index).1 this
  rw [← QuotientGroup.eq] at hm ⊢
  rw [hm, QuotientGroup.mk_pow, QuotientGroup.mk_pow, group_pow_eq_pow_mod_of_pow_eq_one _ _ k hq,
    group_pow_eq_pow_mod_of_pow_eq_one _ _ k1 hq, hmod]

theorem natCast_zmod_val_eq_castHom (L n : ℕ) [NeZero L] (h : n ∣ L) (z : ZMod L) :
    ((z.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) z := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem profiniteInteger_cast_val_add_of_dvd (a : ProfiniteInteger) (n L : ℕ) (hn : 0 < n) (hL : 0 < L) (hd : n ∣ L) :
    (((a.1 ⟨L, hL⟩).val + L : ℕ) : ZMod n) = a.1 ⟨n, hn⟩ := by
  have e0 : ((L : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff L n).2 hd
  rw [Nat.cast_add, e0, add_zero]
  have := a.2 ⟨n, hn⟩ ⟨L, hL⟩ hd
  rw [← this]
  exact @natCast_zmod_val_eq_castHom (((⟨L, hL⟩ : ℕ+) : ℕ)) n ⟨hL.ne'⟩ hd _

theorem partnerProfinitePowStable_of_basis (hB : OpenNormalSubgroupBasis) : PartnerProfinitePowStable := by
  intro p _ K _ D e1 t H k0 g g₁ x x₁ a hgx hg hx
  rw [partnerPairLimitSet_eq_iInter_closure] at hgx ⊢
  simp only [Set.mem_iInter] at hgx ⊢
  intro S hS
  rw [mem_closure_iff_nhds]
  intro T hT
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hT
  obtain ⟨U, hU, V, hV, hUV⟩ := hT
  have hU1 : {h : GK K | g₁ * h ∈ U} ∈ nhds (1 : GK K) :=
    (continuous_const_mul g₁).continuousAt.preimage_mem_nhds (by simpa using hU)
  have hV1 : {h : RatFuncZModGaloisGroup p | x₁ * h ∈ V} ∈ nhds (1 : RatFuncZModGaloisGroup p) :=
    (continuous_const_mul x₁).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨N, hN, hNi, hNU⟩ := hB K _ hU1
  obtain ⟨M, hM, hMi, hMV⟩ := hB (RatFunc (ZMod p)) _ hV1
  have hL : 0 < N.index * M.index := Nat.mul_pos hNi hMi
  have hkN := profiniteInteger_cast_val_add_of_dvd a N.index _ hNi hL (Dvd.intro _ rfl)
  have hkM := profiniteInteger_cast_val_add_of_dvd a M.index _ hMi hL (Dvd.intro_left _ rfl)
  set k := (a.1 ⟨N.index * M.index, hL⟩).val + N.index * M.index with hkdef
  have hk1 : 1 ≤ k := by omega
  have hc : (g ^ k, x ^ k) ∈ closure (partnerGeneratingSet p D e1 t H k0 S) :=
    map_mem_closure (f := fun q : GK K × RatFuncZModGaloisGroup p => (q.1 ^ k, q.2 ^ k))
      ((continuous_fst.pow k).prodMk (continuous_snd.pow k)) (hgx S hS)
      (fun q hq => pow_mem_partnerGeneratingSet p D e1 t H k0 S k hk1 q hq)
  have hO : IsOpen ({h : GK K | g₁⁻¹ * h ∈ N} ×ˢ {y : RatFuncZModGaloisGroup p | x₁⁻¹ * y ∈ M}) :=
    (hN.1.preimage (continuous_const_mul _)).prod (hM.1.preimage (continuous_const_mul _))
  have hmem : (g ^ k, x ^ k) ∈ ({h : GK K | g₁⁻¹ * h ∈ N} ×ˢ {y : RatFuncZModGaloisGroup p | x₁⁻¹ * y ∈ M}) :=
    ⟨inv_mul_pow_mem_of_index_congr hg N hN hNi k hkN, inv_mul_pow_mem_of_index_congr hx M hM hMi k hkM⟩
  obtain ⟨q, hqO, hqG⟩ := mem_closure_iff.1 hc _ hO hmem
  refine ⟨q, hUV ⟨?_, ?_⟩, hqG⟩
  · have := hNU hqO.1
    simpa using this
  · have := hMV hqO.2
    simpa using this

end HE
end G
end PadicSections

end
