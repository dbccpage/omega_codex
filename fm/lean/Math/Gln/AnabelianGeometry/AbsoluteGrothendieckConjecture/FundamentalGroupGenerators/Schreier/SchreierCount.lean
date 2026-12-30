import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.SpanningTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.SchreierGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Schreier.CosetGraph

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
noncomputable section
open Classical

theorem sc_mem_stab {G X ι : Type} [Group G] [MulAction G X] (g : ι → G) (t : X → G) (b : X)
    (ht : ∀ x : X, t x • b = x) (i : ι) (x : X) : sc g t i x ∈ MulAction.stabilizer G b := by
  rw [MulAction.mem_stabilizer_iff]
  unfold sc
  rw [mul_smul, mul_smul, ht, inv_smul_eq_iff, ht]

theorem schreier_count_deleted_cycles : Sch_Cut := by
  intro G _ _ V ι κ _ _ g Q _ φ i w n hg hφ ha hb hn
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (G ⧸ V) := Fintype.ofFinite _
  obtain ⟨t, T, hgood⟩ := good_all g (del V g i w) ((1 : G) : G ⧸ V) (del_stable V g i w hg ha)
  obtain ⟨_, ht, ht1, hT, hc⟩ := hgood
  have ht' : ∀ x : G ⧸ V, t x • ((1 : G) : G ⧸ V) = x := fun x => ht x (Finset.mem_univ x)
  have sv : ∀ (i' : ι) (x : G ⧸ V), sc g t i' x ∈ V := fun i' x => by
    have := sc_mem_stab g t _ ht' i' x
    rwa [MulAction.stabilizer_quotient] at this
  set F : Finset (ι × G ⧸ V) := Finset.univ \ (del V g i w ∪ T) with hFdef
  set ce : ι × G ⧸ V → Q := fun e => φ ⟨sc g t e.1 e.2, sv e.1 e.2⟩ with hce
  have hdisj : Disjoint (del V g i w) T := Finset.disjoint_right.mpr (fun e he => (hT e he).1)
  have hE : (del V g i w).card = Fintype.card κ := by
    unfold del
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ]
    intro j j' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact ha j j' 0 h1 (by rw [pow_zero, mul_one]; exact QuotientGroup.eq.mp h2.symm)
  have hX : Fintype.card (G ⧸ V) = V.index := by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hU : (del V g i w ∪ T).card = Fintype.card κ + T.card := by
    rw [Finset.card_union_of_disjoint hdisj, hE]
  have hF : F.card = Fintype.card ι * Fintype.card (G ⧸ V) - (del V g i w ∪ T).card := by
    rw [hFdef, Finset.card_univ_sdiff, Fintype.card_prod]
  have hle : (del V g i w ∪ T).card ≤ Fintype.card ι * Fintype.card (G ⧸ V) := by
    rw [← Fintype.card_prod]; exact Finset.card_le_univ _
  rw [Finset.card_univ] at hc
  have hcardF : F.card ≤ n := by
    rw [hX] at hF hle hc
    rw [mul_comm] at hF hle
    generalize V.index * Fintype.card ι = P at *
    omega
  let y : Fin n → Q := fun k => if h : (k : ℕ) < F.card then ce (F.equivFin.symm ⟨k, h⟩) else 1
  have hy : ∀ e ∈ F, ce e ∈ Subgroup.closure (Set.range y) := by
    intro e he
    apply Subgroup.subset_closure
    refine ⟨⟨(F.equivFin ⟨e, he⟩ : ℕ), lt_of_lt_of_le (F.equivFin ⟨e, he⟩).2 hcardF⟩, ?_⟩
    dsimp only [y]
    rw [dif_pos (F.equivFin ⟨e, he⟩).2, Fin.eta, Equiv.symm_apply_apply]
  set S := Subgroup.closure (Set.range y) with hS
  let K : Subgroup G := (S.comap φ).map V.subtype
  have hKm : ∀ (z : G) (hz : z ∈ V), φ ⟨z, hz⟩ ∈ S → z ∈ K := fun z hz h => ⟨⟨z, hz⟩, h, rfl⟩
  have hK0 : ∀ e : ι × G ⧸ V, e ∉ del V g i w → sc g t e.1 e.2 ∈ K := by
    intro e he
    by_cases heT : e ∈ T
    · have h5 := (hT e heT).2.2.2
      unfold sc
      rw [h5]
      convert K.one_mem using 1
      group
    · exact hKm _ _ (hy e (by simp [hFdef, he, heT]))
  have hK : ∀ (i' : ι) (x : G ⧸ V), sc g t i' x ∈ K := by
    intro i' x
    by_cases he : (i', x) ∈ del V g i w
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨hm0, hm1⟩ := Nat.find_spec (per_ex (g (i j)) ((w j : G) : G ⧸ V))
      refine cyc_mem g t K (i j) _ (Nat.find (per_ex (g (i j)) ((w j : G) : G ⧸ V))) hm0 hm1 ?_ ?_
      · intro k hk hk'
        exact hK0 _ (del_off V g i w ha j k hk hk')
      · generalize Nat.find (per_ex (g (i j)) ((w j : G) : G ⧸ V)) = m at hm1 ⊢
        have hv : (w j)⁻¹ * t ((w j : G) : G ⧸ V) ∈ V := by
          have h6 := ht' ((w j : G) : G ⧸ V)
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h6
          exact QuotientGroup.eq.mp h6.symm
        have hz : (w j)⁻¹ * g (i j) ^ m * w j ∈ V := by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hm1
          convert V.inv_mem hm1 using 1
          group
        have hmem : (t ((w j : G) : G ⧸ V))⁻¹ * g (i j) ^ m * t ((w j : G) : G ⧸ V) ∈ V := by
          have h7 := V.mul_mem (V.mul_mem (V.inv_mem hv) hz) hv
          convert h7 using 1
          group
        apply hKm _ hmem
        have heq : (⟨_, hmem⟩ : V) = (⟨_, hv⟩ : V)⁻¹ * ⟨_, hz⟩ * ⟨_, hv⟩ :=
          Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
        rw [heq, map_mul, map_mul, map_inv, hb j m hz, mul_one, inv_mul_cancel]
        exact S.one_mem
    · exact hK0 _ he
  have hst := stab_le g t ((1 : G) : G ⧸ V) K hg ht1 hK
  rw [MulAction.stabilizer_quotient] at hst
  refine ⟨y, eq_top_iff.mpr ?_⟩
  intro q _
  obtain ⟨v, rfl⟩ := hφ q
  obtain ⟨v', hv', hvv⟩ := hst v.2
  have h8 : v' = v := Subtype.ext hvv
  rw [← h8]
  exact hv'

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.SchreierCosetGraph
