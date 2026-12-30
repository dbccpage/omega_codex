import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
open Topology Filter

section
variable {F X : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction F X]
  [ContinuousSMul F X]

theorem exists_isOpen_smul_not_mem (hfree : ∀ (g : F) (x : X), g • x = x → g = 1) (C : Set F) (hC : IsClosed C)
    (h1 : (1 : F) ∉ C) (y : X) : ∃ A : Set X, IsOpen A ∧ y ∈ A ∧ ∀ c ∈ C, ∀ v ∈ A, c • v ∉ A := by
  let Z : Set (X × X) := Prod.snd '' {q : F × (X × X) | q.1 ∈ C ∧ q.1 • q.2.1 = q.2.2}
  have hZ : IsClosed Z := by
    apply isClosedMap_snd_of_compactSpace
    exact (hC.preimage continuous_fst).inter
      (isClosed_eq (continuous_fst.smul continuous_snd.fst) continuous_snd.snd)
  have hy : (y, y) ∉ Z := by
    rintro ⟨q, ⟨hqC, hq⟩, hqy⟩
    have h2 : q.2 = (y, y) := hqy
    rw [h2] at hq
    exact h1 (hfree q.1 y hq ▸ hqC)
  obtain ⟨u, v, hu, hv, hyu, hyv, huv⟩ := isOpen_prod_iff.mp hZ.isOpen_compl y y hy
  refine ⟨u ∩ v, hu.inter hv, ⟨hyu, hyv⟩, ?_⟩
  intro c hc w hw hcw
  exact huv (Set.mk_mem_prod hw.1 hcw.2) ⟨(c, (w, c • w)), ⟨hc, rfl⟩, rfl⟩

variable [TotallyDisconnectedSpace X]

theorem exists_closed_transversal_inf_open (hfree : ∀ (g : F) (x : X), g • x = x → g = 1) (K W : Subgroup F)
    (hK : IsClosed (K : Set F)) (hW : IsOpen (W : Set F)) (T : Set X) (hT : IsClosed T)
    (hKT : ∀ k ∈ K, ∀ t ∈ T, k • t ∈ T) :
    ∃ T' : Set X, IsClosed T' ∧ T' ⊆ T ∧ (∀ l ∈ K ⊓ W, ∀ t ∈ T', l • t ∈ T') ∧
      (∀ t ∈ T, ∃ k ∈ K, k • t ∈ T') ∧ (∀ k ∈ K, ∀ t ∈ T', k • t ∈ T' → k ∈ W) := by
  classical
  let C : Set F := (K : Set F) \ W
  have hC : IsClosed C := hK.sdiff hW
  have h1 : (1 : F) ∉ C := fun h => h.2 W.one_mem
  have hV0 : ∀ y : X, ∃ V : Set X, IsClopen V ∧ y ∈ V ∧ ∀ c ∈ C, ∀ v ∈ V, c • v ∉ V := by
    intro y
    obtain ⟨A, hA, hyA, hsep⟩ := exists_isOpen_smul_not_mem hfree C hC h1 y
    obtain ⟨V, hVc, hyV, hVA⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hyA hA
    exact ⟨V, hVc, hyV, fun c hc v hv hcv => hsep c hc v (hVA hv) (hVA hcv)⟩
  choose V hVc hyV hVsep using hV0
  obtain ⟨s, hs⟩ := hT.isCompact.elim_finite_subcover V (fun y => (hVc y).isOpen)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, hyV t⟩)
  let n := s.card
  let e := s.equivFin
  let V' : ℕ → Set X := fun i => if h : i < n then V (e.symm ⟨i, h⟩) else ∅
  have hV'c : ∀ i, IsClopen (V' i) := by
    intro i; by_cases h : i < n
    · simp only [V', dif_pos h]; exact hVc _
    · simp only [V', dif_neg h]; exact isClopen_empty
  have hV'sep : ∀ i, ∀ c ∈ C, ∀ v ∈ V' i, c • v ∉ V' i := by
    intro i; by_cases h : i < n
    · simp only [V', dif_pos h]; exact hVsep _
    · simp only [V', dif_neg h]; intro c _ v hv; exact absurd hv (Set.notMem_empty v)
  have hV'n : ∀ i, (V' i).Nonempty → i < n := by
    intro i hi; by_contra h; simp only [V', dif_neg h] at hi; exact Set.not_nonempty_empty hi
  have hcov : ∀ t ∈ T, ∃ i, t ∈ V' i := by
    intro t ht
    have := hs ht
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, hty⟩ := this
    refine ⟨(e ⟨y, hy⟩ : ℕ), ?_⟩
    show t ∈ V' _
    simp only [V']
    rw [dif_pos (e ⟨y, hy⟩).2]
    simpa using hty
  let L : Subgroup F := K ⊓ W
  have hLK : ∀ l ∈ L, l ∈ K := fun l hl => (Subgroup.mem_inf.mp hl).1
  have hLW : ∀ l ∈ L, l ∈ W := fun l hl => (Subgroup.mem_inf.mp hl).2
  have hLc : IsCompact (L : Set F) := by
    have : (L : Set F) = (K : Set F) ∩ W := rfl
    rw [this]
    exact (hK.inter (W.isClosed_of_isOpen hW)).isCompact
  let KV : ℕ → Set X := fun i => ⋃ k : K, (fun x => (k : F)⁻¹ • x) ⁻¹' V' i
  have hKVo : ∀ i, IsOpen (KV i) := fun i =>
    isOpen_iUnion fun k => (hV'c i).isOpen.preimage (continuous_const_smul _)
  have mem_integralGLAbove_iff_component : ∀ i x, x ∈ KV i ↔ ∃ k ∈ K, k⁻¹ • x ∈ V' i := by
    intro i x
    simp only [KV, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩
  let U : ℕ → Set X := fun i => (fun q : F × X => q.1 • q.2) '' ((L : Set F) ×ˢ (V' i ∩ T))
  have hUc : ∀ i, IsClosed (U i) := fun i =>
    ((hLc.prod ((hV'c i).isClosed.inter hT).isCompact).image continuous_smul).isClosed
  have mem_U : ∀ i x, x ∈ U i ↔ ∃ l ∈ L, ∃ v ∈ V' i, v ∈ T ∧ l • v = x := by
    intro i x
    constructor
    · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
      exact ⟨q.1, hq1, q.2, hq2, hq3, rfl⟩
    · rintro ⟨l, hl, v, hv, hvT, rfl⟩
      exact ⟨(l, v), ⟨hl, hv, hvT⟩, rfl⟩
  let piece : ℕ → Set X := fun i => U i ∩ (⋃ j ∈ Finset.range i, KV j)ᶜ
  have mem_piece : ∀ i x, x ∈ piece i ↔ x ∈ U i ∧ ∀ j < i, x ∉ KV j := by
    intro i x
    simp only [piece, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
      not_exists]
  refine ⟨⋃ i ∈ Finset.range n, piece i, ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_biUnion_finset fun i _ =>
      (hUc i).inter (isOpen_biUnion fun j _ => hKVo j).isClosed_compl
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, _, hx⟩ := hx
    obtain ⟨l, hl, v, _, hvT, rfl⟩ := (mem_U i x).mp ((mem_piece i x).mp hx).1
    exact hKT l (hLK l hl) v hvT
  · intro l hl x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨i, hi, ?_⟩
    rw [mem_piece] at hx ⊢
    obtain ⟨hxU, hxK⟩ := hx
    obtain ⟨l', hl', v, hv, hvT, rfl⟩ := (mem_U i _).mp hxU
    refine ⟨(mem_U i _).mpr ⟨l * l', L.mul_mem hl hl', v, hv, hvT, (smul_smul l l' v).symm⟩, ?_⟩
    intro j hj hj'
    apply hxK j hj
    obtain ⟨k, hk, hkv⟩ := (mem_integralGLAbove_iff_component j _).mp hj'
    refine (mem_integralGLAbove_iff_component j _).mpr ⟨l⁻¹ * k, K.mul_mem (K.inv_mem (hLK l hl)) hk, ?_⟩
    rw [mul_inv_rev, inv_inv, ← smul_smul]
    exact hkv
  · intro t ht
    have hex : ∃ i, ∃ k ∈ K, ∃ v ∈ V' i, v ∈ T ∧ t = k • v := by
      obtain ⟨i, hi⟩ := hcov t ht
      exact ⟨i, 1, K.one_mem, t, hi, ht, (one_smul F t).symm⟩
    obtain ⟨k, hk, v, hv, hvT, rfl⟩ := Nat.find_spec hex
    refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
    rw [inv_smul_smul]
    simp only [Set.mem_iUnion]
    refine ⟨Nat.find hex, Finset.mem_range.mpr (hV'n _ ⟨v, hv⟩), ?_⟩
    rw [mem_piece]
    refine ⟨(mem_U _ _).mpr ⟨1, L.one_mem, v, hv, hvT, one_smul F v⟩, ?_⟩
    intro j hj hvj
    obtain ⟨k', hk', hk'v⟩ := (mem_integralGLAbove_iff_component j v).mp hvj
    apply Nat.find_min hex hj
    refine ⟨k * k', K.mul_mem hk hk', k'⁻¹ • v, hk'v, hKT _ (K.inv_mem hk') v hvT, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]
  · intro k hk t ht hkt
    simp only [Set.mem_iUnion] at ht hkt
    obtain ⟨i, _, ht⟩ := ht
    obtain ⟨j, _, hkt⟩ := hkt
    rw [mem_piece] at ht hkt
    obtain ⟨l, hl, v, hv, _, rfl⟩ := (mem_U i _).mp ht.1
    obtain ⟨l', hl', v', hv', _, hl'v'⟩ := (mem_U j _).mp hkt.1
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      apply hkt.2 i hij
      refine (mem_integralGLAbove_iff_component i _).mpr ⟨k * l, K.mul_mem hk (hLK l hl), ?_⟩
      rw [smul_smul k l v, inv_smul_smul]
      exact hv
    · by_contra hkW
      have hc : l'⁻¹ * k * l ∈ C := by
        refine ⟨K.mul_mem (K.mul_mem (K.inv_mem (hLK l' hl')) hk) (hLK l hl), ?_⟩
        intro hW'
        apply hkW
        have : k = l' * (l'⁻¹ * k * l) * l⁻¹ := by group
        rw [this]
        exact W.mul_mem (W.mul_mem (hLW l' hl') hW') (W.inv_mem (hLW l hl))
      apply hV'sep i _ hc v hv
      have : (l'⁻¹ * k * l) • v = v' := by
        rw [mul_smul, mul_smul, ← hl'v', inv_smul_smul]
      rw [this]; exact hv'
    · exfalso
      apply ht.2 j hji
      refine (mem_integralGLAbove_iff_component j _).mpr ⟨k⁻¹ * l', K.mul_mem (K.inv_mem hk) (hLK l' hl'), ?_⟩
      have : (k⁻¹ * l')⁻¹ • (l • v) = v' := by
        rw [mul_inv_rev, inv_inv, mul_smul, ← hl'v', inv_smul_smul]
      rw [this]; exact hv'

end

theorem existsEquivariantMapOfFree_holds : existsEquivariantMapOfFree := by
  intro F _ _ _ _ _ _ X _ _ _ _ _ _ hfree
  classical
  let Good : Subgroup F × Set X → Prop := fun q =>
    IsClosed (q.1 : Set F) ∧ IsClosed q.2 ∧ (∀ k ∈ q.1, ∀ t ∈ q.2, k • t ∈ q.2) ∧
      (∀ x : X, ∃ g : F, g • x ∈ q.2) ∧ (∀ g : F, ∀ t ∈ q.2, g • t ∈ q.2 → g ∈ q.1)
  let S : Set (Subgroup F × Set X)ᵒᵈ := {q | Good (OrderDual.ofDual q)}
  obtain ⟨m, hm⟩ := zorn_le₀ S (by
    intro c hcS hc
    let Kinf : Subgroup F := ⨅ z ∈ c, (OrderDual.ofDual z).1
    let Tinf : Set X := ⋂ z ∈ c, (OrderDual.ofDual z).2
    have memK : ∀ g, g ∈ Kinf ↔ ∀ z ∈ c, g ∈ (OrderDual.ofDual z).1 := by
      intro g; simp only [Kinf, Subgroup.mem_iInf]
    have memT : ∀ x, x ∈ Tinf ↔ ∀ z ∈ c, x ∈ (OrderDual.ofDual z).2 := by
      intro x; simp only [Tinf, Set.mem_iInter]
    refine ⟨OrderDual.toDual (Kinf, Tinf), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have : (Kinf : Set F) = ⋂ z ∈ c, ((OrderDual.ofDual z).1 : Set F) := by
        ext g; simp only [SetLike.mem_coe, memK, Set.mem_iInter]
      show IsClosed (Kinf : Set F)
      rw [this]
      exact isClosed_biInter fun z hz => (hcS hz).1
    · exact isClosed_biInter fun z hz => (hcS hz).2.1
    · intro k hk t ht
      have hk' : k ∈ Kinf := hk
      have ht' : t ∈ Tinf := ht
      show k • t ∈ Tinf
      rw [memT] at ht' ⊢
      exact fun z hz => (hcS hz).2.2.1 k ((memK k).mp hk' z hz) t (ht' z hz)
    · intro x
      show ∃ g : F, g • x ∈ Tinf
      rcases Set.eq_empty_or_nonempty c with hce | hcne
      · exact ⟨1, (memT _).mpr fun z hz => by rw [hce] at hz; exact absurd hz (Set.notMem_empty z)⟩
      · have : Nonempty c := hcne.to_subtype
        let t : c → Set F := fun z => {g : F | g • x ∈ (OrderDual.ofDual (z : (Subgroup F × Set X)ᵒᵈ)).2}
        have htc : ∀ z, IsClosed (t z) := fun z =>
          (hcS z.2).2.1.preimage (continuous_id.smul continuous_const)
        have htd : Directed (· ⊇ ·) t := by
          intro z1 z2
          rcases hc.total z1.2 z2.2 with h | h
          · refine ⟨z2, ?_, le_rfl⟩
            intro g hg; exact (OrderDual.ofDual_le_ofDual.mpr h).2 hg
          · refine ⟨z1, le_rfl, ?_⟩
            intro g hg; exact (OrderDual.ofDual_le_ofDual.mpr h).2 hg
        obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd
          (fun z => (hcS z.2).2.2.2.1 x) (fun z => (htc z).isCompact) htc
        refine ⟨g, (memT _).mpr fun z hz => ?_⟩
        exact Set.mem_iInter.mp hg ⟨z, hz⟩
    · intro g t ht hgt
      have ht : t ∈ Tinf := ht
      have hgt : g • t ∈ Tinf := hgt
      show g ∈ Kinf
      rw [memT] at ht hgt
      exact (memK g).mpr fun z hz => (hcS hz).2.2.2.2 g t (ht z hz) (hgt z hz)
    · intro z hz
      show OrderDual.ofDual (OrderDual.toDual (Kinf, Tinf)) ≤ OrderDual.ofDual z
      refine ⟨fun g hg => (memK g).mp hg z hz, fun x hx => (memT x).mp hx z hz⟩)
  obtain ⟨hmS, hmax⟩ := hm
  set K := (OrderDual.ofDual m).1 with hKdef
  set T := (OrderDual.ofDual m).2 with hTdef
  obtain ⟨hKc, hTc, hKT, hcov, hsepK⟩ := hmS
  have hK1 : ∀ k ∈ K, k = 1 := by
    intro k0 hk0
    by_contra hne
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := k0)) (by simpa [eq_comm] using hne)
    let W : Subgroup F := H.toSubgroup
    have hWo : IsOpen (W : Set F) := H.isOpen'
    have hk0W : k0 ∉ W := fun h => hH h rfl
    obtain ⟨T', hT'c, hT'T, hT'L, hT'cov, hT'sep⟩ :=
      exists_closed_transversal_inf_open hfree K W hKc hWo T hTc hKT
    have hgood : OrderDual.toDual (K ⊓ W, T') ∈ S := by
      refine ⟨?_, hT'c, hT'L, ?_, ?_⟩
      · show IsClosed (((K ⊓ W : Subgroup F)) : Set F)
        exact hKc.inter (W.isClosed_of_isOpen hWo)
      · intro x
        obtain ⟨g, hg⟩ := hcov x
        obtain ⟨k, hk, hkt⟩ := hT'cov _ hg
        exact ⟨k * g, by rw [← smul_smul]; exact hkt⟩
      · intro g t ht hgt
        have hgK : g ∈ K := hsepK g t (hT'T ht) (hT'T hgt)
        exact Subgroup.mem_inf.mpr ⟨hgK, hT'sep g hgK t ht hgt⟩
    have hle : m ≤ OrderDual.toDual (K ⊓ W, T') := by
      show (K ⊓ W, T') ≤ OrderDual.ofDual m
      exact ⟨inf_le_left, hT'T⟩
    have := hmax hgood hle
    have h2 : OrderDual.ofDual m ≤ (K ⊓ W, T') := this
    exact hk0W (Subgroup.mem_inf.mp (h2.1 hk0)).2
  choose σ hσ using hcov
  have uniq : ∀ g x, g • x ∈ T → g = σ x := by
    intro g x hg
    have h := hsepK (g * (σ x)⁻¹) (σ x • x) (hσ x) (by rw [smul_smul, inv_mul_cancel_right]; exact hg)
    have := hK1 _ h
    rw [mul_inv_eq_one] at this
    exact this
  refine ⟨fun x => (σ x)⁻¹, ?_, ?_⟩
  · rw [continuous_iff_isClosed]
    intro D hD
    have : (fun x => (σ x)⁻¹) ⁻¹' D = (fun q : F × X => q.1 • q.2) '' (D ×ˢ T) := by
      ext x
      constructor
      · intro hx
        exact ⟨((σ x)⁻¹, σ x • x), ⟨hx, hσ x⟩, by simp [smul_smul]⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have : q.1⁻¹ = σ (q.1 • q.2) := uniq _ _ (by rw [inv_smul_smul]; exact hq2)
        show (σ (q.1 • q.2))⁻¹ ∈ D
        rw [← this, inv_inv]; exact hq1
    rw [this]
    exact ((hD.isCompact.prod hTc.isCompact).image continuous_smul).isClosed
  · intro g x
    have : σ (g • x) = σ x * g⁻¹ := (uniq _ _ (by rw [smul_smul, inv_mul_cancel_right]; exact hσ x)).symm
    simp only [this, mul_inv_rev, inv_inv]

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
