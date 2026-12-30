import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Barycentres

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanBarycentricSubdivision
open Classical ArtinGalois.TFan Set Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cOne_nil {x : E} (h : x ∈ coneOf ([] : List E)) : x = 0 := by
  obtain ⟨w, _, rfl⟩ := h; simp

theorem oOne_nil {x : E} (h : x ∈ openConeOf ([] : List E)) : x = 0 := by
  obtain ⟨w, _, rfl⟩ := h; simp

theorem zero_oOne : (0 : E) ∈ openConeOf ([] : List E) := ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem oOne_cons {b : E} {g : List E} {x : E} :
    x ∈ openConeOf (b :: g) ↔ ∃ a : ℝ, 0 < a ∧ ∃ y ∈ openConeOf g, x = a • b + y := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w 0, hw 0, _, ⟨fun i => w i.succ, fun i => hw _, rfl⟩, Fin.sum_univ_succ _⟩
  · rintro ⟨a, ha, y, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨Fin.cons a w, Fin.cases ha hw, ?_⟩
    simp [Fin.sum_univ_succ]

theorem cOne_cons {b : E} {g : List E} {x : E} (h : x ∈ coneOf (b :: g)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ y ∈ coneOf g, x = a • b + y := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w 0, hw 0, _, ⟨fun i => w i.succ, fun i => hw _, rfl⟩, Fin.sum_univ_succ _⟩

theorem oOne_sub {g : List E} {x : E} (h : x ∈ openConeOf g) : x ∈ coneOf g := by
  obtain ⟨w, hw, rfl⟩ := h; exact ⟨w, fun i => (hw i).le, rfl⟩

def IsDecreasingChain (P : Set (Finset E)) (l : List (Finset E)) : Prop :=
  (∀ F ∈ l, F ∈ P) ∧ l.Pairwise fun A B => B ⊂ A

theorem isDecreasingChain_of_cons {P : Set (Finset E)} {F : Finset E} {l : List (Finset E)} (h : IsDecreasingChain P (F :: l)) : IsDecreasingChain P l :=
  ⟨fun G hG => h.1 G (List.mem_cons_of_mem _ hG), (List.pairwise_cons.1 h.2).2⟩

variable {Ω : Set E} {P : Set (Finset E)}

theorem add_mem_cone (hΩ : OpenCone Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : x + y ∈ Ω := by
  have := hΩ.2.2.2.2.1 _ (hΩ.2.1 hx hy (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    2 (by norm_num)
  simpa [smul_add, smul_smul] using this

theorem mem_openCone_of_mem_positiveCone (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) {F : Finset E} (hF : F ∈ P) {x : E} (hx : x ∈ PositiveCone₂ F) :
    x ∈ Ω := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact Finset.sum_induction_nonempty _ (· ∈ Ω) (fun a b ha hb => add_mem_cone hΩ ha hb) (hP.sub F hF).1
    fun v hv => hΩ.2.2.2.2.1 v ((hP.sub F hF).2.1 hv) _ (hw v hv)

theorem ne_zero_of_mem_positiveCone (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) {F : Finset E} (hF : F ∈ P) {x : E} (hx : x ∈ PositiveCone₂ F) :
    x ≠ 0 := fun h => hΩ.2.2.2.1 (h ▸ mem_openCone_of_mem_positiveCone hΩ hP hF hx)

theorem mem_closedCone_of_mem_coneOf_map (hP : IsPolyhedralFan Ω P) {F : Finset E} : ∀ {l : List (Finset E)}, (∀ G ∈ l, G ∈ P ∧ G ⊆ F) →
    ∀ {x : E}, x ∈ coneOf (l.map bc) → x ∈ ClosedCone F
  | [], _, x, hx => by rw [cOne_nil hx]; exact zero_mem_closedCone F
  | G :: l, hl, x, hx => by
    obtain ⟨a, ha, y, hy, rfl⟩ := cOne_cons hx
    have hG := hl G List.mem_cons_self
    exact add_mem_closedCone (smul_mem_closedCone ha (closedCone_mono hG.2 (mem_Cn_of_mem_PC (barycentre_mem_PC (hP.sub G hG.1).1))))
      (mem_closedCone_of_mem_coneOf_map hP (fun G' hG' => hl G' (List.mem_cons_of_mem _ hG')) hy)

theorem mem_closedCone_of_mem_coneOf_chain (hP : IsPolyhedralFan Ω P) {F : Finset E} {l : List (Finset E)} (hl : IsDecreasingChain P (F :: l)) {x : E}
    (hx : x ∈ coneOf ((F :: l).map bc)) : x ∈ ClosedCone F := by
  refine mem_closedCone_of_mem_coneOf_map hP (fun G hG => ⟨hl.1 G hG, ?_⟩) hx
  rcases List.mem_cons.1 hG with rfl | hG
  · exact subset_rfl
  · exact ((List.pairwise_cons.1 hl.2).1 G hG).subset

theorem mem_positiveCone_of_mem_openConeOf_chain (hP : IsPolyhedralFan Ω P) {F : Finset E} {l : List (Finset E)} (hl : IsDecreasingChain P (F :: l)) {x : E}
    (hx : x ∈ openConeOf ((F :: l).map bc)) : x ∈ PositiveCone₂ F := by
  obtain ⟨a, ha, y, hy, rfl⟩ := oOne_cons.1 hx
  refine add_mem_positiveCone_of_mem_closedCone (smul_mem_positiveCone ha (barycentre_mem_PC (hP.sub F (hl.1 F List.mem_cons_self)).1)) ?_
  exact mem_closedCone_of_mem_coneOf_map hP (fun G hG => ⟨hl.1 G (List.mem_cons_of_mem _ hG),
    ((List.pairwise_cons.1 hl.2).1 G hG).subset⟩) (oOne_sub hy)

variable [FiniteDimensional ℝ E]

theorem exists_mem_positiveCone (hP : IsPolyhedralFan Ω P) {x : E} (hx : x ∈ Ω) : ∃ F ∈ P, x ∈ PositiveCone₂ F := by
  obtain ⟨F, ⟨hF, t, ht, hi⟩, -⟩ := hP.cover x hx
  have := smul_mem_positiveCone (inv_pos.2 ht) (mem_PC_of_mem_intrinsicInterior (hP.sub F hF).1 hi)
  rw [inv_smul_smul₀ ht.ne'] at this
  exact ⟨F, hF, this⟩

theorem eq_of_mem_positiveCone (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) {F G : Finset E} (hF : F ∈ P) (hG : G ∈ P) {x : E}
    (hx : x ∈ PositiveCone₂ F) (hx' : x ∈ PositiveCone₂ G) : F = G :=
  (hP.cover x (mem_openCone_of_mem_positiveCone hΩ hP hF hx)).unique
    ⟨hF, exists_smul_mem_intrinsicInterior_of_mem_PC (hP.sub F hF).2.2 (hP.sub F hF).1 hx⟩ ⟨hG, exists_smul_mem_intrinsicInterior_of_mem_PC (hP.sub G hG).2.2 (hP.sub G hG).1 hx'⟩

theorem barycentre_injective_on_fan (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) {F G : Finset E} (hF : F ∈ P) (hG : G ∈ P) (h : bc F = bc G) :
    F = G :=
  eq_of_mem_positiveCone hΩ hP hF hG (barycentre_mem_PC (hP.sub F hF).1) (h ▸ barycentre_mem_PC (hP.sub G hG).1)

theorem down (hP : IsPolyhedralFan Ω P) : ∀ {F : Finset E}, F ∈ P → ∀ {x : E}, x ∈ ClosedCone F → x ≠ 0 →
    ∃ F' ∈ P, F' ⊆ F ∧ x ∈ PositiveCone₂ F' := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hF x hx h0
    by_cases hp : x ∈ PositiveCone₂ F
    · exact ⟨F, hF, subset_rfl, hp⟩
    obtain ⟨ℓ, hℓ, hℓb, hℓx⟩ := sep (hP.sub F hF).1 hx hp
    obtain ⟨w, hw, he⟩ := hx
    have hz : ∀ v ∈ F, w v * ℓ v = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hw v hv) (hℓ v hv)).1
      simpa [he] using hℓx
    have hex : ∃ v ∈ F, ℓ v = 0 := by
      by_contra hne
      push Not at hne
      refine h0 (he.trans (Finset.sum_eq_zero fun v hv => ?_))
      rw [(mul_eq_zero.1 (hz v hv)).resolve_right (hne v hv), zero_smul]
    have hG := hP.faces F hF ℓ 0 hℓ hex
    have hlt : F.filter (fun v => ℓ v = 0) ⊂ F := by
      refine Finset.filter_ssubset.2 ?_
      by_contra hne
      push Not at hne
      refine hℓb.ne' ?_
      rw [bc, map_sum]
      exact Finset.sum_eq_zero fun v hv => by rw [map_smul, hne v hv, smul_zero]
    have hxG : x ∈ ClosedCone (F.filter fun v => ℓ v = 0) := by
      refine ⟨w, fun v hv => hw v (Finset.mem_filter.1 hv).1, he.trans ?_⟩
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with hv0
      · rfl
      · rw [(mul_eq_zero.1 (hz v hv)).resolve_right hv0, zero_smul]
    obtain ⟨F', hF', hs, hp'⟩ := ih _ hlt hG hxG h0
    exact ⟨F', hF', hs.trans hlt.subset, hp'⟩

theorem chain_bd (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) {F : Finset E} {l : List (Finset E)} (hl : IsDecreasingChain P (F :: l))
    {y : E} (hy : y ∈ openConeOf (l.map bc)) :
    y ∈ ClosedCone F ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ z ∈ ClosedCone F, 0 ≤ ℓ z) ∧ 0 < ℓ (bc F) ∧ ℓ y = 0 := by
  have hF := hl.1 F List.mem_cons_self
  have hn := (hP.sub F hF).1
  rcases l with - | ⟨G, l⟩
  · obtain rfl := oOne_nil hy
    obtain ⟨φ, hφ⟩ := exists_phi (hP.sub F hF).2.2 hn
    refine ⟨zero_mem_closedCone F, φ, ?_, pos_of_mem_positiveCone hφ hn (barycentre_mem_PC hn), map_zero φ⟩
    rintro z ⟨w, hw, rfl⟩
    rw [phi_sum hφ]; exact Finset.sum_nonneg hw
  · have hs : G ⊂ F := (List.pairwise_cons.1 hl.2).1 G List.mem_cons_self
    have hG := hl.1 G (by simp)
    have hyG := mem_positiveCone_of_mem_openConeOf_chain hP (isDecreasingChain_of_cons hl) hy
    have hyF := closedCone_mono hs.subset (mem_Cn_of_mem_PC hyG)
    obtain ⟨ℓ, hℓ, hb, h0⟩ := sep hn hyF fun hp => hs.ne (eq_of_mem_positiveCone hΩ hP hG hF hyG hp)
    refine ⟨hyF, ℓ.toLinearMap, ?_, hb, h0⟩
    rintro z ⟨w, hw, rfl⟩
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv) (hℓ v hv)

theorem chain_exists (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) : ∀ (F : Finset E), F ∈ P → ∀ x ∈ PositiveCone₂ F,
    ∃ l, IsDecreasingChain P (F :: l) ∧ x ∈ openConeOf ((F :: l).map bc) := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hF x hx
    obtain ⟨a, y, ha, hy, hy', rfl⟩ := maximal (hP.sub F hF).2.2 (hP.sub F hF).1 hx
    by_cases h0 : y = 0
    · subst h0
      refine ⟨[], ⟨by simpa using hF, List.pairwise_singleton _ _⟩, oOne_cons.2 ⟨a, ha, 0, zero_oOne, rfl⟩⟩
    obtain ⟨G, hG, hs, hyG⟩ := down hP hF hy h0
    have hlt : G ⊂ F := Finset.ssubset_iff_subset_ne.2 ⟨hs, fun h => hy' (h ▸ hyG)⟩
    obtain ⟨l, hl, hyl⟩ := ih G hlt hG y hyG
    refine ⟨G :: l, ⟨?_, List.pairwise_cons.2 ⟨?_, hl.2⟩⟩, oOne_cons.2 ⟨a, ha, y, hyl, rfl⟩⟩
    · intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact hF
      · exact hl.1 K hK
    · intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · exact hlt
      · exact ((List.pairwise_cons.1 hl.2).1 K hK).trans hlt

theorem chain_unique (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) : ∀ {l l' : List (Finset E)}, IsDecreasingChain P l → IsDecreasingChain P l' →
    ∀ {x : E}, x ∈ openConeOf (l.map bc) → x ∈ openConeOf (l'.map bc) → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], G :: l', _, hl', x, hx, hx' =>
    absurd (oOne_nil hx) (ne_zero_of_mem_positiveCone hΩ hP (hl'.1 G List.mem_cons_self) (mem_positiveCone_of_mem_openConeOf_chain hP hl' hx'))
  | F :: l, [], hl, _, x, hx, hx' =>
    absurd (oOne_nil hx') (ne_zero_of_mem_positiveCone hΩ hP (hl.1 F List.mem_cons_self) (mem_positiveCone_of_mem_openConeOf_chain hP hl hx))
  | F :: l, G :: l', hl, hl', x, hx, hx' => by
    have hFG := eq_of_mem_positiveCone hΩ hP (hl.1 F List.mem_cons_self) (hl'.1 G List.mem_cons_self)
      (mem_positiveCone_of_mem_openConeOf_chain hP hl hx) (mem_positiveCone_of_mem_openConeOf_chain hP hl' hx')
    subst hFG
    obtain ⟨a, ha, y, hy, rfl⟩ := oOne_cons.1 hx
    obtain ⟨a', ha', y', hy', he⟩ := oOne_cons.1 hx'
    obtain ⟨hc, ℓ, hℓ, hb, h0⟩ := chain_bd hΩ hP hl hy
    obtain ⟨hc', ℓ', hℓ', hb', h0'⟩ := chain_bd hΩ hP hl' hy'
    have e1 := congrArg ℓ he
    have e2 := congrArg ℓ' he
    simp only [map_add, map_smul, smul_eq_mul, h0, h0'] at e1 e2
    have hle : a' ≤ a := by nlinarith [hℓ y' hc']
    have hge : a ≤ a' := by nlinarith [hℓ' y hc]
    obtain rfl : a = a' := le_antisymm hge hle
    obtain rfl : y = y' := add_left_cancel he
    rw [chain_unique hΩ hP (isDecreasingChain_of_cons hl) (isDecreasingChain_of_cons hl') hy hy']

theorem linearIndependent_barycentres (hΩ : OpenCone Ω) (hP : IsPolyhedralFan Ω P) : ∀ {l : List (Finset E)}, IsDecreasingChain P l →
    LinearIndependent ℝ (l.map bc).get
  | [], _ => by
    change LinearIndependent ℝ ([] : List E).get
    haveI : IsEmpty (Fin ([] : List E).length) := ⟨fun i => i.elim0⟩
    exact linearIndependent_empty_type
  | F :: l, hl => by
    rw [List.map_cons, show (bc F :: l.map bc).get = Fin.cons (bc F) (l.map bc).get from
      funext (Fin.cases rfl fun _ => rfl)]
    refine linearIndependent_finCons.2 ⟨linearIndependent_barycentres hΩ hP (isDecreasingChain_of_cons hl), fun hm => ?_⟩
    have hF := hl.1 F List.mem_cons_self
    rcases l with - | ⟨G, l⟩
    · rw [Submodule.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact i.elim0)] at hm
      exact ne_zero_of_mem_positiveCone hΩ hP hF (barycentre_mem_PC (hP.sub F hF).1) hm
    have hs : G ⊂ F := (List.pairwise_cons.1 hl.2).1 G List.mem_cons_self
    have hG := hl.1 G (by simp)
    obtain ⟨ℓ, hℓ, hb, h0⟩ := sep (hP.sub F hF).1 (closedCone_mono hs.subset (mem_Cn_of_mem_PC (barycentre_mem_PC (hP.sub G hG).1)))
      fun hp => hs.ne (eq_of_mem_positiveCone hΩ hP hG hF (barycentre_mem_PC (hP.sub G hG).1) hp)
    have hG0 : ∀ v ∈ G, ℓ v = 0 := by
      have hc : (0:ℝ) < (G.card : ℝ)⁻¹ := by have := (hP.sub G hG).1.card_pos; positivity
      rw [bc, map_sum] at h0
      intro v hv
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => ?_).1 h0 v hv
      · rw [map_smul, smul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hc.ne'
      · rw [map_smul, smul_eq_mul]; exact mul_nonneg hc.le (hℓ v (hs.subset hv))
    refine hb.ne' ((Submodule.span_le (p := ℓ.toLinearMap.ker)).2 ?_ hm)
    rintro _ ⟨i, rfl⟩
    obtain ⟨K, hK, he⟩ := List.mem_map.1 (List.get_mem ((G :: l).map bc) i)
    have hKG : K ⊆ G := by
      rcases List.mem_cons.1 hK with rfl | hK
      · exact subset_rfl
      · exact ((List.pairwise_cons.1 (isDecreasingChain_of_cons hl).2).1 K hK).subset
    rw [← he, SetLike.mem_coe, LinearMap.mem_ker, bc, map_sum]
    exact Finset.sum_eq_zero fun v hv => by simp [hG0 v (hKG hv)]

end ArtinGaloisProofs.FanBarycentricSubdivision
end
