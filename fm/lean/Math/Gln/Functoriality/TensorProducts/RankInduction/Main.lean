import Gln.Functoriality.TensorProducts.RankInduction.Dichotomy
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.T
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} {L : LF C}
def Val (S : BlockSystem L) (s₀ : ℂ) (A B : List S.β) (q : ℕ → PP C) (d : ℕ) : Prop :=
  S.IsLanglandsOrdered A ∧ S.IsLanglandsOrdered B ∧ sz S A ≤ sz S B + d + 1 ∧ sz S B + d ≤ sz S A + 1 ∧ ∀ j, ∀ p ∈ blockLayers S A, (s₀ + p.2 + (q j).2).im ≠ 0
theorem ok_of_ok_cons (S : BlockSystem L) {X : S.β} {A : List S.β} (h : S.IsLanglandsOrdered (X :: A)) : S.IsLanglandsOrdered A :=
  ⟨(List.pairwise_cons.1 h.1).2, fun Y hY => h.2 Y (List.mem_cons_of_mem _ hY)⟩
theorem ok_dl_of_ok (S : BlockSystem L) {A : List S.β} (h : S.IsLanglandsOrdered A) : S.IsLanglandsOrdered (dl S A) := by
  refine ⟨?_, fun Y hY => ?_⟩
  · unfold dl; rw [List.pairwise_map, List.pairwise_reverse]
    exact h.1.imp fun {X Y} hXY => by rw [S.centre_dual_eq_neg, S.centre_dual_eq_neg]; linarith
  · obtain ⟨Y₀, h0, rfl⟩ := exists_of_mem_dualList S hY; rw [S.centre_dual_eq_neg, abs_neg]; exact h.2 Y₀ h0
theorem valid_dualList (S : BlockSystem L) {s₀ : ℂ} {A B : List S.β} {q : ℕ → PP C} {d : ℕ} (h : Val S s₀ A B q d) :
    Val S (1 - s₀) (dl S A) (dl S B) (fun j => L.du (q j)) d := by
  refine ⟨ok_dl_of_ok S h.1, ok_dl_of_ok S h.2.1, by rw [size_dualList, size_dualList]; exact h.2.2.1, by rw [size_dualList, size_dualList]; exact h.2.2.2.1, ?_⟩
  intro j x hx
  rw [layers_dl] at hx
  obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
  have := h.2.2.2.2 j x0 (List.mem_reverse.1 hx0)
  simp only [LF.du, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im] at this ⊢
  intro h'; apply this; linarith
theorem layers_cons (S : BlockSystem L) (X : S.β) (A : List S.β) : blockLayers S (X :: A) = S.lay X ++ blockLayers S A := by simp [blockLayers]
theorem mem_layers_cons (S : BlockSystem L) {X : S.β} {A : List S.β} {p : PP C} (h : p ∈ blockLayers S A) : p ∈ blockLayers S (X :: A) := by
  rw [layers_cons]; exact List.mem_append_right _ h
theorem total_cons_left (S : BlockSystem L) {s : ℂ} {X : S.β} {A B : List S.β} (h : ∀ Y ∈ B, S.po X Y s = 0) : S.tot (X :: A) B s = S.tot A B s := by
  simp only [BlockSystem.tot, List.map_cons, List.sum_cons]
  rw [List.sum_eq_zero (by simpa using h), zero_add]
theorem total_cons_right (S : BlockSystem L) {s : ℂ} {Y : S.β} {A B : List S.β} (h : ∀ X ∈ A, S.po X Y s = 0) : S.tot A (Y :: B) s = S.tot A B s := by
  simp only [BlockSystem.tot, List.map_cons, List.sum_cons]
  rw [List.sum_map_add, List.sum_eq_zero (by simpa using h), zero_add]
theorem lay_eq_singleton_or_pair (S : BlockSystem L) (X : S.β) : (∃ x, S.lay X = [x]) ∨ ∃ x1 x2, S.lay X = [x1, x2] := by
  rcases S.len X with h | h
  · match e : S.lay X, h with
    | [x], _ => exact Or.inl ⟨x, rfl⟩
  · match e : S.lay X, h with
    | [x1, x2], _ => exact Or.inr ⟨x1, x2, rfl⟩
theorem claim_cons_left (S : BlockSystem L) (hP : PairFamilyClosureProperties) (hPe : Peel) {b : Bool} {s₀ : ℂ} {X : S.β} {A B : List S.β} {q : ℕ → PP C} {d : ℕ}
    (hf : ∀ Y ∈ B, S.po X Y s₀ = 0) (hle : sz S (X :: A) ≤ sz S B + d + 1) (h : Clm S b s₀ A B q d) : Clm S b s₀ (X :: A) B q d := by
  obtain ⟨n, m, W, w, Φ, hW, hw, hG⟩ := h
  have hn := cl_len hW
  have hm := cl_len hw
  have tp := tower_godementPadding (q := q) hw.1 Φ d
  rw [← total_cons_left S (A := A) hf] at hG
  rw [sz_cons] at hle
  change n = sz S A at hn
  change m = sz S B at hm
  rcases lay_eq_singleton_or_pair S X with ⟨x, hx⟩ | ⟨x1, x2, hx⟩
  · rw [hx] at hle
    obtain ⟨W', hW', hG'⟩ := exists_pairHasPoleOrder_succ_left L hP hPe hW tp (by simp at hle; omega) hG x
    exact ⟨n + 1, m, W', w, Φ, by rw [layers_cons, hx]; exact hW', hw, hG'⟩
  · rw [hx] at hle
    obtain ⟨W1, hW1, hG1⟩ := exists_pairHasPoleOrder_succ_left L hP hPe hW tp (by simp at hle; omega) hG x2
    obtain ⟨W2, hW2, hG2⟩ := exists_pairHasPoleOrder_succ_left L hP hPe hW1 tp (by simp at hle; omega) hG1 x1
    exact ⟨n + 1 + 1, m, W2, w, Φ, by rw [layers_cons, hx]; exact hW2, hw, hG2⟩
theorem claim_cons_right (S : BlockSystem L) (hP : PairFamilyClosureProperties) (hPe : Peel) {b : Bool} {s₀ : ℂ} {Y : S.β} {A B : List S.β} {q : ℕ → PP C}
    (hf : ∀ X ∈ A, S.po X Y s₀ = 0) (hle : sz S (Y :: B) ≤ sz S A + 1) (h : Clm S b s₀ A B q 0) : Clm S b s₀ A (Y :: B) q 0 := by
  obtain ⟨n, m, W, w, Φ, hW, hw, hG⟩ := h
  have hn := cl_len hW
  have hm := cl_len hw
  rw [← total_cons_right S (B := B) hf] at hG
  rw [sz_cons] at hle
  change n = sz S A at hn
  change m = sz S B at hm
  change PairHasPoleOrder s₀ _ W w at hG
  rcases lay_eq_singleton_or_pair S Y with ⟨y, hy⟩ | ⟨y1, y2, hy⟩
  · rw [hy] at hle
    obtain ⟨w', hw', hG'⟩ := exists_pairHasPoleOrder_succ_right L hP hPe hW.1 hw (by simp at hle; omega) hG y
    exact ⟨n, m + 1, W, w', Φ, hW, by rw [layers_cons, hy]; exact hw', hG'⟩
  · rw [hy] at hle
    obtain ⟨w1, hw1, hG1⟩ := exists_pairHasPoleOrder_succ_right L hP hPe hW.1 hw (by simp at hle; omega) hG y2
    obtain ⟨w2, hw2, hG2⟩ := exists_pairHasPoleOrder_succ_right L hP hPe hW.1 hw1 (by simp at hle; omega) hG1 y1
    exact ⟨n, m + 1 + 1, W, w2, Φ, hW, by rw [layers_cons, hy]; exact hw2, hG2⟩
theorem topCase (S : BlockSystem L) (hP : PairFamilyClosureProperties) (hPe : Peel) {N : ℕ}
    (IH : ∀ b s₀ (A B : List S.β) q d, sz S A + sz S B + d < N → Val S s₀ A B q d → Clm S b s₀ A B q d)
    {b : Bool} {s₀ : ℂ} {A B : List S.β} {q : ℕ → PP C} {d : ℕ} (hN : sz S A + sz S B + d = N)
    (hV : Val S s₀ A B q d) (hTop : Top S s₀ A B d) : Clm S b s₀ A B q d := by
  obtain ⟨hA, hB, h1, h2, hq⟩ := hV
  rcases hTop with ⟨hd, hle⟩ | ⟨hsz, X, A', rfl, hf⟩ | ⟨hd0, hsz, Y, B', rfl, hf⟩ | ⟨hd0, hsz, ⟨rfl, rfl⟩ | ⟨⟨X, A', rfl, hfa⟩, ⟨Y, B', rfl, hfb⟩⟩⟩
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨n, m, W, w, Φ, hW, hw, hG⟩ := IH b s₀ A B q d' (by omega) ⟨hA, hB, by omega, by omega, hq⟩
    have hn := cl_len hW
    have hm := cl_len hw
    change n = sz S A at hn
    change m = sz S B at hm
    obtain ⟨Φ', hG'⟩ := exists_pairHasPoleOrder_padding_succ L hPe hW.1 hw.1 (by omega) hG
    exact ⟨n, m, W, w, Φ', hW, hw, hG'⟩
  · have lx := one_le_length_lay S X
    have lx2 : (S.lay X).length ≤ 2 := by rcases S.len X with h | h <;> omega
    rw [sz_cons] at hsz h1 h2 hN
    refine claim_cons_left S hP hPe hf (by rw [sz_cons]; omega) (IH b s₀ A' B q d (by omega)
      ⟨ok_of_ok_cons S hA, hB, by omega, by omega, fun j p hp => hq j p (mem_layers_cons S hp)⟩)
  · subst hd0
    have ly := one_le_length_lay S Y
    have ly2 : (S.lay Y).length ≤ 2 := by rcases S.len Y with h | h <;> omega
    rw [sz_cons] at hsz h1 h2 hN
    refine claim_cons_right S hP hPe hf (by rw [sz_cons]; omega) (IH b s₀ A B' q 0 (by omega) ⟨hA, ok_of_ok_cons S hB, by omega, by omega, hq⟩)
  · subst hd0
    exact ⟨0, 0, fun _ => 1, fun _ => 1, fun _ => 0, cl_nil L hP b, cl_nil L hP (!b), pairHasPoleOrder_rank_zero s₀⟩
  · subst hd0
    have lx := one_le_length_lay S X
    have lx2 : (S.lay X).length ≤ 2 := by rcases S.len X with h | h <;> omega
    have ly := one_le_length_lay S Y
    have ly2 : (S.lay Y).length ≤ 2 := by rcases S.len Y with h | h <;> omega
    have hA' := ok_of_ok_cons S hA
    have hB' := ok_of_ok_cons S hB
    rw [sz_cons, sz_cons] at hsz h1 h2 hN
    by_cases cx : (S.lay X).length = 1
    · exact claim_cons_left S hP hPe hfa (by rw [sz_cons, sz_cons]; omega) (IH b s₀ A' (Y :: B') q 0 (by rw [sz_cons]; omega)
        ⟨hA', hB, by rw [sz_cons]; omega, by rw [sz_cons]; omega, fun j p hp => hq j p (mem_layers_cons S hp)⟩)
    by_cases cy : (S.lay Y).length = 1
    · exact claim_cons_right S hP hPe hfb (by rw [sz_cons, sz_cons]; omega) (IH b s₀ (X :: A') B' q 0 (by rw [sz_cons]; omega)
        ⟨hA, hB', by rw [sz_cons]; omega, by rw [sz_cons]; omega, hq⟩)
    obtain ⟨n, m, W, w, Φ, hW, hw, hG⟩ := IH b s₀ A' B' q 0 (by omega) ⟨hA', hB', by omega, by omega,
      fun j p hp => hq j p (mem_layers_cons S hp)⟩
    have hn := cl_len hW
    have hm := cl_len hw
    change n = sz S A' at hn
    change m = sz S B' at hm
    change PairHasPoleOrder s₀ _ W w at hG
    have et : S.tot (X :: A') (Y :: B') s₀ = S.tot A' B' s₀ := by
      rw [total_cons_left S hfa, total_cons_right S fun X' hX' => hfb X' (List.mem_cons_of_mem _ hX')]
    rw [← et] at hG
    rcases lay_eq_singleton_or_pair S X with ⟨x, hx⟩ | ⟨x1, x2, hx⟩
    · rw [hx] at cx; simp at cx
    rcases lay_eq_singleton_or_pair S Y with ⟨y, hy⟩ | ⟨y1, y2, hy⟩
    · rw [hy] at cy; simp at cy
    rw [hx, hy] at hsz
    simp at hsz
    obtain ⟨W1, hW1, hG1⟩ := exists_pairHasPoleOrder_succ_left L hP hPe hW hw.1 (by omega) hG x2
    obtain ⟨w1, hw1, hG2⟩ := exists_pairHasPoleOrder_succ_right L hP hPe hW1.1 hw (by omega) hG1 y2
    obtain ⟨W2, hW2, hG3⟩ := exists_pairHasPoleOrder_succ_left L hP hPe hW1 hw1.1 (by omega) hG2 x1
    obtain ⟨w2, hw2, hG4⟩ := exists_pairHasPoleOrder_succ_right L hP hPe hW2.1 hw1 (by omega) hG3 y1
    exact ⟨n + 1 + 1, m + 1 + 1, W2, w2, Φ, by rw [layers_cons, hx]; exact hW2, by rw [layers_cons, hy]; exact hw2, hG4⟩
theorem main (S : BlockSystem L) (hT : TowerClosure₂) (hP : PairFamilyClosureProperties) (hPe : Peel) (hD : DualTowerPoleOrders) :
    ∀ N b s₀ (A B : List S.β) q d, sz S A + sz S B + d = N → Val S s₀ A B q d → Clm S b s₀ A B q d := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro b s₀ A B q d hN hV
    have IH : ∀ b s₀ (A B : List S.β) q d, sz S A + sz S B + d < N → Val S s₀ A B q d → Clm S b s₀ A B q d :=
      fun b s₀ A B q d h hV => ih _ h b s₀ A B q d rfl hV
    rcases top_or_top_dual S (s₀ := s₀) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 with h | h
    · exact topCase S hP hPe IH hN hV h
    · exact dualBack S hT hP hD hV.2.2.2.2 (topCase S hP hPe IH (by rw [size_dualList, size_dualList]; exact hN) (valid_dualList S hV) h)
end FontaineMazurTheory.Z.T
namespace FontaineMazurTheory.Z
theorem localTheoremImplication_holds : LocalTheoremImplication := by
  intro h1 hT hP hPe hD 𝕜 _ C L S A B m d q s₀ hA hB hlA hlB hq
  have hV : T.Val S s₀ A B q d := ⟨hA, hB, by simp only [T.sz, T.blockLayers]; omega, by simp only [T.sz, T.blockLayers]; omega, hq⟩
  obtain ⟨n, m', W, w, Φ, hW, hw, hG⟩ := T.main S hT hP hPe hD _ true s₀ A B q d rfl hV
  have hn : n = m + d + 1 := (T.cl_len hW).trans hlA
  have hm : m' = m := (T.cl_len hw).trans hlB
  subst hn; subst hm
  refine ⟨W, w, Φ, hW, hw, ?_⟩
  rw [T.characterPadding_eq]
  exact T.pole_psiA_of_pairHasPoleOrder hG
end FontaineMazurTheory.Z
