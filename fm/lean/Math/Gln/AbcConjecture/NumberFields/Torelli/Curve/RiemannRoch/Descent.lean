import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace TranslatedSumsDescent

variable {X X' A : Type} [AddCommGroup A]

private theorem add_mem_sums (φ : X → A) {x z : A} {n n' : ℕ} (hx : x ∈ sums φ n)
    (hz : z ∈ sums φ n') : x + z ∈ sums φ (n + n') := by
  obtain ⟨T, hT, rfl⟩ := hx
  obtain ⟨T', hT', rfl⟩ := hz
  exact ⟨T + T', by simp [hT, hT'], by simp⟩

private theorem sub_mem_sums_of_mem (φ : X → A) {T : Multiset X} {n : ℕ} (hc : T.card = n + 1)
    {x : X} (hx : x ∈ T) : (T.map φ).sum - φ x ∈ sums φ n := by
  classical
  refine ⟨T.erase x, by rw [Multiset.card_erase_of_mem hx, hc]; rfl, ?_⟩
  conv_rhs => rw [← Multiset.cons_erase hx]
  simp

variable [UptoSys] {g : ℕ}

private theorem of_infinite (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c e : A}
    (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ g)
    (hinf : {Q | M'.φ Q - e ∈ sums M.φ 1}.Infinite) :
    ∃ b, ∀ Q, M'.φ Q - b ∈ sums M.φ r := by
  have hg : 1 + (g - 1) = g := by omega
  have hall : ∀ Q, M'.φ Q - e ∈ sums M.φ 1 := by
    intro Q
    rw [M.mem_iff hg]
    intro y hy
    rcases M'.finite_or_all (c - e + y) with hfin | hall
    · refine absurd (hfin.subset fun Q' hQ' => ?_) hinf
      have := (M.mem_iff hg _).1 hQ' y hy
      show c - e + y + M'.φ Q' ∈ sums M'.φ g
      rw [h]
      convert this using 1
      abel
    · have := (h _).1 (hall Q)
      convert this using 1
      abel
  have := M.unc
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine ⟨e - (r - 1) • M.φ x, fun Q => ?_⟩
  have hx : (r - 1) • M.φ x ∈ sums M.φ (r - 1) :=
    ⟨Multiset.replicate (r - 1) x, by simp, by simp⟩
  have := add_mem_sums M.φ (hall Q) hx
  rw [show 1 + (r - 1) = r by omega] at this
  convert this using 1
  abel

private theorem descent (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c a : A}
    (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g) {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 ≤ g)
    (ha : ∀ Q, M'.φ Q - a ∈ sums M.φ (r + 1)) :
    ∃ b, (∀ Q, M'.φ Q - b ∈ sums M.φ r) ∨ ∀ Q, b - M'.φ Q ∈ sums M.φ r := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨m, rfl⟩ : ∃ m, g = r + m := ⟨g - r, by omega⟩
  have := M.unc
  have := M'.unc
  have hout : ∀ z, z ∉ sums M.φ r → ∃ y ∈ sums M.φ m, z + y ∉ sums M.φ (r + m) := by
    intro z hz
    rw [M.mem_iff (r := r) (m := m) rfl] at hz
    push Not at hz
    exact hz
  choose qA hqA using fun b => (hn b).1
  choose qB hqB using fun b => (hn b).2
  let F : X → Set X' := fun P => {Q | M'.φ Q - a - M.φ P ∈ sums M.φ r}
  have hF : ∀ P, (F P).Finite := by
    intro P
    obtain ⟨y, hy, hy'⟩ := hout _ (hqA (a + M.φ P))
    rcases M'.finite_or_all (c - a - M.φ P + y) with hfin | hall
    · refine hfin.subset fun Q hQ => ?_
      have := (M.mem_iff (r := r) (m := m) rfl _).1 hQ y hy
      show c - a - M.φ P + y + M'.φ Q ∈ sums M'.φ (r + m)
      rw [h]
      convert this using 1
      abel
    · exact absurd (by have := (h _).1 (hall (qA (a + M.φ P))); convert this using 1; abel) hy'
  let p : ℕ ↪ X := Infinite.natEmbedding X
  let d : ℕ → X' → X' → A := fun n Q1 Q2 => M'.k + a + M.φ (p n) - c - M'.φ Q1 - M'.φ Q2
  let av : (Σ n : ℕ, Option ((hF (p n)).toFinset × (hF (p n)).toFinset)) → A := fun i =>
    Option.elim i.2 (M'.φ (qA (a + M.φ (p i.1))) - (a + M.φ (p i.1)))
      (fun q => (c + M.k - d i.1 q.1 q.2) - M'.φ (qB (c + M.k - d i.1 q.1 q.2)))
  have hav : ∀ i, ∃ y ∈ sums M.φ m, av i + y ∉ sums M.φ (r + m) := by
    rintro ⟨n, _ | q⟩
    · exact hout _ (hqA _)
    · exact hout _ (hqB _)
  obtain ⟨P, -, -, hP⟩ := avoid M.φ (sums M.φ (r + m)) M.finite_or_all m (fun _ => Set.univ)
    (fun _ => Set.not_countable_univ) av hav
  let Y : Multiset X := Finset.univ.val.map P
  have hYc : Y.card = m := by simp [Y]
  set y := ∑ j, M.φ (P j) with hy
  have hYs : (Y.map M.φ).sum = y := by
    simp only [Y, Multiset.map_map, hy]
    rfl
  have hi : ∀ n, M'.φ (qA (a + M.φ (p n))) - (a + M.φ (p n)) + y ∉ sums M.φ (r + m) :=
    fun n => hP ⟨n, none⟩
  have hii : ∀ n, ∀ Q1 ∈ F (p n), ∀ Q2 ∈ F (p n), ∀ R : Multiset X', R.card = r + m - 1 →
      M'.φ Q1 + (M'.φ Q2 + (R.map M'.φ).sum) ≠ M'.k + a + M.φ (p n) - y - c := by
    intro n Q1 hQ1 Q2 hQ2 R hR hs
    have h' : (c + M.k - d n Q1 Q2) - M'.φ (qB (c + M.k - d n Q1 Q2)) + y ∉ sums M.φ (r + m) :=
      hP ⟨n, some (⟨Q1, (hF _).mem_toFinset.2 hQ1⟩, ⟨Q2, (hF _).mem_toFinset.2 hQ2⟩)⟩
    have hmem : (R.map M'.φ).sum + M'.φ (qB (c + M.k - d n Q1 Q2)) ∈ sums M'.φ (r + m) :=
      ⟨qB (c + M.k - d n Q1 Q2) ::ₘ R, by rw [Multiset.card_cons, hR]; omega,
        by rw [Multiset.map_cons, Multiset.sum_cons, add_comm]⟩
    rw [h, M.symm] at hmem
    have hR' : (R.map M'.φ).sum = M'.k + a + M.φ (p n) - y - c - M'.φ Q1 - M'.φ Q2 := by
      rw [← hs]
      abel
    apply h'
    convert hmem using 1
    simp only [d, hR']
    abel
  have hs_top : ∀ s : A, ∃ T : Multiset X', T.card = r + m + 1 ∧ (T.map M'.φ).sum = s := by
    intro s
    have : s ∈ sums M'.φ (r + m + 1) := by
      rw [M'.sums_top]
      exact Set.mem_univ _
    exact this
  choose T hTc hTs using fun n => hs_top (M'.k + a + M.φ (p n) - y - c)
  have hT : ∀ n Q, Q ∈ T n ↔ M'.φ Q - a - M.φ (p n) + y ∈ sums M.φ (r + m) := by
    intro n
    have key : ∀ Q, ((T n).map M'.φ).sum - M'.φ Q ∈ sums M'.φ (r + m) ↔
        M'.φ Q - a - M.φ (p n) + y ∈ sums M.φ (r + m) := by
      intro Q
      rw [hTs n, M'.symm, h]
      rw [show M'.k - (M'.k + a + M.φ (p n) - y - c - M'.φ Q) - c =
        M'.φ Q - a - M.φ (p n) + y by abel]
    rcases M'.meet (hTc n) with hall | ⟨-, hB⟩
    · exfalso
      apply hi n
      convert (key _).1 (hall (qA (a + M.φ (p n)))) using 1
      abel
    · intro Q
      rw [← hB Q, key]
  have hS : ∀ n, ∀ Q ∈ T n, Q ∉ F (p n) →
      ∀ P', M'.φ Q - a + y - M.φ P' ∈ sums M.φ (r + m) := by
    intro n Q hQ hQF
    obtain ⟨U, hUc, hUs⟩ := ha Q
    have hc : (U + Y).card = r + m + 1 := by
      rw [Multiset.card_add, hUc, hYc]
      omega
    have hs : ((U + Y).map M.φ).sum = M'.φ Q - a + y := by
      rw [Multiset.map_add, Multiset.sum_add, hUs, hYs]
    rcases M.meet hc with hall | ⟨-, hB⟩
    · intro P'
      rw [← hs]
      exact hall P'
    · exfalso
      have hpn : p n ∈ U + Y := (hB (p n)).1 (by
        rw [hs]
        convert (hT n Q).1 hQ using 1
        abel)
      rcases Multiset.mem_add.1 hpn with hU | hYm
      · apply hQF
        have := sub_mem_sums_of_mem M.φ hUc hU
        rw [hUs] at this
        exact this
      · obtain ⟨U', hU'c, hU's⟩ := ha (qA (a + M.φ (p n)))
        have hm : 1 ≤ m := by
          have := Multiset.card_pos_iff_exists_mem.2 ⟨_, hYm⟩
          omega
        have h3 : (Y.map M.φ).sum - M.φ (p n) ∈ sums M.φ (m - 1) :=
          sub_mem_sums_of_mem M.φ (by omega) hYm
        have h4 := add_mem_sums M.φ ⟨U', hU'c, hU's⟩ h3
        rw [show r + 1 + (m - 1) = r + m by omega, hYs] at h4
        apply hi n
        convert h4 using 1
        abel
  have hT0 : ∀ n, ∀ x ∈ T n, x ∉ F (p n) → x ∈ T 0 := fun n x hx hxF =>
    (hT 0 x).2 (by convert hS n x hx hxF (p 0) using 1; abel)
  have hdec : ∀ n, ∃ Q R, T n = Q ::ₘ R ∧ ∀ x ∈ R, x ∈ T 0 := by
    intro n
    by_cases hex : ∃ Q ∈ T n, Q ∈ F (p n)
    · obtain ⟨Q, hQT, hQF⟩ := hex
      refine ⟨Q, (T n).erase Q, (Multiset.cons_erase hQT).symm, fun x hx => ?_⟩
      have hxT := Multiset.mem_of_mem_erase hx
      by_contra hx0
      have hxF : x ∈ F (p n) := by
        by_contra hxF
        exact hx0 (hT0 n x hxT hxF)
      apply hii n Q hQF x hxF (((T n).erase Q).erase x)
      · rw [Multiset.card_erase_of_mem hx, Multiset.card_erase_of_mem hQT, hTc n]
        simp only [Nat.pred_eq_sub_one]
        omega
      · rw [← hTs n]
        conv_rhs => rw [← Multiset.cons_erase hQT, ← Multiset.cons_erase hx]
        simp
    · push Not at hex
      obtain ⟨Q, hQ⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hTc n]; omega)
      exact ⟨Q, (T n).erase Q, (Multiset.cons_erase hQ).symm, fun x hx =>
        hT0 n x (Multiset.mem_of_mem_erase hx) (hex x (Multiset.mem_of_mem_erase hx))⟩
  choose Qn Rn hQR hR0 using hdec
  have hRc : ∀ n, (Rn n).card = r + m := fun n => by
    have := congrArg Multiset.card (hQR n)
    rw [hTc n, Multiset.card_cons] at this
    omega
  let e : ℕ → A := fun n => M'.φ (Qn n) - M.φ (p n)
  have he : ∀ n, e n = M'.k + a - y - c - ((Rn n).map M'.φ).sum := by
    intro n
    have h5 := hTs n
    rw [hQR n, Multiset.map_cons, Multiset.sum_cons] at h5
    rw [show e n = M'.φ (Qn n) - M.φ (p n) from rfl, eq_sub_of_add_eq h5]
    abel
  have hfin : (Set.range e).Finite := by
    refine (((T 0).toFinset.sym (r + m)).image (fun R : _root_.Sym X' (r + m) =>
      M'.k + a - y - c - (R.val.map M'.φ).sum)).finite_toSet.subset ?_
    rintro _ ⟨n, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨⟨Rn n, hRc n⟩, Finset.mem_sym_iff.2 fun x hx => Multiset.mem_toFinset.2 (hR0 n x hx),
      (he n).symm⟩
  obtain ⟨e0, hinf⟩ : ∃ e0, {n | e n = e0}.Infinite := by
    by_contra hne
    simp only [not_exists, Set.not_infinite] at hne
    apply Set.infinite_univ (α := ℕ)
    have hU : (Set.univ : Set ℕ) = ⋃ v ∈ Set.range e, {n | e n = v} := by
      ext n
      simp
    rw [hU]
    exact hfin.biUnion fun v _ => hne v
  have hinj : Set.InjOn Qn {n | e n = e0} := by
    intro n1 hn1 n2 hn2 heq
    have h6 : M'.φ (Qn n1) - M.φ (p n1) = M'.φ (Qn n2) - M.φ (p n2) := hn1.trans hn2.symm
    rw [heq] at h6
    exact p.injective (M.inj (sub_right_inj.1 h6))
  have hsub : Qn '' {n | e n = e0} ⊆ {Q | M'.φ Q - e0 ∈ sums M.φ 1} := by
    rintro _ ⟨n, hn, rfl⟩
    have h7 : M'.φ (Qn n) - e0 = M.φ (p n) := by
      rw [← show e n = e0 from hn]
      exact sub_sub_cancel _ _
    exact ⟨{p n}, by simp, by rw [h7]; simp⟩
  obtain ⟨b, hb⟩ := of_infinite M M' h h1 (by omega) ((hinf.image hinj).mono hsub)
  obtain ⟨Q, hQ⟩ := (hn b).1
  exact hQ (hb Q)

end TranslatedSumsDescent

open TranslatedSumsDescent in
theorem classSystemDescentLemmas_holds : ClassSystemDescentLemmasOf := by
  intro _
  exact ⟨@fun _ _ _ _ _ M M' _ _ h _ h1 h2 ha => descent M M' h h1 h2 ha⟩

end AbcNumberFields.Torelli
