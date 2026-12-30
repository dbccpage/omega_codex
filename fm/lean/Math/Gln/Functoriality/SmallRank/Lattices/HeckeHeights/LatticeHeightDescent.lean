import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.ConcaveHull
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]

noncomputable def ri (A B : Submodule O V) : ℕ := A.toAddSubgroup.relIndex B.toAddSubgroup

lemma relIndex_sup_eq_relIndex_inf (A B : Submodule O V) : ri A (A ⊔ B) = ri (A ⊓ B) B := by
  unfold ri
  rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
  exact (AddSubgroup.inf_relIndex_right _ _).symm

lemma submoduleRelIndex_mul_relIndex {A B C : Submodule O V} (h1 : A ≤ B) (h2 : B ≤ C) : ri A B * ri B C = ri A C :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2

lemma relIndex_eq_one_iff_le {A B : Submodule O V} : ri A B = 1 ↔ B ≤ A := AddSubgroup.relIndex_eq_one

structure DegreeRankProperties (dg : Submodule O V → ℝ) (p : Ideal O) (q : ℕ) : Prop where
  q1 : 1 < q
  idx : ∀ A B : Submodule O V, B.FG → A ≤ B → finrank O A = finrank O B →
    ri A B ≠ 0 ∧ dg B = dg A + Real.log (ri A B)
  sub : ∀ A B : Submodule O V, A.FG → B.FG → dg A + dg B ≤ dg (A ⊓ B) + dg (A ⊔ B)
  bot : dg ⊥ = 0
  indexSmul : ∀ M : Submodule O V, M.FG → ri (p • M) M = q ^ finrank O M
  prk : ∀ M : Submodule O V, M.FG → finrank O ↥(p • M) = finrank O M
  gap : ∀ A B : Submodule O V, B.FG → p • B ≤ A → A < B → q ≤ ri A B
  finrank_modular : ∀ A B : Submodule O V, A.FG → B.FG →
    finrank O ↥(A ⊔ B) + finrank O ↥(A ⊓ B) = finrank O A + finrank O B
  finrank_mono_of_fg : ∀ A B : Submodule O V, B.FG → A ≤ B → finrank O A ≤ finrank O B
  rk0 : ∀ A : Submodule O V, A.FG → finrank O A = 0 → A = ⊥
  fgOfLe : ∀ A B : Submodule O V, B.FG → A ≤ B → A.FG
  existsLeFinrankEq : ∀ M : Submodule O V, M.FG → ∀ k ≤ finrank O M, ∃ E ≤ M, finrank O E = k
  ext : ∀ Λ Λ₁ : Submodule O V, Λ.FG → Λ₁ ≤ Λ →
    (∀ M, Λ₁ ≤ M → M ≤ Λ → finrank O M = finrank O Λ₁ → M ≤ Λ₁) →
    ∃ Λ' : Submodule O V, Λ'.FG ∧ Λ ≤ Λ' ∧ Λ = Λ₁ ⊔ p • Λ' ∧ Λ₁ ⊓ p • Λ' ≤ p • Λ₁

variable {dg : Submodule O V → ℝ} {p : Ideal O} {q : ℕ}

lemma DegreeRankProperties.mono (ax : DegreeRankProperties dg p q) {A B : Submodule O V} (hB : B.FG) (h : A ≤ B)
    (hr : finrank O A = finrank O B) : dg A ≤ dg B := by
  obtain ⟨h1, h2⟩ := ax.idx A B hB h hr
  have : 0 ≤ Real.log (ri A B) := Real.log_natCast_nonneg _
  linarith

lemma DegreeRankProperties.le_of_deg (ax : DegreeRankProperties dg p q) {A B : Submodule O V} (hB : B.FG) (h : A ≤ B)
    (hr : finrank O A = finrank O B) (hd : dg B ≤ dg A) : B ≤ A := by
  obtain ⟨h1, h2⟩ := ax.idx A B hB h hr
  rw [← relIndex_eq_one_iff_le]
  by_contra h3
  have : (1 : ℝ) < ri A B := by exact_mod_cast (by omega : 1 < ri A B)
  have := Real.log_pos this
  linarith

lemma DegreeRankProperties.degree_ideal_smul (ax : DegreeRankProperties dg p q) {M : Submodule O V} (hM : M.FG) :
    dg (p • M) = dg M - finrank O M * Real.log q := by
  have := (ax.idx _ _ hM Submodule.smul_le_right (ax.prk M hM)).2
  rw [ax.indexSmul M hM] at this
  push_cast at this
  rw [Real.log_pow] at this
  linarith

lemma DegreeRankProperties.rk_between (ax : DegreeRankProperties dg p q) {A B : Submodule O V} (hB : B.FG) (h1 : p • B ≤ A)
    (h2 : A ≤ B) : finrank O A = finrank O B := by
  have := ax.finrank_mono_of_fg _ _ hB h2
  have := ax.finrank_mono_of_fg _ _ (ax.fgOfLe _ _ hB h2) h1
  have := ax.prk B hB
  omega

structure HeightDescentSituation (dg : Submodule O V → ℝ) (p : Ideal O) (n j : ℕ) (P : ℕ → ℝ)
    (Λ Λ₁ Λ' : Submodule O V) : Prop where
  fg : Λ'.FG
  le1 : Λ₁ ≤ Λ
  le2 : Λ ≤ Λ'
  eq : Λ = Λ₁ ⊔ p • Λ'
  inf : Λ₁ ⊓ p • Λ' ≤ p • Λ₁
  rk : finrank O Λ = n
  rk1 : finrank O Λ₁ = j
  d1 : dg Λ₁ = P j
  maj : ∀ E ≤ Λ, dg E ≤ P (finrank O E)

variable {n j : ℕ} {P : ℕ → ℝ} {Λ Λ₁ Λ' : Submodule O V}

lemma HeightDescentSituation.ple (s : HeightDescentSituation dg p n j P Λ Λ₁ Λ') : p • Λ' ≤ Λ := s.eq ▸ le_sup_right

lemma HeightDescentSituation.rk' (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n j P Λ Λ₁ Λ') : finrank O Λ' = n := by
  rw [← ax.rk_between s.fg s.ple s.le2, s.rk]

lemma HeightDescentSituation.index (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n j P Λ Λ₁ Λ') : ri Λ Λ' = q ^ (n - j) := by
  have f1 : Λ₁.FG := ax.fgOfLe _ _ s.fg (s.le1.trans s.le2)
  have h1 := submoduleRelIndex_mul_relIndex s.ple s.le2
  have h2 : p • Λ' ⊓ Λ₁ = p • Λ₁ := le_antisymm (by rw [inf_comm]; exact s.inf)
    (le_inf (smul_mono_right _ (s.le1.trans s.le2)) Submodule.smul_le_right)
  have h3 : ri (p • Λ') Λ = q ^ j := by
    rw [s.eq, sup_comm, relIndex_sup_eq_relIndex_inf, h2, ax.indexSmul _ f1, s.rk1]
  have hj : j ≤ n := by
    rw [← s.rk, ← s.rk1]; exact ax.finrank_mono_of_fg _ _ (ax.fgOfLe _ _ s.fg s.le2) s.le1
  rw [h3, ax.indexSmul _ s.fg, s.rk' ax, show q ^ n = q ^ j * q ^ (n - j) by
    rw [← pow_add]; congr 1; omega] at h1
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by have := ax.q1; omega) _) h1

lemma HeightDescentSituation.bound1 (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n j P Λ Λ₁ Λ') {X : Submodule O V}
    (h1 : Λ₁ ≤ X) (h2 : X ≤ Λ') :
    dg X ≤ P (finrank O X) + ((finrank O X : ℝ) - j) * Real.log q := by
  have fX := ax.fgOfLe _ _ s.fg h2
  have f1 := ax.fgOfLe _ _ fX h1
  have e1 : Λ₁ ⊓ p • X = p • Λ₁ := le_antisymm
    ((inf_le_inf_left _ (smul_mono_right _ h2)).trans s.inf)
    (le_inf Submodule.smul_le_right (smul_mono_right _ h1))
  have h3 := ax.sub Λ₁ (p • X) f1 (ax.fgOfLe _ _ fX Submodule.smul_le_right)
  have h4 := s.maj (Λ₁ ⊔ p • X) (s.eq ▸ sup_le_sup_left (smul_mono_right _ h2) _)
  rw [ax.rk_between fX le_sup_right (sup_le h1 Submodule.smul_le_right)] at h4
  rw [e1, ax.degree_ideal_smul fX, ax.degree_ideal_smul f1, s.rk1] at h3
  linarith

lemma HeightDescentSituation.bound2 (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n j P Λ Λ₁ Λ') {X Λ'' : Submodule O V}
    (hp : p • Λ' ≤ Λ'') (hl : Λ'' ≤ Λ') (hd : dg Λ'' = dg Λ) (h2 : X ≤ Λ'' ⊔ Λ₁) :
    dg X ≤ P (finrank O X) + (dg Λ₁ - dg (Λ'' ⊓ Λ₁)) := by
  have hZ : Λ'' ⊔ Λ₁ ≤ Λ' := sup_le hl (s.le1.trans s.le2)
  have fZ := ax.fgOfLe _ _ s.fg hZ
  have fX := ax.fgOfLe _ _ fZ h2
  have fΛ := ax.fgOfLe _ _ s.fg s.le2
  have f1 := ax.fgOfLe _ _ fΛ s.le1
  have hΛZ : Λ ≤ Λ'' ⊔ Λ₁ := by
    rw [s.eq]; exact sup_le le_sup_right (hp.trans le_sup_left)
  have h3 := ax.sub X Λ fX fΛ
  have h4 := s.maj (X ⊓ Λ) inf_le_right
  rw [ax.rk_between fX (le_inf Submodule.smul_le_right
    ((smul_mono_right _ (h2.trans hZ)).trans s.ple)) inf_le_left] at h4
  have rZ := ax.rk_between s.fg (hp.trans le_sup_left) hZ
  have h5 := ax.mono fZ (sup_le h2 hΛZ) (by
    rw [rZ]
    exact ax.rk_between s.fg (s.ple.trans le_sup_right) (sup_le (h2.trans hZ) s.le2))
  have h6 := (ax.idx Λ'' _ fZ le_sup_left (by rw [rZ]; exact ax.rk_between s.fg hp hl)).2
  have h7 := (ax.idx (Λ'' ⊓ Λ₁) Λ₁ f1 inf_le_right (ax.rk_between f1 (le_inf
    ((smul_mono_right _ (s.le1.trans s.le2)).trans hp) Submodule.smul_le_right) inf_le_right)).2
  rw [relIndex_sup_eq_relIndex_inf] at h6
  linarith

lemma HeightDescentSituation.gap (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n j P Λ Λ₁ Λ') {Λ'' : Submodule O V}
    (hp : p • Λ' ≤ Λ'') (hl : Λ'' ≤ Λ') (hd : dg Λ'' = dg Λ) (hne : Λ'' ≠ Λ) :
    finrank O ↥(Λ'' ⊓ Λ₁) = j ∧ dg (Λ'' ⊓ Λ₁) ≤ dg Λ₁ - Real.log q := by
  have f1 := ax.fgOfLe _ _ s.fg (s.le1.trans s.le2)
  have hp1 : p • Λ₁ ≤ Λ'' ⊓ Λ₁ :=
    le_inf ((smul_mono_right _ (s.le1.trans s.le2)).trans hp) Submodule.smul_le_right
  have hr := ax.rk_between f1 hp1 inf_le_right
  have hlt : Λ'' ⊓ Λ₁ < Λ₁ := by
    refine lt_of_le_of_ne inf_le_right fun h => hne ?_
    have h1 : Λ ≤ Λ'' := by rw [s.eq]; exact sup_le (inf_eq_right.mp h) hp
    refine le_antisymm (ax.le_of_deg (ax.fgOfLe _ _ s.fg hl) h1 ?_ hd.le) h1
    rw [ax.rk_between s.fg hp hl, ax.rk_between s.fg s.ple s.le2]
  have h2 := ax.gap _ _ f1 hp1 hlt
  have h3 := (ax.idx _ _ f1 inf_le_right hr).2
  have h4 : Real.log q ≤ Real.log (ri (Λ'' ⊓ Λ₁) Λ₁) :=
    Real.log_le_log (by have := ax.q1; positivity) (by exact_mod_cast h2)
  exact ⟨hr.trans s.rk1, by linarith⟩

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]
variable {dg : Submodule O V → ℝ} {p : Ideal O} {q : ℕ}
variable {n i : ℕ} {P : ℕ → ℝ} {Λ Λ₁ Λ' : Submodule O V}

lemma HeightDescentSituation.split (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n (i + 1) P Λ Λ₁ Λ') {E : Submodule O V}
    (hE : E ≤ Λ') : ∃ a m : ℕ, a ≤ i + 1 ∧ i + 1 + m ≤ n ∧ finrank O E = a + m ∧
      finrank O ↥(E ⊓ Λ₁) = a ∧ finrank O ↥(E ⊔ Λ₁) = i + 1 + m ∧
      dg E ≤ dg (E ⊓ Λ₁) + dg (E ⊔ Λ₁) - P (i + 1) ∧ dg (E ⊓ Λ₁) ≤ P a ∧
      dg (E ⊔ Λ₁) ≤ P (i + 1 + m) + m * Real.log q := by
  have fE := ax.fgOfLe _ _ s.fg hE
  have l1 := s.le1.trans s.le2
  have f1 := ax.fgOfLe _ _ s.fg l1
  have h1 := ax.finrank_modular E Λ₁ fE f1
  have h2 := ax.finrank_mono_of_fg _ _ f1 (inf_le_right : E ⊓ Λ₁ ≤ Λ₁)
  have h3 := ax.finrank_mono_of_fg _ _ fE (inf_le_left : E ⊓ Λ₁ ≤ E)
  have h4 := ax.finrank_mono_of_fg _ _ s.fg (sup_le hE l1)
  have h5 := ax.sub E Λ₁ fE f1
  have h6 := s.bound1 ax (X := E ⊔ Λ₁) le_sup_right (sup_le hE l1)
  rw [s.rk1] at h1 h2
  rw [s.rk' ax] at h4
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3
  have h7 : finrank O ↥(E ⊔ Λ₁) = i + 1 + m := by omega
  refine ⟨_, m, h2, by omega, hm, rfl, h7, by linarith [s.d1],
    s.maj _ (inf_le_right.trans s.le1), ?_⟩
  rw [h7] at h6
  push_cast at h6
  linarith

lemma cross (hP : IsConcaveSeq n P) {l x : ℝ} (hl : 0 ≤ l) {a m : ℕ} (ha : a ≤ i)
    (hm : i + 1 + (m + 1) ≤ n) (hΓ : 2 * (n + 1) * l < 2 * P (i + 1) - P i - P (i + 2))
    (hx : x ≤ P a + (P (i + 1 + (m + 1)) + (m + 1 : ℕ) * l) - P (i + 1)) :
    x ≤ P (a + (m + 1)) - l := by
  have h1 := isConcaveSeq_key hP ha m hm
  have h2 : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_right h2 hl, mul_nonneg h3 hl]

lemma HeightDescentSituation.deg_le_polygon_add_mul_log (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n (i + 1) P Λ Λ₁ Λ') (hP : IsConcaveSeq n P)
    (hΓ : 2 * (n + 1) * Real.log q < 2 * P (i + 1) - P i - P (i + 2)) {E : Submodule O V}
    (hE : E ≤ Λ') :
    dg E ≤ P (finrank O E) + ((finrank O E - (i + 1) : ℕ) : ℝ) * Real.log q := by
  obtain ⟨a, m, h1, h2, h3, -, -, h6, h7, h8⟩ := s.split ax hE
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h0 : 0 ≤ ((finrank O E - (i + 1) : ℕ) : ℝ) * Real.log q := by positivity
  rcases h1.eq_or_lt with h | h
  · subst h
    rw [h3, Nat.add_sub_cancel_left]; linarith
  · rcases m with _ | m
    · rw [h3] at h0 ⊢; simp only [add_zero, Nat.cast_zero, zero_mul] at *; linarith
    · have := cross (x := dg E) hP hl (by omega : a ≤ i) h2 hΓ (by linarith)
      rw [← h3] at this; linarith

lemma HeightDescentSituation.maj'' (ax : DegreeRankProperties dg p q) (s : HeightDescentSituation dg p n (i + 1) P Λ Λ₁ Λ') (hP : IsConcaveSeq n P)
    (hΓ : 2 * (n + 1) * Real.log q < 2 * P (i + 1) - P i - P (i + 2)) {Λ'' : Submodule O V}
    (hp : p • Λ' ≤ Λ'') (hl' : Λ'' ≤ Λ') (hd : dg Λ'' = dg Λ) (hne : Λ'' ≠ Λ) {E : Submodule O V}
    (hE : E ≤ Λ'') :
    dg E ≤ if finrank O E = i + 1 then P (finrank O E) - Real.log q else P (finrank O E) := by
  obtain ⟨a, m, h1, h2, h3, h4, h5, h6, h7, h8⟩ := s.split ax (hE.trans hl')
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  rcases h1.eq_or_lt with h | h
  · subst h
    obtain ⟨g1, g2⟩ := s.gap ax hp hl' hd hne
    have g3 := ax.mono (ax.fgOfLe _ _ s.fg (inf_le_left.trans hl'))
      (inf_le_inf_right Λ₁ hE) (h4.trans g1.symm)
    have g4 := s.bound2 ax hp hl' hd (sup_le_sup_right hE Λ₁)
    have g5 := s.d1
    rw [h5] at g4
    rw [h3]
    split_ifs with hh
    · have : m = 0 := by omega
      subst this
      simp only [add_zero, Nat.cast_zero, zero_mul] at *; linarith
    · linarith
  · rcases m with _ | m
    · rw [if_neg (by omega), h3]; simp only [add_zero, Nat.cast_zero, zero_mul] at *; linarith
    · have := cross (x := dg E) hP hl (by omega : a ≤ i) h2 hΓ (by linarith)
      rw [← h3] at this
      split_ifs <;> linarith

lemma sum_drop {j : ℕ} (h0 : 0 < j) (hj : j < n) {f g : ℕ → ℝ} {δ : ℝ}
    (h : ∀ k, k < n → f k ≤ g k) (h' : f j ≤ g j - δ) :
    ∑ k ∈ Finset.Ioo 0 n, f k ≤ ∑ k ∈ Finset.Ioo 0 n, g k - δ := by
  have hm : j ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr ⟨h0, hj⟩
  rw [← Finset.add_sum_erase _ f hm, ← Finset.add_sum_erase _ g hm]
  have : ∑ k ∈ (Finset.Ioo 0 n).erase j, f k ≤ ∑ k ∈ (Finset.Ioo 0 n).erase j, g k :=
    Finset.sum_le_sum fun k hk => h k (Finset.mem_Ioo.mp (Finset.mem_of_mem_erase hk)).2
  linarith

variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼}

lemma sSup_le_of (ax : DegreeRankProperties (deg ι) p q) {M : Submodule O V} (hM : M.FG) {c : ℕ → ℝ}
    (h : ∀ E ≤ M, deg ι E ≤ c (finrank O E)) :
    ∀ k ≤ finrank O M, sSup (degs ι M k) ≤ c k := by
  intro k hk
  obtain ⟨E, h1, h2⟩ := ax.existsLeFinrankEq M hM k hk
  refine csSup_le ⟨_, E, h1, h2, rfl⟩ ?_
  rintro x ⟨E, h1, rfl, rfl⟩; exact h E h1

lemma pol_top (ax : DegreeRankProperties (deg ι) p q) {M : Submodule O V} (hM : M.FG) (hn : finrank O M = n) :
    Pol ι n M n = deg ι M := by
  unfold Pol
  rw [hull_top]
  refine IsGreatest.csSup_eq ⟨⟨M, le_rfl, hn, rfl⟩, ?_⟩
  rintro x ⟨E, h1, h2, rfl⟩
  exact ax.mono hM h1 (h2.trans hn.symm)

lemma pol_zero (ax : DegreeRankProperties (deg ι) p q) {M : Submodule O V} (hM : M.FG) [Nontrivial O] :
    Pol ι n M 0 = 0 := by
  unfold Pol
  rw [hull_zero]
  refine IsGreatest.csSup_eq ⟨⟨⊥, bot_le, finrank_bot _ _, ax.bot⟩, ?_⟩
  rintro x ⟨E, h1, h2, rfl⟩
  rw [ax.rk0 E (ax.fgOfLe _ _ hM h1) h2, ax.bot]

lemma concave_add_tsub_mul (hP : IsConcaveSeq n P) {l : ℝ} (hΓ : l ≤ 2 * P (i + 1) - P i - P (i + 2)) :
    IsConcaveSeq n (fun k => P k + ((k - (i + 1) : ℕ) : ℝ) * l) := by
  intro k hk
  have := hP k hk
  simp only
  rcases lt_trichotomy k i with h | h | h
  · rw [show k - (i + 1) = 0 by omega, show k + 2 - (i + 1) = 0 by omega,
      show k + 1 - (i + 1) = 0 by omega]; simp only [Nat.cast_zero]; linarith
  · subst h
    rw [show k - (k + 1) = 0 by omega, show k + 2 - (k + 1) = 1 by omega,
      show k + 1 - (k + 1) = 0 by omega]; simp only [Nat.cast_zero, Nat.cast_one]; linarith
  · rw [show k + 2 - (i + 1) = k - (i + 1) + 2 by omega,
      show k + 1 - (i + 1) = k - (i + 1) + 1 by omega]; push_cast; linarith

lemma natCast_tsub_le_mul_sub_div {j k : ℕ} (hj : j < n) (hk : k < n) :
    ((k - j : ℕ) : ℝ) ≤ k * ((n : ℝ) - j) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [le_div_iff₀ hn]
  rcases le_total k j with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero, zero_mul]; nlinarith
  · rw [Nat.cast_sub h]; nlinarith

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]
variable {p : Ideal O} {q : ℕ}
variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] {ι : V →+ 𝔼}

theorem lattice_of_ax [Nontrivial O] (ax : DegreeRankProperties (deg ι) p q) (n : ℕ) (Λ : Submodule O V)
    (fΛ : Λ.FG) (hn : finrank O Λ = n) (hg : ∀ j ≤ n, ∃ x, IsGreatest (degs ι Λ j) x) :
    0 ≤ height ι n Λ ∧ Pol ι n Λ n = deg ι Λ ∧
    (2 * n ^ 3 * (n + 1) * Real.log q < height ι n Λ →
      ∃ (j : ℕ) (Λ' : Submodule O V), 0 < j ∧ j < n ∧ Λ'.FG ∧ Λ ∈ heckeTerms p q (n - j) Λ' ∧
        deg ι Λ' = deg ι Λ + (n - j) * Real.log q ∧
        height ι n Λ' ≤ height ι n Λ - Real.log q / n ∧
        ∀ Λ'' ∈ heckeTerms p q (n - j) Λ', Λ'' ≠ Λ →
          deg ι Λ'' = deg ι Λ ∧ height ι n Λ'' ≤ height ι n Λ - Real.log q) := by
  have hP : IsConcaveSeq n (Pol ι n Λ) := concave_hull
  have h0 : Pol ι n Λ 0 = 0 := pol_zero ax fΛ
  have htop := pol_top ax fΛ hn
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨Finset.sum_nonneg fun j hj => term_nonneg hP h0 (Finset.mem_Ioo.mp hj).2, htop,
    fun norms_le_uniformBound => ?_⟩
  obtain ⟨i, hi, hΓ⟩ : ∃ i, i + 2 ≤ n ∧ 2 * (n + 1) * Real.log q <
      2 * Pol ι n Λ (i + 1) - Pol ι n Λ i - Pol ι n Λ (i + 2) := by
    by_contra hc
    push Not at hc
    have hG : 0 ≤ 2 * ((n : ℝ) + 1) * Real.log q := by positivity
    have h1 : height ι n Λ ≤ (Finset.Ioo 0 n).card • ((n : ℝ) ^ 2 * (2 * (n + 1) * Real.log q)) :=
      Finset.sum_le_card_nsmul _ _ _ fun j hj => term_le hP h0 hG hc (Finset.mem_Ioo.mp hj).2
    have h2 : (((Finset.Ioo 0 n).card : ℕ) : ℝ) ≤ n := by
      rw [Nat.card_Ioo]; exact_mod_cast (by omega)
    rw [nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg (n : ℝ)) hG)]
  have hnl : 0 ≤ (n : ℝ) * Real.log q := by positivity
  have hv : Pol ι n Λ (i + 1) = sSup (degs ι Λ (i + 1)) :=
    hull_vertex (ε := (2 * Pol ι n Λ (i + 1) - Pol ι n Λ i - Pol ι n Λ (i + 2)) / 2) (by omega)
      (by nlinarith) fun i' h _ => by
        obtain rfl : i = i' := by omega
        unfold Pol; linarith
  obtain ⟨x, hx⟩ := hg (i + 1) (by omega)
  rw [hx.csSup_eq] at hv
  obtain ⟨⟨Λ₁, l1, r1, d1⟩, hub⟩ := hx
  have hmaj : ∀ E ≤ Λ, deg ι E ≤ Pol ι n Λ (finrank O E) := by
    intro E hE
    have hk : finrank O E ≤ n := hn ▸ ax.finrank_mono_of_fg _ _ fΛ hE
    obtain ⟨y, hy⟩ := hg _ hk
    refine le_trans ?_ (le_hull hk)
    rw [hy.csSup_eq]; exact hy.2 ⟨E, hE, rfl, rfl⟩
  obtain ⟨Λ', f', le2, e, inf⟩ := ax.ext Λ Λ₁ fΛ l1 fun M h1 h2 h3 =>
    ax.le_of_deg (ax.fgOfLe _ _ fΛ h2) h1 h3.symm (d1 ▸ hub ⟨M, h2, h3.trans r1, rfl⟩)
  have s : HeightDescentSituation (deg ι) p n (i + 1) (Pol ι n Λ) Λ Λ₁ Λ' :=
    ⟨f', l1, le2, e, inf, hn, r1, d1.trans hv.symm, hmaj⟩
  have hdeg : ∀ M ∈ heckeTerms p q (n - (i + 1)) Λ',
      deg ι Λ' = deg ι M + (n - (i + 1 : ℕ)) * Real.log q := by
    rintro M ⟨h1, h2, h3⟩
    have := (ax.idx M Λ' f' h2 (ax.rk_between f' h1 h2)).2
    rw [show ri M Λ' = q ^ (n - (i + 1)) from h3, Nat.cast_pow, Real.log_pow,
      Nat.cast_sub (by omega)] at this
    exact this
  have hmem : Λ ∈ heckeTerms p q (n - (i + 1)) Λ' := ⟨s.ple, le2, s.index ax⟩
  have hd' := hdeg Λ hmem
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨i + 1, Λ', by omega, by omega, f', hmem, hd', ?_, fun Λ'' h'' hne => ?_⟩
  · have hm := sSup_le_of ax f'
      (c := fun k => Pol ι n Λ k + ((k - (i + 1) : ℕ) : ℝ) * Real.log q)
      fun E hE => s.deg_le_polygon_add_mul_log ax hP hΓ hE
    rw [s.rk' ax] at hm
    have hb := fun k (hk : k ≤ n) => hull_le hm (concave_add_tsub_mul hP (by nlinarith)) hk
    unfold height
    rw [pol_top ax f' (s.rk' ax), htop, hd']
    refine sum_drop (j := i + 1) (by omega) (by omega) (fun k hk => ?_) ?_
    · have h1 : Pol ι n Λ' k ≤ _ := hb k hk.le
      have h2 := mul_le_mul_of_nonneg_right (natCast_tsub_le_mul_sub_div (j := i + 1) (by omega) hk) hl
      have e1 : (k : ℝ) * (deg ι Λ + (n - (i + 1 : ℕ)) * Real.log q) / n =
        k * deg ι Λ / n + k * ((n : ℝ) - (i + 1 : ℕ)) / n * Real.log q := by ring
      rw [e1]; linarith
    · have h1 : Pol ι n Λ' (i + 1) ≤ _ := hb (i + 1) (by omega)
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h1
      have e1 : ((i + 1 : ℕ) : ℝ) * (deg ι Λ + (n - (i + 1 : ℕ)) * Real.log q) / n =
        (i + 1 : ℕ) * deg ι Λ / n + (i + 1 : ℕ) * ((n : ℝ) - (i + 1 : ℕ)) * (Real.log q / n) := by
        ring
      have h2 : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast (by omega)
      have h3 : (1 : ℝ) ≤ (n : ℝ) - (i + 1 : ℕ) := by
        have : ((i + 1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega)
        linarith
      have h4 : (1 : ℝ) ≤ (i + 1 : ℕ) * ((n : ℝ) - (i + 1 : ℕ)) := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (div_nonneg hl hn0)
      rw [e1]; linarith
  · have hd : deg ι Λ'' = deg ι Λ := by have := hdeg Λ'' h''; linarith
    obtain ⟨h1, h2, -⟩ := h''
    have f'' := ax.fgOfLe _ _ f' h2
    have r'' : finrank O Λ'' = n := (ax.rk_between f' h1 h2).trans (s.rk' ax)
    have hm := sSup_le_of ax f''
      (c := fun k => if k = i + 1 then Pol ι n Λ k - Real.log q else Pol ι n Λ k)
      fun E hE => s.maj'' ax hP hΓ h1 h2 hd hne hE
    rw [r''] at hm
    have hb := fun k (hk : k ≤ n) => hull_le hm (concave_update_sub hP (i + 1) hl fun i' h _ => by
      obtain rfl : i = i' := by omega
      nlinarith) hk
    refine ⟨hd, ?_⟩
    unfold height
    rw [pol_top ax f'' r'', htop, hd]
    refine sum_drop (j := i + 1) (by omega) (by omega) (fun k hk => ?_) ?_
    · have h1 : Pol ι n Λ'' k ≤ _ := hb k hk.le
      split_ifs at h1 <;> linarith
    · have h1 : Pol ι n Λ'' (i + 1) ≤ _ := hb (i + 1) (by omega)
      simp only [if_true] at h1
      linarith

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
