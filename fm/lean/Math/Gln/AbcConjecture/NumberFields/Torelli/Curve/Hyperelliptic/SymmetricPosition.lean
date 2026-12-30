import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Module (finrank)

namespace SymmetricJacobianPosition

section Group

variable {X A : Type} [AddCommGroup A]

private theorem mem_sums_zero (φ : X → A) (a : A) : a ∈ sums φ 0 ↔ a = 0 := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [Multiset.card_eq_zero.1 hT]
    simp
  · rintro rfl
    exact ⟨0, by simp, by simp⟩

private theorem mem_sums_add_const (φ : X → A) (b : A) (m : ℕ) (a : A) :
    a ∈ sums (fun P => φ P + b) m ↔ a - m • b ∈ sums φ m := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T, hT, ?_⟩
    simp [Multiset.sum_map_add, hT]
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, ?_⟩
    simp [Multiset.sum_map_add, hT, h]

private theorem mem_sums_const_sub (φ : X → A) (b : A) (m : ℕ) (a : A) :
    a ∈ sums (fun P => b - φ P) m ↔ m • b - a ∈ sums φ m := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T, hT, ?_⟩
    simp [Multiset.sum_map_sub, hT]
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, ?_⟩
    simp [Multiset.sum_map_sub, hT, h]

variable [UptoRiemann] {g : ℕ} (M : Sys X A (g + 1))

private theorem add_mem_sums_iff (a : A) :
    (∀ y ∈ sums M.φ g, y + a ∈ sums M.φ g) ↔ a = 0 := by
  rw [← mem_sums_zero M.φ a, M.mem_iff (r := 0) (m := g) (zero_add g) a]
  exact forall₂_congr fun y _ => by rw [add_comm y a]

private theorem neg_mem_sums_iff (d : A) (hd : ∀ a, a ∈ sums M.φ g ↔ d - a ∈ sums M.φ g) :
    (∀ a ∈ sums M.φ g, -a ∈ sums M.φ g) ↔ d = 0 := by
  rw [← add_mem_sums_iff M d]
  exact forall₂_congr fun y _ => by rw [hd, sub_neg_eq_add, add_comm d y]

private theorem neg_mem_sums_add_const (b : A) (hb : (2 * g) • b = -M.k) (a : A)
    (ha : a ∈ sums (fun P => M.φ P + b) g) : -a ∈ sums (fun P => M.φ P + b) g := by
  rw [mem_sums_add_const] at ha ⊢
  rw [M.symm]
  have : M.k - (-a - g • b) = (a - g • b) + (M.k + (2 * g) • b) := by
    rw [two_mul, add_nsmul]
    abel
  rwa [this, hb, add_neg_cancel, add_zero]

private theorem neg_mem_sums_add_const_iff (hS : ∀ a ∈ sums M.φ g, -a ∈ sums M.φ g) (b : A) :
    (∀ a ∈ sums (fun P => M.φ P + b) g, -a ∈ sums (fun P => M.φ P + b) g) ↔ (2 * g) • b = 0 := by
  simp only [mem_sums_add_const]
  constructor
  · intro h
    rw [← add_mem_sums_iff M]
    intro y hy
    have h1 := hS _ (h (y + g • b) (by rwa [add_sub_cancel_right]))
    have : -(-(y + g • b) - g • b) = y + (2 * g) • b := by
      rw [two_mul, add_nsmul]
      abel
    rwa [this] at h1
  · intro h0 a ha
    have : -a - g • b = -(a - g • b) - (2 * g) • b := by
      rw [two_mul, add_nsmul]
      abel
    rw [this, h0, sub_zero]
    exact hS _ ha

private theorem neg_mem_sums_const_sub_iff (hS : ∀ a ∈ sums M.φ g, -a ∈ sums M.φ g) (b : A) :
    (∀ a ∈ sums (fun P => b - M.φ P) g, -a ∈ sums (fun P => b - M.φ P) g) ↔ (2 * g) • b = 0 := by
  simp only [mem_sums_const_sub]
  constructor
  · intro h
    rw [← neg_eq_zero, ← add_mem_sums_iff M]
    intro y hy
    have h1 := hS _ (h (g • b - y) (by rwa [sub_sub_cancel]))
    have : -(g • b - -(g • b - y)) = y + -((2 * g) • b) := by
      rw [two_mul, add_nsmul]
      abel
    rwa [this] at h1
  · intro h0 a ha
    have : g • b - -a = -(g • b - a) + (2 * g) • b := by
      rw [two_mul, add_nsmul]
      abel
    rw [this, h0, add_zero]
    exact hS _ ha

end Group

section Torus

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W}

omit [FiniteDimensional ℂ W] in
private theorem sym_iff [UptoRiemann] {X : Type} (ψ : X → W ⧸ Λ) (Z : Set W)
    (hZ : ∀ y, y ∈ Z ↔ ∃ P, (y : W ⧸ Λ) = ψ P) :
    Sym Λ Z ↔ ∀ a ∈ sums ψ (finrank ℂ W - 1), -a ∈ sums ψ (finrank ℂ W - 1) := by
  have hmk : ∀ {m : ℕ} (f : Fin m → W), ((∑ i, f i : W) : W ⧸ Λ) = ∑ i, (f i : W ⧸ Λ) :=
    fun f => map_sum (QuotientAddGroup.mk' Λ) f _
  constructor
  · intro h a ha
    obtain ⟨P, rfl⟩ := (mem_sums ψ _ a).1 ha
    choose y hy using fun i => QuotientAddGroup.mk_surjective (ψ (P i))
    obtain ⟨y', hy', hs⟩ := h y fun i => (hZ _).2 ⟨P i, hy i⟩
    choose Q hQ using fun i => (hZ _).1 (hy' i)
    refine (mem_sums ψ _ _).2 ⟨Q, ?_⟩
    have h0 := (QuotientAddGroup.eq_zero_iff _).2 hs
    rw [QuotientAddGroup.mk_add, hmk, hmk] at h0
    simp only [hy, hQ] at h0
    exact eq_neg_of_add_eq_zero_right h0
  · intro h y hy
    choose P hP using fun i => (hZ _).1 (hy i)
    obtain ⟨Q, hQ⟩ := (mem_sums ψ _ _).1 (h _ ((mem_sums ψ _ _).2 ⟨P, rfl⟩))
    choose y' hy' using fun i => QuotientAddGroup.mk_surjective (ψ (Q i))
    refine ⟨y', fun i => (hZ _).2 ⟨Q i, hy' i⟩, ?_⟩
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, hmk, hmk]
    simp only [hP, hy', hQ]
    exact add_neg_cancel _

end Torus

end SymmetricJacobianPosition

open SymmetricJacobianPosition in
theorem curveSymmetryLemmas_holds : CurveSymmetryLemmasOf := by
  classical
  intro _
  refine ⟨fun hθ W _ _ _ Λ c hP hm h2 => ?_⟩
  have : DiscreteTopology Λ := hP.1
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (M := W) (by omega)
  obtain ⟨s, hs⟩ := hθ W Λ hP
  obtain ⟨g, hg⟩ : ∃ g, finrank ℂ W = g + 1 := ⟨finrank ℂ W - 1, by omega⟩
  obtain ⟨M, hφ, hk⟩ := Curve.Theory.sys (hm.theory hs.level) hm hg
  have hg1 : finrank ℂ W - 1 = g := by omega
  have hg2 : 2 * finrank ℂ W - 2 = 2 * g := by omega
  have hpos : 0 < g := by omega
  have himg : ∀ y, y ∈ c.image ↔ ∃ P, (y : W ⧸ Λ) = M.φ P := fun y => by
    simp [hφ, Curve.image, Curve.cl, QuotientAddGroup.eq_iff_sub_mem]
  have hadd : ∀ e y : W, y ∈ (· + e) '' c.image ↔ ∃ P, (y : W ⧸ Λ) = M.φ P + (e : W ⧸ Λ) := by
    intro e y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨P, hP⟩ := (himg z).1 hz
      exact ⟨P, by rw [QuotientAddGroup.mk_add, hP]⟩
    · rintro ⟨P, hP⟩
      refine ⟨y - e, (himg _).2 ⟨P, ?_⟩, sub_add_cancel y e⟩
      rw [QuotientAddGroup.mk_sub, hP, add_sub_cancel_right]
  have hsub : ∀ e y : W, y ∈ (e - ·) '' c.image ↔ ∃ P, (y : W ⧸ Λ) = (e : W ⧸ Λ) - M.φ P := by
    intro e y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨P, hP⟩ := (himg z).1 hz
      exact ⟨P, by rw [QuotientAddGroup.mk_sub, hP]⟩
    · rintro ⟨P, hP⟩
      refine ⟨e - y, (himg _).2 ⟨P, ?_⟩, sub_sub_cancel e y⟩
      rw [QuotientAddGroup.mk_sub, hP, sub_sub_cancel]
  have hsym : Sym Λ c.image ↔ ∀ a ∈ sums M.φ g, -a ∈ sums M.φ g := by
    rw [sym_iff M.φ _ himg, hg1]
  have hmk : ∀ (n : ℕ) (e : W), n • e ∈ Λ ↔ n • (e : W ⧸ Λ) = 0 := fun n e => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hsum : ∀ T : Multiset c.C, (T.map M.φ).sum = ((c.sum T : W) : W ⧸ Λ) := by
    intro T
    rw [hφ, Curve.sum, ← QuotientAddGroup.mk'_apply, map_multiset_sum, Multiset.map_map]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (-M.k)
    have h2g : ((2 * g : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * g ≠ 0)
    refine ⟨((2 * g : ℕ) : ℂ)⁻¹ • w, ?_⟩
    rw [sym_iff _ _ (hadd _), hg1]
    refine neg_mem_sums_add_const M _ ?_
    rw [← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h2g, hw]
  · intro e he
    rw [← QuotientAddGroup.eq_zero_iff, ← add_mem_sums_iff M]
    rintro y ⟨T, hT, rfl⟩
    obtain ⟨P, hPT⟩ := Multiset.card_pos_iff_exists_mem.1 (hT ▸ hpos)
    obtain ⟨Q, hQ⟩ := (himg _).1 (he ⟨c.x P, (himg _).2 ⟨P, by rw [hφ]; rfl⟩, rfl⟩)
    refine ⟨Q ::ₘ T.erase P, by rw [Multiset.card_cons, Multiset.card_erase_of_mem hPT, Nat.pred_eq_sub_one]; omega, ?_⟩
    conv_rhs => rw [← Multiset.cons_erase hPT]
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ← hQ,
      QuotientAddGroup.mk_add, hφ]
    simp only [Curve.cl]
    abel
  · intro hS e
    rw [hsym] at hS
    rw [sym_iff _ _ (hadd _), sym_iff _ _ (hsub _), hg1, hg2, hmk,
      neg_mem_sums_add_const_iff M hS, neg_mem_sums_const_sub_iff M hS]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro t κ ht hκ
    have hone : ∀ a ∈ sums M.φ g, -(((2 • κ : W) : W ⧸ Λ)) - a ∈ sums M.φ g := by
      rintro a ⟨T, hT, rfl⟩
      have hz : t (-(c.sum T) - κ) = 0 := by
        refine (hκ.theta _).2 ⟨T, by omega, ?_⟩
        rw [show -(c.sum T) - κ + c.sum T + κ = 0 by abel]
        exact zero_mem _
      rw [← ht.2.2.2] at hz
      obtain ⟨T', hT', hΛ⟩ := (hκ.theta _).1 hz
      refine ⟨T', by omega, ?_⟩
      have hw : c.sum T' - (-(2 • κ) - c.sum T) = -(-(c.sum T) - κ) + c.sum T' + κ := by
        rw [two_nsmul]
        abel
      rw [hsum, hsum, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_sub,
        QuotientAddGroup.eq_iff_sub_mem, hw]
      exact hΛ
    rw [hsym, neg_mem_sums_iff M _ fun a => ⟨hone a, fun h => by
      simpa using hone _ h⟩, neg_eq_zero, QuotientAddGroup.eq_zero_iff]
  · intro a D hD
    rw [hsym, neg_mem_sums_iff M _ M.symm, hk a D hD, QuotientAddGroup.eq_zero_iff]

end AbcNumberFields.Torelli
