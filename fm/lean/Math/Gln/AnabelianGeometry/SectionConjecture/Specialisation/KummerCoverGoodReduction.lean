import Gln.AnabelianGeometry.SectionConjecture.Specialisation.StabilisersKummerCovers

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
open scoped IntermediateField Classical
open Filter Module

section sums
variable {α : Type} {A B : α →₀ ℤ} {a b : ℤ}

theorem sum_cmp (h : ∀ w, a * A w ≤ b * B w) : a * A.sum (fun _ n => n) ≤ b * B.sum (fun _ n => n) ∧
    (b * B.sum (fun _ n => n) ≤ a * A.sum (fun _ n => n) → ∀ w, a * A w = b * B w) := by
  have hA : a * A.sum (fun _ n => n) = ∑ w ∈ A.support ∪ B.support, a * A w := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => rfl, Finset.mul_sum]
  have hB : b * B.sum (fun _ n => n) = ∑ w ∈ A.support ∪ B.support, b * B w := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl, Finset.mul_sum]
  rw [hA, hB]
  have h1 := Finset.sum_le_sum (s := A.support ∪ B.support) fun w _ => h w
  refine ⟨h1, fun h2 w => ?_⟩
  by_cases hw : w ∈ A.support ∪ B.support
  · exact (Finset.sum_eq_sum_iff_of_le fun w _ => h w).1 (h1.antisymm h2) w hw
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hw
    simp [hw.1, hw.2]

theorem one_le_right (h : 0 < a * b) (ha : 0 < a) : 1 ≤ b := (mul_pos_iff_of_pos_left ha).1 h
end sums

section curve
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isIntegral_of_mem_V {t y : F} {m : ℕ} (h : y ∈ V k t m) : IsIntegral (Algebra.adjoin k {t}) y := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.1
  | zero => exact isIntegral_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

theorem transcendental_of_ord (hRR : RiemannRochStatement) [IsAlgClosed k] (hF : IsCurve k F) (w : Place k F) {f : F} (h : ord w.1 f = 1) :
    Transcendental k f := fun ha => by
  obtain ⟨a, rfl⟩ := hF.const f ha
  have := (ord_nonneg_iff ((hRR k F hF).isDiscreteValuationRingPlace w) _).2 (w.2.mem a⁻¹)
  rw [map_inv₀, ord_inv] at this
  omega

theorem adjoin_inv (t : F) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
  · exact inv_mem (IntermediateField.mem_adjoin_simple_self k t)
  · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)

theorem exists_zeros (hRR : RiemannRochStatement) [IsAlgClosed k] (hF : IsCurve k F) {f : F} (hf : Transcendental k f) :
    ∃ D : Place k F →₀ ℤ, (∀ w, D w = max 0 (ord w.1 f)) ∧ D.sum (fun _ n => n) = finrank k⟮f⟯ F := by
  obtain ⟨-, D, h1, h2⟩ := (hRR k F hF).poles f⁻¹ (fun h => hf (IsAlgebraic.inv_iff.1 h))
  exact ⟨D, fun w => by rw [h1, ord_inv, neg_neg], by rw [h2, adjoin_inv]⟩
end curve

variable {Ω κ F F' : Type} [Field Ω] [IsAlgClosed Ω] [Field κ] [IsAlgClosed κ] [Field F] [Field F'] [Algebra Ω F] [Algebra κ F']
  {ρ : Red Ω κ} {R : Red F F'} {t : F} {t' : F'}

theorem const_transcendental (h : R.Const ρ t t') : Transcendental Ω t := fun ha => by
  obtain ⟨a, rfl⟩ := h.curve.const t ha
  have h1 : a ∈ ρ.W := by rw [← h.above.1]; exact h.sends.1
  exact h.transcendental (sends_unique (h.above.2 _ _ (sends_of_mem h1)) h.sends ▸ isAlgebraic_algebraMap _)

theorem i0_one (h0 : I0) (h : R.Const ρ t t') : GaussExtensionsValuationTheory Ω κ F ρ t 1 (fun _ => F') (fun _ => R) (fun _ => t') :=
  h0 Ω κ F ρ t 1 _ _ _ h.curve (const_transcendental h) (fun _ => h) fun _ _ _ => Subsingleton.elim _ _

theorem i1_one (h1 : I1) (h : R.Const ρ t t') (hd : finrank κ⟮t'⟯ F' = finrank Ω⟮t⟯ F) {g g' : ℕ} (hg : genus Ω F = g)
    (hg' : genus κ F' = g') : ConstantReductionGenusInequality Ω κ F ρ t 1 (fun _ => F') (fun _ => R) (fun _ => t') g (fun _ => g') :=
  h1.main Ω κ F ρ t 1 _ _ _ g _ h.curve (const_transcendental h) (fun _ => h) (fun _ _ _ => Subsingleton.elim _ _)
    (by simpa using hd) hg fun _ => hg'

theorem isIntegral_self {k : Type} [Field k] [Algebra k F] (t : F) : IsIntegral (Algebra.adjoin k {t}) t :=
  isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem value_t (hRR : RiemannRochStatement) (h : R.Const ρ t t') (η : Place Ω F) (x : Place κ F') (ht : t ∈ η.1) (hs : R.SpecialisesTo₃ ρ t η.1 x.1) :
    (∃ a ∈ ρ.W, t - algebraMap Ω F a ∈ η.1.nonunits) ∧ t' ∈ x.1 := by
  obtain ⟨a, ha⟩ := (hRR Ω F h.curve).value η t ht
  obtain ⟨a', h1, h2⟩ := hs t t' a (isIntegral_self t) h.sends ha
  exact ⟨⟨a, h1.1, ha⟩, by simpa using add_mem (x.1.nonunits_subset h2) (x.2.mem a')⟩

structure IsKummerCoverFunction (R : Red F F') (η : Place Ω F) (x y : Place κ F') (n : ℕ) (h : F) (h' : F') : Prop where
  sends : R.Sends h h'
  zero : h ∈ η.1.nonunits
  pole (w : Place Ω F) : ord w.1 h ≤ 0 → (n : ℤ) ∣ ord w.1 h
  ord_x_eq_one : ord x.1 h' = 1
  aty : (n : ℤ) ∣ ord y.1 h'
  simple (w : Place κ F') : ord w.1 h' ≤ 1
  degree : finrank κ⟮h'⟯ F' = finrank Ω⟮h⟯ F

theorem exists_isKummerCoverFunction (hRR : RiemannRochStatement) (hB : Basics) (hBe : Bertini) (h0 : I0) (h1 : I1) (hR : R.Good ρ t t') (η : Place Ω F)
    (x y : Place κ F') (hxy : x ≠ y) (ht : t ∈ η.1) (hs : R.SpecialisesTo₃ ρ t η.1 x.1) {n : ℕ} (hn : n ≠ 0) : ∃ h h', IsKummerCoverFunction R η x y n h h' := by
  have hF := hR.curve
  have hF' : IsCurve κ F' := ((i0_one h0 hR.toConst).curve 0).1
  have r := hRR Ω F hF
  have r' := hRR κ F' hF'
  have htt := const_transcendental hR.toConst
  obtain ⟨g, hg, -⟩ := r.riemannRoch
  have hg' := hR.genus.trans hg
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ((hBe κ F' t' x y hF' hR.transcendental (value_t hRR hR.toConst η x ht hs).2 hxy).and
    ((i1_one h1 hR.toConst hR.degree hg hg').onto (by simp)))
  obtain ⟨⟨h', hx, hy, hw⟩, hon⟩ := hm₀ (n * m₀) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  set m := n * m₀ with hm
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hnm : (n : ℤ) ∣ m := by rw [hm]; simp
  have hp' : ∀ w : Place κ F', max 0 (-ord w.1 h') = m * max 0 (-ord w.1 t') ∧ ord w.1 h' ≤ 1 ∧
      m * min 0 (ord w.1 t') ≤ ord w.1 h' := fun w => by
    by_cases h : t' ∈ w.1
    · have h2 := (ord_nonneg_iff (r'.isDiscreteValuationRingPlace w) _).2 h
      rw [max_eq_left (neg_nonpos.2 h2), min_eq_left h2]
      rcases (hw w).1 h with h3 | h3 <;> simp [h3]
    · have h2 := (not_le.1 (mt (ord_nonneg_iff (r'.isDiscreteValuationRingPlace w) _).1 h)).le
      have h3 := mul_nonpos_of_nonneg_of_nonpos hm0 h2
      rw [(hw w).2 h, max_eq_right (neg_nonneg.2 h2), min_eq_right h2, max_eq_right (neg_nonneg.2 h3)]
      exact ⟨by ring, by omega, le_rfl⟩
  have hV := (hB.dimV Ω F t g hF htt hg).2.2 m
  obtain ⟨h₀, hV₀, hs₀⟩ := hon (fun _ => h') fun _ =>
    ((hB.dimV κ F' t' g hF' hR.transcendental hg').2.2 m h').2 (Or.inr fun w => (hp' w).2.2)
  have hη : h₀ ∈ η.1 := by
    rcases (hV h₀).1 hV₀ with rfl | h
    · exact zero_mem _
    · have := h η
      rw [min_eq_left ((ord_nonneg_iff (r.isDiscreteValuationRingPlace η) _).2 ht), mul_zero] at this
      exact (ord_nonneg_iff (r.isDiscreteValuationRingPlace η) _).1 this
  obtain ⟨a, ha⟩ := r.value η h₀ hη
  obtain ⟨a', ha1, ha2⟩ := hs h₀ h' a (isIntegral_of_mem_V hV₀) (hs₀ 0) ha
  have hh0 : h' ≠ 0 := fun h => by simp [h, ord_zero] at hx
  obtain rfl : a' = 0 := const_eq_zero x.2 (by
    simpa using sub_mem ((ord_pos_iff (r'.isDiscreteValuationRingPlace x) hh0).1 (by omega)) ha2)
  have hsd : R.Sends (h₀ - algebraMap Ω F a) h' := by simpa using sends_sub (hs₀ 0) (hR.above.2 _ _ ha1)
  have hVa : h₀ - algebraMap Ω F a ∈ V Ω t m := sub_mem hV₀ ((hV _).2 (Or.inr fun w =>
    (mul_nonpos_of_nonneg_of_nonpos hm0 (min_le_left _ _)).trans ((ord_nonneg_iff (r.isDiscreteValuationRingPlace w) _).2 (w.2.mem a))))
  set h := h₀ - algebraMap Ω F a
  have hc : R.Const ρ h h' := { hR.toConst with sends := hsd, transcendental := transcendental_of_ord hRR hF' x hx }
  have hle : finrank κ⟮h'⟯ F' ≤ finrank Ω⟮h⟯ F := by simpa using (i0_one h0 hc).le
  obtain ⟨-, D, hD, hDs⟩ := r.poles h (const_transcendental hc)
  obtain ⟨-, T, hT, hTs⟩ := r.poles t htt
  obtain ⟨-, D', hD', hDs'⟩ := r'.poles h' hc.transcendental
  obtain ⟨-, T', hT', hTs'⟩ := r'.poles t' hR.transcendental
  have c' := (sum_cmp (A := T') (B := D') (a := m) (b := 1) fun w => by rw [hD', hT', (hp' w).1, one_mul]).1
  have c := sum_cmp (A := D) (B := T) (a := 1) (b := m) fun w => by
    rw [hD, hT, one_mul]
    refine max_le (mul_nonneg hm0 (le_max_left _ _)) ?_
    rcases (hV h).1 hVa with h2 | h2
    · exact (hh0 (sends_unique hsd (h2 ▸ sends_zero))).elim
    · have := h2 w
      rw [← neg_zero, max_neg_neg]
      linarith
  rw [hTs', hDs', hR.degree] at c'
  rw [hTs, hDs] at c
  refine ⟨h, h', hsd, ha, fun w hw => ?_, hx, ?_, fun w => (hp' w).2.1, by have := c.1; omega⟩
  · have := c.2 (by omega) w
    rw [hD, max_eq_right (neg_nonneg.2 hw), one_mul] at this
    exact dvd_neg.1 (this ▸ hnm.mul_right _)
  · have := (hp' y).1
    rw [max_eq_right (neg_nonneg.2 hy)] at this
    exact dvd_neg.1 (this ▸ hnm.mul_right _)

variable {L L' : Type} [Field L] [Field L'] [Algebra F L] [Algebra Ω L] [IsScalarTower Ω F L] [Algebra F' L'] [Algebra κ L']
  [IsScalarTower κ F' L'] [FiniteDimensional F L] {S : Red L L'}

theorem const_up (hB : Basics) (h : R.Const ρ t t') (onto : Function.Surjective S.r)
    (above : S.Over R (algebraMap F L) (algebraMap F' L')) : S.Const ρ (algebraMap F L t) (algebraMap F' L' t') where
  onto₀ := h.onto₀
  onto := onto
  above := by rw [IsScalarTower.algebraMap_eq Ω F L, IsScalarTower.algebraMap_eq κ F' L']; exact over_trans h.above above
  curve := (hB.index Ω F L h.curve).1
  sends := above.2 _ _ h.sends
  transcendental := (transcendental_algebraMap_iff (algebraMap F' L').injective).2 h.transcendental

theorem finite_up (hB : Basics) (h0 : I0) (h : R.Good ρ t t') (onto : Function.Surjective S.r)
    (above : S.Over R (algebraMap F L) (algebraMap F' L')) : FiniteDimensional F' L' ∧ finrank F' L' ≤ finrank F L := by
  have i := i0_one h0 (const_up hB h.toConst onto above)
  have := (i.curve 0).2
  have h1 : 0 < finrank κ⟮algebraMap F' L' t'⟯ L' := finrank_pos
  have h2 : finrank κ⟮algebraMap F' L' t'⟯ L' ≤ finrank Ω⟮algebraMap F L t⟯ L := by simpa using i.le
  rw [finrank_tower] at h1
  rw [finrank_tower, finrank_tower, ← h.degree] at h2
  exact ⟨Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left h1), Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_mul_pos_right h1)⟩

theorem lifts_up (hB : Basics) (h0 : I0) [IsGalois F L] (h : R.Good ρ t t') (onto : Function.Surjective S.r)
    (above : S.Over R (algebraMap F L) (algebraMap F' L')) (hn : (finrank F L : κ) ≠ 0)
    (unique : ∀ W : ValuationSubring L, W.comap (algebraMap F L) = R.W → W = S.W) : ∃ e, Lifts R L L' S e := by
  obtain ⟨_, hle⟩ := finite_up hB h0 h onto above
  refine exists_lifts h.onto onto above unique (fun y hy => ?_) hle (by simpa using (map_ne_zero (algebraMap κ L')).2 hn)
  obtain ⟨a, y', h1, h2⟩ := (i0_one h0 (const_up hB h.toConst onto above)).scale 0 y hy
  exact ⟨algebraMap Ω F a, y', h1, by rwa [← IsScalarTower.algebraMap_apply]⟩

theorem kummer_good (hRR : RiemannRochStatement) (hHu : Hurwitz) (hB : Basics) (h0 : I0) (h1 : I1) [CharZero Ω] [IsGalois F L] (hR : R.Good ρ t t')
    {η : Place Ω F} {x y : Place κ F'} {n : ℕ} (hn : (n : κ) ≠ 0) {h : F} {h' : F'} (H : IsKummerCoverFunction R η x y n h h')
    (onto : Function.Surjective S.r) (above : S.Over R (algebraMap F L) (algebraMap F' L')) {z : L} (hz : z ^ n = algebraMap F L h)
    (hle : finrank F L ≤ n) (hgen : ∀ σ : L ≃ₐ[F] L, σ z = z → σ = 1) :
    finrank F L = n ∧ finrank F' L' = n ∧ (∃ e, Lifts R L L' S e) ∧ S.Good ρ (algebraMap F L t) (algebraMap F' L' t') ∧
      (∀ w : ValuationSubring L, w.comap (algebraMap F L) = η.1 → Nat.card (stab F w) = n) ∧
      ∀ w : ValuationSubring L', w.comap (algebraMap F' L') = y.1 → stab F' w = ⊥ := by
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hF := hR.curve
  have hF' : IsCurve κ F' := ((i0_one h0 hR.toConst).curve 0).1
  obtain ⟨_, hle'⟩ := finite_up hB h0 hR onto above
  have hc := const_up hB hR.toConst onto above
  have hsh := above.2 _ _ H.sends
  obtain ⟨z', hsz⟩ : ∃ z', S.Sends z z' := ⟨_, sends_of_mem (mem_of_pow_mem hn0 (hz ▸ hsh.1))⟩
  have hz' : z' ^ n = algebraMap F' L' h' := sends_unique (sends_pow hsz n) (hz ▸ hsh)
  have hge := le_finrank hz' H.ord_x_eq_one
  have hd : finrank F L = n := by omega
  have hd' : finrank F' L' = n := by omega
  have hdeg : finrank κ⟮algebraMap F' L' t'⟯ L' = finrank Ω⟮algebraMap F L t⟯ L := by
    rw [finrank_tower, finrank_tower, hd, hd', hR.degree]
  obtain ⟨e, he⟩ := lifts_up hB h0 hR onto above (hd ▸ hn) fun W hW => by
    obtain ⟨_, hj⟩ := (i0_one h0 hc).all (by simpa using hdeg) 0 W (by
      ext ⟨a, ha⟩
      rw [adjoin_algebraMap] at ha
      obtain ⟨b, -, rfl⟩ := ha
      exact SetLike.ext_iff.1 (hW.trans above.1.symm) b)
    exact hj
  have := he.galois
  obtain ⟨hL, hi⟩ := hB.index Ω F L hF
  obtain ⟨hL', hi'⟩ := hB.index κ F' L' hF'
  obtain ⟨g, hg, -⟩ := (hRR Ω F hF).riemannRoch
  obtain ⟨g₁, hg₁, -⟩ := (hRR Ω L hL).riemannRoch
  obtain ⟨g₁', hg₁', -⟩ := (hRR κ L' hL').riemannRoch
  obtain ⟨A, hA, -, hAs⟩ := hHu Ω F L g g₁ hF hg hg₁
  obtain ⟨A', hA', hAs', -⟩ := hHu κ F' L' g g₁' hF' (hR.genus.trans hg) hg₁'
  replace hAs := hAs inferInstance
  have hI : (g₁' : ℤ) ≤ g₁ := by simpa using (i1_one h1 hc hdeg hg₁ hg₁').le
  have hch := const_up hB ({ hR.toConst with sends := H.sends, transcendental := transcendental_of_ord hRR hF' x H.ord_x_eq_one } :
    R.Const ρ h h') onto above
  obtain ⟨Z, hZ, hZs⟩ := exists_zeros hRR hL (const_transcendental hch)
  obtain ⟨Z', hZ', hZs'⟩ := exists_zeros hRR hL' hch.transcendental
  have hram : ∀ w : Place Ω L, (ram F w.1 : ℤ) ≤ n := fun w => by
    rw [← (hB.galois Ω F L hF w).1, ← hd, ← IsGalois.card_aut_eq_finrank]
    exact_mod_cast Subgroup.card_le_card_group _
  have c := sum_cmp (A := A) (B := Z) (a := n) (b := n - 1) fun w => by
    rw [hA, hZ]
    obtain ⟨h2, h3, h4⟩ := hi w
    by_cases h5 : ord (w.1.comap (algebraMap F L)) h ≤ 0
    · have h6 : stab F w.1 = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun σ hσ =>
        hgen σ (kummer_fix hRR hB hF w hn0 hz (H.pole ⟨_, h3⟩ h5) hσ)
      rw [← (hB.galois Ω F L hF w).1, h6]
      simpa using mul_nonneg (sub_nonneg.2 hn1) (le_max_left _ _)
    · have h6 : 0 < ord w.1 (algebraMap F L h) := by rw [h4]; exact mul_pos (by exact_mod_cast h2) (not_le.1 h5)
      rw [max_eq_right h6.le]
      rw [← hz, ord_pow] at h6 ⊢
      have h7 : 1 ≤ ord w.1 z := one_le_right h6 (by omega)
      have h8 := hram w
      have h9 : (ram F w.1 : ℤ) - 1 ≤ (n - 1) * ord w.1 z := by nlinarith
      nlinarith
  have c' := (sum_cmp (A := Z') (B := A') (a := n - 1) (b := n) fun w => by
    rw [hA', hZ']
    obtain ⟨h2, h3, h4⟩ := hi' w
    have h2' : (1 : ℤ) ≤ ram F' w.1 := by exact_mod_cast h2
    rcases le_or_gt (ord w.1 (algebraMap F' L' h')) 0 with h5 | h5
    · rw [max_eq_left h5]; nlinarith
    · have h6 := H.simple ⟨_, h3⟩
      have h7 := h4 h'
      have h8 : 0 < ord (w.1.comap (algebraMap F' L')) h' := one_le_right (h7 ▸ h5) (by omega)
      have h9 : ord (w.1.comap (algebraMap F' L')) h' = 1 := le_antisymm h6 h8
      rw [h9, mul_one] at h7
      rw [max_eq_right h5.le, h7]
      rw [← hz', ord_pow] at h5 h7
      have h10 : 1 ≤ ord w.1 z' := one_le_right h5 (by omega)
      nlinarith).1
  rw [hZs', finrank_tower, H.degree, hd'] at c'
  rw [hZs, finrank_tower, hd] at c
  rw [hd] at hAs
  rw [hd'] at hAs'
  have hAA : A.sum (fun _ n => n) ≤ A'.sum (fun _ n => n) := le_of_mul_le_mul_left (c.1.trans c') (by omega)
  have hAA' : A'.sum (fun _ n => n) = A.sum (fun _ n => n) := by omega
  refine ⟨hd, hd', ⟨e, he⟩, ⟨hc, hdeg, ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hg₁, hg₁', show g₁' = g₁ by omega]
  · have hp : IsPlace Ω w := isPlace_of_comap (F := F) (hw ▸ η.2)
    have h2 := c.2 (hAA' ▸ c') ⟨w, hp⟩
    have h6 : 0 < ord w (algebraMap F L h) := (ord_pos_iff ((hRR Ω L hL).isDiscreteValuationRingPlace ⟨w, hp⟩) (const_transcendental hch).ne_zero).2
      ((mem_nonunits_comap _ _).1 (hw ▸ H.zero))
    rw [hA, hZ, max_eq_right h6.le] at h2
    rw [← hz, ord_pow] at h6 h2
    have h7 : 1 ≤ ord w z := one_le_right h6 (by omega)
    have h8 := hram ⟨w, hp⟩
    have h9 : (ram F w : ℤ) - 1 = (n - 1) * ord w z := mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) (by rw [h2]; ring)
    rw [(hB.galois Ω F L hF ⟨w, hp⟩).1]
    have : (n : ℤ) ≤ ram F w := by nlinarith
    exact_mod_cast le_antisymm h8 this
  · have hp : IsPlace κ w := isPlace_of_comap (F := F') (hw ▸ y.2)
    refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
    have h2 := kummer_fix hRR hB hF' ⟨w, hp⟩ hn0 hz' (by rw [hw]; exact H.aty) hσ
    have h3 : F'⟮z'⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top (by
      rw [IntermediateField.finrank_top', hd']
      exact le_finrank (z := IntermediateField.AdjoinSimple.gen F' z') (Subtype.ext hz') H.ord_x_eq_one)
    have h4 : F'⟮z'⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      exact fun f hf => Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer _ z' from h2) hf
    ext a
    exact (IntermediateField.mem_fixedField_iff _ _).1 (h4 (h3 ▸ IntermediateField.mem_top)) σ (Subgroup.mem_zpowers σ)

end SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
