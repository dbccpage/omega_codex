import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.FixedElementsLemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_regularDifferential_two_poles {K F ι : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F] [Fintype ι] {u y : F} {n : ℕ}
    (hn : 1 < n) (d : F →+* F) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hK : ∀ x, d (algebraMap K F x) = algebraMap K F x) (hdu : d u = u)
    (y0 : y ≠ 0) (hy : d y = algebraMap K F ζ * y) {c : ι → K} (hc : Function.Injective c) (e : Option ι → ℤ) (h0 : ∑ i, e i = 0)
    (he : ∀ i, e i ≠ 0 ∧ |e i| < n) (h2 : {i | e i < 0}.ncard = 2) (hz : y ^ n = ∏ t, (u - algebraMap K F (c t)) ^ e (some t)) :
    ∃ f ≠ 0, ∀ f', (f' ∈ K⟮u, y⟯ ∧ IsRegularDifferential (Ω := K) u f') ∧ d (f' * y) = f' * y ↔ ∃ b : K, f' = b • f := by
  have hn0 : 0 < n := by omega
  have hm : ∀ t, u - algebraMap K F (c t) ∈ K⟮u⟯ := fun t => sub_mem (mem_adjoin_simple_self K u) (_root_.algebraMap_mem _ _)
  have hL : y ^ n ∈ K⟮u⟯ := hz ▸ _root_.prod_mem fun t _ => zpow_mem (hm t) _
  have hd : ∀ x ∈ K⟮u⟯, d x = x := fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx => rw [hx, hdu]
    | algebraMap x => exact hK x
    | add x y _ _ h k => rw [map_add, h, k]
    | inv x _ h => rw [map_inv₀, h]
    | mul x y _ _ h k => rw [map_mul, h, k]
  have hu : Transcendental K u := fun h => by
    obtain ⟨x, rfl⟩ := exists_const_eq_of_isAlgebraic h
    rw [adjoin_simple_eq_bot_iff.2 (_root_.algebraMap_mem _ x)] at hL
    obtain ⟨w, hw⟩ := mem_bot.1 hL
    obtain ⟨v, rfl⟩ := exists_const_eq_of_isAlgebraic (K := K) (IsAlgebraic.of_pow hn0 (hw ▸ isAlgebraic_algebraMap w))
    rw [hK] at hy
    exact hζ.ne_one hn (by simpa using (mul_right_cancel₀ y0 ((one_mul _).trans hy)).symm)
  have hne : ∀ t, u - algebraMap K F (c t) ≠ 0 := fun t h => hu (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap _)
  let δ : Option ι → ℕ := fun i => if e i < 0 then 1 else 0
  let a : Option ι → ℕ := fun i => (e i + δ i * n).toNat
  have ha : ∀ i, (a i : ℤ) = e i + δ i * n ∧ 0 < a i ∧ a i < n := fun i => by
    have h1 := he i
    rw [abs_lt] at h1
    simp only [a, δ]
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] <;> omega
  have hδ : ∑ i, δ i = 2 := by
    classical
    rw [← h2, Set.ncard_eq_toFinset_card']
    simp [δ]
  have hs : a none + ∑ t, a (some t) = 2 * n := by
    rw [← Fintype.sum_option, ← hδ]
    zify
    simp [(ha _).1, Finset.sum_add_distrib, h0, Finset.sum_mul, add_mul]
  have h3 := ha none
  set D := ∏ t, (u - algebraMap K F (c t)) ^ δ (some t) with hD
  have DL : D ∈ K⟮u⟯ := _root_.prod_mem fun t _ => pow_mem (hm t) _
  have D0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (hne t)
  have hw : (y * D) ^ n = ∏ t, (u - algebraMap K F (c t)) ^ a (some t) := by
    rw [mul_pow, hz, hD, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← zpow_natCast _ (a _), (ha _).1, zpow_add₀ (hne t), zpow_mul, zpow_natCast, zpow_natCast]
  have hle : K⟮u⟯ ≤ K⟮u, y⟯ := adjoin.mono _ _ _ (by simp)
  have hyM : y ∈ K⟮u, y⟯ := subset_adjoin _ _ (by simp)
  refine ⟨(y * D)⁻¹, inv_ne_zero (mul_ne_zero y0 D0), fun f => ⟨fun ⟨⟨h1, h4⟩, h5⟩ => ?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := const_of_isRegularDifferential hu hn0 (by omega) hw
      (mul_assoc f y D ▸ mul_mem (mem_adjoin_of_fixed_kummer hn0 d hζ hd hy hL (mul_mem h1 hyM) h5) DL) h4
    exact ⟨b, by rw [Algebra.smul_def, ← hb, mul_inv_cancel_right₀ (mul_ne_zero y0 D0)]⟩
  · rintro ⟨b, rfl⟩
    rw [Algebra.smul_def, ← div_eq_mul_inv]
    refine ⟨⟨div_mem (_root_.algebraMap_mem _ _) (mul_mem hyM (hle DL)),
      isRegularDifferential_of_const hu hc hn0 (fun t => (ha _).2.2) (by omega) hw b⟩, hd _ ?_⟩
    rw [show algebraMap K F b / (y * D) * y = algebraMap K F b / D by field_simp]
    exact div_mem (_root_.algebraMap_mem _ _) DL

theorem oneFormForTwoPoles_holds : OneFormForTwoPoles := by
  intro p hp F _ _ _ k u y π d m V _ _ ι g ⟨_, _, _, hπ, hd, y0, _, ζ, hζ, hy⟩ _ N c e h0 he h2 hz
  exact exists_regularDifferential_two_poles (K := Qb p) (Nat.one_lt_pow (by omega) hp.out.one_lt) (d : F →+* F) (ζ := ζ)
    (hζ.map_of_injective (algebraMap k (Qb p)).injective) (fun x => by simpa [hd] using hπ d x)
    (d.commutes ⟨u, mem_adjoin_simple_self k u⟩) y0 hy c.injective e h0 (by exact_mod_cast he) h2 hz
end ProPGrothendieck.AbsoluteGenusZero.N
