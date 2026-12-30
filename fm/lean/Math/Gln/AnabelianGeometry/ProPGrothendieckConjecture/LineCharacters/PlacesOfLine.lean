import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open Polynomial IntermediateField ProPGrothendieck.FinitelyGeneratedFields

variable {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] [IsAlgClosed A]

theorem adjoin_simple_induction_linear (u : Ω) (P : Ω → Prop) (h1 : ∀ c, P (algebraMap A Ω c)) (h2 : ∀ c, P (u + algebraMap A Ω c))
    (h3 : ∀ x y, P x → P y → P (x * y)) (h4 : ∀ x, P x → P x⁻¹) (x : Ω) (hx : x ∈ A⟮u⟯) : P x := by
  have k : ∀ f : A[X], P (aeval u f) := fun f => by
    have hf : f.Splits := IsAlgClosed.splits f
    unfold Splits at hf
    induction hf using Submonoid.closure_induction with
    | mem g hg =>
      rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simpa using h1 a
      · simpa using h2 a
    | one => simpa using h1 1
    | mul f g _ _ a b => rw [map_mul]; exact h3 _ _ a b
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff A _).1 hx
  rw [div_eq_mul_inv]
  exact h3 _ _ (k f) (h4 _ (k g))

theorem transcendental_of_forall_algebraMap_ne {x : Ω} (h : ∀ a, algebraMap A Ω a ≠ x) : Transcendental A x := fun e => by
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one A x
    (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible e.isIntegral))
  exact h a ha

theorem isAlgebraic_adjoin_simple_of_trdeg_le_one (hd : Algebra.trdeg A Ω ≤ 1) {x : Ω} (h : ∀ a, algebraMap A Ω a ≠ x) : Algebra.IsAlgebraic A⟮x⟯ Ω := by
  have h1 : AlgebraicIndependent A fun _ : Unit => x := (algebraicIndependent_unique_type_iff).2 (transcendental_of_forall_algebraMap_ne h)
  have h2 := (h1.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hd)).isAlgebraic_field
  rwa [Set.range_const] at h2

variable (V : ValuationSubring Ω) (hA : ∀ c : A, algebraMap A Ω c ∈ V)
include hA

omit [IsAlgClosed A] in
theorem valuation_algebraMap_const_eq_one {c : A} (hc : c ≠ 0) : V.valuation (algebraMap A Ω c) = 1 :=
  valuation_eq_one_of_mem_of_inv_mem₉ V ((_root_.map_ne_zero _).2 hc) (hA c) (by rw [← map_inv₀]; exact hA _)

omit [IsAlgClosed A] in
theorem valuation_add_algebraMap_eq_one {u : Ω} (hu : V.valuation u < 1) {c : A} (hc : c ≠ 0) : V.valuation (u + algebraMap A Ω c) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ (by rwa [valuation_algebraMap_const_eq_one V hA hc]), valuation_algebraMap_const_eq_one V hA hc]

omit [IsAlgClosed A] in
theorem algebraMap_ne_of_valuation_lt_one {u : Ω} (h0 : u ≠ 0) (hu : V.valuation u < 1) (a : A) : algebraMap A Ω a ≠ u := by
  rintro rfl
  rw [valuation_algebraMap_const_eq_one V hA fun h => h0 (by rw [h, map_zero])] at hu
  exact lt_irrefl _ hu

theorem exists_valuation_add_algebraMap_lt_one (hd : Algebra.trdeg A Ω ≤ 1) (hV : V ≠ ⊤) (x : Ω) (hx : x ∈ V) :
    ∃ a : A, V.valuation (x + algebraMap A Ω a) < 1 := by
  by_contra! H
  have := isAlgebraic_adjoin_simple_of_trdeg_le_one hd (x := x) fun a ha => by simpa [← ha] using H (-a)
  have k : ∀ y ∈ A⟮x⟯, y ∈ V ∧ y⁻¹ ∈ V := adjoin_simple_induction_linear x _ (fun c => ⟨hA c, by rw [← map_inv₀]; exact hA _⟩)
    (fun c => ⟨add_mem hx (hA c), by
      rw [← V.valuation_le_one_iff, map_inv₀]; exact inv_le_one_of_one_le₀ (H c)⟩)
    (fun y z a b => ⟨mul_mem a.1 b.1, by rw [mul_inv]; exact mul_mem a.2 b.2⟩) fun y a => ⟨a.2, by simpa using a.1⟩
  refine hV (eq_top_iff.2 fun y _ => ?_)
  have h1 : IsIntegral V y := IsIntegral.map_of_comp_eq ((A⟮x⟯.val.toRingHom).codRestrict V fun z => (k z z.2).1)
    (RingHom.id Ω) rfl (Algebra.IsAlgebraic.isAlgebraic (R := A⟮x⟯) y).isIntegral
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  exact z.2

theorem exists_algEquiv_preserving_place [CharZero A] [IsAlgClosed Ω] (hd : Algebra.trdeg A Ω ≤ 1) {u : Ω} (h0 : u ≠ 0) (hu : V.valuation u < 1)
    (s : Ω →+* Ω) (hs : ∀ c, ∃ b, s (algebraMap A Ω c) = algebraMap A Ω b) (su : V.valuation (s u) = V.valuation u) :
    ∃ d : Ω ≃ₐ[A⟮u⟯] Ω, ∀ x, s (d x) ∈ V ↔ x ∈ V := by
  have := isAlgebraic_adjoin_simple_of_trdeg_le_one hd (algebraMap_ne_of_valuation_lt_one V hA h0 hu)
  have : IsAlgClosure A⟮u⟯ Ω := ⟨inferInstance, this⟩
  have : CharZero A⟮u⟯ := algebraRat.charZero _
  have hb : ∀ c ≠ 0, ∃ b ≠ 0, s (algebraMap A Ω c) = algebraMap A Ω b := fun c hc => by
    obtain ⟨b, e⟩ := hs c
    refine ⟨b, ?_, e⟩
    rintro rfl
    simp [hc] at e
  have k : ∀ y ∈ A⟮u⟯, V.valuation (s y) = V.valuation y := by
    refine adjoin_simple_induction_linear u _ (fun c => ?_) (fun c => ?_) (fun y z a b => by simp only [map_mul, a, b])
      fun y a => by simp only [map_inv₀, a]
    · by_cases hc : c = 0
      · simp [hc]
      obtain ⟨b, b0, e⟩ := hb c hc
      rw [e, valuation_algebraMap_const_eq_one V hA hc, valuation_algebraMap_const_eq_one V hA b0]
    · by_cases hc : c = 0
      · simp [hc, su]
      obtain ⟨b, b0, e⟩ := hb c hc
      rw [map_add, e, valuation_add_algebraMap_eq_one V hA hu hc, valuation_add_algebraMap_eq_one V hA (su ▸ hu) b0]
  refine (cj A⟮u⟯ Ω V (V.comap s)).1 ?_
  ext y
  simp only [ValuationSubring.mem_comap]
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff]
  exact (congrArg (· ≤ 1) (k y y.2)).symm.to_iff

theorem exists_parameter_adjoin_eq (hd : Algebra.trdeg A Ω ≤ 1) (hV : V ≠ ⊤) {t : Ω} (ht : Transcendental A t) :
    ∃ u, u ≠ 0 ∧ V.valuation u < 1 ∧ A⟮u⟯ = A⟮t⟯ := by
  by_cases h : t ∈ V
  · obtain ⟨a, ha⟩ := exists_valuation_add_algebraMap_lt_one V hA hd hV t h
    refine ⟨_, fun e => ht ?_, ha, le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)⟩
    · rw [eq_neg_of_add_eq_zero_left e]; exact (isAlgebraic_algebraMap a).neg
    · exact add_mem (mem_adjoin_simple_self A t) (IntermediateField.algebraMap_mem _ a)
    · simpa using sub_mem (mem_adjoin_simple_self A (t + algebraMap A Ω a)) (IntermediateField.algebraMap_mem _ a)
  · refine ⟨t⁻¹, inv_ne_zero fun e => h (e ▸ V.zero_mem), ?_,
      le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)⟩
    · rw [← V.valuation_le_one_iff, not_le] at h
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    · exact inv_mem (mem_adjoin_simple_self A t)
    · simpa using inv_mem (mem_adjoin_simple_self A t⁻¹)

theorem exists_valuation_eq_of_inertia_fixes_root [CharZero A] [IsAlgClosed Ω] (hd : Algebra.trdeg A Ω ≤ 1) (hV : V ≠ ⊤) {u : Ω} (h0 : u ≠ 0)
    (hu : V.valuation u < 1) (r : Ω) (hr : r ≠ 0) (n : ℕ) (hn : n ≠ 0) (hx : r ^ n ∈ A⟮u⟯)
    (H : ∀ g : Ω ≃ₐ[A⟮u⟯] Ω, In V g → g r = r) : ∃ y ∈ A⟮u⟯, V.valuation r = V.valuation y := by
  have := isAlgebraic_adjoin_simple_of_trdeg_le_one hd (algebraMap_ne_of_valuation_lt_one V hA h0 hu)
  have : IsAlgClosure A⟮u⟯ Ω := ⟨inferInstance, this⟩
  have : CharZero A⟮u⟯ := algebraRat.charZero _
  have : NeZero n := ⟨hn⟩
  have v0 : V.valuation u ≠ 0 := (_root_.map_ne_zero _).2 h0
  have kk : ∀ y ∈ A⟮u⟯, y ≠ 0 → ∃ k : ℤ, V.valuation y = V.valuation u ^ k := by
    refine adjoin_simple_induction_linear u _ (fun c h => ⟨0, ?_⟩) (fun c _ => ?_) (fun y z a b h => ?_) fun y a h => ?_
    · rw [zpow_zero, valuation_algebraMap_const_eq_one V hA ((_root_.map_ne_zero _).1 h)]
    · by_cases hc : c = 0
      · exact ⟨1, by simp [hc]⟩
      · exact ⟨0, by rw [zpow_zero, valuation_add_algebraMap_eq_one V hA hu hc]⟩
    · obtain ⟨i, a⟩ := a (left_ne_zero_of_mul h)
      obtain ⟨j, b⟩ := b (right_ne_zero_of_mul h)
      exact ⟨i + j, by rw [map_mul, a, b, zpow_add₀ v0]⟩
    · obtain ⟨i, a⟩ := a fun e => h (by rw [e, inv_zero])
      exact ⟨-i, by rw [map_inv₀, a, zpow_neg]⟩
  obtain ⟨k, hk⟩ := kk _ hx (pow_ne_zero _ hr)
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hn)
  have r0 : ρ ≠ 0 := fun e => h0 (by rw [e, zero_pow hn])
  have rv : V.valuation ρ < 1 := by rw [map_pow] at hu; exact (pow_lt_one_iff hn).1 hu
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A n
  have z0 := hζ.ne_zero hn
  have zv : V.valuation (algebraMap A Ω ζ * ρ) = V.valuation ρ := by rw [map_mul, valuation_algebraMap_const_eq_one V hA z0, one_mul]
  have := isAlgebraic_adjoin_simple_of_trdeg_le_one hd (algebraMap_ne_of_valuation_lt_one V hA r0 rv)
  obtain ⟨s, s1, s2⟩ := exists_ringHom_extension_transcendental_eq ρ (transcendental_of_forall_algebraMap_ne (algebraMap_ne_of_valuation_lt_one V hA r0 rv)) (algebraMap A Ω) (algebraMap A Ω ζ * ρ)
    (algebraMap_ne_of_valuation_lt_one V hA (mul_ne_zero ((_root_.map_ne_zero _).2 z0) r0) (zv ▸ rv))
  obtain ⟨d, hd'⟩ := exists_algEquiv_preserving_place V hA hd r0 rv s (fun c => ⟨c, s1 c⟩) (s2 ▸ zv)
  have d1 : ∀ c, s (d (algebraMap A Ω c)) = algebraMap A Ω c := fun c =>
    (congrArg s (d.commutes (algebraMap A _ c))).trans (s1 c)
  have d2 : s (d ρ) = algebraMap A Ω ζ * ρ := (congrArg s (d.commutes (AdjoinSimple.gen A ρ))).trans s2
  obtain ⟨g, hg⟩ := exists_algEquiv_comp_eq_of_eq_on_base (E := A⟮ρ ^ n⟯) (RingHom.id Ω) (s.comp d.toRingEquiv.toRingHom) (ringHom_eq_on_adjoin_simple₂ _ _ _ d1 (by
    change s (d _) = ρ ^ n
    rw [map_pow, map_pow, d2, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]))
  replace hg : ∀ x, g x = s (d x) := hg
  have gv := (cj _ Ω V V).2 g fun x => by rw [hg]; exact hd' x
  have gi : In V g := fun x hx => by
    obtain ⟨a, ha⟩ := exists_valuation_add_algebraMap_lt_one V hA hd hV x hx
    have : g x - x = g (x + algebraMap A Ω a) - (x + algebraMap A Ω a) := by rw [map_add, hg (algebraMap _ _ _), d1]; ring
    rw [this]
    exact Valuation.map_sub_lt _ ((gv _).symm ▸ ha) ha
  have w1 : V.valuation (ρ ^ k / r) = 1 := by
    rw [← pow_eq_one_iff_left hn, ← map_pow, div_pow, map_div₀, hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, map_zpow₀, div_self (zpow_ne_zero _ v0)]
  have w2 := gi _ ((V.valuation_le_one_iff _).1 w1.le)
  have w3 : g (ρ ^ k / r) - ρ ^ k / r = algebraMap A Ω (ζ ^ k - 1) * (ρ ^ k / r) := by
    rw [map_div₀, H g gi, map_zpow₀, hg, d2, mul_zpow, map_sub, map_zpow₀, map_one]; ring
  rw [w3, map_mul, w1, mul_one] at w2
  have w4 : ζ ^ k = 1 := by
    by_contra e
    rw [valuation_algebraMap_const_eq_one V hA (sub_ne_zero.2 e)] at w2
    exact lt_irrefl _ w2
  obtain ⟨m, rfl⟩ := (hζ.zpow_eq_one_iff_dvd k).1 w4
  refine ⟨(ρ ^ n) ^ m, zpow_mem (mem_adjoin_simple_self A _) m, ?_⟩
  rw [map_div₀, div_eq_one_iff_eq ((_root_.map_ne_zero _).2 hr), zpow_mul, zpow_natCast] at w1
  exact w1.symm

end ProPGrothendieck.FreeGroupTowers
