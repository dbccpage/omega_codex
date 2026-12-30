import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Rigidity Module Filter WithZero
open Transfer (Point)
open scoped IntermediateField Pointwise

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsFunctionField k F] {x : F}

theorem linearIndependent_iff_derivative (hx : Transcendental k x) {n : ℕ} {u : Fin (n + 1) → F} (h0 : u 0 ≠ 0) :
    LinearIndependent k u ↔ LinearIndependent k fun i : Fin n => derivative k x (u i.succ / u 0) := by
  have key (c : Fin n → k) : ∑ i, c i • derivative k x (u i.succ / u 0) = 0 ↔
      ∃ a : k, a • u 0 + ∑ i, c i • u i.succ = 0 := by
    simp only [← Derivation.map_smul, ← map_sum, ← smul_div_assoc, ← Finset.sum_div]
    rw [← not_ne_iff, derivative_ne_zero_iff hx, transcendental_iff_notMem_range, not_not, Set.mem_range,
      neg_surjective.exists]
    simp only [eq_div_iff h0, ← Algebra.smul_def, neg_smul, neg_eq_iff_add_eq_zero]
  simp only [Fintype.linearIndependent_iff, key, Fin.sum_univ_succ]
  refine ⟨fun h c ⟨a, e⟩ i => h (Fin.cons a c) e i.succ, fun h c e => ?_⟩
  have := h (fun i => c i.succ) ⟨_, e⟩
  exact Fin.cases (by simpa [this, h0] using e) this

omit [IsAlgClosed k] [CharZero k] in
theorem mem_sections_smul_poles {m : ℕ} {f : F} : f ∈ sections (m • (principalDivisor k x)⁻) ↔
    ∀ v : Place k F, f ∈ v.ring ∨ ∃ h ∈ v.ring, f = h * x ^ m := by
  refine forall_congr' fun v => ?_
  rw [Finsupp.smul_apply, negPart_principalDivisor_apply]
  obtain hx | hx := le_or_gt 0 (v.ord x)
  · rw [max_eq_right (by omega), smul_zero, exp_zero, v.valuation_le_one_iff, iff_self_or]
    exact fun ⟨h, hh, e⟩ => e ▸ mul_mem hh (pow_mem (v.ord_nonneg_iff.1 hx) m)
  have h0 := v.ne_zero_of_ord_ne_zero hx.ne
  rw [max_eq_left (by omega), exp_nsmul, ← v.valuation_eq_exp h0]
  simp only [← v.valuation_le_one_iff]
  refine ⟨fun h => .inr ⟨f / x ^ m, by simpa using div_le_one_of_le₀ h zero_le, by simp [h0]⟩, ?_⟩
  rintro (h | ⟨h, hh, rfl⟩)
  · exact h.trans (one_le_pow₀ (v.one_lt_valuation_iff.2 hx).le)
  · simpa only [map_mul, map_pow] using mul_le_of_le_one_left' hh

theorem finrank_sections_smul_poles (hx : Transcendental k x) {m : ℕ} (hm : 2 * genus k F ≤ m) :
    (finrank k (sections (m • (principalDivisor k x)⁻)) : ℤ) = m * finrank k⟮x⟯ F + 1 - genus k F := by
  have := IsFunctionField.finiteDimensional_adjoin hx
  have := finrank_pos (R := k⟮x⟯) (M := F)
  rw [finrank_sections_of_lt] <;> rw [map_nsmul, degree_negPart_principalDivisor hx, nsmul_eq_mul]
  nlinarith

end

variable {L F : Type} [Field L] [Algebra Qbar L] [Field F] [Algebra L F] {I : Type*} {w : I → Point L}
  {F₀ : I → Type} [∀ i, Field (F₀ i)] [∀ i, Algebra Qbar (F₀ i)]

structure IsGeneral (r : ∀ i, ConstantReduction (w i) F (F₀ i)) (l : Filter I) : Prop where
  mem : ∀ f, ∀ᶠ i in l, f ∈ (r i).ring
  surjective : ∀ i f₀, ∃ f, (r i).Maps f f₀
  exists_transcendental : ∃ x, ∀ᶠ i in l, Transcendental Qbar (r i x)

namespace IsGeneral
variable {r : ∀ i, ConstantReduction (w i) F (F₀ i)} {l l' : Filter I} (h : IsGeneral r l) {f x : F}
include h

theorem mono (hl : l' ≤ l) : IsGeneral r l' :=
  ⟨fun f => hl (h.mem f), h.surjective, h.exists_transcendental.imp fun _ h => hl h⟩

theorem maps (f : F) : ∀ᶠ i in l, (r i).Maps f (r i f) := (h.mem f).mono fun i => (r i).maps

theorem ne_zero (hf : f ≠ 0) : ∀ᶠ i in l, r i f ≠ 0 := by
  filter_upwards [h.maps f, h.maps f⁻¹] with i h₁ h₂ using left_ne_zero_of_mul_eq_one (h₁.mul_eq_one hf h₂)

theorem map_mul (a b : F) : ∀ᶠ i in l, r i (a * b) = r i a * r i b := by
  filter_upwards [h.maps a, h.maps b] with i ha hb using (ha.mul hb).eq

variable [IsFunctionField L F] [∀ i, IsFunctionField Qbar (F₀ i)]

theorem forall_place {Q : ∀ i, Place Qbar (F₀ i) → Prop}
    (H : ∀ l' ≤ l, ∀ (v₀ : ∀ i, Place Qbar (F₀ i)) (v : Place L F),
      (∀ f ∈ v.ring, ∀ᶠ i in l', r i f ∈ (v₀ i).ring) → ∀ᶠ i in l', Q i (v₀ i)) :
    ∀ᶠ i in l, ∀ v, Q i v := by
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  have h := h.mono hU
  have (i : I) : ∃ v, Q i v → ∀ v, Q i v := by
    by_cases hQ : ∀ v, Q i v
    · exact ⟨Classical.arbitrary _, fun _ => hQ⟩
    · exact (not_forall.1 hQ).imp fun _ h h' => (h h').elim
  choose v₀ hv using this
  let V : ValuationSubring F :=
    { carrier := {f | ∀ᶠ i in U, ∃ f₀ ∈ (v₀ i).ring, (r i).Maps f f₀}
      mul_mem' ha hb := (ha.and hb).mono fun _ ⟨⟨_, a, a'⟩, _, b, b'⟩ => ⟨_, mul_mem a b, a'.mul b'⟩
      add_mem' ha hb := (ha.and hb).mono fun _ ⟨⟨_, a, a'⟩, _, b, b'⟩ => ⟨_, add_mem a b, a'.add b'⟩
      neg_mem' ha := Eventually.mono ha fun _ ⟨_, a, a'⟩ => ⟨_, neg_mem a, a'.neg⟩
      one_mem' := .of_forall fun i => ⟨_, one_mem _, (r i).maps_one⟩
      zero_mem' := .of_forall fun i => ⟨_, zero_mem _, (r i).maps_zero⟩
      mem_or_inv_mem' f := U.eventually_or.1 <| (h.maps f).mono fun i hf => by
        by_cases hm : r i f ∈ (v₀ i).ring
        · exact .inl ⟨_, hm, hf⟩
        · exact .inr ⟨_, ((v₀ i).ring.mem_or_inv_mem _).resolve_left hm, hf.inv fun e => hm (e ▸ zero_mem _)⟩ }
  obtain ⟨v, hV⟩ : ∃ v : Place L F, v.ring ≤ V := by
    by_cases hV : V = ⊤
    · exact ⟨Classical.arbitrary _, hV ▸ le_top⟩
    · exact ⟨⟨V, hV, fun c => (h.mem (algebraMap L F c)).mono fun i hc =>
        ⟨_, (v₀ i).algebraMap_mem _, (r i).maps_const ((r i).mem_of_algebraMap_mem hc)⟩⟩, le_rfl⟩
  exact (H U hU v₀ v fun f hf => Eventually.mono (hV hf) fun i ⟨_, a, a'⟩ => a'.eq ▸ a).mono hv

variable [IsAlgClosed L] [CharZero L]

theorem transcendental (hf : Transcendental L f) : ∀ᶠ i in l, Transcendental Qbar (r i f) := by
  obtain ⟨x, hx⟩ := h.exists_transcendental
  filter_upwards [hx, h.maps x, h.maps f, eventually_imp_distrib_left.2
    fun hx : Transcendental L x => h.ne_zero ((derivative_ne_zero_iff hx).2 hf)] with i hx mx mf h0
  rw [← derivative_ne_zero_iff hx, ← (mf.derivative mx hx).eq]
  exact h0 (mx.transcendental hx)

theorem map_derivative (hx : Transcendental L x) (f : F) :
    ∀ᶠ i in l, r i (derivative L x f) = derivative Qbar (r i x) (r i f) := by
  filter_upwards [h.transcendental hx, h.maps x, h.maps f] with i hx mx mf using (mf.derivative mx hx).eq

theorem linearIndependent {n : ℕ} {u : Fin n → F} (hu : LinearIndependent L u) :
    ∀ᶠ i in l, LinearIndependent Qbar (r i ∘ u) := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := L) (F := F)
  induction n with
  | zero => exact .of_forall fun _ => linearIndependent_empty_type
  | succ n ih =>
    filter_upwards [ih ((linearIndependent_iff_derivative hx (hu.ne_zero 0)).1 hu), h.ne_zero (hu.ne_zero 0),
      eventually_all.2 fun j => h.maps (u j), h.transcendental hx, h.maps x] with i hi h0 mu hx mx
    rw [linearIndependent_iff_derivative hx h0]
    simpa only [Function.comp_def, (((mu _).div (mu 0) h0).derivative mx hx).eq] using hi

theorem finrank_sections_le {D : Divisor L F} {D₀ : ∀ i, Divisor Qbar (F₀ i)}
    (H : ∀ f ∈ sections D, ∀ᶠ i in l, r i f ∈ sections (D₀ i)) :
    ∀ᶠ i in l, finrank L (sections D) ≤ finrank Qbar (sections (D₀ i)) := by
  let b := finBasis L (sections D)
  filter_upwards [h.linearIndependent (b.linearIndependent.map' _ (Submodule.ker_subtype _)),
    eventually_all.2 fun j => H _ (b j).2] with i hi hm
  simpa using (LinearIndependent.of_comp (sections (D₀ i)).subtype
    (v := fun j => (⟨r i (b j), hm j⟩ : sections (D₀ i))) hi).fintype_card_le_finrank

theorem genus_le : ∀ᶠ i in l, genus L F ≤ genus Qbar (F₀ i) := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := L) (F := F)
  suffices ∀ f ∈ sections (1 • canonicalDivisor L x), ∀ᶠ i in l, r i f ∈ sections (1 • canonicalDivisor Qbar (r i x)) by
    filter_upwards [h.finrank_sections_le this, h.transcendental hx] with i hi hx'
    rwa [one_smul, one_smul, finrank_sections_canonicalDivisor hx, finrank_sections_canonicalDivisor hx'] at hi
  refine fun f hf => ((h.transcendental hx).and (h.forall_place fun l' hl v₀ v hv => ?_)).mono
    fun i hi => (mem_sections_smul_canonicalDivisor hi.1).2 hi.2
  have h := h.mono hl
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have ht' := v.transcendental_of_ord_ne_zero (f := t) (by omega)
  filter_upwards [hv _ ((mem_sections_smul_canonicalDivisor hx).1 hf v t ht), hv t (v.ord_nonneg_iff.1 (by omega)),
    h.map_mul f (derivative L t x), h.map_derivative ht' x, h.transcendental ht'] with i h₁ h₂ e₁ e₂ ht s hs
  rw [pow_one, e₁, e₂] at h₁
  rw [pow_one, ← derivative_mul_derivative ht, ← mul_assoc]
  exact mul_mem h₁ ((v₀ i).derivative_mem hs h₂)

theorem genus_eq [l.NeBot] {g : ℕ} (hg : ∀ i, genus Qbar (F₀ i) = g) : genus L F = g := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := L) (F := F)
  have (f) (hf : f ∈ sections ((2 * g) • (principalDivisor L x)⁻)) :
      ∀ᶠ i in l, r i f ∈ sections ((2 * g) • (principalDivisor Qbar (r i x))⁻) := by
    simp only [mem_sections_smul_poles] at hf ⊢
    refine h.forall_place fun l' hl v₀ v hv => ?_
    obtain hf | ⟨a, ha, rfl⟩ := hf v
    · exact (hv f hf).mono fun _ => .inl
    · filter_upwards [hv a ha, hl (h.maps a), hl (h.maps x)] with i ha ma mx
      exact .inr ⟨_, ha, (ma.mul (mx.pow _)).eq⟩
  refine (eventually_const (f := l)).1 ?_
  filter_upwards [h.genus_le, h.finrank_sections_le this, h.transcendental hx, h.maps x] with i h₁ h₂ hx' mx
  have h₃ := mx.finrank_le hx' (h.surjective i)
  have := hg i
  zify at h₂
  rw [finrank_sections_smul_poles hx (by omega), finrank_sections_smul_poles hx' (by omega)] at h₂
  exact le_antisymm (by omega) (by push_cast at h₂; nlinarith)

theorem exists_smul_eq {G : Type} [Group G] [MulSemiringAction G F] [SMulCommClass G L F]
    [∀ i, MulSemiringAction G (F₀ i)] [∀ i, SMulCommClass G Qbar (F₀ i)]
    (hG : ∀ i (γ : G) f f₀, (r i).Maps f f₀ → (r i).Maps (γ • f) (γ • f₀)) {v : Place L F} {γ : G}
    (hγ : γ • v = v) : ∀ᶠ i in l, ∃ v₀ : Place Qbar (F₀ i), γ • v₀ = v₀ := by
  classical
  obtain ⟨n, hn⟩ := exists_gt (2 * genus L F)
  obtain ⟨y, hy, hv⟩ := exists_mem_sections_valuation_eq (D := .single v n) (by simp; omega) v
  replace hv : v.ord y = -n := by simp [Place.ord, hv]
  replace hy (v' : Place L F) (h : v' ≠ v) : y ∈ v'.ring :=
    v'.valuation_le_one_iff.1 (by simpa [h.symm] using hy v')
  have hy' := v.transcendental_of_ord_ne_zero (f := y) (by omega)
  have hd : (principalDivisor L y)⁻ = .single v n := Finsupp.ext fun v' => by
    obtain rfl | h := eq_or_ne v' v
    · simp [negPart_principalDivisor_apply, hv]
    · simpa [negPart_principalDivisor_apply, h.symm] using v'.ord_nonneg_iff.2 (hy v' h)
  have hdeg := degree_negPart_principalDivisor hy'
  rw [hd, Finsupp.degree_single] at hdeg
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have key : ∀ᶠ i in l, ∀ v₀ : Place Qbar (F₀ i), v₀.ord (r i y) < 0 →
      v₀.ord (r i y) ≤ -n ∧ (γ • v₀).ord (r i y) = v₀.ord (r i y) := by
    refine h.forall_place fun l' hl v₀ v' H => ?_
    have h := h.mono hl
    obtain hne | rfl := ne_or_eq v' v
    · exact (H y (hy v' hne)).mono fun i hi h => (h.not_ge ((v₀ i).ord_nonneg_iff.2 hi)).elim
    have hle (a b : F) (ha : v'.ord a = -n) (hb : v'.ord b = -n) :
        ∀ᶠ i in l', (v₀ i).ord (r i b) ≤ (v₀ i).ord (r i a) := by
      have a0 := v'.ne_zero_of_ord_ne_zero (f := a) (by omega)
      have b0 := v'.ne_zero_of_ord_ne_zero (f := b) (by omega)
      filter_upwards [H (a * b⁻¹) (v'.ord_nonneg_iff.1 (by simp [v'.ord_mul a0 (inv_ne_zero b0), ha, hb])),
        h.maps a, h.maps b, h.ne_zero a0, h.ne_zero b0] with i hi ma mb a0 b0
      rw [(ma.mul (mb.inv b0)).eq, ← Place.ord_nonneg_iff, Place.ord_mul _ a0 (inv_ne_zero b0)] at hi
      simpa using hi
    have h₁ : v'.ord (t⁻¹ ^ n) = -n := by simp [ht]
    have h₂ : v'.ord (γ⁻¹ • y) = -n := by rwa [← Place.smul_ord, hγ]
    filter_upwards [hle _ _ hv h₁, hle _ _ h₁ hv, hle _ _ hv h₂, hle _ _ h₂ hv, h.maps t⁻¹, h.maps y]
      with i a b c d mt my hi
    rw [Place.smul_ord, ← (hG i _ _ _ my).eq]
    rw [(mt.pow n).eq, Place.ord_pow] at a b
    have : (v₀ i).ord (r i t⁻¹) < 0 := by nlinarith
    exact ⟨by nlinarith, by omega⟩
  filter_upwards [key, h.transcendental hy', h.maps y] with i key hy my
  obtain ⟨v₀, h₀⟩ := Place.exists_notMem hy
  rw [← Place.ord_nonneg_iff, not_le] at h₀
  obtain ⟨h₁, h₂⟩ := key v₀ h₀
  refine ⟨v₀, by_contra fun hne => ?_⟩
  have h₃ := Place.sum_neg_ord_le_finrank_adjoin (x := r i y) (s := {γ • v₀, v₀}) (by simp [h₂, h₀])
  have := my.finrank_le hy (h.surjective i)
  rw [Finset.sum_pair hne] at h₃
  omega

end IsGeneral
end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
