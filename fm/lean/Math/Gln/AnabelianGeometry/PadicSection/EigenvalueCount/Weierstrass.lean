import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.DiscDefs
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.DiscRing

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open Polynomial IsLocalRing
open Algebra (adjoin)

variable {K L : Type} [Field K] [Field L] [Algebra K L] {O : ValuationSubring K} {t x f g : L}
  {a c : O} {v : ValuationSubring L}

namespace Weierstrass

theorem algebraMap_coe (a : O) : algebraMap K L a = algebraMap O L a := rfl

theorem left_mem_adjoin : t ∈ adjoin O {t, x} := Algebra.subset_adjoin (.inl rfl)

theorem right_mem_adjoin : x ∈ adjoin O {t, x} := Algebra.subset_adjoin (.inr rfl)

theorem adjoin_left_le : adjoin O {t} ≤ adjoin O {t, x} := Algebra.adjoin_mono (by simp)

theorem exists_eq_aeval_add (hg : g ∈ adjoin O {t, x}) (b : O) :
    ∃ G : O[X], ∃ r ∈ adjoin O {t, x}, g = aeval t G + (x - algebraMap O L b) * r := by
  induction hg using Algebra.adjoin_induction with
  | mem g h =>
    obtain rfl | rfl := h
    exacts [⟨X, 0, zero_mem _, by simp⟩, ⟨C b, 1, one_mem _, by simp⟩]
  | algebraMap a => exact ⟨C a, 0, zero_mem _, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨F, r, hr, rfl⟩, G, s, hs, rfl⟩ := And.intro hf hg
    exact ⟨F + G, r + s, add_mem hr hs, by rw [map_add]; ring⟩
  | mul f g _ h hf hg =>
    obtain ⟨⟨F, r, hr, rfl⟩, G, s, hs, rfl⟩ := And.intro hf hg
    exact ⟨F * G, _, add_mem (mul_mem hr h)
      (mul_mem hs (adjoin_left_le (aeval_mem_adjoin_singleton (p := F) O t))), by rw [map_mul]; ring⟩

theorem exists_taylor (hg : g ∈ adjoin O {t, x}) (a : O) :
    ∃ G : O[X], ∀ b, ∃ r ∈ adjoin O {t, x}, ∃ s ∈ adjoin O {t, x},
      g = algebraMap O L (G.eval b) + ((t - algebraMap O L a) * r + (x - algebraMap O L b) * s) := by
  rw [Set.pair_comm] at hg ⊢
  obtain ⟨G, r, hr, rfl⟩ := exists_eq_aeval_add hg a
  refine ⟨G, fun b => ?_⟩
  obtain ⟨H, e⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := G)
  replace e := congr(aeval x $e)
  simp only [map_sub, map_mul, aeval_C, aeval_X] at e
  exact ⟨r, hr, aeval x H, adjoin_left_le (aeval_mem_adjoin_singleton O x), by linear_combination e⟩

variable (t x c) in
def discRing : Subalgebra O L := (adjoin O {t, x}).saturation
  { carrier := {u | ∃ r ∈ adjoin O {t, x}, 1 + algebraMap O L c * r = u}
    one_mem' := ⟨0, zero_mem _, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
      exact ⟨_, add_mem (add_mem hr hs) (mul_mem (algebraMap_mem _ c) (mul_mem hr hs)), by ring⟩ }
  (by rintro _ ⟨r, hr, rfl⟩; exact Subalgebra.add_mem _ (one_mem _) (mul_mem (algebraMap_mem _ c) hr))

theorem mem_discRing :
    f ∈ discRing t x c ↔ ∃ r ∈ adjoin O {t, x}, (1 + algebraMap O L c * r) * f ∈ adjoin O {t, x} :=
  exists_exists_and_eq_and (q := (· * f ∈ adjoin O {t, x}))

theorem le_discRing : adjoin O {t, x} ≤ discRing t x c := Subalgebra.le_saturation

variable (O t x v) in
structure IsInDisc : Prop where
  mem : ∀ r ∈ adjoin O {t, x}, r ∈ v
  unit : ∀ m ∈ maximalIdeal O, ∀ r ∈ adjoin O {t, x}, v.valuation (1 + algebraMap O L m * r) = 1

theorem mem_of_mem_adjoin (hO : ∀ a, algebraMap O L a ∈ v) (ht : t ∈ v) (hx : x ∈ v) :
    ∀ r ∈ adjoin O {t, x}, r ∈ v :=
  Algebra.adjoin_le (S := ⟨v.toSubsemiring, hO⟩) (Set.pair_subset ht hx)

theorem valuation_const (h : IsDiscPoint O t x a v) {β : O} (hβ : β ≠ 0) :
    v.valuation (algebraMap O L β) = 1 :=
  (Valuation.IsTrivialOn.of_le_one v.valuation fun c : K =>
    (v.valuation_le_one_iff _).2 (h.const c)).eq_one (β : K) (by simpa)

theorem eq_zero_of_mem_nonunits (h : IsDiscPoint O t x a v) {β : O}
    (hβ : algebraMap O L β ∈ v.nonunits) : β = 0 :=
  by_contra fun h0 => (v.mem_nonunits_iff.1 hβ).ne (valuation_const h h0)

theorem isInDisc_of_isDiscPoint (h : IsDiscPoint O t x a v) : IsInDisc O t x v := by
  obtain ⟨b, hb⟩ := h.integral
  have hv : ∀ r ∈ adjoin O {t, x}, r ∈ v := mem_of_mem_adjoin (fun a => h.const a)
    (by simpa using add_mem (v.nonunits_subset h.coord) (h.const a))
    (by simpa using add_mem (v.nonunits_subset hb) (h.const b))
  refine ⟨hv, fun m hm g hg => ?_⟩
  obtain ⟨G, hG⟩ := exists_taylor hg a
  obtain ⟨r, hr, s, hs, rfl⟩ := hG b
  have h1 := valuation_const h (isUnit_one_add_mul hm (G.eval b)).ne_zero
  have h2 := v.mem_nonunits_iff.1 <| mul_mem_nonunits
    (add_mem (mul_mem_nonunits h.coord (hv r hr)) (mul_mem_nonunits hb (hv s hs))) (h.const m)
  rw [← h1, ← v.valuation.map_add_eq_of_lt_left (h2.trans_eq h1.symm)]
  congr 1
  simp only [algebraMap_coe, map_add, map_mul, map_one]
  ring

theorem isInDisc_of_comap_eq (h : v.comap (algebraMap K L) = O) (ht : t ∈ v) (hx : x ∈ v) :
    IsInDisc O t x v := by
  have hO (a : K) : algebraMap K L a ∈ v ↔ a ∈ O := SetLike.ext_iff.1 h a
  have hv := mem_of_mem_adjoin (fun a : O => (hO a).2 a.2) ht hx
  refine ⟨hv, fun m hm r hr => v.valuation.map_one_add_of_lt (mul_mem_nonunits ?_ (hv r hr))⟩
  rwa [← algebraMap_coe, v.mem_nonunits_iff_or, ← map_inv₀, hO, _root_.map_eq_zero,
    ← O.mem_nonunits_iff_or, O.coe_mem_nonunits_iff]

theorem IsInDisc.mem_of_mem_discRing (h : IsInDisc O t x v) (hc : c ∈ maximalIdeal O)
    (hf : f ∈ discRing t x c) : f ∈ v := by
  obtain ⟨r, hr, hf⟩ := mem_discRing.1 hf
  have := (v.valuation_le_one_iff _).2 (h.mem _ hf)
  rwa [map_mul, h.unit c hc r hr, one_mul, v.valuation_le_one_iff] at this

theorem IsInDisc.valuation_eq_one (h : IsInDisc O t x v) (hc : c ∈ maximalIdeal O) {m : O}
    (hm : m ∈ maximalIdeal O) (hf : f ∈ discRing t x c) :
    v.valuation (1 + algebraMap O L m * f) = 1 := by
  obtain ⟨r, hr, hf⟩ := mem_discRing.1 hf
  have h1 := h.unit c hc r hr
  obtain ⟨d, hd, ⟨c, rfl⟩, ⟨m, rfl⟩⟩ := exists_common_dvd hc hm
  refine mul_left_cancel₀ (ne_zero_of_eq_one h1) ?_
  rw [← map_mul, h1, mul_one,
    ← h.unit d hd _ (add_mem (mul_mem (algebraMap_mem _ c) hr) (mul_mem (algebraMap_mem _ m) hf))]
  congr 1
  simp only [map_mul]
  ring

variable (t x c) in
structure IsChartWith : Prop where
  ne_zero : t ≠ 0
  centre : ∃ z, IsDiscPoint O t x 0 z
  small : c ∈ maximalIdeal O
  nilpotent : ∀ a : K, ∃ n : ℕ, (c : K) ^ n * a ∈ O
  equation : ∃ r ∈ adjoin O {t, x}, x = algebraMap O L c * r

namespace IsChartWith
variable (h : IsChartWith t x c)
include h

theorem eq_zero (hf : f ∈ discRing t x c) (e : algebraMap O L a = t * f) : a = 0 := by
  obtain ⟨z, hz⟩ := h.centre
  exact eq_zero_of_mem_nonunits hz <| e ▸ mul_mem_nonunits (by simpa using hz.coord)
    ((isInDisc_of_isDiscPoint hz).mem_of_mem_discRing h.small hf)

theorem sub_ne_zero (a : O) : t - algebraMap O L a ≠ 0 := fun e => by
  obtain rfl : a = 0 := h.eq_zero (one_mem _) (by linear_combination -e)
  exact h.ne_zero (by simpa using e)

theorem exists_approximation (hf : f ∈ discRing t x c) (n : ℕ) :
    ∃ G : O[X], ∃ d ∈ discRing t x c, f - aeval t G = algebraMap O L (c ^ n) * d := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨G, d, hd, e⟩ := ih
    obtain ⟨q, hq, ex⟩ := h.equation
    obtain ⟨r, hr, hg⟩ := mem_discRing.1 hd
    obtain ⟨H, s, hs, eg⟩ := exists_eq_aeval_add hg 0
    refine ⟨G + C (c ^ n) * H, q * s - r * d,
      sub_mem (le_discRing (mul_mem hq hs)) (mul_mem (le_discRing hr) hd), ?_⟩
    simp only [map_add, map_mul, map_pow, map_zero, aeval_C] at e eg ⊢
    linear_combination e + algebraMap O L c ^ n * (eg + s * ex)

theorem exists_aeval_eq_mul (hg : g ∈ adjoin O {t, x}) (h0 : g ≠ 0) :
    ∃ G : O[X], G ≠ 0 ∧ ∃ d ∈ adjoin O {t, x}, aeval t G = g * d := by
  have hA (f : L) : f ∈ adjoin O {t, x} ↔ f ∈ adjoin (adjoin O {t}) {x} :=
    SetLike.ext_iff.1 (Algebra.adjoin_union_eq_adjoin_adjoin O {t} {x}) f
  have hx : IsAlgebraic (adjoin O {t}) x := by
    obtain ⟨⟨z, hz⟩, r, hr, ex⟩ := And.intro h.centre h.equation
    obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ ((hA r).1 hr)
    refine ⟨X - C (algebraMap O _ c) * P, fun e => ?_, by simpa [sub_eq_zero] using ex⟩
    have : 1 + algebraMap O L c * -(P.coeff 1).1 = 0 := by
      simpa [sub_eq_add_neg] using congr((coeff $e 1).1)
    simpa only [this, map_zero, zero_ne_one] using
      (isInDisc_of_isDiscPoint hz).unit c h.small _ (neg_mem (adjoin_left_le (P.coeff 1).2))
  rw [hA] at hg
  obtain ⟨d, hd, q, hq, e⟩ := (Algebra.isAlgebraic_adjoin_singleton_iff.2 hx g hg)
    |>.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero h0)
  obtain ⟨G, hG⟩ := Algebra.adjoin_mem_exists_aeval _ _ q.2
  exact ⟨G, fun h0 => hq (Subtype.ext (by simp [← hG, h0])), d,
    (hA d).2 (Algebra.adjoin_singleton_le hg hd), hG.trans e.symm⟩

variable [IsAlgClosed K]

theorem exists_value (a : O) (hf : f ∈ discRing t x c) :
    ∃ β, ∃ d ∈ discRing t x c, f - algebraMap O L β = (t - algebraMap O L a) * d := by
  obtain ⟨b, q, hq, ex⟩ :
      ∃ b, ∃ q ∈ discRing t x c, x - algebraMap O L b = (t - algebraMap O L a) * q := by
    obtain ⟨g, hg, ex⟩ := h.equation
    obtain ⟨G, hG⟩ := exists_taylor hg a
    obtain ⟨b, hb⟩ := exists_eq_mul_eval h.small G
    obtain ⟨r, hr, s, hs, rfl⟩ := hG b
    refine ⟨b, _, mem_discRing.2 ⟨-s, neg_mem hs, ?_⟩, (mul_div_cancel₀ _ (h.sub_ne_zero a)).symm⟩
    convert mul_mem (algebraMap_mem _ c) hr using 1
    rw [← mul_div_assoc, div_eq_iff (h.sub_ne_zero a)]
    linear_combination ex - (congr(algebraMap O L $hb).trans (map_mul ..))
  have hA {g : L} (hg : g ∈ adjoin O {t, x}) :
      ∃ β, ∃ d ∈ discRing t x c, g = algebraMap O L β + (t - algebraMap O L a) * d := by
    obtain ⟨G, hG⟩ := exists_taylor hg a
    obtain ⟨r, hr, s, hs, rfl⟩ := hG b
    exact ⟨G.eval b, _, add_mem (le_discRing hr) (mul_mem hq (le_discRing hs)), by rw [ex]; ring⟩
  obtain ⟨r, hr, hg⟩ := mem_discRing.1 hf
  obtain ⟨⟨ρ, d, hd, rfl⟩, γ, d', hd', e⟩ := And.intro (hA hr) (hA hg)
  obtain ⟨ε, hε⟩ := (isUnit_one_add_mul h.small ρ).exists_left_inv
  refine ⟨ε * γ, _,
    mul_mem (algebraMap_mem _ ε) (sub_mem hd' (mul_mem (algebraMap_mem _ c) (mul_mem hd hf))), ?_⟩
  replace hε := congr(algebraMap O L $hε)
  simp only [map_mul, map_add, map_one] at hε ⊢
  linear_combination algebraMap O L ε * e - f * hε

theorem isDiscRing : IsDiscRing O (⟨t, le_discRing left_mem_adjoin⟩ : discRing t x c) where
  sub_ne_zero a e := h.sub_ne_zero a (congrArg Subtype.val e)
  centre := fun _ ⟨f, e⟩ => h.eq_zero f.2 (congrArg Subtype.val e)
  value a f := (h.exists_value a f.2).imp fun _ ⟨d, hd, e⟩ => ⟨⟨d, hd⟩, Subtype.ext e⟩
  dense α hα f := by
    obtain ⟨n, hn⟩ := h.nilpotent (α : K)⁻¹
    obtain ⟨G, d, hd, e⟩ := h.exists_approximation f.2 (n + 1)
    have : α * (⟨_, hn⟩ * c) = c ^ (n + 1) := by
      have : (α : K) ≠ 0 := by simpa
      ext; push_cast; field_simp; ring
    refine ⟨⟨_, hn⟩ * c, Ideal.mul_mem_left _ _ h.small, G, ⟨d, hd⟩, Subtype.ext ?_⟩
    simpa [this] using e

theorem exists_point (a : O) : ∃ w, IsDiscPoint O t x a w := by
  let B := (discRing t x c).saturation (Algebra.algebraMapSubmonoid L (nonZeroDivisors O))
    (by rintro _ ⟨α, -, rfl⟩; exact (discRing t x c).algebraMap_mem α)
  have hB : discRing t x c ≤ B := Subalgebra.le_saturation
  let s : B.toSubring := ⟨_, hB (le_discRing (sub_mem left_mem_adjoin (algebraMap_mem _ a)))⟩
  obtain ⟨w, hw, hs⟩ := (Ideal.span {s}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨f, _, ⟨α, hα, rfl⟩, hf⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e : (t - algebraMap O L a) * f = 1 := congrArg Subtype.val e
    refine nonZeroDivisors.ne_zero hα (h.isDiscRing.eq_zero_of_dvd (a := a) ⟨⟨_, hf⟩, Subtype.ext ?_⟩)
    push_cast
    linear_combination -algebraMap O L α * e
  have ht : t - algebraMap O L a ∈ w.nonunits := hs ⟨s, Ideal.mem_span_singleton_self s, rfl⟩
  obtain ⟨b, d, hd, e⟩ := h.exists_value a (le_discRing right_mem_adjoin)
  refine ⟨w, fun γ => ?_, ht, b, by rw [algebraMap_coe, e]; exact mul_mem_nonunits ht (hw (hB hd))⟩
  obtain ⟨⟨β, α⟩, e⟩ := IsLocalization.surj (nonZeroDivisors O) γ
  refine hw ⟨_, ⟨α, α.2, rfl⟩, ?_⟩
  rw [mul_comm, IsScalarTower.algebraMap_apply O K L, ← map_mul, e]
  exact (discRing t x c).algebraMap_mem β

theorem preparation (hg : g ∈ adjoin O {t, x}) (h0 : g ≠ 0) :
    ∃ (n : O →₀ ℤ) (β : O), ∃ m ∈ maximalIdeal O, ∃ b ∈ discRing t x c,
      g = (n.prod fun a i => (t - algebraMap O L a) ^ i) *
        (algebraMap O L β * (1 + algebraMap O L m * b)) := by
  classical
  obtain ⟨G, hG, d, hd, e⟩ := h.exists_aeval_eq_mul hg h0
  obtain ⟨s, β, m, hm, b, e⟩ := h.isDiscRing.preparation (g := ⟨g, le_discRing hg⟩) hG
    ⟨⟨d, le_discRing hd⟩, Subtype.ext (by simpa using e)⟩
  refine ⟨s.toFinsupp.mapRange Nat.cast rfl, β, m, hm, b, b.2, ?_⟩
  rw [Finset.prod_multiset_map_count] at e
  rw [Finsupp.prod_mapRange_index (by simp)]
  simpa [Finsupp.prod] using congrArg Subtype.val e

theorem isDiscUnit {α β m n : O} (hα : α ≠ 0) (hβ : β ≠ 0) (hm : m ∈ maximalIdeal O)
    (hn : n ∈ maximalIdeal O) (hf : f ∈ discRing t x c) (hg : g ∈ discRing t x c) :
    IsDiscUnit O t x (algebraMap O L α * (1 + algebraMap O L m * f) /
      (algebraMap O L β * (1 + algebraMap O L n * g))) where
  valuation_eq_one a w hw := by
    have := isInDisc_of_isDiscPoint hw
    simp [valuation_const hw, hα, hβ, this.valuation_eq_one h.small hm hf,
      this.valuation_eq_one h.small hn hg]
  schwarz a := by
    obtain ⟨γ, d, hd, ef⟩ := h.exists_value a hf
    obtain ⟨δ, d', hd', eg⟩ := h.exists_value a hg
    refine ⟨β * (1 + n * δ) / (α * (1 + m * γ)), fun v hO ht hx => ?_⟩
    have hv := isInDisc_of_comap_eq hO ht hx
    have h1 := hv.unit m hm _ (algebraMap_mem _ γ)
    have h2 := hv.valuation_eq_one h.small hn hg
    have h3 := hv.mem_of_mem_discRing h.small (sub_mem (mul_mem (algebraMap_mem _ ((1 + n * δ) * m)) hd)
      (mul_mem (algebraMap_mem _ ((1 + m * γ) * n)) hd'))
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 h3))
    refine mul_left_cancel₀ (mul_ne_zero (ne_zero_of_eq_one h1) (ne_zero_of_eq_one h2)) ?_
    conv_rhs => rw [h1, h2, one_mul, one_mul]
    simp only [← v.valuation.map_mul]
    congr 1
    replace h1 := v.valuation.ne_zero_iff.1 (ne_zero_of_eq_one h1)
    replace h2 := v.valuation.ne_zero_iff.1 (ne_zero_of_eq_one h2)
    replace hα : algebraMap O L α ≠ 0 := by simpa [← algebraMap_coe]
    replace hβ : algebraMap O L β ≠ 0 := by simpa [← algebraMap_coe]
    simp only [map_div₀, map_mul, map_add, map_one, algebraMap_coe]
    field_simp
    linear_combination (1 + algebraMap O L n * algebraMap O L δ) * algebraMap O L m * ef -
      (1 + algebraMap O L m * algebraMap O L γ) * algebraMap O L n * eg

end IsChartWith

theorem exists_div_eq (hf : f ∈ IntermediateField.adjoin K {t, x}) :
    ∃ g ∈ adjoin O {t, x}, ∃ g' ∈ adjoin O {t, x}, g / g' = f := by
  have : f ∈ Subfield.closure ((adjoin O {t, x}).toSubring : Set L) := by
    refine Subfield.closure_le.2 (Set.union_subset ?_
      (Algebra.subset_adjoin.trans Subfield.subset_closure)) hf
    rintro _ ⟨γ, rfl⟩
    obtain ⟨α, β, -, rfl⟩ := IsFractionRing.div_surjective (A := O) γ
    rw [map_div₀]
    exact div_mem (Subfield.subset_closure ((adjoin O {t, x}).algebraMap_mem α))
      (Subfield.subset_closure ((adjoin O {t, x}).algebraMap_mem β))
  rwa [Subfield.mem_closure_iff, Subring.closure_eq] at this

end Weierstrass

open Weierstrass in
theorem IsDiscChart.hasPreparation [IsAlgClosed K] (h : IsDiscChart O t x) :
    HasPreparation O t x := by
  obtain ⟨c, hc, hn, r, hr, e⟩ := h.equation
  obtain ⟨_, hc⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.1 hc
  have h : IsChartWith t x _ :=
    ⟨h.ne_zero, h.centre, hc, hn, t * r, mul_mem left_mem_adjoin hr, e.trans (mul_assoc ..)⟩
  refine ⟨h.exists_point, fun f hf h0 => ?_⟩
  obtain ⟨g, hg, g', hg', rfl⟩ := exists_div_eq (O := O) hf
  obtain ⟨h0, h0'⟩ := div_ne_zero_iff.1 h0
  obtain ⟨n, β, m, hm, b, hb, rfl⟩ := h.preparation hg h0
  obtain ⟨n', β', m', hm', b', hb', rfl⟩ := h.preparation hg' h0'
  refine ⟨n - n', _, h.isDiscUnit (α := β) (β := β') (fun e => h0 (by simp [e]))
    (fun e => h0' (by simp [e])) hm hm' hb hb', ?_⟩
  rw [mul_div_mul_comm]
  congr 1
  simp only [algebraMap_coe]
  rw [div_eq_iff (left_ne_zero_of_mul h0'),
    ← Finsupp.prod_add_index' (fun _ => zpow_zero _) fun a => zpow_add₀ (h.sub_ne_zero a),
    sub_add_cancel]

end MainClauses.AnabelianReciprocity.PadicSection.Count
