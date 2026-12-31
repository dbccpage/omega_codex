import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.IsometricExtension
noncomputable section

section Ultra
variable {S : Type} [NormedAddCommGroup S] [IsUltrametricDist S]

theorem n_sub_of_lt {a b : S} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max a (-b)
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le le_rfl h.le)
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem n_sub_max {a b : S} (h : ‖a‖ ≠ ‖b‖) : ‖a - b‖ = max ‖a‖ ‖b‖ := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [norm_sub_rev, n_sub_of_lt h1, max_eq_right h1.le]
  · rw [n_sub_of_lt h1, max_eq_left h1.le]

theorem n_sub_le (a b c : S) : ‖a - b‖ ≤ max ‖c - b‖ ‖c - a‖ := by
  have := IsUltrametricDist.norm_add_le_max (c - b) (-(c - a))
  rw [norm_neg] at this
  have e : c - b + -(c - a) = a - b := by abel
  rwa [e] at this

end Ultra

variable {E₁ K : Type} [NormedField E₁] [NormedField K]

def IsIsometricSubring (H : Subring (E₁ × K)) : Prop := ∀ x : E₁ × K, x ∈ H → ‖x.1‖ = ‖x.2‖

theorem graph {H : Subring (E₁ × K)} (hH : IsIsometricSubring H) {x : E₁} {y y' : K} (h1 : (x, y) ∈ H)
    (h2 : (x, y') ∈ H) : y = y' := by
  have := hH _ (H.sub_mem h1 h2)
  rw [Prod.mk_sub_mk, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

open Classical in
def fn (H : Subring (E₁ × K)) (x : E₁) : K := if h : ∃ y : K, (x, y) ∈ H then h.choose else 0

theorem fn_mem {H : Subring (E₁ × K)} {x : E₁} (h : ∃ y : K, (x, y) ∈ H) : (x, fn H x) ∈ H := by
  unfold fn; rw [dif_pos h]; exact h.choose_spec

theorem fn_eq {H : Subring (E₁ × K)} (hH : IsIsometricSubring H) {x : E₁} {y : K} (h : (x, y) ∈ H) : fn H x = y :=
  graph hH (fn_mem ⟨y, h⟩) h

theorem fn_norm {H : Subring (E₁ × K)} (hH : IsIsometricSubring H) {x : E₁} (h : ∃ y : K, (x, y) ∈ H) :
    ‖fn H x‖ = ‖x‖ := (hH _ (fn_mem h)).symm

def isometricSubfieldHom {H : Subring (E₁ × K)} (hH : IsIsometricSubring H) (D : Subfield E₁)
    (hD : ∀ x : E₁, x ∈ D → ∃ y : K, (x, y) ∈ H) : D →+* K where
  toFun x := fn H x
  map_one' := fn_eq hH (show ((1 : E₁), (1 : K)) ∈ H from H.one_mem)
  map_mul' x y := fn_eq hH (show ((x : E₁) * y, fn H x * fn H y) ∈ H from
    H.mul_mem (fn_mem (hD x x.2)) (fn_mem (hD y y.2)))
  map_zero' := fn_eq hH (show ((0 : E₁), (0 : K)) ∈ H from H.zero_mem)
  map_add' x y := fn_eq hH (show ((x : E₁) + y, fn H x + fn H y) ∈ H from
    H.add_mem (fn_mem (hD x x.2)) (fn_mem (hD y y.2)))

theorem isometricSubfieldHom_apply {H : Subring (E₁ × K)} (hH : IsIsometricSubring H) (D : Subfield E₁)
    (hD : ∀ x : E₁, x ∈ D → ∃ y : K, (x, y) ∈ H) (x : D) : isometricSubfieldHom hH D hD x = fn H x := rfl

def isometricTotalHom {H : Subring (E₁ × K)} (hH : IsIsometricSubring H) (hD : ∀ x : E₁, ∃ y : K, (x, y) ∈ H) : E₁ →+* K where
  toFun x := fn H x
  map_one' := fn_eq hH (show ((1 : E₁), (1 : K)) ∈ H from H.one_mem)
  map_mul' x y := fn_eq hH (show (x * y, fn H x * fn H y) ∈ H from
    H.mul_mem (fn_mem (hD x)) (fn_mem (hD y)))
  map_zero' := fn_eq hH (show ((0 : E₁), (0 : K)) ∈ H from H.zero_mem)
  map_add' x y := fn_eq hH (show (x + y, fn H x + fn H y) ∈ H from
    H.add_mem (fn_mem (hD x)) (fn_mem (hD y)))

def quotientsSubring (H : Subring (E₁ × K)) (hH : IsIsometricSubring H) : Subring (E₁ × K) where
  carrier := {x | ∃ a ∈ H, ∃ b ∈ H, b.1 ≠ 0 ∧ x = (a.1 / b.1, a.2 / b.2)}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    refine ⟨a * c, H.mul_mem ha hc, b * d, H.mul_mem hb hd, mul_ne_zero hb0 hd0, ?_⟩
    rw [Prod.mk_mul_mk, div_mul_div_comm, div_mul_div_comm]; rfl
  one_mem' := ⟨1, H.one_mem, 1, H.one_mem, one_ne_zero, Prod.ext (by simp) (by simp)⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    have hb2 : b.2 ≠ 0 := by
      intro h; apply hb0; rw [← norm_eq_zero, hH b hb, h, norm_zero]
    have hd2 : d.2 ≠ 0 := by
      intro h; apply hd0; rw [← norm_eq_zero, hH d hd, h, norm_zero]
    refine ⟨a * d + b * c, H.add_mem (H.mul_mem ha hd) (H.mul_mem hb hc), b * d, H.mul_mem hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    rw [Prod.mk_add_mk, div_add_div _ _ hb0 hd0, div_add_div _ _ hb2 hd2]; rfl
  zero_mem' := ⟨0, H.zero_mem, 1, H.one_mem, one_ne_zero, Prod.ext (by simp) (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    refine ⟨-a, H.neg_mem ha, b, hb, hb0, ?_⟩
    rw [Prod.neg_mk, ← neg_div, ← neg_div]; rfl

theorem isIsometricSubring_quotientsSubring (H : Subring (E₁ × K)) (hH : IsIsometricSubring H) : IsIsometricSubring (quotientsSubring H hH) := by
  rintro _ ⟨a, ha, b, hb, _, rfl⟩
  show ‖a.1 / b.1‖ = ‖a.2 / b.2‖
  rw [norm_div, norm_div, hH a ha, hH b hb]

theorem le_quotientsSubring (H : Subring (E₁ × K)) (hH : IsIsometricSubring H) : H ≤ quotientsSubring H hH :=
  fun x hx => ⟨x, hx, 1, H.one_mem, one_ne_zero, Prod.ext (by simp) (by simp)⟩

theorem inv_mem {M : Subring (E₁ × K)} (hM : IsIsometricSubring M)
    (hmax : ∀ H : Subring (E₁ × K), IsIsometricSubring H → M ≤ H → H ≤ M) {p : E₁ × K} (hp : p ∈ M)
    (h0 : p.1 ≠ 0) : (p.1⁻¹, p.2⁻¹) ∈ M := by
  apply hmax _ (isIsometricSubring_quotientsSubring M hM) (le_quotientsSubring M hM)
  exact ⟨1, M.one_mem, p, hp, h0, Prod.ext (by simp) (by simp)⟩

theorem closed_of_max {M : Subring (E₁ × K)} (hM : IsIsometricSubring M)
    (hmax : ∀ H : Subring (E₁ × K), IsIsometricSubring H → M ≤ H → H ≤ M) : IsClosed (M : Set (E₁ × K)) := by
  have hc : closure (M : Set (E₁ × K)) ⊆ {x : E₁ × K | ‖x.1‖ = ‖x.2‖} :=
    closure_minimal (fun x hx => hM x hx)
      (isClosed_eq (continuous_norm.comp continuous_fst) (continuous_norm.comp continuous_snd))
  have h := hmax M.topologicalClosure (fun x hx => hc hx) M.le_topologicalClosure
  exact closure_subset_iff_isClosed.1 h

theorem dom_closed [CompleteSpace K] {M : Subring (E₁ × K)} (hM : IsIsometricSubring M)
    (hcl : IsClosed (M : Set (E₁ × K))) : IsClosed {x : E₁ | ∃ y : K, (x, y) ∈ M} := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose v hv using hu
  have hd : ∀ m n : ℕ, dist (v m) (v n) = dist (u m) (u n) := by
    intro m n; rw [dist_eq_norm, dist_eq_norm]
    exact (hM _ (M.sub_mem (hv m) (hv n))).symm
  have hc : CauchySeq v := Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε).imp fun N hN m hm n hn => by
      rw [hd]; exact hN m hm n hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y, hcl.mem_of_tendsto (hlim.prodMk_nhds hy) (Filter.Eventually.of_forall hv)⟩

def dom {M : Subring (E₁ × K)} (hinv : ∀ p : E₁ × K, p ∈ M → p.1 ≠ 0 → (p.1⁻¹, p.2⁻¹) ∈ M) :
    Subfield E₁ where
  carrier := {x | ∃ y : K, (x, y) ∈ M}
  mul_mem' := by
    rintro _ _ ⟨y, hy⟩ ⟨y', hy'⟩; exact ⟨y * y', M.mul_mem hy hy'⟩
  one_mem' := ⟨1, M.one_mem⟩
  add_mem' := by
    rintro _ _ ⟨y, hy⟩ ⟨y', hy'⟩; exact ⟨y + y', M.add_mem hy hy'⟩
  zero_mem' := ⟨0, M.zero_mem⟩
  neg_mem' := by
    rintro _ ⟨y, hy⟩; exact ⟨-y, M.neg_mem hy⟩
  inv_mem' := by
    rintro x ⟨y, hy⟩
    by_cases h : x = 0
    · subst h; rw [inv_zero]; exact ⟨0, M.zero_mem⟩
    · exact ⟨y⁻¹, hinv _ hy h⟩

end
end AbsoluteGrothendieck.WittFrames.IsometricExtension
