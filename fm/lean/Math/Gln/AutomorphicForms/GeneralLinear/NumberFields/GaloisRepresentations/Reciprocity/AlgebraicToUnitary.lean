import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.AlmostAllPlaces

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link
open GeneralLinearForms.LanglandsGroupStatements (OfWeight)
variable {K : Type} [Field K] [NumberField K]

theorem bounds (t : AdelicTransferComparison.Transfers) (f : Form K) : f.Bounds := (((MainTheorems₃.partial_all_number_fields_of_transfers t).2.2.1.ramanujan K).1.1 f).2.2.2

theorem exists_weight (t : AdelicTransferComparison.Transfers) (f : Form K) (x : ℝ) (h : ∀ τ : K →+* ℂ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a) :
    ∃ (a : ℕ) (m : ℤ), (∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ OfWeight a l) ∧ -x = m + a / 2 := by
  choose l i h using h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * x = n := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    obtain ⟨z, m⟩ := Multiset.card_pos_iff_exists_mem.1 ((Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (i τ)).symm ▸ f.pos)
    obtain ⟨a, ha⟩ := h τ z m
    obtain ⟨b, hb⟩ := (bounds t f).2.2 τ _ (i τ) z m
    have := congrArg Complex.re ha
    simp at this
    exact ⟨2 * a - b, by push_cast; linarith⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ τ, ∀ z ∈ l τ, |z.re| + |x| ≤ B := by
    obtain ⟨B, hB⟩ := ((∑ τ, l τ).toFinset.finite_toSet.image fun z : ℂ => |z.re| + |x|).bddAbove
    exact ⟨⌈B⌉₊, fun τ z m => (hB ⟨z, by simpa [Multiset.mem_sum] using ⟨τ, m⟩, rfl⟩).trans (Nat.le_ceil B)⟩
  obtain ⟨C, hC⟩ := exists_nat_ge |x|
  have x1 := le_abs_self x
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (a := 2 * (B + C) - n) (by
    have : (0 : ℝ) ≤ 2 * (B + C) - n := by have := Nat.cast_nonneg (α := ℝ) B; linarith
    exact_mod_cast this)
  have ha' : (a : ℝ) = 2 * (B + C) - 2 * x := by rw [hn]; exact_mod_cast ha.symm
  refine ⟨a, -(B + C), fun τ => ⟨_, i τ, fun z m => ?_⟩, by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := h τ z m
  have re : z.re + x = k := by simpa using congrArg Complex.re hk
  have b := hB τ z m
  have z1 := le_abs_self z.re
  have z2 := neg_abs_le z.re
  have c0 := Nat.cast_nonneg (α := ℝ) C
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (a := k + (B + C) - n) (by
    have : (0 : ℝ) ≤ k + (B + C) - n := by linarith
    exact_mod_cast this)
  have hc' : (c : ℝ) = k + (B + C) - 2 * x := by rw [hn]; exact_mod_cast hc.symm
  refine ⟨c, ?_, ?_⟩
  · have : (c : ℝ) ≤ a := by linarith
    exact_mod_cast this
  · have e : (c : ℝ) - a / 2 = k - x := by linarith
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at e'
    rw [e', ← hk]; ring

theorem q_pos (v : Pl K) : 0 < q v := by
  have : Ideal.absNorm v.asIdeal ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  unfold q; positivity

theorem rpow_eq (v : Pl K) (m : ℤ) (a : ℕ) : ((q v ^ ((m : ℝ) + a / 2) : ℝ) : ℂ) = (q v : ℂ) ^ m * (√(q v) : ℂ) ^ a := by
  rw [Real.rpow_add (q_pos v), Real.rpow_intCast, Real.sqrt_eq_rpow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos v).le]
  push_cast; congr 3; ring

theorem s_split (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : St_split K := by
  rintro Y β ⟨s, i⟩
  obtain ⟨b, hb⟩ := s.choice
  have (n : Fin Y.r) := exists_weight t (Y.f n) (Y.x n) fun τ => by
    obtain ⟨_, ⟨l, h, rfl⟩, w⟩ := i τ
    exact ⟨_, h n, fun z m => w _ (Multiset.mem_sum.2 ⟨n, Finset.mem_univ _, Multiset.mem_map_of_mem _ m⟩)⟩
  choose a m w e using this
  refine ⟨fun n v => b v n, a, m, fun n => ⟨hb.mono fun v h => h.1 n, w n, e n⟩, hb.mono fun v h => h.2.trans ?_⟩
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [shift, scale, Multiset.map_map, e, rpow_eq]
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring

theorem algebraic_one (f : Form K) {α : Sys K} {a : ℕ} (s : ∀ᶠ v in cofinite, Sat v f.φ (α v)) (w : ∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ OfWeight a l) : Algebraic α f.n a :=
  ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RealIsobaricSum.rank], s.mono fun v s => ⟨fun _ => α v, fun _ => s, by simp⟩,
    fun τ => (w τ).imp fun l w => ⟨⟨fun _ => l, fun _ => w.1, by simp⟩, w.2⟩⟩

end GeneralLinearForms.Reciprocity
