import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.RegularLattices

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Diagonal PartialClassEmbedding PartialClassEmbedding.Test Native
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _

theorem exists_small (d : ℕ) [NeZero d] : ∃ (N : ℕ) (C : ℝ≥0), ∀ {P J : Type} [Divisors P] {X : Summit.Model P d} {h : (convex P).Convex} {A : Native X} {T} {g : J → Deg h} {δ m η ζ Γ Z x},
    A.Quotient T g N δ m η ζ Γ Z x → T.IsPlain → 0 ≤ h.1 → |x| ≤ C * (lengths Γ 0 + η) := by
  refine ⟨(d + 2) * width d + (next d (width d) + 3 * d), Real.toNNReal (2 * ((sumCost d + 1) * (next d (width d) * (d + 2) ^ next d (width d) + 1))),
    fun {P J _ X h A T g δ m η ζ Γ Z x} k plain up => ?_⟩
  obtain ⟨a, top, bot⟩ := k.tame
  obtain ⟨y, eq⟩ : ∃ y, lengths Γ 0 + η = y := ⟨_, rfl⟩
  have less : η ≤ y := le_add_self.trans eq.le
  have size (n) (le : n ≤ next d (width d)) : 𝔤 (Γ ((3 * d + n) • (X.self.all.axes h).h)) ⊥ ≤ ↑((d + 2) ^ n * y) := by
    induction n with
    | zero => rw [pow_zero, one_mul, ← eq, ENNReal.coe_add]; exact le_add_right ((Gauge.mono_left _ (congrArg Γ (show (3 * d + 0) • Tests.Space.polar h = ((0 : ℕ) + 3 * d : ℝ) • Tests.Space.polar h by module)).le).trans (ENNReal.coe_toNNReal (top.finite _)).ge)
    | succ n ih =>
    refine (Gauge.triangle ..).trans ((add_le_add ((top.fair.spans (n := 3 * d + n) top.keeps (by omega) (by omega)).trans
      (ENNReal.coe_le_coe.2 (less.trans (le_mul_of_one_le_left' (one_le_pow₀ (n := n) (le_add_left one_le_two : 1 ≤ (d + 2 : ℝ≥0)))))))
      ((Gauge.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => le_trans (by simpa using Gauge.map_le 𝔤 ((A.action h).hom ((X.self.all.axes h).x i)) _ ⊥) (ih (by omega))))).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  have small {V b} (tame : A.Tame T ((d + 2) * width d + (next d (width d) + 3 * d)) δ m η V b) (le : V ≤ Γ) : |b| ≤ (sumCost d + 1) * (next d (width d) * (d + 2) ^ next d (width d) + 1) * y := by
    have := ((acts_of_plain plain (A.action h)).has_small (b := width d) (η := (d + 2) ^ next d (width d) * y) (tame.twist ((3 * d : ℝ) • Tests.Space.polar h)).keeps fun n l =>
      (Gauge.mono_left _ ((le _).trans (congrArg Γ (show n • Tests.Space.polar h + _ = (3 * d + n) • Tests.Space.polar h by module)).le)).trans
        ((size n l).trans (by gcongr; exact le_add_left one_le_two))).unique (tame.has.mono le_self_add less)
    rw [zero_sub, abs_neg] at this; exact this.trans_eq (by push_cast; ring)
  grw [← Real.le_coe_toNNReal]; rw [← NNReal.coe_add, eq, ← add_sub_cancel_right x a]; exact (abs_sub ..).trans ((add_le_add (small top le_rfl) (small bot k.le)).trans_eq (by push_cast; ring))

end FormsAsCovers.Summit.Far.Slow
