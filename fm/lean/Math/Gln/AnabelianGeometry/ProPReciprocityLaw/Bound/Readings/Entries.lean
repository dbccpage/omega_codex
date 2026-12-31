import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Jets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.RowsOfJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Fintype Matrix
open scoped Classical NNReal Kronecker

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Readings

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E MumfordTateTateForms.LG
open MumfordTateTateForms.N (mx)

variable {K₀ K : IntermediateField ℚ ℂ} [NumberField K] {n g l k δ p : ℕ} [Fact p.Prime]
  {Φ : Raw K₀ n g} {A : Arith} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}

variable (c) in
theorem le_scale (B i : ℕ) : ∀ᶠ j in c.UU, B * c.τ j ^ i ≤ c.Q₀ j :=
  (c.κτ_Q₀ i (r := 0) (by have := c.E_pos; omega) B).mono fun _ h =>
    le_trans (Nat.mul_le_mul_left _ (by simp)) h

variable (c) in
theorem const_le_scale (B : ℕ) : ∀ᶠ j in c.UU, B ≤ c.Q₀ j := by
  simpa using le_scale c B 0

variable (c) in
theorem frame_small : ∀ᶠ j in c.UU, (∀ y, (c.X j).Nice (c.Q₀ j) (c.Q₀ j) (fS' c j y)) ∧
    c.C₀ * c.ν j ^ 2 ≤ c.Q₀ j ∧ card (c.X j).G ≤ 2 ^ c.Q₀ j := by
  obtain ⟨B, h⟩ := eventually_nice_and_card_le_two_pow c
  filter_upwards [h, le_scale c B 1, le_scale c B 2] with j h h₁ h₂
  exact ⟨fun y => (h.1 y).mono c.st (by simpa using h₁) h₂, h.2.1.trans h₂,
    h.2.2.trans (Nat.pow_le_pow_right two_pos h₂)⟩

variable (c) in
theorem base_small {f : BaseFunction Φ} (h : f ∈ RegK Φ K) :
    ∀ᶠ j in c.UU, (c.X j).Nice (c.Q₀ j) (c.Q₀ j) ⟨f, (c.X j).le h⟩ := by
  obtain ⟨s, h⟩ := nice_reg c.st h
  exact (const_le_scale c s).mono fun j le => (h _ _).mono c.st le le

section

variable {r : ℕ → ℕ} (deep : ∀ᶠ j in c.UU, c.Q₀ j ^ 10 ≤ r j)

include deep

theorem isLittle_of_lt_ten {i : ℕ} (h : i < 10) : E.Lil c.b (fun j => (c.Q₀ j ^ i : ℕ)) (r ·) := by
  refine squeeze_zero' (g := fun j => 1 / (c.Q₀ j : ℝ)) (.of_forall fun _ => by positivity) ?_
    (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_atTop.2 (const_le_scale c)))
  filter_upwards [deep, const_le_scale c 1] with j d pos
  rw [div_le_div_iff₀ (Nat.cast_pos.2 ((Nat.pow_pos pos).trans_le d)) (Nat.cast_pos.2 pos), one_mul]
  exact_mod_cast (pow_succ _ i).ge.trans ((Nat.pow_le_pow_right pos h).trans d)

theorem log_le_of_deep : Cx.Le' (c := c) 4 1 (r ·) := by
  filter_upwards [deep, le_scale c 1 4] with j d h
  rw [Pi.one_apply]
  exact_mod_cast h.trans ((Nat.le_self_pow (by omega) _).trans d)

end

theorem exists_entries (s : Bse c p) (Λ : s.π.Loc) (ex : Λ.SidesAgreeExceptOrderOne s.e fun _ => False)
    (small : SmallCentres Λ) : ∀ᶠ j in c.UU, ∃ (Δ : (c.X j).S)
      (f : Λ.o.ix.ι j → Λ.a.ix.ι j → c.β.ι j → s.e.ix.ι j → (c.X j).S),
      ((p : ℝ) ^ c.Q₀ j ^ 6)⁻¹ ≤ ‖s.π.φ j Δ‖ ∧ (∀ m a β μ, (c.X j).HasIntegralSize (c.Q₀ j ^ 7) (f m a β μ)) ∧
      ∀ y x, Λ.row c.F₁ s.e (s.π.φ j Δ) j y x =
        s.π.φ j (if y.1.1 = x.1.1 then (Λ.sh j y.2.1).1 (f y.1.2 y.2.2 x.1.2 x.2) else 0) := by
  obtain ⟨_, num⟩ := s.num
  filter_upwards [num, ex.2, small, frame_small c, base_small c a_mem,
    eventually_all.2 fun i => base_small c (pol_le (coordinate_mem_polynomialSubring i)), E.row_eq (e := s.e) Λ,
    const_le_scale c (n * n + 3 * n + card Ax + 3), const_le_scale c c.d₀]
    with j num ex ⟨d, hd, z, val, hw⟩ hb hα hy row big hd₀
  have side (v) : s.e.e j v ≤ c.Q₀ j := by
    rw [num.2.2.2.1]
    rcases v with v | v
    exacts [le_rfl, Nat.div_le_self _ _]
  obtain ⟨Δ, val, h⟩ := exists_denominator c.st big hd z val hw
  choose f size e using fun (m : Λ.o.ix.ι j) (a : Λ.a.ix.ι j) (β : c.β.ι j) (μ : s.e.ix.ι j) =>
    h (fS' c j (c.eβ j β).1) (aS' c j) (c.X j).y (c.eβ j β).2 (fun i => μ (Sum.inl i))
      (fun u => a u) (fun u => μ (Sum.inr u)) (hb.1 _) hα hy ((c.eβ j β).2.2.le.trans hd₀)
      (fun _ => (μ _).2.le.trans (side _)) (fun u => (a u).2.le.trans ((ex.1 u).trans_le (side _)))
      (fun _ => (μ _).2.le.trans (side _)) (mon m)
      fun i => (m i).2.le.trans (((ex.2 i).trans (ite_eq_right id)).trans_le (side _))
  refine ⟨Δ, f, val, size, fun y x => ?_⟩
  have tay (f σ) : sheetTaylor (s.π.φ j) f σ = (c.X j).tay c.std.2.1 (s.π.φ j) (σ.1 f) := rfl
  rw [Cx.Pt.Loc.row, apply_ite (s.π.φ j), map_zero, e,
    row _ _ _ _ ⟨0, (c.eβ j x.1.2).2.pos⟩ rfl]
  refine if_congr .rfl (congrArg _ ((ite_eq_left (.inl rfl)).trans ?_)) rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, tay,
    apply_of_mem_base (f := aS' c j) a_mem,
    fun i => apply_of_mem_base (f := (c.X j).y i) (pol_le (coordinate_mem_polynomialSubring i)), Tow.tay_y]
  rfl

end MainClauses.AnabelianReciprocity.ProP.Bound.Readings
