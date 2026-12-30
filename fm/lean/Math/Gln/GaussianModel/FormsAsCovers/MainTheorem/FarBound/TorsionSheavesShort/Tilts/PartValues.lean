import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.CornerTilt
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TransferFromGoodPrime

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Joint FormsAsCovers.Summit.Far.Lift FormsAsCovers.Summit.Far.Lift.Worlds
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Far.Line.PrimeToPointPath (tilted)

variable {G : Given} {C : Choices G} {P P₀ α ι I : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ M n : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X}
  {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {A : C.chained.counted.Atlas} {small : C.target.square.full.source.Small} {S : R.Stands A small}
  {H : (convex P).Convex} {L : Line.Levels R.along.lines (polarisationWithoutLines R H) H} {u : Counts ι d d₀} {b : Scales.Band P} {k : List (Scales.LinePolynomialData d b)} {y : Scales.Point b} {a x : ℝ}

theorem le_limitTest {D : Support (X.self.all.rich H)} {m} (eq : D.h = L.pol m) (test : ∀ V, D.IsTest (tilted L k y x a m V)) (ne : x ≠ 0) (pos : 0 ≤ a)
    {V : FormsAsCovers.Bound.Flat.Values} {Q : (X.self.all.axes H).Mod V.R} (has : D.Has Q) :
    x * ((4 ^ m) ^ k.length * lastValue k y V Q) - |x| * (huge d ^ 2 * a * Transport.size (L.pol m) Q) ≤ limitTest (tilted L k y x a m) V Q := by
  have value : lastValue k y V Q = _ := Tendsto.limUnder_eq <| (((tendsto_test test has).add_const (huge d * (|x| * a) * lean (L.pol m) Q)).div_const (x * (4 ^ m) ^ k.length)).congr' <|
    (eventually_copy Q).mono fun W c => by simp only [tilted, lean, charge, c.chi, NNReal.coe_one, one_mul, sub_add_cancel]; field_simp
  have big : 0 ≤ huge d := huge_pos.le
  rw [value, ← mul_assoc, mul_div_cancel₀ _ (by positivity), ← eq]
  grw [le_of_abs_le (D.abs_lean_le Q), (D.window V.R).mass_le, mul_le_mul_of_nonneg_right (show (numbers d).C ≤ huge d by linarith [le_huge (r := d) (n := 1)])
    (Transport.size_nonneg ..)]; exact le_of_eq (by ring)

theorem exists_sixPartsOrZero (D : Support (X.self.all.rich H)) {t : Fin 3 → ∀ V : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H).Mod V.R → ℝ} (test : ∀ i V, D.IsTest (t i V)) (zero : t 1 = 0) :
    ∃ (τ : Fin 3 × Bool → ∀ V : FormsAsCovers.Bound.Flat.Values, (X.self.all.axes H).Mod V.R → ℝ) (h : ∀ j V, D.IsTest (τ j V)), letI q j : Worlds.Part _ := ⟨D, τ j, h j⟩
      sixPartsOrZero D t = q ∧ ∀ V (Q : (X.self.all.axes H).Mod (FormsAsCovers.Bound.Flat.Values.R V)), limitTest (t 0) V Q =
        ∑ j, projections j (Lift.first 0) * (q j).expectedLength Q - ∑ j, projections j (Lift.first 1) * (q j).expectedLength Q := by
  refine ⟨fun j => (six D t test j).t, fun ⟨i, e⟩ V => e.rec (test i V).neg (test i V), (sixPartsOrZero_eq D t test).trans (funext fun ⟨_, e⟩ => e.rec rfl rfl), fun V Q => ?_⟩
  simp only [projections, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Worlds.Part.expectedLength, add_sub_add_left_eq_sub]
  exact (sub_eq_self.2 (limitTest_eq (t := t 1) fun _ _ _ _ => by rw [zero]; rfl)).symm

set_option maxHeartbeats 800000 in
theorem isDecided {𝒦} {φ : I → S.blank.Ω} {s f} {c : PointClass X.self.all y.core L.h (S.blank.ord <| φ ·) (fun i k => S.blank.x ((k : ℚ)⁻¹ • φ i)) s (n : ℝ)⁻¹}
    {Y : ℕ → Boxes.Cross (Wild.Base.surface S.upon.base ⊤) f} (ne : x ≠ 0) (pos : 0 ≤ a) (test : ∀ m i V, (c.D.raise (L.pol m) (raise_le c m)).IsTest (![tilted L k y x a m, 0, 0] i V))
    (decides : ∀ {V : Type} [Fintype V] {deg : V → _} {F : R.enlargedDegrees.Frame _} (ρ : Line.Ray n deg (L.fits.mid L.h) (X := X₀) F),
      HasRatios S F.act → F.act (ρ.row 1) (ρ.row 1) 1 ≠ 0 → ∀ D₀,
        Boxes.Decides (ρ.const (Fin 3 × Bool) M u.z (coefficient d)) d D₀ Y (nilpotents c) F.ring (fun m j => ρ.arrows u.z m (S.blank.value (Y j).degrees))
          (fun m => ruleOf (sixPartsOrZero (c.D.raise (L.pol m) (raise_le c m)) ![tilted L k y x a m, 0, 0]) (projections (B := Fin 3 × Bool))) Lift.first) :
    IsDecided u M k 𝒦 c Y (huge d ^ 2 * a) x := by
  choose τ h eq sum using fun m => exists_sixPartsOrZero _ (test m) rfl
  refine ⟨τ, h, projections, fun i j => (ite_eq_or_eq ..).symm, .of_forall fun m V Q lies _ => ?_, fun {V _ deg F} ρ ratio ne D₀ => ?_⟩
  · exact (le_limitTest (D := c.D.raise (L.pol m) (raise_le c m)) (L := L) (m := m) rfl (test m 0) ne pos ((c.cuts.raise (raise_le c m)).has.2 lies)).trans_eq (sum m V Q)
  have := decides ρ ratio ne D₀
  simp only [eq] at this
  exact this

end FormsAsCovers.Summit.Far.Short
