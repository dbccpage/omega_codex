import Gln.GaussianModel.AllRanks.ModeratePlaces.LatticeEigenvalues
import Gln.GaussianModel.AllRanks.ModeratePlaces.SpecialisationLimit

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Type} [CField L]

def height (μ : Measure (Pt (Entire L))) (a : L) : ℝ≥0∞ := ∫⁻ y, y.len (resolvent a) ∂μ

namespace Eigen

variable {B : CSubring L} (S : Eigen B) {b : L}

def hom (x : S.X) : PartialHom L (S.E x) := ⟨B, S.val x, S.const x⟩

theorem hom_apply (m : b ∈ B) (x) : S.hom x b = S.val x (.mk b m) := dite_eq_left m

theorem lawMeasurable (m : b ∈ B) : LawMeasurable (S.hom · b) := by simpa only [S.hom_apply m] using S.measurable (.mk b m)

end Eigen

theorem LawMeasurable.inverse {X : Type*} [MeasurableSpace X] {E : X → Type} [∀ x, VField (E x)] {a : ∀ x, E x} (h : LawMeasurable a) :
    LawMeasurable fun x => Ring.inverse (a x) := fun s => measurable_of_Iio fun r => by
  have m : Measurable fun x => ‖a x‖ := measurable_of_tendsto_metrizable' atTop h (tendsto_pi_nhds.2 fun x => tendsto_rks_atTop (a x))
  convert (m (measurableSet_singleton 1)).ite (.iUnion fun q : ℚ => (MeasurableSet.const (s + q < 0)).inter (h q (measurableSet_Ioi (a := 1 - r))))
    (.const (0 < r))
  ext x
  by_cases u : IsUnit (a x)
  · simp [Set.ite, ← isUnit_iff_rank, u, rks_lt_iff (Ring.inverse_mul_cancel _ u)]
  · simp [Set.ite, ← isUnit_iff_rank, u]

theorem exists_measure {ι : Type} (𝒱 : Filter ι) [𝒱.NeBot] {B : ι → CSubring L} (S : ∀ i, Eigen (B i)) (dense : Fractions fun b => ∀ᶠ i in 𝒱, b ∈ B i) :
    ∃ μ : Measure (Pt (Entire L)), IsProbabilityMeasure μ ∧ ∀ b, (∀ᶠ i in 𝒱, b ∈ B i) → ∀ l : ℝ, 0 ≤ l →
      ((∀ᶠ i in 𝒱, ∫⁻ x, pole ((S i).hom x b) ∂(S i).μ ≤ .ofReal l) → height μ b ≤ .ofReal l) ∧
      (IsUnit b → (∀ᶠ i in 𝒱, ∫⁻ x, len ((S i).hom x b) ∂(S i).μ ≤ .ofReal l) → height μ (Ring.inverse b) ≤ .ofReal l) ∧
      ∀ a : ℕ, (∀ᶠ i in 𝒱, (∀ x, (-a : ℝ) ≤ v ((S i).hom x b)) ∧ .ofReal l ≤ ∫⁻ x, pole ((S i).hom x b) ∂(S i).μ) → .ofReal l ≤ height μ b := by
  let 𝒜 : Filter (Σ i, (S i).X) := 𝒱.bind fun i => (ae (S i).μ).map (Sigma.mk i)
  have mem {b} (m : ∀ᶠ i in 𝒱, b ∈ B i) : ∀ᶠ j in 𝒜, b ∈ B j.1 := eventually_bind.2 (m.mono fun i m => eventually_map.2 (.of_forall fun _ => m))
  have rank (b) : ∀ᶠ j in 𝒜, b ∈ B j.1 → ‖(S j.1).hom j.2 b‖ = ‖b‖ := eventually_bind.2 <| .of_forall fun i => eventually_map.2 <|
    eventually_imp_distrib_left.2 fun m : b ∈ B i => by simpa [(S i).hom_apply m] using (S i).rank (.mk b m)
  choose y hy using fun (𝒲 : Ultrafilter (Σ i, (S i).X)) (l : ↑𝒲 ≤ 𝒜) =>
    exists_limit_point 𝒲 (fun j => (S j.1).hom j.2) (fun b => l (rank b)) (dense.mono fun _ m => l (mem m))
  obtain ⟨μ, -, prob, h⟩ := Rigid.exists_probability (X := Pt (Entire L))
    (C := {f | ∃ F : (Σ i, (S i).X) → ℝ, (∀ᶠ i in 𝒱, Integrable (F ⟨i, ·⟩) (S i).μ ∧ ∫ x, F ⟨i, x⟩ ∂(S i).μ ≤ 0) ∧
      ∀ (𝒲 : Ultrafilter _) l, Tendsto F 𝒲 (𝓝 (f (y 𝒲 l)))})
    (fun f ⟨F, i, t⟩ g ⟨G, j, u⟩ a b p q _ => ⟨fun j => a * F j + b * G j, by
      filter_upwards [i, j] with _ i j
      refine ⟨(i.1.const_mul a).add (j.1.const_mul b), ?_⟩
      rw [integral_add (i.1.const_mul a) (j.1.const_mul b), integral_const_mul, integral_const_mul]
      nlinarith [i.2, j.2], fun 𝒲 l => ((t 𝒲 l).const_mul a).add ((u 𝒲 l).const_mul b)⟩)
    ⟨0, by simp, fun _ _ => tendsto_const_nhds⟩ fun f ⟨F, i, t⟩ => by
      have : ∃ᶠ j in 𝒜, F j ≤ 0 := frequently_bind.2 (i.mono fun i k =>
        frequently_map.2 ((frequently_ae_iff.2 (measure_le_integral_pos k.1).ne').mono fun _ l => l.trans k.2)).frequently
      obtain ⟨𝒲, l⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 this)
      exact ⟨_, le_of_tendsto (t 𝒲 (l.trans inf_le_left)) (le_principal_iff.1 (l.trans inf_le_right))⟩
  have int (n a) : Integrable (fun y : Pt (Entire L) => y.lenTo n a) μ := (Pt.continuous_lenTo n a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have test {g : L} {a : ∀ i x, (S i).E x} {n : ℕ} {c l : ℝ}
      (t : ∀ (𝒲 : Ultrafilter _) l, Tendsto (fun j : Σ i, (S i).X => poleTo n (a j.1 j.2)) 𝒲 (𝓝 ((y 𝒲 l).lenTo n (resolvent g))))
      (k : ∀ᶠ i in 𝒱, LawMeasurable (a i) ∧ c * ∫ x, poleTo n (a i x) ∂(S i).μ ≤ l) : c * ∫ y, y.lenTo n (resolvent g) ∂μ ≤ l := by
    have := h ⟨fun y => c * y.lenTo n (resolvent g) - l, by fun_prop⟩ ⟨fun j => c * poleTo n (a j.1 j.2) - l, k.mono fun i k =>
      have j := (k.1.integrable_poleTo n.cast_nonneg (S i).μ).const_mul c
      ⟨j.sub (by simp), by rw [integral_sub j (by simp)]; simpa [integral_const_mul] using k.2⟩, fun 𝒲 k => ((t 𝒲 k).const_mul c).sub_const l⟩
    simpa [integral_sub ((int ..).const_mul c), integral_const_mul] using this
  have real {i} {a : ∀ x, (S i).E x} (m : LawMeasurable a) (n : ℕ) :=
    ofReal_integral_eq_lintegral_ofReal (m.integrable_poleTo n.cast_nonneg (S i).μ) (.of_forall fun x => (poleTo_spec n.cast_nonneg (a x)).1)
  have real' (n a) := ofReal_integral_eq_lintegral_ofReal (int n a) (.of_forall (by simp))
  have up {g : L} {a : ∀ i x, (S i).E x} {l : ℝ} (p : 0 ≤ l)
      (t : ∀ (n : ℕ) (𝒲 : Ultrafilter _) l, Tendsto (fun j : Σ i, (S i).X => poleTo n (a j.1 j.2)) 𝒲 (𝓝 ((y 𝒲 l).lenTo n (resolvent g))))
      (k : ∀ᶠ i in 𝒱, LawMeasurable (a i) ∧ ∫⁻ x, pole (a i x) ∂(S i).μ ≤ .ofReal l) : height μ g ≤ .ofReal l := by
    refine (lintegral_iSup (by fun_prop) fun _ _ l y => ENNReal.ofReal_le_ofReal (y.lenTo_mono _ (by simpa))).trans_le (iSup_le fun n => ?_)
    refine (real' ..).ge.trans (ENNReal.ofReal_le_ofReal ((one_mul _).ge.trans (test (t n) (k.mono fun i k => ⟨k.1, ?_⟩))))
    rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff p, real k.1]
    exact (lintegral_mono fun _ => (poleTo_spec n.cast_nonneg _).2.2.1).trans k.2
  refine ⟨μ, prob, fun b m l p => ?_⟩
  have t (n : ℕ) (𝒲 l) := hy 𝒲 l b 1 n (l (mem m)) (by simp) isUnit_one (by simp)
  simp only [PartialHom.map_one, Ring.inverse_one, mul_one] at t
  refine ⟨fun k => up (a := fun i x => (S i).hom x b) p t ((m.mono fun i => (S i).lawMeasurable).and k),
    fun u k => up (a := fun i x => Ring.inverse ((S i).hom x b)) p (fun n 𝒲 l => ?_) ?_, fun a k => ?_⟩
  · simpa only [PartialHom.map_one, one_mul] using hy 𝒲 l 1 b n (by simp) (l (mem m)) u (by simp)
  · filter_upwards [m, k] with i m k
    refine ⟨((S i).lawMeasurable m).inverse, (lintegral_congr_ae (((S i).rank (.mk b m)).mono fun x r => Valued.LengthLaw.pole_inverse ?_)).trans_le k⟩
    rwa [(S i).hom_apply m, isUnit_iff_rank, r, ← isUnit_iff_rank]
  refine le_trans ?_ ((real' a _).trans_le (lintegral_mono fun y => y.lenTo_le_len ..))
  refine ENNReal.ofReal_le_ofReal (le_of_neg_le_neg ((neg_one_mul _).ge.trans (test (a := fun i x => (S i).hom x b) (t a) ?_)))
  filter_upwards [m, k] with i m k
  refine ⟨(S i).lawMeasurable m, ?_⟩
  rw [neg_one_mul, neg_le_neg_iff, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (poleTo_spec a.cast_nonneg _).1), real ((S i).lawMeasurable m)]
  exact k.2.trans (lintegral_mono fun x => ((poleTo_spec a.cast_nonneg _).2.2.2 (k.1 x)).le)

end Grand.Place
