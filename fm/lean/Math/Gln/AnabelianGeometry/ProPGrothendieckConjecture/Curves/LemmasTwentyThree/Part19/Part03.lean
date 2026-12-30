import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part37
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.T.B (h0R)
theorem closure_exists_eq_add_mul {F : Type} [CommRing F] {G : Set F} {O : Subring F} (le : O ≤ .closure G) {τ : F} (h : ∀ a ∈ G, ∃ b ∈ O, ∃ a' ∈ Subring.closure G, a = b + τ * a') : ∀ a ∈ Subring.closure G, ∃ b ∈ O, ∃ a' ∈ Subring.closure G, a = b + τ * a' := fun a m => by
  induction m using Subring.closure_induction with
  | mem x o => exact h x o
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ u w => obtain ⟨b, u, a, u', rfl⟩ := u; obtain ⟨c, w, d, w', rfl⟩ := w; exact ⟨_, add_mem u w, _, add_mem u' w', by ring⟩
  | neg x _ u => obtain ⟨b, u, a, u', rfl⟩ := u; exact ⟨_, neg_mem u, _, neg_mem u', by ring⟩
  | mul x y _ m u w => obtain ⟨b, u, a, u', rfl⟩ := u; obtain ⟨c, w, d, w', rfl⟩ := w; exact ⟨_, mul_mem u w, _, add_mem (mul_mem u' m) (mul_mem (le u) w'), by ring⟩
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s t g : F} {V : ValuationSubring F} {e : Qb p}
theorem c2_rho : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ρ : h0R p →+* R), ∀ f, ρ f = 0 ↔ ∀ n, ‖PowerSeries.coeff n f.1‖ < 1 := by
  choose l hl using fun f : h0R p => (U.M.mem_range_powerSeries_map_iff_coeff_mem (unitBallValuationSubring₂ p).toSubring f.1).2 f.2.1
  have i := PowerSeries.map_injective (unitBallValuationSubring₂ p).toSubring.subtype Subtype.val_injective
  refine ⟨_, _, inferInstance, (PowerSeries.map (IsLocalRing.residue (unitBallValuationSubring₂ p))).comp ⟨⟨⟨l, i (by simp [hl])⟩, fun a b => i (by simp [hl])⟩, i (by simp [hl]), fun a b => i (by simp [hl])⟩, fun f => PowerSeries.ext_iff.trans (forall_congr' fun n => ?_)⟩
  rw [← hl f]
  exact (IsLocalRing.residue_eq_zero_iff _).trans (((unitBallValuationSubring₂ p).valuation_lt_one_iff _).trans (abvValuationSubring_valuation_lt_one_iff _ _))
variable (W t) in
def firstAuxiliarySubring : Subring F := .closure (insert t W.A)
variable (p W t) in
def secondAuxiliarySubring : Subring F := .closure (insert t (W.A ∪ Set.range (algebraMap (Qb p) F)))
theorem c2_AB : firstAuxiliarySubring W t ≤ secondAuxiliarySubring p W t := Subring.closure_mono (Set.insert_subset_insert Set.subset_union_left)
theorem secondAuxiliarySubring_le_valuationSubring (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) (m : t ∈ V) : secondAuxiliarySubring p W t ≤ V.toSubring := Subring.closure_le.2 (by
  rintro a (rfl | o | ⟨c, rfl⟩)
  exacts [m, (z.2 a o).elim fun _ u => mem_of_valuation_sub_algebraMap_lt_one z.1 u.1, algebraMap_mem_of_Pl z.1 c])
variable (dk : IsDiscParameter₂ v D L W s)
include dk
theorem c2_e (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) (a : V.valuation (s - algebraMap _ _ e) < 1) : ‖e‖ < 1 := (z.2 s dk.2.2.2.2.2.1).elim fun _ o => value_unique_of_Pl z.1 o.1 a ▸ o.2 dk.2.1.2.1
theorem c2_z1 (m : g ∈ W.A) (g1 : v g = 1) (l : W.valuation g < 1) : ∃ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ V.valuation g < 1 := by_contra fun h => ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 l).elim (fun o => by simp [o] at g1) fun o =>
  o (dk.2.2.2.1 _ ((dk.2.2.1 _).2 ⟨inv_mem ((dk.2.2.1 _).1 m).1, by simp [g1], fun V z => by_contra fun n => h ⟨V, z, (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr n)⟩⟩))
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (rd : ResidueNotPthPower v L s)
include vc
theorem algebraMap_mem_discRing_of_norm_le_one₂ (h : ‖e‖ ≤ 1) : algebraMap _ F e ∈ W.A := (dk.2.2.1 _).2 ⟨L.algebraMap_mem e, (vc e).trans_le h, fun _ z => algebraMap_mem_of_Pl z.1 e⟩
theorem c2_sc (m : g ∈ W.A) : ∃ (c : Qb p), ∃ a ∈ W.A, ‖c‖ = v g ∧ g = algebraMap _ _ c * a := by
  obtain ⟨-, -, mA, -, -, _, φ, -, hφ, -⟩ := dk
  obtain ⟨n, e⟩ := (hφ ⟨g, m⟩).2.1.1
  replace e : ‖PowerSeries.coeff n (φ ⟨g, m⟩)‖ = v g := e
  generalize PowerSeries.coeff n (φ ⟨g, m⟩) = c at e
  obtain rfl | o := eq_or_ne g 0
  · exact ⟨c, 0, m, e, by simp⟩
  have c0 := norm_pos_iff.1 (e ▸ v.pos o)
  exact ⟨c, algebraMap _ _ c⁻¹ * g, (mA _).2 ⟨mul_mem (L.algebraMap_mem _) ((mA g).1 m).1, by rw [map_mul, vc, norm_inv, e, inv_mul_cancel₀ (v.pos o).ne'], fun V z => mul_mem (algebraMap_mem_of_Pl z.1 _) (((mA g).1 m).2.2 V z)⟩, e, by simp [c0]⟩
include na rd
theorem c2_z2 (m : g ∈ W.A) (h : v (g + s) < 1) (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) (a : V.valuation (s - algebraMap _ _ e) < 1) (b : V.valuation g < 1) : ∃ u ∈ W.A, s - algebraMap _ _ e = g * u := by
  have e1 := c2_e dk z a
  have s1 := abv_sub_algebraMap_eq_one na vc rd e e1.le
  obtain ⟨pt, -, mA, -, -, _, φ, -, -, -, st⟩ := dk
  obtain ⟨β, -, b1, b2⟩ := (st V e z a).2 ⟨g, m⟩
  obtain rfl : β = 0 := value_unique_of_Pl z.1 b1 (by simpa using b)
  rw [map_zero, sub_zero] at b2
  have k : v (g / (s - algebraMap _ _ e) - algebraMap _ _ (-1 : Qb p)) < 1 := by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (v.pos_iff.1 (s1 ▸ one_pos)), map_div₀, s1, div_one, ← add_sub_assoc]; exact abv_sub_lt_of_lt_of_lt na h ((vc e).trans_lt e1)
  have g1 := abv_eq_of_abv_sub_lt₂ na (k.trans_eq (by simp))
  rw [vc, norm_neg, norm_one] at g1
  refine ⟨_, (mA _).2 ⟨inv_mem ((mA _).1 b2).1, by rw [map_inv₀, g1, inv_one], fun V' z' => by_contra fun n => ?_⟩, by rw [inv_div, mul_div_cancel₀ _ fun o => by simp [show g = 0 from o] at g1]⟩
  obtain ⟨c, c1, c2⟩ := z'.2 _ (sub_mem b2 (show algebraMap _ F (-1 : Qb p) ∈ W.A by simp))
  obtain rfl : c = 1 := value_unique_of_Pl z'.1 c1 (by simpa using (valuation_lt_one_iff_eq_zero_or_inv_notMem V' _).2 (.inr n))
  simpa using c2 (valuation_lt_one_of_point_of_abv_lt_one pt k)
theorem c2_z3 {R : W.A[X]} {n : ℕ} (n0 : n ≠ 0) (hR : ∀ i, v (R.coeff i) < 1) {c : Qb p} (c1 : ‖c‖ < 1) (hg : g = algebraMap _ _ c ^ n + R.eval₂ W.A.subtype (algebraMap _ _ c) - s) : g ∈ W.A ∧ v (g + s) < 1 ∧
    (s = t ^ n + R.eval₂ W.A.subtype t → ∃ y ∈ firstAuxiliarySubring W t, g = (t - algebraMap _ _ c) * y) := by
  have m := algebraMap_mem_discRing_of_norm_le_one₂ dk vc c1.le
  have le : W.A ≤ firstAuxiliarySubring W t := fun a o => Subring.subset_closure (.inr o)
  subst hg
  refine ⟨sub_mem (add_mem (pow_mem m n) (eval₂_at_apply W.A.subtype ⟨_, m⟩ ▸ Subtype.prop _)) dk.2.2.2.2.2.1, ?_, fun e => ?_⟩
  · rw [sub_add_cancel, eval₂_eq_sum_range]
    exact abv_add_lt_of_lt_of_lt na (by rw [map_pow, vc]; exact pow_lt_one₀ (norm_nonneg _) c1 n0) (abv_sum_lt_one_of_forall_lt_one na fun i _ => abv_mul_lt_of_lt_of_le_one (hR i) (by rw [map_pow, vc]; exact pow_le_one₀ (norm_nonneg _) c1.le))
  obtain ⟨y, o⟩ := sub_dvd_eval_sub (⟨t, Subring.subset_closure (.inl rfl)⟩ : firstAuxiliarySubring W t) ⟨_, le m⟩ (X ^ n + R.map (Subring.inclusion le))
  replace o := congrArg (firstAuxiliarySubring W t).subtype o
  simp only [eval_add, eval_pow, eval_X, eval_map, map_sub, map_add, map_pow, map_mul, hom_eval₂] at o
  replace o : t ^ n + R.eval₂ W.A.subtype t - (algebraMap _ _ c ^ n + R.eval₂ W.A.subtype (algebraMap _ _ c)) = (t - algebraMap _ _ c) * y := o
  exact ⟨_, neg_mem y.2, by linear_combination -o - e⟩
theorem secondAuxiliarySubring_exists_const_add_mul (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W V) (a : V.valuation (s - algebraMap _ _ e) < 1) {c : Qb p} {y} (m : y ∈ firstAuxiliarySubring W t) (h : s - algebraMap _ _ e = (t - algebraMap _ _ c) * y) :
    ∀ a ∈ secondAuxiliarySubring p W t, ∃ b ∈ (algebraMap (Qb p) F).range, ∃ a' ∈ secondAuxiliarySubring p W t, a = b + (t - algebraMap _ _ c) * a' := closure_exists_eq_add_mul (fun _ o => Subring.subset_closure (.inr (.inr o))) (by
  have s1 := abv_sub_algebraMap_eq_one na vc rd e (c2_e dk z a).le
  obtain ⟨-, -, -, -, -, _, φ, -, -, -, st⟩ := dk
  rintro x (rfl | o | o)
  · exact ⟨_, ⟨c, rfl⟩, 1, one_mem _, by ring⟩
  · obtain ⟨β, -, -, b2⟩ := (st V e z a).2 ⟨x, o⟩
    exact ⟨_, ⟨β, rfl⟩, _, mul_mem (c2_AB m) (Subring.subset_closure (.inr (.inl b2))), by rw [← mul_assoc, ← h, mul_div_cancel₀ _ (v.pos_iff.1 (s1 ▸ one_pos)), add_sub_cancel]⟩
  exact ⟨x, o, 0, zero_mem _, by simp⟩)
end ProPGrothendieck.CurveTowers.W
