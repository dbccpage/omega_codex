import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part33

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s : F}
structure dmH (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F) (W : ResidueDisc₂ F) (s : F) (sA : s ∈ W.A) (φ : W.A →+* (Qb p)⟦X⟧) : Prop where
  mem : ∀ a, a ∈ W.A ↔ a ∈ L ∧ v a ≤ 1 ∧ ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V
  ws : W.valuation s < 1
  x : φ ⟨s, sA⟩ = X
  c : ∀ (a : W.A) c, a.1 = algebraMap _ _ c → φ a = C c
  g : ∀ a : W.A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖) (v a)
  fd : ∀ a : W.A, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n (φ a)))
  der : ∀ a : W.A, ∃ a' : W.A, a' * D s = D a ∧ φ a' = derivative (R := _) (φ a)
  pt : ∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInLocalDisc p W V ∧ V.valuation (s - algebraMap _ _ c) < 1
  loc : ∀ V (c : Qb p), PlaceLiesInLocalDisc p W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : W.A, ∃ b, HasSum (fun n => coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s - algebraMap _ _ c) ∈ W.A
theorem exists_dmH_of_Dk (h : IsDiscParameter₂ v D L W s) : ∃ sA φ, dmH v D L W s sA φ := by
  obtain ⟨-, h2, h3, -, -, sA, φ, h6, h7, h8, h9⟩ := h
  exact ⟨sA, φ, h3, h2.2.1, h6, fun a => (h7 a).1, fun a => (h7 a).2.1, fun a => (h7 a).2.2.1, fun a => (h7 a).2.2.2, h8, h9⟩
theorem coeff_zero_mul_powerSeries (f g : (Qb p)⟦X⟧) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by simp [coeff_zero_eq_constantCoeff]
theorem valuation_algebraMap_eq_one_of_place {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (c0 : c ≠ 0) : V.valuation (algebraMap _ F c) = 1 := by
  have a := (V.valuation_le_one_iff _).2 (pl.2 _ (isAlgebraic_algebraMap c))
  have b := (V.valuation_le_one_iff _).2 (pl.2 _ (isAlgebraic_algebraMap c⁻¹))
  rw [map_inv₀, map_inv₀] at b
  have n : V.valuation (algebraMap _ F c) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 c0)
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 n)).1 b)
variable {sA : s ∈ W.A} {φ : W.A →+* (Qb p)⟦X⟧} (H : dmH v D L W s sA φ) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include H
theorem expansion_mem_h0R (a : W.A) : φ a ∈ h0R p :=
  ⟨fun n => ((H.g a).2 ⟨n, rfl⟩).trans ((H.mem _).1 a.2).2.1, _, H.fd a, fun n => subset_adjoin _ _ ⟨n, rfl⟩⟩
theorem expansion_eq_zero_imp_eq_zero {a : W.A} (h : φ a = 0) : a = 0 := by
  obtain ⟨n, hn⟩ := (H.g a).1
  simp only [h, map_zero, norm_zero] at hn
  exact Subtype.ext (v.eq_zero.1 hn.symm)
include vc
theorem algebraMap_mem_discRing_of_norm_le_one {c : Qb p} (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ W.A := (H.mem _).2 ⟨L.algebraMap_mem c, (vc c).trans_le h, fun _ z => z.1.2 _ (isAlgebraic_algebraMap c)⟩
theorem expansion_parameter_sub_const_eq_X_sub_C {c : Qb p} (h : ‖c‖ ≤ 1) : φ (⟨s, sA⟩ - ⟨_, algebraMap_mem_discRing_of_norm_le_one H vc h⟩) = X - C c := by rw [map_sub, H.x, H.c _ c rfl]
theorem exists_div_parameter_sub_const_of_expansion {c : Qb p} (c1 : ‖c‖ < 1) (a : W.A) {g} (hg : g ∈ h0R p) (e : φ a = (X - C c) * g) : ∃ a' : W.A, a.1 = (s - algebraMap _ _ c) * a'.1 ∧ φ a' = g := by
  obtain ⟨V, z, l⟩ := H.pt c c1
  obtain ⟨b, hs, -, m⟩ := (H.loc V c z l).2 a
  have e' : φ a = C 0 + (X - C c) * g := by rw [e, map_zero, zero_add]
  obtain rfl : b = 0 := hs.unique (e' ▸ h0_sum hg c1 (e' ▸ expansion_mem_h0R H a))
  have n : (X - C c : (Qb p)⟦X⟧) ≠ 0 := fun o => by simpa using congrArg (coeff 1) o
  have n' : s - algebraMap _ F c ≠ 0 := fun o => n (by
    rw [← expansion_parameter_sub_const_eq_X_sub_C H vc c1.le, show (⟨s, sA⟩ - ⟨_, algebraMap_mem_discRing_of_norm_le_one H vc c1.le⟩ : W.A) = 0 from Subtype.ext o, map_zero])
  rw [map_zero, sub_zero] at m
  have q : a = (⟨s, sA⟩ - ⟨_, algebraMap_mem_discRing_of_norm_le_one H vc c1.le⟩) * ⟨_, m⟩ := Subtype.ext (mul_div_cancel₀ _ n').symm
  exact ⟨⟨_, m⟩, congrArg Subtype.val q, mul_left_cancel₀ n (by rw [← e, ← expansion_parameter_sub_const_eq_X_sub_C H vc c1.le, ← map_mul, ← q])⟩
omit H vc in
theorem h0P_X_mem_h0R {l : Multiset (Qb p)} (h : ∀ c ∈ l, ‖c‖ < 1) : h0P (X : (Qb p)⟦X⟧) l ∈ h0R p :=
  Subring.multiset_prod_mem _ _ fun x m => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
    exact sub_mem h0_X (h0_C (h c hc).le)
theorem exists_div_h0P_of_expansion_eq (l : Multiset (Qb p)) : (∀ c ∈ l, ‖c‖ < 1) → ∀ (a : W.A) {g}, g ∈ h0R p → φ a = h0P X l * g → ∃ a' : W.A, a.1 = h0P s l * a'.1 ∧ φ a' = g := by
  induction l using Multiset.induction_on with
  | empty => exact fun _ a g _ e => ⟨a, by rw [h0_zero, one_mul], by rw [e, h0_zero, one_mul]⟩
  | cons c l ih =>
    intro hl a g hg e
    have hl' : ∀ c ∈ l, ‖c‖ < 1 := fun x m => hl x (Multiset.mem_cons_of_mem m)
    obtain ⟨a₁, e₁, f₁⟩ := exists_div_parameter_sub_const_of_expansion H vc (hl c (Multiset.mem_cons_self c l)) a (mul_mem (h0P_X_mem_h0R hl') hg) (by rw [e, h0_cons, mul_assoc]; rfl)
    obtain ⟨a₂, e₂, f₂⟩ := ih hl' a₁ hg f₁
    exact ⟨a₂, by rw [e₁, e₂, h0_cons, mul_assoc], f₂⟩
omit vc in
theorem inv_mem_of_expansion_mul_eq_one (ε : W.A) {w} (hw : w ∈ h0R p) (e : φ ε * w = 1) : ε.1⁻¹ ∈ W.A ∧ v ε = 1 ∧ ‖coeff 0 (φ ε)‖ = 1 := by
  have hu := expansion_mem_h0R H ε
  have c0 : coeff 0 (φ ε) * coeff 0 w = 1 := by
    have := congrArg (coeff 0) e
    rwa [coeff_zero_mul_powerSeries, coeff_zero_one] at this
  have n0 : ‖coeff 0 (φ ε)‖ = 1 := le_antisymm (hu.1 0) (by
    have := congrArg norm c0
    rw [norm_mul, norm_one] at this
    nlinarith [hu.1 0, hw.1 0, norm_nonneg (coeff 0 (φ ε)), norm_nonneg (coeff 0 w)])
  have vε : v ε = 1 := le_antisymm ((H.mem _).1 ε.2).2.1 (n0 ▸ (H.g ε).2 ⟨0, rfl⟩)
  refine ⟨(H.mem _).2 ⟨L.inv_mem ((H.mem _).1 ε.2).1, by rw [map_inv₀, vε, inv_one], fun V z => ?_⟩, vε, n0⟩
  obtain ⟨c, l, c1⟩ := z.2 s sA
  replace c1 := c1 H.ws
  obtain ⟨b, hs, hb, -⟩ := (H.loc V c z l).2 ε
  have b0 : b ≠ 0 := by
    rintro rfl
    obtain ⟨b', g, hg, q⟩ := h0_div hu c1
    obtain rfl : 0 = b' := hs.unique (q ▸ h0_sum hg c1 (q ▸ hu))
    have := congrArg (coeff 0) e
    rw [q, map_zero, zero_add, mul_assoc, coeff_zero_mul_powerSeries, coeff_zero_one, map_sub, coeff_zero_X, coeff_zero_C, zero_sub] at this
    have k := congrArg norm this
    rw [norm_mul, norm_neg, norm_one] at k
    nlinarith [(mul_mem hg hw).1 0, norm_nonneg (coeff 0 (g * w)), norm_nonneg c]
  have q : V.valuation ε.1 = 1 := by
    have := Valuation.map_add_eq_of_lt_right (v := V.valuation) (x := ε.1 - algebraMap _ F b) (y := algebraMap _ F b) (by rwa [valuation_algebraMap_eq_one_of_place z.1 b0])
    rwa [sub_add_cancel, valuation_algebraMap_eq_one_of_place z.1 b0] at this
  exact (V.valuation_le_one_iff _).1 (by rw [map_inv₀, q, inv_one])
theorem exists_eq_smul_h0P_mul_unit (a : W.A) (a0 : a ≠ 0) : ∃ (γ : Qb p) (l : Multiset (Qb p)) (ε : W.A), γ ≠ 0 ∧ (∀ c ∈ l, ‖c‖ < 1) ∧ ε.1⁻¹ ∈ W.A ∧ a.1 = γ • (h0P s l * ε.1) := by
  obtain ⟨n, l, u, hu, w, hw, uw, hl, -, e⟩ := h0_fac (expansion_mem_h0R H a) (fun o => a0 (expansion_eq_zero_imp_eq_zero H o))
  have γ0 : coeff n (φ a) ≠ 0 := fun o => a0 (expansion_eq_zero_imp_eq_zero H (by rw [e, o, map_zero, zero_mul, zero_mul]))
  have γ1 : ‖coeff n (φ a)‖ ≤ 1 := (expansion_mem_h0R H a).1 n
  generalize coeff n (φ a) = γ at e γ0 γ1
  obtain ⟨a₁, e₁, f₁⟩ := exists_div_h0P_of_expansion_eq H vc l hl a (mul_mem (h0_C γ1) hu) (by rw [e]; ring)
  have va : v a₁ ≤ ‖γ‖ := by
    obtain ⟨k, hk⟩ := (H.g a₁).1
    have hk' : ‖coeff k (φ a₁)‖ = v a₁ := hk
    rw [← hk', f₁, coeff_C_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu.1 k)
  have m : γ⁻¹ • a₁.1 ∈ W.A := (H.mem _).2 ⟨L.smul_mem ((H.mem _).1 a₁.2).1, by
    rw [Algebra.smul_def, map_mul, vc, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.2 γ0)).2 (by rwa [mul_one]), fun V z => by
    rw [Algebra.smul_def]
    exact mul_mem (z.1.2 _ (isAlgebraic_algebraMap _)) (((H.mem _).1 a₁.2).2.2 V z)⟩
  have q : a₁ = ⟨_, algebraMap_mem_discRing_of_norm_le_one H vc γ1⟩ * ⟨_, m⟩ := Subtype.ext (by
    show a₁.1 = algebraMap _ F γ * (γ⁻¹ • a₁.1)
    rw [← Algebra.smul_def, smul_inv_smul₀ γ0])
  have f : φ ⟨_, m⟩ = u := mul_left_cancel₀ (a := C γ) (fun o => γ0 (by simpa using congrArg (coeff 0) o)) (((by rw [map_mul, H.c ⟨_, algebraMap_mem_discRing_of_norm_le_one H vc γ1⟩ γ rfl] : C γ * φ ⟨_, m⟩ = φ (⟨_, algebraMap_mem_discRing_of_norm_le_one H vc γ1⟩ * ⟨_, m⟩)).trans (congrArg φ q.symm)).trans f₁)
  refine ⟨γ, l, ⟨_, m⟩, γ0, hl, (inv_mem_of_expansion_mul_eq_one H ⟨_, m⟩ hw (by rw [f, uw])).1, ?_⟩
  rw [e₁, mul_smul_comm, smul_inv_smul₀ γ0]
omit H vc in
open Classical in
theorem valuation_h0P_eq_pow_count {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (h : V.valuation (s - algebraMap _ F c) < 1) (l : Multiset (Qb p)) : V.valuation (h0P s l) = V.valuation (s - algebraMap _ F c) ^ l.count c := by
  induction l using Multiset.induction_on with
  | empty => simp [h0_zero]
  | cons d l ih =>
    rw [h0_cons, map_mul, ih, Multiset.count_cons]
    by_cases o : c = d
    · subst o; rw [if_pos rfl, pow_succ']
    · rw [if_neg o, add_zero]
      have u := valuation_algebraMap_eq_one_of_place pl (sub_ne_zero.2 o)
      have := Valuation.map_add_eq_of_lt_right (v := V.valuation) (x := s - algebraMap _ F c) (y := algebraMap _ F (c - d)) (by rwa [u])
      rw [u, map_sub, sub_add_sub_cancel] at this
      rw [this, one_mul]
end ProPGrothendieck.CurveTowers.W
