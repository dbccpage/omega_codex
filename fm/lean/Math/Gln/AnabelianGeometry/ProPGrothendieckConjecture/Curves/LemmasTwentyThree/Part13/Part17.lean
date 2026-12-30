import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Topology Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem chartLocalRing_mono {F : Type} [Field F] [Algebra (Qb p) F] {L L' : IntermediateField (Qb p) F} {y : F} {W : ValuationSubring F} (h : L ≤ L') {a : F} (m : a ∈ chartLocalRing L y W) : a ∈ chartLocalRing L' y W :=
  let ⟨b, b1, b2, b3⟩ := m; ⟨b, ⟨h b1.1, b1.2⟩, b2, ⟨h b3.1, b3.2⟩⟩
theorem mem_field_of_mem_localRing {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {x : F} {W : ValuationSubring F} {a : F} (m : a ∈ ModelLocalRing L x W) : a ∈ L := by
  obtain ⟨y, -, -, b, b1, b2, b3⟩ := m
  rw [← mul_div_cancel_right₀ a (ne_zero_of_valuation_eq_one₂ b2)]; exact div_mem b3.1 b1.1
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p}
theorem fixedField_antitone₂ {U U' : Subgroup Y.Q} (h : U' ≤ U) : fx (Qb p) T.af U ≤ fx (Qb p) T.af U' := fun a m => (tower_mem_fixedField_iff T _ a).2 fun d o => (tower_mem_fixedField_iff T _ a).1 m d (h o)
theorem kummerRoot_action_eq_zpow_smul (z1 : IsPrimitiveRoot (ζ 1) p) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {y} (k : Km T ζ e 1 y) (d : O) {n : ℤ} (h : (p : ℤ_[p]) ∣ (e d).toAdd - n) : T.af d y = (ζ 1 ^ n) • y := by
  have z0 : ζ 1 ≠ 0 := z1.ne_zero hp.out.ne_zero
  have a := (Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (e d).toAdd))
  rw [pow_one] at a
  have : (p : ℤ) ∣ ((e d).toAdd.appr 1 : ℤ) - n := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, PadicInt.norm_lt_one_iff_dvd]
    convert dvd_sub h a using 1
    push_cast; ring
  rw [k.2 d, ← zpow_natCast, ← sub_add_cancel ((e d).toAdd.appr 1 : ℤ) n, zpow_add₀ z0, (z1.zpow_eq_one_iff_dvd _).2 this, one_mul]
variable (T) in
def towerElementStabilizer (z : T.KK) : OpenSubgroup Y.Q := ⟨{ carrier := {q | T.af q z = z}, mul_mem' := fun {a b} ha hb => (by rw [map_mul, RingAut.mul_apply, hb, ha] : T.af (a * b) z = z), one_mem' := by simp, inv_mem' := fun {a} ha => (by simpa [← RingAut.mul_apply, ← map_mul] using (congrArg (T.af a⁻¹) ha).symm : T.af a⁻¹ z = z) }, T.lin.2 z⟩
variable {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring T.KK}
theorem conj_cusp_mem_of_cuspGenerator_mem {i q} {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) (h : cu S i q ∈ H) (z) : q * S.c i z * q⁻¹ ∈ H := by
  have k : Continuous fun z : ℤ_[p] => q * S.c i (ofAdd z) * q⁻¹ := (continuous_const.mul ((map_continuous (S.c i)).comp continuous_ofAdd)).mul continuous_const
  refine PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => q * S.c i (ofAdd z) * q⁻¹ ∈ H) z.toAdd (c.preimage k) fun n => ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow]
  exact pow_mem h n
variable {v w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {W : ResidueDisc₂ T.KK} {s x : T.KK} {ρ : ℝ} {t : Y.Q →* Y.Q}
theorem d0_cc (c : AreCuspPlaces T S V) (m1 : ∀ i k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) {W₀} (pt : IsSpecialFibrePoint₂ p v W₀) (z0 : PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W₀ (V 0)) {V'}
    (z : PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W₀ V') {d} (d1 : d ≠ 1) (k : Kv (T.af d) V') : ∃ q e, (∀ a, T.af q a ∈ V' ↔ a ∈ V 0) ∧ d = q * S.c 0 e * q⁻¹ := by
  obtain ⟨i, q, h⟩ := c.2 V' d z.1 d1 k
  have hl : ∀ a ∈ fx (Qb p) T.af ⊤, V'.valuation a < 1 ↔ (V i).valuation a < 1 := fun a m => by rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← h a⁻¹, (tower_mem_fixedField_iff T ⊤ _).1 (inv_mem m) q trivial]
  obtain rfl := m1 0 i W₀ pt z0 ⟨(c.1 i).1, fun a m => (z.2 a m).imp fun e o => ⟨(hl _ (sub_mem (mem_field_of_mem_localRing m) (IntermediateField.algebraMap_mem _ e))).1 o.1, o.2⟩⟩
  obtain ⟨e, he⟩ := ((c.1 0).2 (q⁻¹ * d * q)).1 fun a => by
    rw [← h, ← h a, ← RingAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply]; exact k _
  exact ⟨q, e, h, by rw [he]; group⟩
theorem d0K.ch (K : d0K T v D W s x t) (U : OpenSubgroup Y.Q) (h : DistinguishedElements T v ⊆ U) {y} (hy : y ∈ W.W) (e : y = x ∨ y = x⁻¹) : dsW v D (fx (Qb p) T.af U) y W.W ∧ (chartLocalRing (fx (Qb p) T.af U) y W.W : Set T.KK) = ModelLocalRing (fx (Qb p) T.af U) x W.W := by
  obtain ⟨x0, k⟩ := A.P.both_charts_of_level_good_reduction s0_holds p Y T v D x K.fl K.na K.vc K.hx K.dx U (K.gd U h)
  exact ⟨(k y e).2 _ K.dk.1 hy, chartLocalRing_eq_Lr x0 (fixedField_antitone₂ le_top K.hx) hy e⟩
theorem d0_cl (K : d0K T v D W s x t) (c : d0C T w W) {U : Subgroup Y.Q} {y} (hy : y ∈ W.W) (e : y = x ∨ y = x⁻¹) {a} (m : a ∈ chartLocalRing (fx (Qb p) T.af U) y W.W) : w a ≤ 1 ∧ (W.valuation a < 1 → w a < 1) := by
  obtain ⟨b, m2, u2, m1⟩ := m
  have i2 := isIntegral_of_subring_le (K.yA hy e) m2.2
  have i1 := isIntegral_of_subring_le (K.yA hy e) m1.2
  have wb : w b = 1 := (c b i2).1.antisymm (not_lt.1 fun o => ((c b i2).2.1 o).ne u2)
  have e1 : w a = w (a * b) := by rw [map_mul, wb, mul_one]
  exact ⟨e1 ▸ (c _ i1).1, fun o => e1 ▸ (c _ i1).2.2 (by rw [map_mul, u2, mul_one]; exact o)⟩
end ProPGrothendieck.CurveTowers.W
