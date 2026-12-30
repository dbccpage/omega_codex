import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.LocalGlobalInterpolation
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {w : Pl F}

theorem norm_sub_le_max_padic₂ (x y : Ql l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem kap (w : Pl F) (h : qw w ≡ 1 [MOD l]) : ∃ κ : Fv w → ZMod l,
    (∀ y z, Valued.v y = 1 → Valued.v z = 1 → κ (y * z) = κ y + κ z) ∧
    (∀ y, Valued.v (y - 1) < 1 → κ y = 0) ∧ ∃ y, Valued.v y = 1 ∧ κ y = 1 := by
  have hq : qw w = Ideal.absNorm w.asIdeal := by simp [qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hd : l ∣ Ideal.absNorm w.asIdeal - 1 := by
    rw [← hq]
    rcases Nat.eq_zero_or_pos (qw w) with h0 | h0
    · rw [h0] at h
      exact absurd (Nat.modEq_zero_iff_dvd.1 h.symm) (Nat.Prime.not_dvd_one Fact.out)
    · exact (Nat.modEq_iff_dvd' h0).1 h.symm
  obtain ⟨κ, h1, h2, h3⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog F w l (Fact.out : l.Prime).pos hd
  obtain ⟨y, hy, hy1⟩ := h3 1
  exact ⟨κ, h1, h2, y, hy, hy1⟩

def Dif (χ : Fin 4 → Fv w → Ql l) (i j : Fin 4) : Prop := ∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z
def aa (χ : Fin 4 → Fv w → Ql l) : Fin 4 → ℕ := ![0, if Dif χ 0 1 then 0 else 1, 0, if Dif χ 2 3 then 0 else 1]
def tw (χ : Fin 4 → Fv w → Ql l) (a : Fin 4 → ℕ) (κ : Fv w → ZMod l) (ζ : Ql l) : Fin 4 → Fv w → Ql l :=
  fun i z => χ i z * ζ ^ (a i * (κ z).val)

theorem ne_zero_of_tame {χ : Fv w → Ql l} (h : TameTaylorWilesSystems.IsTameChar w χ) {z : Fv w} (hz : Valued.v z = 1) : χ z ≠ 0 := by
  intro e
  have hz0 : z ≠ 0 := fun e' => by rw [e', map_zero] at hz; exact zero_ne_one hz
  have := h.2.1 z z⁻¹ hz (by rw [map_inv₀, hz, inv_one])
  rw [mul_inv_cancel₀ hz0, h.1, e, zero_mul] at this
  exact one_ne_zero this

theorem cross {χ : Fin 4 → Fv w → Ql l} (hb : ∀ i z, ‖χ i z‖ ≤ 1) {ζ : Ql l} (hζ : ζ ^ l = 1) (a : Fin 4 → ℕ)
    (κ : Fv w → ZMod l) {i j : Fin 4} (hij : ∃ z, Valued.v z = 1 ∧ ‖χ i z - χ j z‖ = 1) :
    ∃ z, Valued.v z = 1 ∧ tw χ a κ ζ i z ≠ tw χ a κ ζ j z := by
  obtain ⟨z, hz, h1⟩ := hij
  refine ⟨z, hz, fun e => ?_⟩
  have c : ∀ k : ℕ, ‖ζ ^ k - 1‖ < 1 := fun k => TameTaylorWilesSystems.RootOfUnityCharacter₂.close_one (N := 1) (by
    rw [pow_one, ← pow_mul, mul_comm, pow_mul, hζ, one_pow])
  have key : χ i z - χ j z = χ j z * (ζ ^ (a j * (κ z).val) - 1) - χ i z * (ζ ^ (a i * (κ z).val) - 1) := by
    simp only [tw] at e
    linear_combination e
  have : ‖χ i z - χ j z‖ < 1 := by
    rw [key]
    refine lt_of_le_of_lt (norm_sub_le_max_padic₂ _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb j z)) (c _)
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb i z)) (c _)
  linarith

theorem blkEq {χ : Fin 4 → Fv w → Ql l} {p q : Fin 4} (hχ : TameTaylorWilesSystems.IsTameChar w (χ p)) (hpq : ¬ Dif χ p q)
    {a : Fin 4 → ℕ} (hap : a p = 0) (haq : a q = 1) {κ : Fv w → ZMod l} (hκ : ∃ y, Valued.v y = 1 ∧ κ y = 1)
    {ζ : Ql l} (hζ1 : ζ ≠ 1) : ∃ z, Valued.v z = 1 ∧ tw χ a κ ζ p z ≠ tw χ a κ ζ q z := by
  have : Fact (1 < l) := ⟨(Fact.out : l.Prime).one_lt⟩
  obtain ⟨z, hz, hk⟩ := hκ
  refine ⟨z, hz, fun e => ?_⟩
  have hq : χ q z = χ p z := by
    by_contra h
    exact hpq ⟨z, hz, Ne.symm h⟩
  simp only [tw, hap, haq, hk, pow_zero, mul_one, ZMod.val_one, pow_one, hq] at e
  have : χ p z * (ζ - 1) = 0 := by linear_combination -e
  rcases mul_eq_zero.1 this with h | h
  · exact ne_zero_of_tame hχ hz h
  · exact hζ1 (sub_eq_zero.1 h)

theorem blkNe {χ : Fin 4 → Fv w → Ql l} {p q : Fin 4} (hpq : Dif χ p q) {a : Fin 4 → ℕ} (hap : a p = 0) (haq : a q = 0)
    (κ : Fv w → ZMod l) (ζ : Ql l) : ∃ z, Valued.v z = 1 ∧ tw χ a κ ζ p z ≠ tw χ a κ ζ q z := by
  obtain ⟨z, hz, h⟩ := hpq
  exact ⟨z, hz, by simpa [tw, hap, haq] using h⟩

theorem pair {χ : Fin 4 → Fv w → Ql l} {p q : Fin 4} (hχ : TameTaylorWilesSystems.IsTameChar w (χ p)) {a : Fin 4 → ℕ} (hap : a p = 0)
    (haq : a q = if Dif χ p q then 0 else 1) {κ : Fv w → ZMod l} (hκ : ∃ y, Valued.v y = 1 ∧ κ y = 1)
    {ζ : Ql l} (hζ1 : ζ ≠ 1) : ∃ z, Valued.v z = 1 ∧ tw χ a κ ζ p z ≠ tw χ a κ ζ q z := by
  by_cases d : Dif χ p q
  · rw [if_pos d] at haq; exact blkNe d hap haq κ ζ
  · rw [if_neg d] at haq; exact blkEq hχ d hap haq hκ hζ1

theorem sep {χ : Fin 4 → Fv w → Ql l} (hχ : ∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) (hb : ∀ i z, ‖χ i z‖ ≤ 1)
    (hx : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → ∃ z, Valued.v z = 1 ∧ ‖χ i z - χ j z‖ = 1)
    {κ : Fv w → ZMod l} (hκ : ∃ y, Valued.v y = 1 ∧ κ y = 1) {ζ : Ql l} (hζ : ζ ^ l = 1) (hζ1 : ζ ≠ 1) :
    ∀ i j, i ≠ j → ∃ z, Valued.v z = 1 ∧ tw χ (aa χ) κ ζ i z ≠ tw χ (aa χ) κ ζ j z := by
  have p01 := pair (p := 0) (q := 1) (hχ 0) (a := aa χ) rfl rfl hκ hζ1
  have p23 := pair (p := 2) (q := 3) (hχ 2) (a := aa χ) rfl rfl hκ hζ1
  have cr : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → ∃ z, Valued.v z = 1 ∧ tw χ (aa χ) κ ζ i z ≠ tw χ (aa χ) κ ζ j z :=
    fun i j hi hj => cross hb hζ _ κ (hx i j hi hj)
  have key : ∀ i j : Fin 4, i.val < j.val → ∃ z, Valued.v z = 1 ∧ tw χ (aa χ) κ ζ i z ≠ tw χ (aa χ) κ ζ j z := by
    intro i j h
    by_cases hi : i.val < 2
    · by_cases hj : 2 ≤ j.val
      · exact cr i j hi hj
      · obtain rfl : i = 0 := Fin.ext (by omega)
        obtain rfl : j = 1 := Fin.ext (by simp at h ⊢; omega)
        exact p01
    · obtain rfl : i = 2 := Fin.ext (by have := j.2; simp; omega)
      obtain rfl : j = 3 := Fin.ext (by have := j.2; simp at h ⊢; omega)
      exact p23
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h
  · obtain ⟨z, hz, e⟩ := key j i h
    exact ⟨z, hz, Ne.symm e⟩

theorem tame_tw {χ : Fin 4 → Fv w → Ql l} (hχ : ∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) {κ : Fv w → ZMod l}
    (h1 : ∀ y z, Valued.v y = 1 → Valued.v z = 1 → κ (y * z) = κ y + κ z) (h2 : ∀ y, Valued.v (y - 1) < 1 → κ y = 0)
    (a : Fin 4 → ℕ) {ζ : Ql l} (hζ : ζ ^ l = 1) (i : Fin 4) : TameTaylorWilesSystems.IsTameChar w (tw χ a κ ζ i) := by
  have k1 : κ 1 = 0 := h2 1 (by simp)
  have e : ∀ m : ℕ, ζ ^ m = ζ ^ (m % l) := fun m => by
    conv_lhs => rw [← Nat.mod_add_div m l, pow_add, pow_mul, hζ, one_pow, mul_one]
  refine ⟨by simp [tw, (hχ i).1, k1], fun x y hx hy => ?_, fun x hx => by simp [tw, (hχ i).2.2 x hx, h2 x hx]⟩
  simp only [tw]
  rw [(hχ i).2.1 x y hx hy, h1 x y hx hy]
  have : ζ ^ (a i * (κ x + κ y).val) = ζ ^ (a i * (κ x).val) * ζ ^ (a i * (κ y).val) := by
    rw [← pow_add, ← mul_add, e (a i * (κ x + κ y).val), e (a i * ((κ x).val + (κ y).val)), Nat.mul_mod,
      ZMod.val_add, Nat.mul_mod (a i) ((κ x).val + (κ y).val), Nat.mod_mod]
  rw [this]; ring

theorem exS (Pi : Cusp F (Fin 4)) [IsCMField F] (w : Pl F) (S0 : Finset (Pl F)) (h0 : ∀ v ∉ S0, (Pi.loc v).Sph) :
    ∃ S : Finset (Pl F), w ∈ S ∧ (∀ v ∈ S, cP (E := F) v ∈ S) ∧ UnitaryTraceFormula.ovP F l ⊆ S ∧ ∀ v ∉ S, (Pi.loc v).Sph := by
  let T : Finset (Pl F) := insert w (S0 ∪ (UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := F) (p := l)).toFinset)
  refine ⟨T ∪ T.image (cP (E := F)), by simp [T], fun v hv => ?_, fun x hx => ?_, fun v hv => h0 v fun h => hv ?_⟩
  · rcases Finset.mem_union.1 hv with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      rw [UnitaryLift.conjPlace_conjPlace₆]; exact Finset.mem_union_left _ hu
  · exact Finset.mem_union_left _ (by simp [T, hx])
  · exact Finset.mem_union_left _ (by simp [T, h])

omit [Fact l.Prime] in
theorem not_mem_places_over_l [IsCMField F] {P : Ideal Zb} (hOv : TameTaylorWilesSystems.Ov w P) (hl : (l : Zb) ∉ P) : w ∉ UnitaryTraceFormula.ovP F l := by
  intro h
  apply hl
  have h' : ((l : ℕ) : 𝓞 F) ∈ w.asIdeal := h
  rw [← hOv.2, Ideal.mem_comap, map_natCast] at h'
  exact h'

end LocalGlobalTorsion.T.LocalGlobalInterpolation
