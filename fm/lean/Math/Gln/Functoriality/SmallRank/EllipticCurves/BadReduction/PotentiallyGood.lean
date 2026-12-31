import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.VariableChange
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing

lemma num_mem (L : Fld) (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Qb) ∈ L := by
  rw [← Nat.cast_ofNat]; exact natCast_mem L n

lemma mk0'_mem (L : Fld) {z : Qb} (hz : z ∈ L) : ((mk0' z : Qbˣ) : Qb) ∈ L := by
  by_cases h : z = 0
  · simp [mk0', h]
  · rw [mk0'_val h]; exact hz

def lev (P : Ideal Zb) : ℕ := if (2 : Zb) ∈ P then 3 else 4

lemma lev_ne (P : Ideal Zb) : lev P ≠ 0 := by unfold lev; split_ifs <;> norm_num

lemma map_fix {k : Fld} {W : WeierstrassCurve Qb} (hO : EllipticTateModule.IsEllipticCurveOver k W) {σ : G} (hσ : σ ∈ Gal k) :
    W.map (rh σ) = W := by
  have f := mem_Gal.1 hσ
  ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] <;> exact f _ (by first
    | exact hO.a₁ | exact hO.a₂ | exact hO.a₃ | exact hO.a₄ | exact hO.a₆)

theorem model (k : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb) (hO : EllipticTateModule.IsEllipticCurveOver k W) (hP : P.IsMaximal)
    (hj : IsJIntegralAt W P) (O : ValuationSubring Qb) (hO' : EllipticTateModule.IsValuationRingOf O P) :
    ∃ C, InF (EllipticTateModule.tf k W (lev P)) C ∧ AllG k O W C := by
  obtain ⟨hNf, hNg, -⟩ := (tateModuleExistence_holds₂ k W hO).2.2.2.1 (lev P) (lev_ne P)
  set L := EllipticTateModule.tf k W (lev P) with hL
  have kL : k ≤ L := hNg.1
  have aL : W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L :=
    ⟨kL hO.a₁, kL hO.a₂, kL hO.a₃, kL hO.a₄, kL hO.a₆⟩
  have vj : O.valuation (W.c₄ ^ 3 / W.Δ) ≤ 1 := (O.valuation_le_one_iff _).2 (hj O hO')
  have slL : ∀ x y, x ∈ L → y ∈ L → sl W x y ∈ L := fun x y hx hy => by
    obtain ⟨a1, a2, a3, a4, -⟩ := aL
    exact div_mem (sub_mem (add_mem (add_mem (mul_mem (num_mem L 3) (pow_mem hx 2))
      (mul_mem (mul_mem (num_mem L 2) a2) hx)) a4) (mul_mem a1 hy))
      (add_mem (add_mem (mul_mem (num_mem L 2) hy) (mul_mem a1 hx)) a3)
  have exL : ∀ x y, x ∈ L → y ∈ L → ex W x y ∈ L := fun x y hx hy => by
    obtain ⟨a1, a2, -, -, -⟩ := aL
    have s := slL x y hx hy
    exact sub_mem (sub_mem (add_mem (pow_mem s 2) (mul_mem a1 s)) a2) (mul_mem (num_mem L 2) hx)
  by_cases h2 : (2 : Zb) ∈ P
  · have hl : lev P = 3 := by simp [lev, h2]
    have h3 : (3 : Zb) ∉ P := fun h3 => hP.ne_top ((Ideal.eq_top_iff_one P).2 (by
      have := P.sub_mem h3 h2; norm_num at this; exact this))
    have v3 : O.valuation 3 = 1 := by
      have := EllipticTateModule.GoodReductionValuationRing.v1 hO' h3; rwa [show ((3 : Zb) : Qb) = 3 from map_ofNat (algebraMap Zb Qb) 3] at this
    obtain ⟨x₀, y₀, x₁, y₁, q₀, q₁, hx, ⟨h₀, t₀⟩, ⟨h₁, t₁⟩⟩ := torsion_exists_points_order_three W hO.ne
    rw [← hl] at t₀ t₁
    obtain ⟨x₀N, y₀N⟩ := coords_mem_torsionField k W _ t₀
    obtain ⟨x₁N, -⟩ := coords_mem_torsionField k W _ t₁
    refine ⟨C3 W x₀ y₀ x₁, ⟨?_, x₀N, slL _ _ x₀N y₀N, y₀N⟩, fun σ hσ => ?_⟩
    · obtain ⟨a1, -, a3, -, -⟩ := aL
      exact mk0'_mem L (div_mem (add_mem (add_mem (mul_mem (num_mem L 2) y₀N) (mul_mem a1 x₀N)) a3)
        (sub_mem x₁N x₀N))
    · rw [C3_map (rh σ) (map_fix hO hσ)]
      exact good_model_of_order_three O.valuation v3 hO.ne vj (orderThree_map (rh σ) (map_fix hO hσ) q₀) (orderThree_map (rh σ) (map_fix hO hσ) q₁)
        (fun e => hx ((rh σ).injective e))
  · have hl : lev P = 4 := by simp [lev, h2]
    have v2 : O.valuation 2 = 1 := by
      have := EllipticTateModule.GoodReductionValuationRing.v1 hO' h2; rwa [show ((2 : Zb) : Qb) = 2 from map_ofNat (algebraMap Zb Qb) 2] at this
    obtain ⟨x, y, d, h, t⟩ := torsion_exists_point_order_four W hO.ne
    rw [← hl] at t
    obtain ⟨xN, yN⟩ := coords_mem_torsionField k W _ t
    obtain ⟨a1, -, a3, -, -⟩ := aL
    refine ⟨C4 W x y, ⟨?_, exL _ _ xN yN, ?_, ?_⟩, fun σ hσ => ?_⟩
    · exact mk0'_mem L (add_mem (slL _ _ xN yN) (div_mem a1 (num_mem L 2)))
    · exact div_mem (neg_mem a1) (num_mem L 2)
    · exact sub_mem (div_mem (neg_mem (mul_mem a1 (exL x y xN yN))) (num_mem L 2)) (div_mem a3 (num_mem L 2))
    · rw [C4_map (rh σ) (map_fix hO hσ)]
      exact good_model_of_order_four O.valuation v2 hO.ne vj (orderFour_map (rh σ) (map_fix hO hσ) d)

theorem exists_goodAt_of_inertia_le (k : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb) (hO : EllipticTateModule.IsEllipticCurveOver k W) (hP : P.IsMaximal)
    (hj : IsJIntegralAt W P) (K : Fld) (hkK : k ≤ K) (hK : FiniteDimensional ℚ K)
    (hI : Ine P ⊓ Gal K ≤ Gal (EllipticTateModule.tf k W (lev P))) : ∃ a, EllipticTateModule.GoodAt K W P a := by
  obtain ⟨O, hO'⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  obtain ⟨hNf, hNg, -⟩ := (tateModuleExistence_holds₂ k W hO).2.2.2.1 (lev P) (lev_ne P)
  set N := EllipticTateModule.tf k W (lev P) with hN
  have : FiniteDimensional ℚ K := hK
  set L : Fld := K ⊔ N with hL
  have hGL : Gal L = Gal K ⊓ Gal N := IntermediateField.fixingSubgroup_sup
  have KL : K ≤ L := le_sup_left
  have NL : N ≤ L := le_sup_right
  have hU : GalOver K L := ⟨KL, fun g hg h hh => by
    rw [hGL] at hh ⊢
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
    exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg h1) (inv_mem hg), hNg.2 g (Gal_anti hkK hg) h h2⟩⟩
  have hIL : Ine P ⊓ Gal K ≤ Gal L := fun g hg => by
    rw [hGL]; exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).2, hI hg⟩
  obtain ⟨T, hT⟩ := reps_exists K L
  obtain ⟨C, ⟨c1, c2, c3, c4⟩, hA⟩ := model k W P hO hP hj O hO'
  obtain ⟨C', hC', hi⟩ := descent (⟨hP, hO', KL, hU, hIL, hT⟩ : Unr K L O P T) ⟨NL c1, NL c2, NL c3, NL c4⟩
    (fun σ hσ => hA σ (Gal_anti hkK hσ))
  exact EllipticTateModule.GoodReductionValuationRing.exists_goodAt_of_integral_variableChange hO' hC' hi

theorem potentiallyGoodReduction_proof : PotentiallyGoodReduction := fun k W P hO hP hj => by
  obtain ⟨hNf, hNg, -⟩ := (tateModuleExistence_holds₂ k W hO).2.2.2.1 (lev P) (lev_ne P)
  exact ⟨EllipticTateModule.tf k W (lev P), hNf, hNg, fun K hkK hK hI => exists_goodAt_of_inertia_le k W P hO hP hj K hkK hK hI⟩

end TotallyRealModularity.PadicAlgClValuationRing
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {O : ValuationSubring Qb} {P : Ideal Zb}

theorem valuation_inertia_sub_lt_one (hP : P.IsMaximal) (hO : EllipticTateModule.IsValuationRingOf O P) {g : G} (hg : g ∈ Ine P) {z : Qb} (hz : z ∈ O) :
    O.valuation (g z - z) < 1 := by
  obtain ⟨a, b, hb, e⟩ := (EllipticTateModule.GoodReductionValuationRing.frac hP hO).1 hz
  have hgb : g • b ∉ P := fun h => hb (by have := P.sub_mem h (hg b); simpa using this)
  have vb := EllipticTateModule.GoodReductionValuationRing.v1 hO hb
  have vgb := EllipticTateModule.GoodReductionValuationRing.v1 hO hgb
  have b0 : (b : Qb) ≠ 0 := fun h => by rw [h, map_zero] at vb; exact zero_ne_one vb
  have gb0 : ((g • b : Zb) : Qb) ≠ 0 := fun h => by rw [h, map_zero] at vgb; exact zero_ne_one vgb
  have n : g • a * b - a * g • b ∈ P := by
    have : g • a * b - a * g • b = (g • a - a) * b - a * (g • b - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (hg a)) (P.mul_mem_left _ (hg b))
  have vn := ((hO _).2).1 n
  have ez : g z - z = ((g • a * b - a * g • b : Zb) : Qb) / ((b : Qb) * ((g • b : Zb) : Qb)) := by
    have hz' : z = a / b := by rw [eq_div_iff b0]; exact e
    rw [hz', map_div₀]
    have c : ((g • a * b - a * g • b : Zb) : Qb) = g (a : Qb) * b - a * g (b : Qb) := by
      push_cast; rfl
    rw [c, coe_smul]; rw [coe_smul] at gb0
    field_simp
  rw [ez, map_div₀, map_mul, vb, vgb, mul_one, div_one]; exact vn

lemma coordRel {F : Type} [Field F] (g : F →+* F) (C D : VariableChange F)
    (hu : g C.u = D.u * C.u) (hr : g C.r = D.r * C.u ^ 2 + C.r) (hs : g C.s = C.u * D.s + C.s)
    (ht : g C.t = D.t * C.u ^ 3 + D.r * C.s * C.u ^ 2 + C.t) {X Y X' Y' : F}
    (hx' : g ((C.u : F) ^ 2 * X + C.r) = C.u ^ 2 * X' + C.r)
    (hy' : g ((C.u : F) ^ 3 * Y + C.u ^ 2 * C.s * X + C.t) = C.u ^ 3 * Y' + C.u ^ 2 * C.s * X' + C.t) :
    X' = D.u ^ 2 * g X + D.r ∧ Y' = D.u ^ 3 * g Y + D.u ^ 2 * D.s * g X + D.t := by
  have u0 : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [map_add, map_mul, map_pow, hu, hr, hs, ht] at hx' hy'
  have e1 : X' = D.u ^ 2 * g X + D.r := by
    have : (C.u : F) ^ 2 * (X' - (D.u ^ 2 * g X + D.r)) = 0 := by linear_combination -hx'
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 u0)
    linear_combination this
  refine ⟨e1, ?_⟩
  have : (C.u : F) ^ 3 * (Y' - (D.u ^ 3 * g Y + D.u ^ 2 * D.s * g X + D.t)) = 0 := by
    rw [e1] at hy'; linear_combination -hy'
  have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 u0)
  linear_combination this

lemma rig {κ : Type} [Field κ] {u r s t X₁ Y₁ X₂ Y₂ X₃ Y₃ Y₄ : κ}
    (h1 : X₁ = u ^ 2 * X₁ + r) (h1' : Y₁ = u ^ 3 * Y₁ + u ^ 2 * s * X₁ + t)
    (h2 : X₂ = u ^ 2 * X₂ + r) (h2' : Y₂ = u ^ 3 * Y₂ + u ^ 2 * s * X₂ + t)
    (h3 : X₃ = u ^ 2 * X₃ + r) (h3' : Y₃ = u ^ 3 * Y₃ + u ^ 2 * s * X₃ + t)
    (h4' : Y₄ = u ^ 3 * Y₄ + u ^ 2 * s * X₃ + t) (hX : X₁ ≠ X₂) (hY : Y₃ ≠ Y₄) :
    u = 1 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have hu2 : u ^ 2 = 1 := by
    have : (u ^ 2 - 1) * (X₁ - X₂) = 0 := by linear_combination h2 - h1
    have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hX); linear_combination this
  have hr : r = 0 := by linear_combination -h1 - X₁ * hu2
  have hu : u = 1 := by
    have : (u ^ 3 - 1) * (Y₃ - Y₄) = 0 := by linear_combination h4' - h3'
    have h := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hY)
    linear_combination h - u * hu2
  subst hu hr
  have hs : s * (X₁ - X₂) = 0 := by linear_combination h2' - h1'
  have hs := (mul_eq_zero.1 hs).resolve_right (sub_ne_zero.2 hX)
  subst hs
  exact ⟨rfl, rfl, rfl, by linear_combination -h1'⟩

end TotallyRealModularity.PadicAlgClValuationRing

open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing
variable {O : ValuationSubring Qb} {P : Ideal Zb}

lemma residue_add_of_mem_valuationSubring {x y : Qb} (hx : x ∈ O) (hy : y ∈ O) : EllipticTateModule.rs O (x + y) = EllipticTateModule.rs O x + EllipticTateModule.rs O y :=
  (EllipticTateModule.GoodReductionValuationRing.rd O).add x y ((O.valuation_le_one_iff x).2 hx) ((O.valuation_le_one_iff y).2 hy)
lemma residue_mul_of_mem_valuationSubring {x y : Qb} (hx : x ∈ O) (hy : y ∈ O) : EllipticTateModule.rs O (x * y) = EllipticTateModule.rs O x * EllipticTateModule.rs O y :=
  (EllipticTateModule.GoodReductionValuationRing.rd O).mul x y ((O.valuation_le_one_iff x).2 hx) ((O.valuation_le_one_iff y).2 hy)
lemma residue_pow_of_mem {x : Qb} (hx : x ∈ O) (n : ℕ) : EllipticTateModule.rs O (x ^ n) = EllipticTateModule.rs O x ^ n := by
  induction n with
  | zero => simpa using (EllipticTateModule.GoodReductionValuationRing.rd O).one
  | succ n ih => rw [pow_succ, residue_mul_of_mem_valuationSubring (pow_mem hx n) hx, ih, pow_succ]
lemma residue_eq_of_valuation_sub_lt_one₃ {x y : Qb} (hx : x ∈ O) (hy : y ∈ O) (h : O.valuation (x - y) < 1) : EllipticTateModule.rs O x = EllipticTateModule.rs O y := by
  have hxy : x - y ∈ O := sub_mem hx hy
  have h0 : EllipticTateModule.rs O (x - y) = 0 :=
    ((EllipticTateModule.GoodReductionValuationRing.rd O).ker _ ((O.valuation_le_one_iff _).2 hxy)).2 h
  have := residue_add_of_mem_valuationSubring hxy hy; rw [sub_add_cancel, h0, zero_add] at this; exact this

lemma tor_E1 {V : WeierstrassCurve Qb} (hV : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation V) {n : ℕ} (hn : O.valuation (n : Qb) = 1)
    {R : EllipticTateModule.Pt V} (hR : n • R = 0) (hE : EllipticTateModule.E1 O.valuation R) : R = 0 := by
  rcases hE with h | h
  · exact h
  have := (EllipticTateModule.fg Qb _ O.valuation V R R hV (Or.inr h) (Or.inr h)).2.2.2.2 n (by rw [Int.cast_natCast]; exact hn)
  rw [natCast_zsmul, hR] at this
  have e0 : EllipticTateModule.xc (0 : EllipticTateModule.Pt V) = 0 := rfl
  rw [e0, inv_zero, map_zero] at this
  have hx : EllipticTateModule.xc R ≠ 0 := fun e => by rw [e, map_zero] at h; exact absurd h (not_lt.2 zero_le)
  exact absurd this.symm ((O.valuation.ne_zero_iff).2 (inv_ne_zero hx))

def rc (O : ValuationSubring Qb) (V : WeierstrassCurve Qb) : WeierstrassCurve (IsLocalRing.ResidueField O) :=
  ⟨EllipticTateModule.rs O V.a₁, EllipticTateModule.rs O V.a₂, EllipticTateModule.rs O V.a₃, EllipticTateModule.rs O V.a₄, EllipticTateModule.rs O V.a₆⟩

lemma good_reducedCurve {V : WeierstrassCurve Qb} (hV : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation V) : EllipticTateModule.Gd O.valuation (EllipticTateModule.rs O) V (rc O V) :=
  ⟨EllipticTateModule.GoodReductionValuationRing.rd O, hV, rfl⟩

lemma red_inj {V : WeierstrassCurve Qb} (hV : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation V) {n : ℕ} (hn : O.valuation (n : Qb) = 1)
    {R₁ R₂ : EllipticTateModule.Pt V} (h₁ : n • R₁ = 0) (h₂ : n • R₂ = 0)
    (h : EllipticTateModule.red O.valuation (EllipticTateModule.rs O) V (rc O V) R₁ = EllipticTateModule.red O.valuation (EllipticTateModule.rs O) V (rc O V) R₂) : R₁ = R₂ := by
  obtain ⟨-, hadd, hker, -, -⟩ := reductionTheory_holds Qb _ _ _ _ V (rc O V) (good_reducedCurve hV)
  let f : EllipticTateModule.Pt V →+ EllipticTateModule.Pt (rc O V) := AddMonoidHom.mk' _ hadd
  have : f (R₁ - R₂) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (tor_E1 hV hn (by rw [smul_sub, h₁, h₂, sub_zero]) ((hker _).1 this))

lemma tor_int {V : WeierstrassCurve Qb} (hV : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation V) {n : ℕ} (hn : O.valuation (n : Qb) = 1)
    {x y : Qb} {h : V.toAffine.Nonsingular x y} (hR : n • (Point.some x y h : EllipticTateModule.Pt V) = 0) :
    x ∈ O ∧ y ∈ O ∧ ∃ h', EllipticTateModule.red O.valuation (EllipticTateModule.rs O) V (rc O V) (.some x y h) = .some (EllipticTateModule.rs O x) (EllipticTateModule.rs O y) h' := by
  obtain ⟨-, -, -, hint, -⟩ := reductionTheory_holds Qb _ _ _ _ V (rc O V) (good_reducedCurve hV)
  have hx : O.valuation x ≤ 1 := by
    by_contra c; push Not at c
    exact Point.some_ne_zero h (tor_E1 hV hn hR (Or.inr c))
  obtain ⟨hy, h', e⟩ := hint x y h hx
  exact ⟨(O.valuation_le_one_iff x).1 hx, (O.valuation_le_one_iff y).1 hy, h', e⟩

lemma act_some {k : Fld} {W : WeierstrassCurve Qb} (hO : EllipticTateModule.IsEllipticCurveOver k W) {g : G} (hg : g ∈ Gal k) {x y : Qb}
    (h : W.toAffine.Nonsingular x y) : ∃ h', EllipticTateModule.act W g (.some x y h) = .some (g x) (g y) h' := by
  have h' : W.toAffine.Nonsingular (g x) (g y) := by
    have := (map_nonsingular (W := W) (rh g).injective x y).2 h
    change (W.map (rh g)).toAffine.Nonsingular _ _ at this
    rw [map_fix hO hg] at this; exact this
  exact ⟨h', by simp [EllipticTateModule.act, EllipticTateModule.pm, h']⟩

end TotallyRealModularity.PadicAlgClValuationRing
end
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing

lemma v_nat {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {n : ℕ} (h : (n : Zb) ∉ P) :
    O.valuation (n : Qb) = 1 := by
  have := EllipticTateModule.GoodReductionValuationRing.v1 hO h; rwa [show ((n : Zb) : Qb) = n from map_natCast (algebraMap Zb Qb) n] at this

lemma v_lev {O : ValuationSubring Qb} {P : Ideal Zb} (hP : P.IsMaximal) (hO : EllipticTateModule.IsValuationRingOf O P) :
    O.valuation (lev P : Qb) = 1 := by
  by_cases h2 : (2 : Zb) ∈ P
  · have h3 : ((3 : ℕ) : Zb) ∉ P := fun h3 => hP.ne_top ((Ideal.eq_top_iff_one P).2 (by
      have := P.sub_mem h3 h2; norm_num at this; exact this))
    simpa [lev, h2] using v_nat hO h3
  · have h2' : ((2 : ℕ) : Zb) ∉ P := by simpa using h2
    have := v_nat hO h2'
    simp only [lev, h2, if_false]
    rw [show ((4 : ℕ) : Qb) = (2 : ℕ) * (2 : ℕ) by norm_num, map_mul, this, one_mul]

theorem rel {k : Fld} {W : WeierstrassCurve Qb} (hO : EllipticTateModule.IsEllipticCurveOver k W) {P : Ideal Zb} (hP : P.IsMaximal)
    {O : ValuationSubring Qb} (hO' : EllipticTateModule.IsValuationRingOf O P) {g : G} (hg : g ∈ Ine P ⊓ Gal k) {C D : VariableChange Qb}
    (du : O.valuation (D.u : Qb) = 1) (dr : O.valuation D.r ≤ 1) (ds : O.valuation D.s ≤ 1)
    (dt : O.valuation D.t ≤ 1) (eu : g C.u = D.u * C.u) (er : g C.r = D.r * C.u ^ 2 + C.r)
    (es : g C.s = C.u * D.s + C.s) (et : g C.t = D.t * C.u ^ 3 + D.r * C.s * C.u ^ 2 + C.t)
    (e : EllipticTateModule.Pt (C • W) ≃+ EllipticTateModule.Pt W) (he : ∀ x y h, ∃ h', e (.some x y h) =
      .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) h')
    {X Y : Qb} (h : (C • W).toAffine.Nonsingular X Y) (hX : X ∈ O) (hY : Y ∈ O) :
    ∃ X' Y' h', e.symm (EllipticTateModule.act W g (e (.some X Y h))) = .some X' Y' h' ∧
      EllipticTateModule.rs O X' = EllipticTateModule.rs O D.u ^ 2 * EllipticTateModule.rs O X + EllipticTateModule.rs O D.r ∧
      EllipticTateModule.rs O Y' = EllipticTateModule.rs O D.u ^ 3 * EllipticTateModule.rs O Y + EllipticTateModule.rs O D.u ^ 2 * EllipticTateModule.rs O D.s * EllipticTateModule.rs O X + EllipticTateModule.rs O D.t := by
  obtain ⟨gI, gk⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h1, e1⟩ := he X Y h
  obtain ⟨h2, e2⟩ := act_some hO gk h1
  set Q := e.symm (EllipticTateModule.act W g (e (.some X Y h))) with hQ
  have hQe : e Q = .some _ _ h2 := by rw [hQ, AddEquiv.apply_symm_apply, e1, e2]
  rcases hQ' : Q with _ | ⟨X', Y', h3⟩
  · rw [hQ'] at hQe; exact absurd (hQe.symm.trans (map_zero e)) (Point.some_ne_zero h2)
  rw [hQ'] at hQe
  obtain ⟨h4, e4⟩ := he X' Y' h3
  rw [e4] at hQe
  obtain ⟨ex, ey⟩ := Point.some.inj hQe
  obtain ⟨cX, cY⟩ := coordRel (rh g) C D eu er es et (X := X) (Y := Y) ex.symm ey.symm
  have gD : g ∈ Dec P := Ine_le_Dec P gI
  have hO'' : EllipticTateModule.IsValuationRingOf O (g • P) := by rw [mem_Dec.1 gD]; exact hO'
  have gX : g X ∈ O := (EllipticTateModule.GoodReductionValuationRing.smul_mem_valuationSubring_iff hP hO' hO'').2 hX
  have gY : g Y ∈ O := (EllipticTateModule.GoodReductionValuationRing.smul_mem_valuationSubring_iff hP hO' hO'').2 hY
  have rX : EllipticTateModule.rs O (g X) = EllipticTateModule.rs O X := residue_eq_of_valuation_sub_lt_one₃ gX hX (valuation_inertia_sub_lt_one hP hO' gI hX)
  have rY : EllipticTateModule.rs O (g Y) = EllipticTateModule.rs O Y := residue_eq_of_valuation_sub_lt_one₃ gY hY (valuation_inertia_sub_lt_one hP hO' gI hY)
  have mu : (D.u : Qb) ∈ O := (O.valuation_le_one_iff _).1 du.le
  have mr : D.r ∈ O := (O.valuation_le_one_iff _).1 dr
  have ms : D.s ∈ O := (O.valuation_le_one_iff _).1 ds
  have mt : D.t ∈ O := (O.valuation_le_one_iff _).1 dt
  refine ⟨X', Y', h3, rfl, ?_, ?_⟩
  · change X' = D.u ^ 2 * g X + D.r at cX
    rw [cX, residue_add_of_mem_valuationSubring (mul_mem (pow_mem mu 2) gX) mr, residue_mul_of_mem_valuationSubring (pow_mem mu 2) gX, residue_pow_of_mem mu, rX]
  · change Y' = D.u ^ 3 * g Y + D.u ^ 2 * D.s * g X + D.t at cY
    rw [cY, residue_add_of_mem_valuationSubring (add_mem (mul_mem (pow_mem mu 3) gY) (mul_mem (mul_mem (pow_mem mu 2) ms) gX)) mt,
      residue_add_of_mem_valuationSubring (mul_mem (pow_mem mu 3) gY) (mul_mem (mul_mem (pow_mem mu 2) ms) gX),
      residue_mul_of_mem_valuationSubring (pow_mem mu 3) gY, residue_mul_of_mem_valuationSubring (mul_mem (pow_mem mu 2) ms) gX, residue_mul_of_mem_valuationSubring (pow_mem mu 2) ms,
      residue_pow_of_mem mu, residue_pow_of_mem mu, rX, rY]

end TotallyRealModularity.PadicAlgClValuationRing

open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.PadicAlgClValuationRing

lemma two_pts {V : WeierstrassCurve Qb} (hΔ : V.Δ ≠ 0) {l : ℕ} (hl : l.Prime) :
    ∃ R R₂ : EllipticTateModule.Pt V, (l ^ 2) • R = 0 ∧ 2 • R ≠ 0 ∧ (l ^ 2) • R₂ = 0 ∧ R₂ ≠ 0 ∧ R₂ ≠ R ∧ R₂ ≠ -R := by
  have l0 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne_zero
  obtain ⟨-, fin, card⟩ := xn1 Qb V (l ^ 2) hΔ l0
  have cl : Nat.card {Q : EllipticTateModule.Pt V // (l ^ 2) • Q = 0} = (l ^ 2) ^ 2 := card (by exact_mod_cast l0)
  obtain ⟨-, fin2, card2⟩ := xn1 Qb V 2 hΔ two_ne_zero
  have c2 : Nat.card {Q : EllipticTateModule.Pt V // 2 • Q = 0} = 4 := by simpa using card2 (by norm_num)
  have l16 : 16 ≤ (l ^ 2) ^ 2 := by
    have := hl.two_le
    calc 16 = (2 ^ 2) ^ 2 := by norm_num
      _ ≤ (l ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left this 2) 2
  obtain ⟨R, hR, hR2⟩ : ∃ R : EllipticTateModule.Pt V, (l ^ 2) • R = 0 ∧ 2 • R ≠ 0 := by
    by_contra H; push Not at H
    have := Nat.card_le_card_of_injective (fun Q : {Q : EllipticTateModule.Pt V // (l ^ 2) • Q = 0} =>
      (⟨Q.1, H Q.1 Q.2⟩ : {Q : EllipticTateModule.Pt V // 2 • Q = 0}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    omega
  obtain ⟨R₂, hR₂, hs⟩ : ∃ Q : EllipticTateModule.Pt V, (l ^ 2) • Q = 0 ∧ Q ∉ ({0, R, -R} : Finset (EllipticTateModule.Pt V)) := by
    by_contra H; push Not at H
    have := Nat.card_le_card_of_injective (fun P : {P : EllipticTateModule.Pt V // (l ^ 2) • P = 0} =>
      (⟨P.1, H P.1 P.2⟩ : ({0, R, -R} : Finset (EllipticTateModule.Pt V))))
      (fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e))
    rw [cl, Nat.card_eq_fintype_card, Fintype.card_coe] at this
    have := Finset.card_le_three (a := (0 : EllipticTateModule.Pt V)) (b := R) (c := -R)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  exact ⟨R, R₂, hR, hR2, hR₂, hs.1, hs.2.1, hs.2.2⟩

lemma some_congr {κ : Type} [Field κ] {V : WeierstrassCurve κ} {a b a' b' : κ} {p : V.toAffine.Nonsingular a b}
    {p' : V.toAffine.Nonsingular a' b'} (ha : a = a') (hb : b = b') :
    (Point.some a b p : V.toAffine.Point) = Point.some a' b' p' := by subst ha hb; rfl

theorem inertia_fixes_level_torsion (k : Fld) (W : WeierstrassCurve Qb) (P : Ideal Zb) (hO : EllipticTateModule.IsEllipticCurveOver k W) (hP : P.IsMaximal)
    (hj : IsJIntegralAt W P) {l : ℕ} (hl : l.Prime) (hlP : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P ⊓ Gal k)
    (hfix : ∀ R : EllipticTateModule.Pt W, (l ^ 2) • R = 0 → EllipticTateModule.act W g R = R) :
    ∀ R : EllipticTateModule.Pt W, lev P • R = 0 → EllipticTateModule.act W g R = R := by
  obtain ⟨O, hO'⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  obtain ⟨C, -, hA⟩ := model k W P hO hP hj O hO'
  have gk := (Subgroup.mem_inf.1 hg).2
  have hV : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation (C • W) := by
    have := hA 1 (one_mem _); rwa [rh_one_eq_id, VariableChange.map_id] at this
  obtain ⟨D, du, dr, ds, dt, eu, er, es, et⟩ := cocyc hA gk
  obtain ⟨e, he, -⟩ := (EllipticTateModule.pointMap_additivity_holds Qb Qb W).2 C (C • W) rfl
  have hadd := (tateModuleExistence_holds₂ k W hO).1 g gk
  let A : EllipticTateModule.Pt W →+ EllipticTateModule.Pt W := AddMonoidHom.mk' (EllipticTateModule.act W g) hadd
  have VΔ : (C • W).Δ ≠ 0 := fun h0 => by have := hV.Δ; rw [h0, map_zero] at this; exact zero_ne_one this
  have vl2 : O.valuation ((l ^ 2 : ℕ) : Qb) = 1 := by rw [Nat.cast_pow, map_pow, v_nat hO' hlP, one_pow]
  have fixV : ∀ Q : EllipticTateModule.Pt (C • W), (l ^ 2) • Q = 0 → e.symm (EllipticTateModule.act W g (e Q)) = Q := fun Q hQ => by
    rw [hfix (e Q) (by rw [← map_nsmul, hQ, map_zero]), AddEquiv.symm_apply_apply]
  obtain ⟨-, hradd, -, -, -⟩ := reductionTheory_holds Qb _ _ _ _ (C • W) (rc O (C • W)) (good_reducedCurve hV)
  let f : EllipticTateModule.Pt (C • W) →+ EllipticTateModule.Pt (rc O (C • W)) := AddMonoidHom.mk' _ hradd
  have fixrel : ∀ X Y (h : (C • W).toAffine.Nonsingular X Y),
      (l ^ 2) • (Point.some X Y h : EllipticTateModule.Pt (C • W)) = 0 →
      EllipticTateModule.rs O X = EllipticTateModule.rs O D.u ^ 2 * EllipticTateModule.rs O X + EllipticTateModule.rs O D.r ∧
      EllipticTateModule.rs O Y = EllipticTateModule.rs O D.u ^ 3 * EllipticTateModule.rs O Y + EllipticTateModule.rs O D.u ^ 2 * EllipticTateModule.rs O D.s * EllipticTateModule.rs O X + EllipticTateModule.rs O D.t := by
    intro X Y h hQ
    obtain ⟨hX, hY, -⟩ := tor_int hV vl2 hQ
    obtain ⟨X', Y', h', e', r1, r2⟩ := rel hO hP hO' hg du dr ds dt eu er es et e he h hX hY
    rw [fixV _ hQ] at e'
    obtain ⟨rfl, rfl⟩ := Point.some.inj e'
    exact ⟨r1, r2⟩
  obtain ⟨R, R₂, hR, hR2, hR₂, hR₂0, hR₂R, hR₂R'⟩ := two_pts VΔ hl
  rcases R with _ | ⟨X₁, Y₁, h₁⟩
  · exact absurd (smul_zero 2) hR2
  rcases R₂ with _ | ⟨X₂, Y₂, h₂⟩
  · exact absurd rfl hR₂0
  have hN : (l ^ 2) • (-(Point.some X₁ Y₁ h₁) : EllipticTateModule.Pt (C • W)) = 0 := by rw [smul_neg, hR, neg_zero]
  rw [Point.neg_some] at hN
  obtain ⟨-, -, k1, ek1⟩ := tor_int hV vl2 hR
  obtain ⟨-, -, k2, ek2⟩ := tor_int hV vl2 hR₂
  obtain ⟨-, -, k3, ek3⟩ := tor_int hV vl2 hN
  have d1 : EllipticTateModule.rs O X₁ ≠ EllipticTateModule.rs O X₂ := by
    intro hx
    rcases Y_eq_of_X_eq k1.1 k2.1 hx with hy | hy
    · exact hR₂R (red_inj hV vl2 hR hR₂ (by rw [ek1, ek2]; exact some_congr hx hy)).symm
    · apply hR₂R'
      have : (Point.some X₁ Y₁ h₁ : EllipticTateModule.Pt (C • W)) = -(Point.some X₂ Y₂ h₂) := by
        refine red_inj hV vl2 hR (by rw [smul_neg, hR₂, neg_zero]) ?_
        show _ = f (-(Point.some X₂ Y₂ h₂))
        rw [map_neg]
        show _ = -(EllipticTateModule.red O.valuation (EllipticTateModule.rs O) (C • W) (rc O (C • W)) (Point.some X₂ Y₂ h₂))
        rw [ek1, ek2, Point.neg_some]; exact some_congr hx hy
      rw [this, neg_neg]
  have d2 : EllipticTateModule.rs O Y₁ ≠ EllipticTateModule.rs O ((C • W).toAffine.negY X₁ Y₁) := by
    intro hy
    apply hR2
    have : (Point.some X₁ Y₁ h₁ : EllipticTateModule.Pt (C • W)) = -(Point.some X₁ Y₁ h₁) := by
      rw [Point.neg_some]; exact red_inj hV vl2 hR hN (by rw [ek1, ek3]; exact some_congr rfl hy)
    rw [two_nsmul]; nth_rewrite 2 [this]; exact add_neg_cancel _
  obtain ⟨a1, a2⟩ := fixrel _ _ h₁ hR
  obtain ⟨b1, b2⟩ := fixrel _ _ h₂ hR₂
  obtain ⟨-, c2⟩ := fixrel _ _ _ hN
  obtain ⟨hu1, hr0, hs0, ht0⟩ := rig a1 a2 b1 b2 a1 a2 c2 d1 d2
  intro R hR
  have hQ : lev P • e.symm R = 0 := by rw [← map_nsmul, hR, map_zero]
  rcases hQ' : e.symm R with _ | ⟨X, Y, h⟩
  · have : R = 0 := by rw [← e.apply_symm_apply R, hQ']; exact map_zero e
    rw [this]; exact A.map_zero
  · rw [hQ'] at hQ
    obtain ⟨hX, hY, k, ek⟩ := tor_int hV (v_lev hP hO') hQ
    obtain ⟨X', Y', h', e', r1, r2⟩ := rel hO hP hO' hg du dr ds dt eu er es et e he h hX hY
    have eR : e (Point.some X Y h) = R := by rw [← hQ', AddEquiv.apply_symm_apply]
    rw [eR] at e'
    have hQ2 : lev P • (Point.some X' Y' h' : EllipticTateModule.Pt (C • W)) = 0 := by
      rw [← e', ← map_nsmul]
      show e.symm (lev P • A R) = 0
      rw [← map_nsmul A, hR, map_zero, map_zero]
    obtain ⟨-, -, k', ek'⟩ := tor_int hV (v_lev hP hO') hQ2
    have : (Point.some X' Y' h' : EllipticTateModule.Pt (C • W)) = Point.some X Y h :=
      red_inj hV (v_lev hP hO') hQ2 hQ (by
        rw [ek', ek]; apply some_congr
        · rw [r1, hu1, hr0]; ring
        · rw [r2, hu1, hs0, ht0]; ring)
    rw [this] at e'
    calc EllipticTateModule.act W g R = e (e.symm (EllipticTateModule.act W g R)) := (e.apply_symm_apply _).symm
      _ = R := by rw [e', eR]

end TotallyRealModularity.PadicAlgClValuationRing
end
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace TotallyRealModularity

theorem potentiallyGoodReduction_holds : PotentiallyGoodReduction := PadicAlgClValuationRing.potentiallyGoodReduction_proof

theorem neronOggShafarevichPotentiallyGood_holds : NeronOggShafarevichPotentiallyGood := by
  intro l _ k W e ρ P hO hT hP hl hj hU
  refine PadicAlgClValuationRing.exists_goodAt_of_inertia_le k W P hO hP hj k le_rfl hO.fd fun g hg => ?_
  have gk := (Subgroup.mem_inf.1 hg).2
  rw [((PadicAlgClValuationRing.tateModuleExistence_holds₂ k W hO).2.2.2.1 (PadicAlgClValuationRing.lev P) (PadicAlgClValuationRing.lev_ne P)).2.2 g]
  refine ⟨gk, PadicAlgClValuationRing.inertia_fixes_level_torsion k W P hO hP hj (Fact.out) hl hg fun R hR => ?_⟩
  obtain ⟨hB, hM⟩ := hT
  have m := hM g gk
  rw [hU g hg, Units.val_one] at m
  have hadd := (PadicAlgClValuationRing.tateModuleExistence_holds₂ k W hO).1 g gk
  let A : EllipticTateModule.Pt W →+ EllipticTateModule.Pt W := AddMonoidHom.mk' (EllipticTateModule.act W g) hadd
  have l1 : 1 < l ^ 2 := Nat.one_lt_pow two_ne_zero (Fact.out : l.Prime).one_lt
  have fixe : ∀ j, EllipticTateModule.act W g (e 2 j) = e 2 j := fun j => by
    rw [m 2 j, Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq, map_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt l1, one_smul]
    · intro i _ hij; rw [Matrix.one_apply_ne hij, map_zero, ZMod.val_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  obtain ⟨c, rfl⟩ := hB.span 2 R hR
  show A (∑ i, c i • e 2 i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul]; exact congrArg _ (fixe i)

end TotallyRealModularity
end
end
