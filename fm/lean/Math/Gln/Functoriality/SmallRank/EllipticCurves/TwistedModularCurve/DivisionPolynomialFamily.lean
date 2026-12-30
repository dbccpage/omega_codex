import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.Functoriality.SmallRank.Curves.MoretBailly.LocalFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve IsLocalRing
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv SEq)
noncomputable section
namespace TotallyRealModularity.P.E
section poly
variable {R R' : Type} [CommRing R] [CommRing R']

lemma fam_map (f : R →+* R') (l : ℕ) (a b x : R) (k : ℕ) :
    f ((fam l a b x).coeff k) = (fam l (f a) (f b) (f x)).coeff k := by
  have := S.ev_map (mapRingHom f) l (C a) (C b + X) (C x)
  simp only [coe_mapRingHom, Polynomial.map_add, map_C, map_X] at this
  rw [fam, fam, ← this, coeff_map]

lemma fam_eval (l : ℕ) (a b x t : R) : (fam l a b x).eval t = ((cv a (b + t)).preΨ' l).eval x := by
  have := S.ev_map (evalRingHom t) l (C a) (C b + X) (C x)
  simpa [fam] using this

def bl (l : ℕ) (a b x : R) : R := (taylor x ((cv a b).preΨ' l)).coeff l

lemma divisionValue_map (f : R →+* R') (l : ℕ) (a b x : R) : f (bl l a b x) = bl l (f a) (f b) (f x) := by
  rw [bl, bl, ← coeff_map, map_taylor, ← S.map_twoTorsionCurve, map_preΨ']

lemma expand2 (p : R[X]) (t : R) : p.eval t = p.coeff 0 + p.coeff 1 * t + t ^ 2 * (divX (divX p)).eval t := by
  conv_lhs => rw [← divX_mul_X_add p, ← divX_mul_X_add (divX p)]
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX, zero_add]
  ring
end poly

section val
variable (O : ValuationSubring Qb)

lemma nat_mem (a : ℕ) : O.valuation (a : Qb) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O a)

lemma pow_int {l : ℕ} {u : Qb} (hl : (l : Qb) ≠ 0) (h : (u - 1) / l ∈ O) (d : ℕ) : (u ^ d - 1) / l ∈ O := by
  have hu : u ∈ O := by
    have := add_mem (mul_mem (natCast_mem O l) h) (O.one_mem)
    rwa [mul_div_cancel₀ _ hl, sub_add_cancel] at this
  induction d with
  | zero => simp [O.zero_mem]
  | succ d ih =>
    have := add_mem (mul_mem hu ih) h
    rwa [show u * ((u ^ d - 1) / l) + (u - 1) / l = (u ^ (d + 1) - 1) / l by field_simp; ring] at this

variable {O}

lemma fam_congr {l : ℕ} {a b a' b' x : Qb} (ha : a ∈ O) (hb : b ∈ O) (hx : x ∈ O)
    (ha' : O.valuation (a' - a) < 1) (hb' : O.valuation (b' - b) < 1) (k : ℕ) :
    O.valuation ((fam l a' b' x).coeff k - (fam l a b x).coeff k) < 1 := by
  have m := O.mem_of_valuation_le_one
  lift a' to O using m _ (S.le_of O ((O.valuation_le_one_iff _).2 ha) ha')
  lift b' to O using m _ (S.le_of O ((O.valuation_le_one_iff _).2 hb) hb')
  lift a to O using ha
  lift b to O using hb
  lift x to O using hx
  have e : ∀ a b : O, (fam l (a : Qb) b x).coeff k = ((fam l a b x).coeff k : O) :=
    fun a b => (fam_map O.subtype l a b x k).symm
  rw [← S.res_eq] at ha' hb'
  rw [e, e, ← S.res_eq, fam_map, fam_map, ha', hb']

lemma divisionValue_congr {l : ℕ} {a b b' x : Qb} (ha : a ∈ O) (hb : b ∈ O) (hx : x ∈ O) (hb' : O.valuation (b' - b) < 1) :
    O.valuation (bl l a b' x - bl l a b x) < 1 := by
  have m := O.mem_of_valuation_le_one
  lift b' to O using m _ (S.le_of O ((O.valuation_le_one_iff _).2 hb) hb')
  lift a to O using ha
  lift b to O using hb
  lift x to O using hx
  have e : ∀ b : O, bl l (a : Qb) b x = (bl l a b x : O) := fun b => (divisionValue_map O.subtype l a b x).symm
  rw [← S.res_eq] at hb'
  rw [e, e, ← S.res_eq, divisionValue_map, divisionValue_map, hb']

def tt (l : ℕ) (a b x lam c : Qb) : Qb :=
  -((fam l a b x).coeff 0 / l + bl l a b x * lam ^ l * c) / (fam l a b x).coeff 1

lemma fam_int {l : ℕ} {a b x : Qb} (ha : a ∈ O) (hb : b ∈ O) (hx : x ∈ O) (k : ℕ) : (fam l a b x).coeff k ∈ O := by
  lift a to O using ha
  lift b to O using hb
  lift x to O using hx
  have e := (fam_map O.subtype l a b x k).symm
  simp only [ValuationSubring.coe_subtype] at e
  exact e ▸ ((fam l a b x).coeff k).2

lemma divisionValue_mem {l : ℕ} {a b x : Qb} (ha : a ∈ O) (hb : b ∈ O) (hx : x ∈ O) : bl l a b x ∈ O := by
  lift a to O using ha
  lift b to O using hb
  lift x to O using hx
  have e := (divisionValue_map O.subtype l a b x).symm
  simp only [ValuationSubring.coe_subtype] at e
  exact e ▸ (bl l a b x).2

lemma tt_int {l : ℕ} {a b x lam c : Qb} (hl : (l : Qb) ≠ 0) (ha : a ∈ O) (hb : b ∈ O) (hx : x ∈ O) (hlam : lam ∈ O) (hc : c ∈ O)
    (h0 : O.valuation ((fam l a b x).coeff 0) ≤ O.valuation (l : Qb)) (h1 : O.valuation ((fam l a b x).coeff 1) = 1) :
    tt l a b x lam c ∈ O := by
  have v0 : O.valuation (l : Qb) ≠ 0 := (Valuation.ne_zero_iff _).2 hl
  have i0 : (fam l a b x).coeff 0 / l ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ h0 zero_le)
  have i1 := add_mem i0 (mul_mem (mul_mem (divisionValue_mem (l := l) ha hb hx) (pow_mem hlam l)) hc)
  refine (O.valuation_le_one_iff _).1 ?_
  rw [tt, map_div₀, h1, div_one, Valuation.map_neg]
  exact (O.valuation_le_one_iff _).2 i1

lemma tt_fix (f : Qb →+* Qb) {l : ℕ} {a b x lam c : Qb} (ha : f a = a) (hb : f b = b) (hx : f x = x) (hlam : f lam = lam)
    (hc : f c = c) : f (tt l a b x lam c) = tt l a b x lam c := by
  simp only [tt, map_div₀, map_neg, map_add, map_mul, map_pow, fam_map, divisionValue_map, ha, hb, hx, hlam, hc, map_natCast]

lemma krasner_condition_valuation_lt_one {l : ℕ} {a b x lam c s : Qb} (hl : (l : Qb) ≠ 0) (vl : O.valuation (l : Qb) < 1) (ha : a ∈ O) (hb : b ∈ O)
    (hx : x ∈ O) (hlam : lam ∈ O) (hc : c ∈ O) (hs0 : s ∈ O) (h1 : O.valuation ((fam l a b x).coeff 1) = 1)
    (hs : O.valuation (s - tt l a b x lam c) < 1) :
    O.valuation (((cv a (b + l * s)).preΨ' l).eval x / l + bl l a (b + l * s) x * lam ^ l * c) < 1 := by
  have hls : O.valuation (b + l * s - b) < 1 := by
    rw [add_sub_cancel_left, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le vl ((O.valuation_le_one_iff _).2 hs0)
  have hB := divisionValue_congr (l := l) ha hb hx hls
  set G := fam l a b x with hG
  have g1 : G.coeff 1 ≠ 0 := fun e => by simp [e] at h1
  obtain ⟨q, hq, e⟩ : ∃ q ∈ O, ((cv a (b + l * s)).preΨ' l).eval x =
      G.coeff 0 + G.coeff 1 * (l * s) + (l * s) ^ 2 * q := by
    lift a to O using ha
    lift b to O using hb
    lift x to O using hx
    lift s to O using hs0
    have ee := expand2 (fam l a b x) ((l : O) * s)
    rw [fam_eval] at ee
    have := congrArg (O.subtype) ee
    rw [S.ev_map] at this
    simp only [map_add, map_mul, map_pow, fam_map, map_natCast, ValuationSubring.coe_subtype] at this
    exact ⟨_, SetLike.coe_mem _, this⟩
  rw [e, show (G.coeff 0 + G.coeff 1 * (l * s) + (l * s) ^ 2 * q) / l + bl l a (b + l * s) x * lam ^ l * c =
    G.coeff 1 * (s - tt l a b x lam c) + l * (s ^ 2 * q) + (bl l a (b + l * s) x - bl l a b x) * (lam ^ l * c) by
      rw [tt, ← hG]; field_simp; ring]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · rw [map_mul, h1, one_mul]; exact hs
  · rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le vl
      ((O.valuation_le_one_iff _).2 (mul_mem (pow_mem hs0 2) hq))
  · rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hB
      ((O.valuation_le_one_iff _).2 (mul_mem (pow_mem hlam l) hc))
end val

lemma good_of {F : Fld} {O : ValuationSubring Qb} {P : Ideal Zb} {W : WeierstrassCurve Qb} (h : IsValuationRingOf O P)
    (hI : IsIntegralUnitDiscriminant O.valuation W) : ∃ a, GoodAt F W P a := by
  refine ⟨_, O, 1, ⟨EllipticTateModule.rs O W.a₁, EllipticTateModule.rs O W.a₂, EllipticTateModule.rs O W.a₃, EllipticTateModule.rs O W.a₄, EllipticTateModule.rs O W.a₆⟩, h,
    ⟨F.one_mem, F.zero_mem, F.zero_mem, F.zero_mem⟩, ?_, rfl⟩
  rw [one_smul]
  exact ⟨MoretBaillyTheory.AbsoluteGaloisTransfer.rd O, hI, rfl⟩

section lin
variable {l : ℕ} [Fact l.Prime]

lemma cyc_pow (g : G) {ζ : Qb} (h : ζ ^ l = 1) : g ζ = ζ ^ (eb l g).val := by
  have hs : g ζ = _ := cyclotomicCharacter.spec l (L := Qb) (n := 1) g.toRingEquiv ζ (by simpa using h)
  rw [hs, pow_eq_pow_mod _ h, pow_eq_pow_mod (eb l g).val h]
  congr 1
  have e : (((cyclotomicCharacter Qb l g.toRingEquiv).val.toZModPow 1).val : ZMod l) = eb l g := by
    show _ = PadicInt.toZMod (cyclotomicCharacter Qb l g.toRingEquiv).val
    rw [← MoretBaillyTheory.WeierstrassNormalFormTorsion.val_toZModPow_one]
  rw [← e, ZMod.val_natCast]
  simp

lemma equivariant_upperTriangular_matrix {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E} {g₀ : Matrix (Fin 2) (Fin 2) (ZMod l)}
    {σ : G} (hadd : ∀ P Q, act E σ (P + Q) = act E σ P + act E σ Q) {e κ : ℕ}
    (hT : act E σ (β (g₀ *ᵥ ![1, 0])) = e • β (g₀ *ᵥ ![1, 0]))
    (hQ : act E σ (β (g₀ *ᵥ ![0, 1])) = β (g₀ *ᵥ ![0, 1]) + κ • β (g₀ *ᵥ ![1, 0])) :
    Eqv E β g₀ σ !![(e : ZMod l), (κ : ZMod l); 0, 1] := by
  intro m
  set f : Pt E →+ Pt E := AddMonoidHom.mk' (act E σ) hadd with hf
  have hfa : ∀ P, EllipticTateModule.pm E E σ P = f P := fun _ => rfl
  have vec : ∀ m : Fin 2 → ZMod l, m = (m 0).val • ![1, 0] + (m 1).val • ![0, 1] := fun m => by
    ext i; fin_cases i <;> simp
  have vec' : !![(e : ZMod l), (κ : ZMod l); 0, 1] *ᵥ m =
      ((m 0).val * e + (m 1).val * κ) • ![1, 0] + (m 1).val • ![0, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; ring
  rw [vec', hfa]
  conv_rhs => rw [vec m]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_nsmul]
  have hT' : f (β (g₀ *ᵥ ![1, 0])) = e • β (g₀ *ᵥ ![1, 0]) := hT
  have hQ' : f (β (g₀ *ᵥ ![0, 1])) = β (g₀ *ᵥ ![0, 1]) + κ • β (g₀ *ᵥ ![1, 0]) := hQ
  rw [hT', hQ', add_nsmul, mul_nsmul', mul_nsmul', nsmul_add]
  abel_nf

lemma seq_of {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E} {g₀ : Matrix (Fin 2) (Fin 2) (ZMod l)}
    {X : GL (Fin 2) (ZMod l)} {ε : (ZMod l)ˣ} {H : Set G} {r : Rep 2 (ZMod l)} (hd : g₀.det ≠ 0)
    (hsq : IsSquare (g₀.det * ε))
    (h : ∀ σ ∈ H, ∃ e κ κ' : ℕ, (X * r σ * X⁻¹).val = !![(e : ZMod l), (κ : ZMod l); 0, 1] ∧
      (κ' : ZMod l) = ε * X.val.det * κ ∧ Eqv E β g₀ σ !![(e : ZMod l), (κ' : ZMod l); 0, 1]) :
    SEq E β H r := by
  obtain ⟨c, hc⟩ := hsq
  have hX : X.val.det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _
  have hε : (ε : ZMod l) ≠ 0 := ε.ne_zero
  have c0 : c ≠ 0 := fun e => by
    rw [e, mul_zero] at hc
    exact (mul_ne_zero hd hε) hc
  set D : ZMod l := ε * X.val.det with hD
  set Y : Matrix (Fin 2) (Fin 2) (ZMod l) := !![D, 0; 0, 1] * X.val with hY
  set w : ZMod l := c * X.val.det with hw
  have w0 : w ≠ 0 := mul_ne_zero c0 hX
  refine ⟨w⁻¹ • (g₀ * Y), ?_, fun σ hσ m => ?_⟩
  · rw [Matrix.det_smul, Matrix.det_mul, hY, Matrix.det_mul, Matrix.det_fin_two_of]
    simp only [Fintype.card_fin]
    field_simp
    rw [hw, hD]
    linear_combination (X.val.det) ^ 2 * hc
  · obtain ⟨e, κ, κ', h1, h2, h3⟩ := h σ hσ
    have hYR : Y * (r σ).val = !![(e : ZMod l), (κ' : ZMod l); 0, 1] * Y := by
      have hXR : X.val * (r σ).val = !![(e : ZMod l), (κ : ZMod l); 0, 1] * X.val := by
        have e : X * r σ = (X * r σ * X⁻¹) * X := by group
        rw [← h1, ← Units.val_mul, ← Units.val_mul, ← e]
      rw [hY, Matrix.mul_assoc, hXR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hD] <;> ring
    have e1 : (w⁻¹ • (g₀ * Y)) *ᵥ ((r σ).val *ᵥ m) =
        g₀ *ᵥ (!![(e : ZMod l), (κ' : ZMod l); 0, 1] *ᵥ (w⁻¹ • (Y *ᵥ m))) := by
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_assoc, hYR, Matrix.smul_mulVec]
    have e2 : (w⁻¹ • (g₀ * Y)) *ᵥ m = g₀ *ᵥ (w⁻¹ • (Y *ᵥ m)) := by
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [e1, e2]
    exact h3 _
end lin
end TotallyRealModularity.P.E
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.GoodReductionValuationRing
noncomputable section
namespace TotallyRealModularity.P.U
variable {O O' : ValuationSubring Qb} {P : Ideal Zb}

theorem valuationSubring_eq_of_centered (hP : P.IsMaximal) (h : IsValuationRingOf O P) (h' : IsValuationRingOf O' P) : O' = O := by
  ext x; rw [frac hP h', frac hP h]

theorem val_mono (hP : P.IsMaximal) (h : IsValuationRingOf O P) {g : G} (hg : g ∈ Dec P) {a b : Qb}
    (e : O.valuation a ≤ O.valuation b) : O.valuation (g a) ≤ O.valuation (g b) := by
  have gm : ∀ x, x ∈ O → g x ∈ O := fun x hx => (smul_mem_valuationSubring_iff hP h (by rwa [mem_Dec.1 hg])).2 hx
  by_cases b0 : b = 0
  · have : a = 0 := by
      subst b0
      simpa using e
    simp [this, b0]
  have gb : g b ≠ 0 := by simpa using b0
  have : a / b ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ e zero_le
  have := gm _ this
  rw [map_div₀, ← O.valuation_le_one_iff, map_div₀] at this
  have v0 : O.valuation (g b) ≠ 0 := by simpa using gb
  exact (div_le_one₀ (zero_lt_iff.2 v0)).1 this

theorem fin_orbit (g : G) (z : Qb) : ∃ n : ℕ, 0 < n ∧ (g ^ n) z = z := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hf : ((minpoly ℚ z).rootSet Qb).Finite := Polynomial.rootSet_finite _ _
  have hm : ∀ n : ℕ, (g ^ n) z ∈ (minpoly ℚ z).rootSet Qb := fun n => by
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have := hf.to_subtype
  obtain ⟨a, b, ab, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨(g ^ n) z, hm n⟩ : (minpoly ℚ z).rootSet Qb))
  have e' : (g ^ a) z = (g ^ b) z := congrArg Subtype.val e
  wlog l : a < b generalizing a b
  · exact this b a ab.symm e.symm e'.symm (by omega)
  refine ⟨b - a, by omega, ?_⟩
  apply (g ^ a).injective
  rw [e', ← AlgEquiv.mul_apply, ← pow_add]
  congr 2; omega

theorem val_dec (hP : P.IsMaximal) (h : IsValuationRingOf O P) {g : G} (hg : g ∈ Dec P) (z : Qb) :
    O.valuation (g z) = O.valuation z := by
  obtain ⟨n, n0, e⟩ := fin_orbit g z
  have up : ∀ {a b : Qb}, O.valuation a ≤ O.valuation b → ∀ m : ℕ,
      O.valuation ((g ^ m) a) ≤ O.valuation ((g ^ m) b) := fun {a b} ab m => by
    induction m with
    | zero => simpa using ab
    | succ m ih => rw [pow_succ']; exact val_mono hP h hg ih
  have sh : ∀ m : ℕ, (g ^ m) (g z) = (g ^ (m + 1)) z := fun m => by
    rw [← AlgEquiv.mul_apply, ← pow_succ]
  let f : ℕ → _ := fun m => O.valuation ((g ^ m) z)
  have f0 : f 0 = O.valuation z := by simp [f]
  have f1 : f 1 = O.valuation (g z) := by simp [f]
  have fn : f n = O.valuation z := by show O.valuation ((g ^ n) z) = _; rw [e]
  rcases le_total (O.valuation (g z)) (O.valuation z) with c | c
  · have : Antitone f := antitone_nat_of_succ_le fun m => by
      have := up c m
      rwa [sh] at this
    exact le_antisymm c (by rw [← fn, ← f1]; exact this n0)
  · have : Monotone f := monotone_nat_of_le_succ fun m => by
      have := up c m
      rwa [sh] at this
    exact le_antisymm (by rw [← fn, ← f1]; exact this n0) c

theorem unr_core (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) {l : ℕ}
    (l0 : l ≠ 0) (hl : (l : 𝓞 k) ∉ v.asIdeal ^ 2) {a : 𝓞 k} (ha : a ∈ v.asIdeal) :
    ∃ d ∉ v.asIdeal, ∃ n : 𝓞 k, a * d = l * n := by
  have lne : (l : 𝓞 k) ≠ 0 := by exact_mod_cast l0
  have lk : ((l : 𝓞 k) : k) ≠ 0 := by exact_mod_cast l0
  have h1 : v.intValuation a ≤ v.intValuation (l : 𝓞 k) := by
    rw [← v.intValuation_le_pow_iff_mem] at hl
    have ha' : v.intValuation a ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
      rw [v.intValuation_le_pow_iff_mem, pow_one]; exact ha
    refine ha'.trans ?_
    rw [v.intValuation_if_neg lne] at hl ⊢
    rw [WithZero.exp_le_exp] at hl ⊢
    push_cast at hl ⊢
    omega
  have h2 : v.valuation k ((a : k) / (l : 𝓞 k)) ≤ 1 := by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    rw [show ((a : 𝓞 k) : k) = algebraMap (𝓞 k) k a from rfl, show (((l : 𝓞 k)) : k) = algebraMap (𝓞 k) k (l : 𝓞 k) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    exact h1
  obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer _ h2
  refine ⟨d, d.2, n, ?_⟩
  apply RingOfIntegers.coe_injective
  have e' : ((n : 𝓞 k) : k) = (a : k) / (l : 𝓞 k) * ((d : 𝓞 k) : k) := e.symm
  show (a : k) * ((d : 𝓞 k) : k) = ((l : 𝓞 k) : k) * (n : k)
  rw [e']; field_simp

theorem not_sq (k : Type) [Field k] [NumberField k] (q : Ideal (𝓞 k)) [q.IsPrime] [Algebra.IsUnramifiedAt ℤ q]
    {l : ℕ} (hl : l.Prime) (lq : (l : 𝓞 k) ∈ q) : (l : 𝓞 k) ∉ q ^ 2 := fun c => by
  have l0 : ((l : ℤ)) ≠ 0 := by exact_mod_cast hl.ne_zero
  have e1 : q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one q ℤ
  have ml : (Ideal.span {(l : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
  have hu : Ideal.span {(l : ℤ)} = q.under ℤ := by
    refine ml.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using lq
  have : q.LiesOver (Ideal.span {(l : ℤ)}) := ⟨hu⟩
  have mp : (Ideal.span {(l : ℤ)}).map (algebraMap ℤ (𝓞 k)) ≠ ⊥ := by
    rw [Ne, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot]
    simpa using hl.ne_zero
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' (p := Ideal.span {(l : ℤ)}) (q := q) mp] at e1
  have hle : (Ideal.span {(l : ℤ)}).map (algebraMap ℤ (𝓞 k)) ≤ q := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using lq
  refine (Ideal.ramificationIdx'_ne_one_iff hle).2 ?_ e1
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa using c

theorem unr_val (hP : P.IsMaximal) (h : IsValuationRingOf O P) {l : ℕ} (hl : l.Prime) (lP : (l : Zb) ∈ P) {z : Qb}
    (hz : ∀ g ∈ Ine P, g z = z) (vz : O.valuation z < 1) : O.valuation z ≤ O.valuation (l : Qb) := by
  let k : Fld := IntermediateField.adjoin ℚ {z}
  have zk : z ∈ k := IntermediateField.mem_adjoin_simple_self ℚ z
  have fd : FiniteDimensional ℚ k := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : NumberField k := CharactersWithLocalConditions.nf k
  have : P.IsMaximal := hP
  have hI : Ine P ≤ Gal k := fun g hg => by
    rw [mem_Gal]
    intro x hx
    have hle : k ≤ IntermediateField.fixedField (Ine P) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact fun f => hz f.1 f.2
    exact hle hx ⟨g, hg⟩
  have hu := WeilDeligneTheory.unram_int k P hI
  let q : Ideal (𝓞 k) := P.under (𝓞 k)
  have lq : (l : 𝓞 k) ∈ q := by simpa [q, Ideal.mem_comap] using lP
  have qb : q ≠ ⊥ := fun c => by
    rw [c, Ideal.mem_bot] at lq
    exact hl.ne_zero (by exact_mod_cast lq)
  have ns := not_sq k q (hl := hl) lq
  let v : HeightOneSpectrum (𝓞 k) := ⟨q, inferInstance, qb⟩
  have mz : ∀ a : 𝓞 k, (a : Qb) = ((algebraMap (𝓞 k) Zb a : Zb) : Qb) := fun _ => rfl
  have va : ∀ a : 𝓞 k, O.valuation ((a : k) : Qb) ≤ 1 := fun a => (O.valuation_le_one_iff _).2 (h (algebraMap (𝓞 k) Zb a)).1
  have mem : ∀ a : 𝓞 k, O.valuation ((a : k) : Qb) < 1 ↔ a ∈ q := fun a => by
    rw [Ideal.mem_comap]; exact ((h (algebraMap (𝓞 k) Zb a)).2).symm
  obtain ⟨n, d, e | e⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (⟨z, zk⟩ : k)
  · have e' : z * ((d : 𝓞 k) : k) = ((n : k) : Qb) := congrArg (fun x : k => (x : Qb)) e
    have d1 : O.valuation (((d : 𝓞 k) : k) : Qb) = 1 := le_antisymm (va _) (not_lt.1 fun c => d.2 ((mem _).1 c))
    have vn : O.valuation (((n : 𝓞 k) : k) : Qb) = O.valuation z := by rw [← e', map_mul, d1, mul_one]
    obtain ⟨d', hd', m, e2⟩ := unr_core k v hl.ne_zero ns ((mem n).1 (vn ▸ vz))
    have d2 : O.valuation (((d' : 𝓞 k) : k) : Qb) = 1 := le_antisymm (va _) (not_lt.1 fun c => hd' ((mem _).1 c))
    have e3 : ((n : k) : Qb) * ((d' : k) : Qb) = (l : Qb) * ((m : k) : Qb) := by
      have := congrArg (fun x : 𝓞 k => (((x : k)) : Qb)) e2
      simpa using this
    have := congrArg O.valuation e3
    rw [map_mul, map_mul, vn, d2, mul_one] at this
    rw [this]
    exact mul_le_of_le_one_right' (va m)
  · have e' : z * ((n : k) : Qb) = (((d : 𝓞 k) : k) : Qb) := congrArg (fun x : k => (x : Qb)) e
    have d1 : O.valuation (((d : 𝓞 k) : k) : Qb) = 1 := le_antisymm (va _) (not_lt.1 fun c => d.2 ((mem _).1 c))
    have : O.valuation z * O.valuation ((n : k) : Qb) = 1 := by rw [← map_mul, e', d1]
    exact absurd this (ne_of_lt (mul_lt_one_of_lt_of_le vz (va n)))

theorem approx (F : Fld) (S : Finset (Ideal Zb)) (t : Ideal Zb → Qb) (hF : TR F)
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ∀ g ∈ loc F P, g (t P) = t P)
    (hd : ∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') :
    ∃ a ∈ F, ∀ P ∈ S, ∀ O, IsValuationRingOf O P → O.valuation (a - t P) < 1 := by
  obtain ⟨R, _, _, x, c, dn, hx, -, -⟩ := MoretBaillyTheory.localCompletionsExist₂ F hF S (fun P h => (hS P h).1) hd
  have hp : ∀ P : S, ∃ p : (x (.inl P)).k, (x (.inl P)).j (t P) = algebraMap _ _ p := fun P => by
    obtain ⟨p, e⟩ := ((hx P).1 (t P.1)).2 (hS _ P.2).2
    exact ⟨p, e.symm⟩
  choose p hp using hp
  let tgt : ∀ v, (x v).k := fun v => match v with
    | .inl P => p P
    | .inr _ => 0
  let U : Set (∀ v, (x v).k) := ⋂ P : S, {w | ‖w (.inl P) - p P‖ < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun P =>
    isOpen_lt (((continuous_apply _).sub continuous_const).norm) continuous_const
  have ht : tgt ∈ U := Set.mem_iInter.2 fun P => by simp [tgt]
  obtain ⟨a, ha⟩ := dn.exists_mem_open hU ⟨tgt, ht⟩
  refine ⟨a, a.2, fun P hP O hO => ?_⟩
  have hc := (hx ⟨P, hP⟩).2 O hO ((a : Qb) - t P) (algebraMap F (x (.inl ⟨P, hP⟩)).k a - p ⟨P, hP⟩) (by
    rw [map_sub, map_sub, (x (.inl ⟨P, hP⟩)).cm a, hp ⟨P, hP⟩])
  exact hc.2 (Set.mem_iInter.1 ha ⟨P, hP⟩)

end TotallyRealModularity.P.U
end
end
