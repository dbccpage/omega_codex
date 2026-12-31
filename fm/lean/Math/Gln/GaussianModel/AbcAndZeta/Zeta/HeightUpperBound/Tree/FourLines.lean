import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Semistable
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.HarmonicPoints
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Instability
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP ParabolicBundle JetFlag
open FiltrationCone LocalFrame ModP.DigitProfile MeasureTheory Filter LatticeBox
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace HeightUpperBound

def line {κ R : Type} [AddCommGroup R] (v : Fin 4) : (κ ⊕ κ → R) →+ κ → R where
  toFun Z k := ![Z (.inl k), Z (.inl k) + Z (.inr k), Z (.inl k) - Z (.inr k), Z (.inr k)] v
  map_zero' := by fin_cases v <;> simp [Pi.zero_def]
  map_add' Z Z' := by fin_cases v <;> simp [Pi.add_def, add_add_add_comm, add_sub_add_comm]

theorem bijective_lines {κ R : Type} [AddCommGroup R] {v : Fin 4} (hv : v ≠ 3) :
    Bijective fun Z : κ ⊕ κ → R => (line 3 Z, line v Z) := by
  refine bijective_iff_has_inverse.2
    ⟨fun p => Sum.elim (p.2 - line v (Sum.elim 0 p.1)) p.1, fun Z => ?_, fun p => ?_⟩ <;>
  fin_cases v <;> simp_all [line, funext_iff]

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Δ κ : Type} [Fintype Δ]
  [Nonempty Δ] [Fintype κ] [DecidableEq κ] {ϱ : ℝ≥0}

variable {V : Δ → κ ⊕ κ → 𝓞 L} {a c : κ → DigitProfile}

omit [Fintype Δ] [Nonempty Δ] [Fintype κ] [DecidableEq κ] in
theorem line_comp_eq (v : Fin 4) :
    line v ∘ V = line 0 ∘ (linearPolynomialCoords κ).chart (fourMarkedPoints _ v) ∘ V := by
  ext d k
  fin_cases v <;>
    simp [line, coe_fourMarkedPoints, SpectralMeasure.linearPolynomialCoords_chart_some,
      SpectralMeasure.PolynomialCoords.chart_infty, sub_eq_add_neg]

omit [NumberField L] [Fintype Δ] [Nonempty Δ] [Fintype κ] [DecidableEq κ] in
theorem line_comp_chart (s : 𝓞 L) :
    line 3 ∘ (linearPolynomialCoords κ).chart (.some s) ∘ V = line 3 ∘ V := by
  ext d k
  simp [line, SpectralMeasure.linearPolynomialCoords_chart_some]

theorem digitFamily_chart_comp (s : 𝓞 L) : digitFamily X (Sum.elim c c)
    ((linearPolynomialCoords κ).chart (.some s) ∘ V) = digitFamily X (Sum.elim c c) V := by
  set T := (linearPolynomialCoords κ).chart (.some s)
  refine digitFamily_linearMap_comp (T := T.toLinearMap) T.isUnit_det'.ne_zero fun k l ne => ?_
  cases k <;> cases l <;>
    simp_all [T, SpectralMeasure.linearPolynomialCoords_chart_some, Pi.single_apply]

namespace HasIsometricDigits

variable {γ : DigitProfile} (chart : HasIsometricDigits X γ V) {v : Fin 4}
include chart

omit [Fintype Δ] [Nonempty Δ] [DecidableEq κ] in
theorem line_comp :
    HasIsometricDigits X γ (line v ∘ V) := ⟨chart.le_one, fun _ hD => line_comp_eq (V := V) v ▸
  ((chart.linearEquiv_comp _).hasFullNorm hD).comp_of_injective Sum.inl_injective⟩

omit [DecidableEq κ] in
theorem digitFamily_sumElim (le : ∀ k, a k ≤ ϱ • γ) (le' : ∀ k, c k ≤ ϱ • γ) :
    digitFamily X (Sum.elim a c) V = digitFamily X a (line 0 ∘ V) ∔ digitFamily X c
      (line 3 ∘ V) := by
  refine CenteredFamily.ext fun D hD => ?_
  have both : X.HasFullNorm (Sum.elim a c) (V ∘ D) :=
    (chart.hasFullNorm hD).of_le_smul (Sum.rec le le')
  have pairs : V ∘ D = concat ((line 0 ∘ V) ∘ D) ((line 3 ∘ V) ∘ D) :=
    funext fun o => (Sum.elim_comp_inl_inr (V (D o))).symm
  rw [pairs] at both
  simp only [CenteredFamily.add_apply, digitFamily_apply hD, pairs, both.digitPoint_sumElim]

theorem digitFamily_line_coneAdd (le : ∀ k, a k ≤ ϱ • γ) (hv : v ≠ 3) :
    digitFamily X a (line v ∘ V) ∔ digitFamily X a (line 3 ∘ V) =
      digitFamily X (Sum.elim a a) V := by
  obtain ⟨s, node_eq⟩ : ∃ s : 𝓞 L, fourMarkedPoints _ v = .some s := by
    fin_cases v <;> simp_all [coe_fourMarkedPoints]
  rw [← digitFamily_chart_comp s, (chart.linearEquiv_comp _).digitFamily_sumElim le le,
    line_comp_chart,
    line_comp_eq v, node_eq]

theorem line_coneAdd_eq_one (full : digitFamily X (fun _ => γ) V = 1) (hv : v ≠ 3) :
    digitFamily X (fun _ => γ) (line v ∘ V) ∔ digitFamily X (fun _ => γ) (line 3 ∘ V) = 1 := by
  rw [chart.digitFamily_line_coneAdd (fun _ => (one_smul ℝ≥0 _).ge) hv,
    Sum.elim_lam_const_lam_const, full]

omit [DecidableEq κ] in
theorem inner_le_inner_chart (le : ∀ k, a k ≤ ϱ • γ) (c_le : c ≤ a) (s : 𝓞 L)
    (y : CenteredFamily X Δ) :
    ⟪y, digitFamily X c (line 3 ∘ V)⟫ ≤
      ⟪y, digitFamily X (Sum.elim a c) ((linearPolynomialCoords κ).chart (.some s) ∘ V)⟫ := by
  have sheared := chart.linearEquiv_comp ((linearPolynomialCoords κ).chart (.some s))
  grw [sheared.digitFamily_sumElim le fun k => (c_le k).trans (le k),
    ← inner_add_inner_le, line_comp_chart,
    inner_comm y (digitFamily X a _), ← sheared.line_comp.inner_digitFamily_nonneg le, zero_add]

end HasIsometricDigits

theorem HeightBoundParameters.I_notMem (S : HeightBoundParameters L) :
    ↑(S.I : L) ∉ range (fourMarkedPoints L) :=
  coe_notMem_range_fourMarkedPoints (mod_cast S.I_sq)

section Fresh

variable {Θ : Type} [Fintype Θ] [Nonempty Θ] {S : HeightBoundParameters L} {U : Θ → κ ⊕ κ → 𝓞 L}

variable (X S U V) in
abbrev linePoint (v : Fin 4) : CenteredFamily X (Θ × Δ) :=
  (digitFamily X (fun _ => S.fullWindow) (line v ∘ U)).prod (infoComp X (line v ∘ V))

variable (chart : HasIsometricDigits X S.fullWindow U) (le : ∀ k, a k ≤ ϱ • S.fullWindow)
include chart le

local notation "W" => U ∘ Prod.fst + V ∘ Prod.snd
local notation "z" s:max => digitFamily X (Sum.elim a c) (SpectralMeasure.PolynomialCoords.chart
  (linearPolynomialCoords κ) (OnePoint.some s) ∘ W)

theorem profileMass_add_inner_le (full : digitFamily X (fun _ => S.fullWindow) U = 1) (c_le : c ≤ a)
    {v} (hv : v ≠ 3)
    (s : 𝓞 L) (y : CenteredFamily X Δ) :
    letI y' := (digitFamily X (fun _ => S.fullWindow) (line 3 ∘ U)).prod y
    profileMass c + ⟪y', digitFamily X a (line 3 ∘ W)⟫ ≤ ⟪z s, linePoint X V S U v ∔ y'⟫ := by
  set y' := (digitFamily X (fun _ => S.fullWindow) (line 3 ∘ U)).prod y
  set n := linePoint X V S U v
  let T := (linearPolynomialCoords κ).chart (.some s)
  let ζ (v) := digitFamily X a (line v ∘ W)
  have acute (v x) : 0 ≤ ⟪ζ v, x⟫ := (chart.add V).line_comp.inner_digitFamily_nonneg le x
  have on_line := calc profileMass a
    _ = profileInner a fun _ => S.fullWindow :=
        (profileInner_window fun k => ((isSupportedIn_window ..).smul ϱ).of_le (le k)).symm
    _ ≤ ⟪ζ v, n⟫ := by
        simp only [ζ, map_comp_add]
        exact chart.line_comp.profileInner_le_inner_prod (t := line v ∘ V) le .rfl
  have equal_weights := calc profileMass a + ⟪y', ζ 3⟫
    _ ≤ ⟪ζ v, n⟫ + ⟪ζ v, y'⟫ + (⟪ζ 3, n⟫ + ⟪ζ 3, y'⟫) := by
        linarith [on_line, acute v y', acute 3 n, inner_comm y' (ζ 3)]
    _ ≤ ⟪n ∔ y', ζ v⟫ + ⟪n ∔ y', ζ 3⟫ := by
        grw [inner_add_inner_le, inner_add_inner_le, inner_comm (ζ v), inner_comm (ζ 3)]
    _ ≤ ⟪n ∔ y', ζ v ∔ ζ 3⟫ := inner_add_inner_le ..
    _ = ⟪n ∔ y', digitFamily X (Sum.elim a a) (T ∘ W)⟫ := by
        rw [digitFamily_chart_comp, (chart.add V).digitFamily_line_coneAdd le hv]
  let x := infoComp X (line v ∘ V) ∔ y
  have sum_eq : n ∔ y' = (1 : CenteredFamily X Θ).prod x := by
    rw [CenteredFamily.prod_add_prod, chart.line_coneAdd_eq_one full hv]
  have pairing (b) :
      ⟪n ∔ y', digitFamily X b (T ∘ W)⟫ = randomShiftPairing b (T ∘ U) (T ∘ V) x := by
    rw [sum_eq, map_comp_add]
    rfl
  have lowered : ⟪n ∔ y', digitFamily X (Sum.elim a a) (T ∘ W)⟫ + profileMass (Sum.elim a c) ≤
      ⟪n ∔ y', z s⟫ + profileMass (Sum.elim a a) := by
    rw [pairing, pairing]
    exact (chart.linearEquiv_comp T).randomShiftPairing_add_profileMass_le
      ((digitFamily_const_comp ..).trans full) (Sum.rec le le) (by simpa using c_le)
  have mass_pair (b : κ → DigitProfile) : profileMass (Sum.elim a b) =
      profileMass a + profileMass b :=
    Fintype.sum_sum_type _
  linarith [equal_weights, lowered, mass_pair a, mass_pair c, inner_comm (z s) (n ∔ y')]

omit le in
theorem absorbsTranslation_linePoint {E D} (hP : Uniform (pair E D)) (v) :
    X.AbsorbsTranslation (fun _ => S.fullWindow)
      (charted (fourMarkedPoints _ v) (U ∘ E + V ∘ D) · ∘ .inl)
      (X.reduce (linePoint X V S U v (pair E D))) := by
  let m (_ : κ) := S.fullWindow
  let lU := line v ∘ U ∘ E
  let lV := line v ∘ V ∘ D
  have on_U : X.AbsorbsTranslation m lU (X.reduce (X.digitPoint m lU)) :=
    (chart.line_comp.hasFullNorm hP.fst).absorbsTranslation
  have on_V : X.AbsorbsTranslation m lV (X.reduce (info _ lV)) := by
    simpa only [one_smul] using X.absorbsTranslation_info (a := m) (Z := lV)
      (hP.snd.isLocal.comp (line v ∘ V)) .rfl isIndicator_window.le_one
  have value_eq : (charted (fourMarkedPoints _ v) (U ∘ E + V ∘ D) · ∘ .inl) = lU + lV :=
    (line_comp_eq (V := U ∘ E + V ∘ D) v).symm.trans (map_comp_add ..)
  have point_eq : linePoint X V S U v (pair E D) = X.digitPoint m lU ∔ info _ lV := by
    rw [CenteredFamily.prod_pair hP, digitFamily_apply hP.fst, infoComp_apply _ hP.snd]
    rfl
  rw [value_eq, point_eq, X.isConeEmbedding_reduce.map_coneAdd]
  exact on_U.coneAdd on_V

theorem le_inner_fibre (m : ℕ) (interlaced : ∀ k, Interlaced (a k) (c k)) {f : ℝ≥0} (hf : 0 < f)
    {w : Fin 4 → ℝ≥0} {u : Fin 4 → CenteredFamily X (Θ × Δ)} {b : Fin 4 → ℝ} {δ : κ → DigitProfile}
    (cut : ∀ k j μ, a k j μ ≠ c k j μ →
      (4 * m + 1) * μ + f * δ k j μ ≤ ∑ v, min (f * w v : ℝ) ((2 * m + 1) * μ))
    (sees : ∀ v (s : 𝓞 L), b v ≤ ⟪z s, u v⟫) :
    ∑ v, (w v * profileMass c + b v) + (profileInner a δ - profileInner c δ) ≤
      ⟪z S.I, fibre (fourMarkedPoints L) f (fun v => w v • linePoint X V S U v ∔ u v) S.I⟫ := by
  obtain ⟨E, D, hP⟩ := exists_uniform_pair Θ Δ
  have detached := (chart.add V).hasFullNorm hP
  have ha : IsPencilProfile _ _ _ a c :=
    ⟨S.fullWindowLowerEnd_pos, fun k => ((isSupportedIn_window ..).smul ϱ).of_le (le k), interlaced⟩
  have full := eqOneOnSupport_window ha.inside
  let 𝒞 := pencil X ha detached.isLocal
  obtain ⟨r, ne, small⟩ :=
    (linearPolynomialCoords κ).exists_hasSmallGaps S.fullWindowLowerEnd_pos ha.isSupportedIn
  have contact : 𝒞.HasFullContact r := hasFullContact_pencil ha full detached ne small
  have point (s : 𝓞 L) : (z s) (pair E D) = 𝒞.fibre s := digitFamily_apply hP
  let n (v) := linePoint X V S U v (pair E D)
  let gap := gapWeight a c
  have tests (v) (t : ℝ≥0) :
      𝒞.IsCondition (fourMarkedPoints _ v) (t • n v) (t * profileMass c + gap t) := by
    simpa only [sub_zero] using!
      isCondition_smul_of_hasFullNorm ha full detached (absorbsTranslation_linePoint chart hP v) t
  let e : ℝ≥0 := 2 * m + 1
  let t (v) := f * w v / e
  have cancel (v) : e * t v = f * w v := mul_div_cancel₀ _ (by positivity)
  have gaps : (4 * m + 1) * 𝒞.degree + (f * profileInner a δ - f * profileInner c δ) ≤
      ∑ v, e * gap (t v) := by
    rw [← profileInner_smul_right, ← profileInner_smul_right]
    refine ha.le_sum_gapWeight (d := 4 * m + 1) fun k j μ ne => ?_
    simp only [← NNReal.coe_mul e (t _), cancel]
    exact cut k j μ ne
  let h := harderNarasimhanFibre (fourMarkedPoints L)
      (fun v => e • t v • n v ∔ f • u v (pair E D)) (S.I : L)
  have fibre_eq :
      fibre (fourMarkedPoints L) f (fun v => w v • linePoint X V S U v ∔ u v) S.I (pair E D) =
        f⁻¹ • h := by
    simp [fibre_apply S.I_notMem hP, h, n, smul_smul, cancel,
      smul_coneAdd]
  have remainder (v) (s : 𝓞 L) : f * b v ≤ ⟪𝒞.fibre s, f • u v (pair E D)⟫ := by
    grw [← point, EuclideanCone.inner_smul_right, CenteredFamily.inner_apply, sees v s]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 hf)
  calc f * (∑ v, (w v * profileMass c + b v) + (profileInner a δ - profileInner c δ))
    _ ≤ ∑ v, (e * (t v * profileMass c + gap (t v)) + f * b v) - (4 * m + 1) * 𝒞.degree := by
        simp only [mul_add, ← mul_assoc, ← NNReal.coe_mul, cancel, Finset.mul_sum,
          Finset.sum_add_distrib]
        linarith [gaps]
    _ ≤ ⟪𝒞.fibre S.I, h⟫ :=
        contact.le_inner_harderNarasimhanFibre (mod_cast S.I_sq) m (fun v => tests v (t v)) remainder
    _ = f * ⟪(z S.I) (pair E D), f⁻¹ • h⟫ := by
        rw [point, EuclideanCone.inner_smul_right]
        simp [hf.ne']
    _ = _ := by rw [← fibre_eq, CenteredFamily.inner_apply]

end Fresh

variable {S : HeightBoundParameters L} (P : Probe S) {Z : Δ → κ ⊕ κ → ℤ} (y : CenteredFamily X Δ)

variable (Z) in
abbrev markedPointFamily (v : Fin 4) : CenteredFamily X Δ := infoComp X (line v ∘ Z) ∔ share v • y

namespace Probe

abbrev fibre (x : Fin 4 → CenteredFamily X Δ) : CenteredFamily X Δ :=
  HeightUpperBound.fibre (fourMarkedPoints L) P.r x S.I

variable (Z) in
def step : CenteredFamily X Δ := (P.fibre (markedPointFamily Z y)).subSmulOne 2

omit [Fintype κ] [DecidableEq κ] in
theorem fibre_le {Γ R α : Type} [Fintype Γ] [AddCommGroup Γ] [AddCommGroup R] {φ : Γ → κ ⊕ κ → R}
    {f t} {e δ : ℝ} (adds : HasSmallCarry e φ f t) {π : Fin 4 → Δ → α}
    (known : ∀ v, (line v ∘ t).FactorsThrough (π v)) {x} (below : LeAlong f x y δ) :
    LeAlong f (P.fibre fun v => infoComp X (line v ∘ φ) ∔ share v • x)
      (P.fibre fun v => infoComp X (π v) ∔ share v • y) (8 * e + 2 * δ) := by
  have on_node (v) := ((adds.comp (line v)).leAlong_infoComp_of_factorsThrough (known v)).coneAdd
    (below.smul_mul (share v))
  refine (CenteredFamily.LeAlong.fibre S.I_notMem P.r_pos.ne' on_node).mono
    (le_of_eq ?_)
  simp [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share_eq_two]
  ring

theorem fibre_lines (r : ℕ) :
    P.fibre (infoComp X <| line ·) = ((2 : ℝ≥0) • 1 : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ r))) := by
  refine CenteredFamily.ext fun D hD => ?_
  let U := line 2 ∘ D
  let V := line 3 ∘ D
  have coordinates :=
    Prod.swap_bijective.comp (bijective_lines (κ := κ) (R := ZMod (2 ^ r)) (v := 2) (by decide))
  have data (v) : infoComp X (line v) D = info X (![V + U, U + 2 • V, U, V] v) := by
    rw [infoComp_apply _ hD]
    congr 1 with o k
    fin_cases v <;> simp [U, V, line, two_mul]
  have nilpotent : 2 ^ r • AddMonoidHom.id (κ → ZMod (2 ^ r)) = 0 := by
    ext
    simp [-Nat.cast_pow]
  calc _ = P.r⁻¹ • (2 * P.r) • info X (pair U V) := by
        simp only [fibre_apply S.I_notMem hD, data, harderNarasimhanFibre,
          LimitBundleFiltration.fibre_const,
          harderNarasimhanFiltration₂_fourForms_eq_const_of_nilpotent nilpotent (U := U) (V := V)
            (hD.comp (.of_bijective coordinates))]
    _ = (2 : ℝ≥0) • info X D := by
        rw [mul_comm, mul_smul, inv_smul_smul₀ P.r_pos.ne', ← info_comp_of_injective coordinates.1]
        rfl
    _ = _ := by simp [hD]

variable (Z) in
theorem exists_leAlong_fibre : ∃ r : ℕ, Z.FactorsThrough (cubeMod (2 ^ r) ∘ Z) ∧
    LeAlong (cubeMod (2 ^ r) ∘ Z) ((2 : ℝ≥0) • 1) (P.fibre (markedPointFamily Z y)) := by
  obtain ⟨r, large⟩ := eventually_atTop.1 (eventually_factorsThrough_cubeMod Z)
  let ψ := cubeMod (2 ^ r) ∘ Z
  have on_line (v) : (line v ∘ ψ).FactorsThrough (line v ∘ Z) := fun p q same => funext fun k => by
    have cast := congrArg (Int.cast (R := ZMod (2 ^ r))) (congrFun same k)
    fin_cases v <;> simpa [ψ, line, coordMod] using cast
  have below : LeAlong ψ (P.fibre (infoComp X <| line ·)) (P.fibre (markedPointFamily Z y)) := by
    simpa using! P.fibre_le y (.addMonoidHom (.id _)) on_line .zero_left
  rw [P.fibre_lines] at below
  exact ⟨r, large _ Nat.lt_two_pow_self.le, below⟩

theorem fibre_markedPointFamily (hZ : Injective Z) :
    P.fibre (markedPointFamily Z y) = P.step Z y ∔ (2 : ℝ≥0) • 1 :=
  have ⟨_, known, below⟩ := P.exists_leAlong_fibre Z y
  (below.subSmulOne_add fun _ _ same => hZ (known same)).symm

theorem fibre_eq_one_add_two_smul_one_of_add_eq_one {θ : Fin 4 → CenteredFamily X Δ}
    (whole : ∀ v ≠ 3, θ v ∔ θ 3 = 1) :
    P.fibre (fun v => θ v ∔ share v • θ 3) = 1 ∔ (2 : ℝ≥0) • 1 := by
  let u := (2 / 3 : ℝ≥0) • θ 3
  have last : θ 3 ∔ share 3 • θ 3 = ((3 : ℕ) : ℝ≥0) • u := by
    nth_rw 1 [smul_smul, ← one_smul ℝ≥0 (θ _)]
    exact (smul_coneAdd_smul ..).trans (by rw [show share 3 = 1 from rfl]; norm_num)
  have completes (v) (hv : v ≠ 3) : θ v ∔ share v • θ 3 ∔ u = 1 := by
    rw [coneAdd_smul_coneAdd_smul, ← whole v hv,
      show share v = 3⁻¹ by fin_cases v <;> simp_all [share]]
    norm_num
  calc _ = ((3 : ℕ) : ℝ≥0) • 1 := fibre_balanced P.r_pos.ne' rfl last completes
    _ = (1 : ℝ≥0) • 1 ∔ (2 : ℝ≥0) • 1 := by norm_num [smul_coneAdd_smul, -one_smul]
    _ = _ := by rw [one_smul]

end Probe

abbrev remainingWeight (n : Fin 4 → CenteredFamily X Δ) (τ : Fin 4 → ℝ≥0) (v : Fin 4) :
    CenteredFamily X Δ :=
  τ v • (n (![0, 1, 2, 0] v) ∔ y) ∔ (share v - τ v) • y

theorem coneAdd_share_smul_eq_shiftedLineWeights_smul {τ} (hτ : τ ≤ share) {n : Fin 4 → CenteredFamily X Δ}
    (splits : y ∔ τ 3 • 1 = y ∔ τ 3 • n 0 ∔ τ 3 • n 3) (v) :
    n v ∔ share v • y ∔ ![0, 0, 0, τ 3] v • 1 = shiftedLineWeights τ v • n v ∔ remainingWeight y n τ v := by
  have collect (x) : τ v • (x ∔ y) ∔ (share v - τ v) • y = τ v • x ∔ share v • y := by
    rw [smul_coneAdd, coneAdd_smul_coneAdd_smul, add_tsub_cancel_of_le (hτ v)]
  rw [remainingWeight, collect]
  obtain rfl | hv := eq_or_ne v 3
  ·
    have at_infinity := calc n 3 ∔ y ∔ τ 3 • 1
      _ = y ∔ τ 3 • 1 ∔ n 3 := by rw [CenteredFamily.add_smul_one_right_comm, coneAdd_comm y]
      _ = y ∔ τ 3 • n 0 ∔ τ 3 • n 3 ∔ (1 : ℝ≥0) • n 3 := by rw [splits, one_smul]
      _ = (1 + τ 3) • n 3 ∔ (τ 3 • n 0 ∔ y) := by
          rw [coneAdd_smul_coneAdd_smul, add_comm, coneAdd_comm, coneAdd_comm y]
    simpa [share, shiftedLineWeights] using at_infinity
  ·
    have at_finite := calc n v ∔ share v • y
      _ = share v • y ∔ (τ v + (1 - τ v)) • n v := by
          rw [add_tsub_cancel_of_le ((hτ v).trans (share_le_one v)), one_smul, coneAdd_comm]
      _ = (1 - τ v) • n v ∔ (τ v • n v ∔ share v • y) := by
          rw [← coneAdd_smul_coneAdd_smul, coneAdd_comm, coneAdd_comm (share v • y)]
    obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    all_goals simpa [shiftedLineWeights, EuclideanCone.zero_smul] using at_finite

end HeightUpperBound
