import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Truncation
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.StepHeight
later_mathlib

open Function Set MeasureTheory Discrete CatZeroCone EuclideanCone NumberField ModP ParabolicBundle
  FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι : Type} [Fintype ι]
  [DecidableEq ι] {t : ℕ}

def Leaf (ι : Type) : ℕ → Type
  | 0 => ι
  | t + 1 => Leaf ι t ⊕ Leaf ι t

namespace Leaf

instance fintype : ∀ {t}, Fintype (Leaf ι t)
  | 0 => ‹_›
  | _ + 1 => @instFintypeSum _ _ fintype fintype

instance decidableEq : ∀ {t}, DecidableEq (Leaf ι t)
  | 0 => ‹_›
  | _ + 1 => @instDecidableEqSum _ _ decidableEq decidableEq

omit [DecidableEq ι] in
theorem card_eq : card (Leaf ι t) = card ι * 2 ^ t := by
  induction t with
  | zero => exact (mul_one _).symm
  | succ t ih => exact Fintype.card_sum.trans (by rw [ih, pow_succ, ← mul_assoc, mul_two])

end Leaf

variable {S : HeightBoundParameters L} {P : ℕ → Probe S} {ϱ : ℝ≥0}

section Pairs

variable {κ : Type} (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L)

abbrev onBoth : (κ ⊕ κ → 𝓞 L) ≃ₗ[𝓞 L] κ ⊕ κ → 𝓞 L :=
  .sumArrowLequivProdArrow .. ≪≫ₗ g.prodCongr g ≪≫ₗ .symm (.sumArrowLequivProdArrow ..)

theorem infoComp_line_eq [CharZero L] {Δ : Type} [Fintype Δ] [Nonempty Δ] (Z : Δ → κ ⊕ κ → ℤ) (v) :
    infoComp X (line v ∘ Z) = infoComp X (line v ∘ onBoth g ∘ piIntCastHom _ L ∘ Z) := by
  let h := g.toAddMonoidHom.comp (piIntCastHom κ L)
  have line_eq : ∀ v, line v ∘ onBoth g ∘ piIntCastHom _ L ∘ Z = h ∘ line v ∘ Z
    | 0 | 3 => rfl
    | 1 => funext fun d => (h.map_add (line 0 (Z d)) (line 3 (Z d))).symm
    | 2 => funext fun d => (h.map_sub (line 0 (Z d)) (line 3 (Z d))).symm
  rw [line_eq]
  exact infoComp_congr fun _ _ => (g.injective.comp Int.cast_injective.comp_left).eq_iff.symm

end Pairs

variable (S) in
abbrev HeightBoundParameters.side (l : ℕ) : ℕ := S.Q ^ (S.R + 4 * S.n + l)

variable (X ι P) in
def tree : ∀ t l, CenteredFamily X (Leaf ι t → ZMod (S.side l))
  | 0, _ => 0
  | t + 1, l => clipped ((P t).cubeStep (tree t (l + 1))) leastResidue leastResidue

variable (X ι P) in
abbrev clippedTree : CenteredFamily X (S.Cube (Leaf ι S.n) 4) := tree X _ P _ 0

variable {q : ℕ} [NeZero q]

variable (S) in
abbrev HeightBoundParameters.shiftedPairing (g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L) (a : ι → DigitProfile)
    (x : CenteredFamily X (ι → ZMod q)) : ℝ :=
  randomShiftPairing a (g ∘ S.cubePoint ι 4) (g ∘ piIntCastHom ι L ∘ leastResidue) x

variable (S) in
abbrev HeightBoundParameters.stepCoords (g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L) :
    (ι ⊕ ι → 𝓞 L) ≃ₗ[𝓞 L] ι ⊕ ι → 𝓞 L :=
  onBoth g ≪≫ₗ (linearPolynomialCoords ι).chart (.some S.I)

theorem Probe.fibre_shiftedLineWeights (P : Probe S) {τ : Fin 4 → ℝ≥0} (hτ : τ ≤ share) {Θ : Type} [Fintype Θ]
    [Nonempty Θ] {θ : Fin 4 → CenteredFamily X Θ} (balanced : ∀ v ≠ 3, θ v ∔ θ 3 = 1)
    (x : CenteredFamily X (ι → ZMod q)) :
    letI n (v) := (θ v).prod (infoComp X (line v ∘ leastResidue))
    letI y := (θ 3).prod (x.comap _ isBalanced_line)
    P.fibre (fun v => shiftedLineWeights τ v • n v ∔ remainingWeight y n τ v) =
      .prod 1 (P.cubeStep x) ∔ (2 + τ 3) • 1 := by
  set t := τ 3
  have on_U : θ 3 ∔ t • 1 = θ 3 ∔ t • θ 0 ∔ t • θ 3 :=
    calc θ 3 ∔ t • 1 = t • θ 0 ∔ t • θ 3 ∔ (1 : ℝ≥0) • θ 3 := by
          rw [← balanced 0 (by decide), smul_coneAdd, one_smul, coneAdd_comm]
      _ = t • θ 0 ∔ (1 : ℝ≥0) • θ 3 ∔ t • θ 3 := by
          rw [coneAdd_smul_coneAdd_smul, coneAdd_smul_coneAdd_smul, add_comm]
      _ = _ := by rw [one_smul, coneAdd_comm (t • θ 0)]
  have regroup : x.prod 0 ∔ t • 1 =
      x.prod (0 : CenteredFamily X (ι → ZMod q)) ∔ t • .prod 0 1 ∔ t • .prod 1 0 := by
    simp [← CenteredFamily.prod_smul_one, CenteredFamily.smul_prod, CenteredFamily.prod_add_prod]
  have both := bijective_lines (κ := ι) (R := ZMod q) (v := 0) (by decide)
  let pull (z : CenteredFamily X _) := z.comap _ (.of_bijective both)
  set x' := x.comap _ isBalanced_line
  let p (v) := infoComp X (line v ∘ leastResidue : (ι ⊕ ι → ZMod q) → _)
  have x_eq : pull (x.prod 0) = x' := by
    simp [x', pull, CenteredFamily.prod, CenteredFamily.comap_comap, comp_def]
  have p_eq : pull (.prod 0 1) = p 0 ∧ pull (.prod 1 0) = p 3 := by
    simpa [pull, CenteredFamily.prod, one_comap, infoComp_comap] using!
      ⟨infoComp_congr fun _ _ => leastResidue_injective.eq_iff.symm,
        infoComp_congr fun _ _ => leastResidue_injective.eq_iff.symm⟩
  have on_pairs : x' ∔ t • 1 = x' ∔ t • p 0 ∔ t • p 3 := by
    simpa only [← x_eq, ← p_eq.1, ← p_eq.2, pull, CenteredFamily.comap_add,
      CenteredFamily.comap_smul,
      CenteredFamily.comap_one _ both] using congr(pull $regroup)
  let n (v) := (θ v).prod (p v)
  set y := (θ 3).prod x'
  have splits : y ∔ t • 1 = y ∔ t • n 0 ∔ t • n 3 := by
    simp only [n, y, ← CenteredFamily.prod_smul_one, CenteredFamily.smul_prod,
      CenteredFamily.prod_add_prod,
      on_U, on_pairs]
  have fibre_left : P.fibre (fun v => θ v ∔ share v • θ 3) = 1 ∔ (2 : ℝ≥0) • 1 :=
    P.fibre_eq_one_add_two_smul_one_of_add_eq_one balanced
  have fibre_right : P.fibre (markedPointFamily leastResidue x') = P.cubeStep x ∔ (2 : ℝ≥0) • 1 :=
    P.fibre_markedPointFamily _ leastResidue_injective
  have fibre_both := calc P.fibre fun v => n v ∔ share v • y
    _ = P.fibre fun v => (θ v ∔ share v • θ 3).prod (markedPointFamily leastResidue x' v) := by
        simp only [n, y, p, CenteredFamily.smul_prod, CenteredFamily.prod_add_prod]
    _ = (P.fibre fun v => θ v ∔ share v • θ 3).prod (P.fibre (markedPointFamily leastResidue x')) :=
        fibre_prod S.I_notMem
    _ = .prod (1 ∔ (2 : ℝ≥0) • 1) (P.cubeStep x ∔ (2 : ℝ≥0) • 1) := by rw [fibre_left, fibre_right]
    _ = .prod 1 (P.cubeStep x) ∔ (2 : ℝ≥0) • 1 := by
        rw [← CenteredFamily.prod_add_prod, CenteredFamily.prod_smul_one]
  calc P.fibre fun v => shiftedLineWeights τ v • n v ∔ remainingWeight y n τ v
    _ = P.fibre fun v => n v ∔ share v • y ∔ ![0, 0, 0, τ 3] v • 1 :=
        congrArg _ (funext (coneAdd_share_smul_eq_shiftedLineWeights_smul y hτ splits)).symm
    _ = (P.fibre fun v => n v ∔ share v • y) ∔ τ 3 • 1 := by
        simp [fibre_coneAdd_smul_one S.I_notMem P.r_pos.ne',
          Fin.sum_univ_four]
    _ = .prod 1 (P.cubeStep x) ∔ (2 + τ 3) • 1 := by rw [fibre_both, coneAdd_smul_coneAdd_smul]

variable (P : Probe S) {m : ℕ} {τ : Fin 4 → ℝ≥0} {a c ρ : ι → DigitProfile} (hτ : τ ≤ share)
  (le : ∀ k, a k ≤ ϱ • S.fullWindow) (interlaced : ∀ k, Interlaced (a k) (c k))
  (cause : ∀ k j μ, a k j μ ≠ c k j μ → P.IsDestabilizing m τ μ (ρ k j μ))
include hτ le interlaced cause

theorem Probe.le_inner_fibre_shiftedLineWeights {Θ Δ : Type} [Fintype Θ] [Nonempty Θ] [Fintype Δ] [Nonempty Δ]
    {U : Θ → ι ⊕ ι → 𝓞 L} (chart : HasIsometricDigits X S.fullWindow U)
    (full : digitFamily X (fun _ => S.fullWindow) U = 1) (V : Δ → ι ⊕ ι → 𝓞 L)
    (x : CenteredFamily X Δ) :
    letI W := U ∘ Prod.fst + V ∘ Prod.snd
    letI n := linePoint X V S U
    letI y := (digitFamily X (fun _ => S.fullWindow) (line 3 ∘ U)).prod x
    letI pairing (b) := ⟪y, digitFamily X b (line 3 ∘ W)⟫
    profileInner a ρ - profileInner c ρ + ((∑ v, τ v) * pairing a + (2 - ∑ v, τ v) * pairing c) +
        (2 + τ 3) * (profileMass a + profileMass c) ≤
      ⟪digitFamily X (Sum.elim a c) ((linearPolynomialCoords ι).chart (.some S.I) ∘ W),
        P.fibre fun v => shiftedLineWeights τ v • n v ∔ remainingWeight y n τ v⟫ := by
  set W := U ∘ Prod.fst + V ∘ Prod.snd
  set n := linePoint X V S U
  set y := (digitFamily X (fun _ => S.fullWindow) (line 3 ∘ U)).prod x
  set A := ⟪y, digitFamily X a (line 3 ∘ W)⟫
  set C := ⟪y, digitFamily X c (line 3 ∘ W)⟫
  let z (s : 𝓞 L) := digitFamily X (Sum.elim a c) ((linearPolynomialCoords ι).chart (.some s) ∘ W)
  let β (v) : ℝ := τ v * (profileMass c + A) + (share v - τ v) * C
  have c_le (k) := (interlaced k).le
  have sees (v s) : β v ≤ ⟪z s, remainingWeight y n τ v⟫ := by
    have joined : profileMass c + A ≤ ⟪z s, n (![0, 1, 2, 0] v) ∔ y⟫ :=
      profileMass_add_inner_le chart le full c_le (by fin_cases v <;> simp) s x
    have alone : C ≤ ⟪y, z s⟫ := (chart.add V).inner_le_inner_chart le c_le s y
    calc β v ≤ τ v * ⟪z s, n (![0, 1, 2, 0] v) ∔ y⟫ + (share v - τ v : ℝ≥0) * ⟪y, z s⟫ := by
          grw [← joined, ← alone, NNReal.coe_sub (hτ v)]
      _ = ⟪z s, τ v • (n (![0, 1, 2, 0] v) ∔ y)⟫ + ⟪z s, (share v - τ v) • y⟫ := by
          simp only [EuclideanCone.inner_smul_right, inner_comm y]
      _ ≤ _ := inner_add_inner_le ..
  let θ := 2 + τ 3
  have le_fibre : ∑ v, (shiftedLineWeights τ v * profileMass c + β v) +
      (profileInner a (θ • 1 + ρ) - profileInner c (θ • 1 + ρ)) ≤
      ⟪z S.I, P.fibre fun v => shiftedLineWeights τ v • n v ∔ remainingWeight y n τ v⟫ :=
    le_inner_fibre chart le m interlaced P.r_pos (by simpa [θ] using! cause) sees
  have compact := chart.line_comp (v := 3).isCompactlySupported le
  have shift {b} (b_le : b ≤ a) : profileInner b (θ • 1 + ρ) =
      θ * profileMass b + profileInner b ρ := by
    rw [profileInner_add_right fun k => (compact k).of_le (b_le k), profileInner_smul_right,
      profileInner_one_right]
  have total : ∑ v, (shiftedLineWeights τ v * profileMass c + β v) =
      2 * θ * profileMass c + ((∑ v, τ v) * A + (2 - ∑ v, τ v) * C) := by
    simp [θ, β, Fin.sum_univ_four, shiftedLineWeights, share, (hτ _).trans (share_le_one _)]
    ring
  refine le_fibre.trans' (le_of_eq ?_)
  rw [total, shift le_rfl, shift c_le]
  push_cast [θ]
  ring

theorem Probe.le_shiftedPairing_cubeStep (g) (x : CenteredFamily X (ι → ZMod q)) (q' : ℕ)
    [NeZero q'] :
    profileInner a ρ - profileInner c ρ +
      ((∑ v, τ v) * S.shiftedPairing g a x + (2 - ∑ v, τ v) * S.shiftedPairing g c x) ≤
      S.shiftedPairing (q := q') (S.stepCoords g) (Sum.elim a c)
        (clipped (P.cubeStep x) leastResidue leastResidue) := by
  let U := onBoth g ∘ S.cubePoint (ι ⊕ ι) 4
  let V := onBoth g ∘ piIntCastHom _ L ∘ leastResidue (q := q)
  let W := U ∘ Prod.fst + V ∘ Prod.snd
  have chart : HasIsometricDigits X S.fullWindow U :=
    (S.hasIsometricDigits_cubePoint _ X).linearEquiv_comp _
  have full : digitFamily X (fun _ => S.fullWindow) U = 1 :=
    (digitFamily_const_comp ..).trans S.cubeDigitFamily_fullWindow
  let y := (digitFamily X (fun _ => S.fullWindow) (line 3 ∘ U)).prod (x.comap _ isBalanced_line)
  have fibre_eq : P.fibre (fun v => shiftedLineWeights τ v • linePoint X V S U v ∔
      remainingWeight y (linePoint X V S U) τ v) = .prod 1 (P.cubeStep x) ∔ (2 + τ 3) • 1 := by
    simpa only [infoComp_line_eq g] using!
      P.fibre_shiftedLineWeights hτ (fun _ => chart.line_coneAdd_eq_one full) x
  have old (b) : S.shiftedPairing g b x = ⟪y, digitFamily X b (line 3 ∘ W)⟫ := by
    have second : IsBalanced (Prod.map (line 3 : S.Cube (ι ⊕ ι) 4 → _)
        (line 3 : (ι ⊕ ι → ZMod q) → _)) := isBalanced_line.prodMap isBalanced_line
    let U₀ := g ∘ S.cubePoint ι 4
    let W₀ := U₀ ∘ Prod.fst + (g ∘ piIntCastHom ι L ∘ leastResidue (q := q)) ∘ Prod.snd
    let y₀ := (digitFamily X (fun _ => S.fullWindow) U₀).prod x
    have full₀ : digitFamily X (fun _ => S.fullWindow) U₀ = 1 :=
      (digitFamily_const_comp ..).trans S.cubeDigitFamily_fullWindow
    have y_eq : y₀.comap _ second = y := by
      simp only [y₀, y, CenteredFamily.prod, CenteredFamily.comap_add, CenteredFamily.comap_comap,
        digitFamily_comap]
      rfl
    calc S.shiftedPairing g b x = ⟪y₀, digitFamily X b W₀⟫ := by
          rw [show y₀ = .prod 1 x from congr(.prod $full₀ x)]
          rfl
      _ = ⟪y₀.comap _ second, (digitFamily X b W₀).comap _ second⟫ :=
          (CenteredFamily.inner_comap ..).symm
      _ = ⟪y, digitFamily X b (line 3 ∘ W)⟫ := by
          rw [y_eq, digitFamily_comap]
          rfl
  let T := (linearPolynomialCoords ι).chart (.some S.I)
  let z := digitFamily X (Sum.elim a c) (T ∘ W)
  have both : ∀ k, Sum.elim a c k ≤ ϱ • S.fullWindow :=
    Sum.rec le fun k => (interlaced k).le.trans (le k)
  have inner_one : ⟪z, 1⟫ = profileMass a + profileMass c :=
    (((chart.add V).linearEquiv_comp T).inner_digitFamily_one both).trans (Fintype.sum_sum_type _)
  have full_chart : digitFamily X (fun _ => S.fullWindow) (T ∘ U) = 1 :=
    (digitFamily_const_comp ..).trans full
  let embed := (S.stepCoords g).toAddMonoidHom.comp (piIntCastHom _ L)
  calc _ ≤ ⟪z, .prod 1 (P.cubeStep x) ∔ (2 + τ 3) • 1⟫ -
          (2 + τ 3) * (profileMass a + profileMass c) := by
        rw [old, old, ← fibre_eq, le_sub_iff_add_le]
        exact P.le_inner_fibre_shiftedLineWeights hτ le interlaced cause chart full V _
    _ = ⟪.prod 1 (P.cubeStep x), z⟫ := by
        simp [CenteredFamily.inner_add_smul_one, inner_one, inner_comm z (.prod ..)]
    _ = randomShiftPairing (Sum.elim a c) (T ∘ U) (T ∘ V) (P.cubeStep x) := by
        simp only [z, W, map_comp_add]
        rfl
    _ ≤ _ := (chart.linearEquiv_comp T).randomShiftPairing_le_clipped full_chart both embed

end HeightUpperBound
