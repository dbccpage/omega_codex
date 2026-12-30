import Gln.ForMathlib.Entropy.Bounds
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.Tree.Defs
later_mathlib

open Function Set Filter Discrete CatZeroCone EuclideanCone NumberField ModP ParabolicBundle
  FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open LatticeBox
open scoped NNReal RealInnerProductSpace BigOperators

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι Θ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype Θ] [Nonempty Θ] {t l : ℕ} {S : HeightBoundParameters L} {P : ℕ → Probe S}

theorem expect_sub_sq_le (ζ : Θ → ℤ) : 𝔼 p : Θ × Θ, ((ζ p.1 - ζ p.2 : ℤ) : ℝ) ^ 2 ≤
    2 * 𝔼 θ, (ζ θ : ℝ) ^ 2 := by
  simp [sub_sq, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.expect_mul]
  linarith [mul_self_nonneg (𝔼 θ, (ζ θ : ℝ))]

theorem Probe.exists_clipped_le (P : Probe S) {z : Θ → ι ⊕ ι → ℤ} {τ : Θ × Θ → ι ⊕ ι → ℤ}
    (τ_eq : τ = z ∘ Prod.fst - z ∘ Prod.snd) {q q' : ℕ} [NeZero q] [NeZero q'] {e δ : ℝ}
    (adds : HasSmallCarry e leastResidue (cubeMod q ∘ τ) τ)
    (adds' : HasSmallCarry e leastResidue (cubeMod q' ∘ z ∘ Prod.fst) (z ∘ Prod.fst (β := Θ)))
    {x y} (below : LeAlong (cubeMod q ∘ line 3 ∘ τ) x y δ) :
    ∃ u : CenteredFamily X Θ, LeAlong (cubeMod q' ∘ z)
    (clipped (P.cubeStep x) leastResidue leastResidue) u (12 * e + 2 * δ) ∧
      ∀ ⦃D⦄, Uniform D → ⟪u, 1⟫ + 2 * entropy (τ ∘ D) ≤
        ∑ v, entropy (line v ∘ τ ∘ D) + 2 * ⟪y, 1⟫ := by
  obtain ⟨r, known, above⟩ := P.exists_leAlong_fibre τ y
  obtain ⟨y', mass_le, bounds⟩ := above.exists_sub_infoComp known
  have on_Y : LeAlong (cubeMod _ ∘ τ) (x.comap _ isBalanced_line) y δ :=
    below.comap_left _ _ (congrArg (· ∘ τ) (line_comp_cubeMod 3))
  have step_le : LeAlong (cubeMod _ ∘ τ) (P.cubeStep x) y' (8 * e + 2 * δ) := by
    apply bounds
    rw [← P.fibre_markedPointFamily _ leastResidue_injective]
    exact P.fibre_le y adds (fun _ => .rfl) on_Y
  let u := y' ∔ infoComp X Prod.snd
  have clip_le : LeAlong (cubeMod q' ∘ z ∘ Prod.fst)
      (clipped (P.cubeStep x) leastResidue leastResidue) u (8 * e + 2 * δ + 2 * (e + e)) :=
    step_le.clipped_le_coneAdd adds adds' fun _ _ same => by simp [τ_eq, same]
  refine ⟨u.mapFst, .map_right (clip_le.mono (by linarith)), fun D hD => ?_⟩
  have removed : ⟪y', 1⟫ + 2 * entropy (τ ∘ D) ≤ ∑ v, entropy (line v ∘ τ ∘ D) + 2 * ⟪y, 1⟫ := by
    rw [← P.inner_fibre_markedPointFamily_one y hD]
    exact mass_le hD
  have forget : ⟪u.mapFst, 1⟫ ≤ ⟪y', 1⟫ := by
    simpa only [one_comap] using
      y'.inner_map_add_comap_one_le bijective_id isBalanced_fst isBalanced_snd 1
  linarith only [forget, removed]

variable (X P t) in
theorem exists_tree_le {s Λ : ℝ} (hs : 1 ≤ s) (hΛ : 1 ≤ Λ) {ζ : Θ → ℤ}
    (small : ∀ θ, Λ ^ 4 * |(ζ θ : ℝ)| ≤ S.side l)
    (moment : 𝔼 θ, (ζ θ : ℝ) ^ 2 ≤ s ^ 2) : letI κ := Leaf ι t
    ∃ y, LeAlong (cubeMod _ ∘ (ζ ∘ ·)) (tree X ι P t l) y (24 * (2 * √(card κ) / Λ)) ∧
      ∀ ⦃B A : SampleSpace → κ → Θ⦄, Uniform (pair B A) →
        ⟪y, 1⟫ + entropy (fun o => ζ ∘ B o - ζ ∘ A o) ≤
          card κ * (t / 2 * Real.log 2 + Real.log s + 5) := by
  let ζ' (p : Θ × Θ) := ζ p.1 - ζ p.2
  let zip := (Equiv.arrowProdEquivProdArrow (Leaf ι t) (fun _ => Θ) fun _ => Θ).symm
  induction t generalizing Θ l Λ s with
  | zero =>
    refine ⟨0, CenteredFamily.LeAlong.zero_left.mono (by positivity), fun B A hD => ?_⟩
    have square_le (k) : 𝔼 x : ι → Θ × Θ, (ζ' (x k) : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by
      grw [(isBalanced_eval (α := fun _ => Θ × Θ) k).expect_comp (ζ' · ^ 2), expect_sub_sq_le,
        moment]
      linarith [sq_nonneg s]
    have entropy_le : entropy (fun o => ζ ∘ B o - ζ ∘ A o) ≤
        card (Leaf ι 0) * (Real.log (2 * s) + 4) :=
      (hD.comp (.of_bijective zip.bijective)).entropy_le_of_expect_sq_le
        (κ := (ζ' ∘ ·)) (by linarith) square_le
    grw [entropy_le, Real.log_mul two_ne_zero (by positivity), Real.log_le_sub_one_of_pos two_pos]
    simp [add_comm _ (Real.log s), add_assoc]
    norm_num
  | succ t ih =>
    let κ := Leaf ι t
    have small' (p) : (4 * Λ) ^ 4 * |(ζ' p : ℝ)| ≤ S.side (l + 1) := by
      grw [Int.cast_sub, abs_sub,
        show (S.side (l + 1) : ℝ) = S.side l * S.Q from mod_cast rfl, ← S.le_Q]
      linarith [small p.1, small p.2, (S.side l).cast_nonneg (α := ℝ)]
    have moment' : 𝔼 p, (ζ' p : ℝ) ^ 2 ≤ (√2 * s) ^ 2 := by
      grw [expect_sub_sq_le, moment, mul_pow, Real.sq_sqrt zero_le_two]
    obtain ⟨y, below, mass⟩ := ih (Λ := 4 * Λ) (one_le_mul_of_one_le_of_one_le (by simp) hs)
      (by linarith) small' moment'
    let Δ := (κ ⊕ κ → Θ) × (κ ⊕ κ → Θ)
    let τ (d : Δ) := ζ ∘ d.1 - ζ ∘ d.2
    let halves : Δ ≃ (κ → Θ × Θ) × (κ → Θ × Θ) := zip.trans (.sumArrowEquivProdArrow ..)
    have balanced : IsBalanced halves := .of_bijective halves.bijective
    let e := 2 * √(card (κ ⊕ κ)) / Λ
    have τ_carry : HasSmallCarry e leastResidue (cubeMod (S.side (l + 1)) ∘ τ) τ :=
      hasSmallCarry_leastResidue_of_abs_le hΛ fun d k =>
        (small' (d.1 k, d.2 k)).trans' (by gcongr ?_ ^ 4 * _; linarith)
    have ζ_carry : HasSmallCarry e leastResidue (cubeMod (S.side l) ∘ fun d : Δ => ζ ∘ d.1)
        fun d => ζ ∘ d.1 :=
      hasSmallCarry_leastResidue_of_abs_le hΛ fun _ _ => small _
    obtain ⟨u, clip_le, step⟩ := (P t).exists_clipped_le (z := (ζ ∘ ·)) (τ := τ) rfl
      τ_carry ζ_carry (below.comap_right (isBalanced_snd.comp balanced))
    refine ⟨u, clip_le.mono ?_, fun B A hD => ?_⟩
    ·
      show 12 * e + 2 * (24 * (2 * √(card κ) / (4 * Λ))) ≤ 24 * e
      have quarter : 4 * (2 * √(card κ) / (4 * Λ)) ≤ e := by
        unfold e
        grw [Fintype.card_sum, ← Nat.le_add_right]
        exact le_of_eq (by ring)
      linarith
    let U (o) := ζ' ∘ (halves (B o, A o)).1
    let V (o) := ζ' ∘ (halves (B o, A o)).2
    have pairs : Uniform (halves ∘ pair B A) := hD.comp balanced
    have lines_eq : ∑ v, entropy (line v ∘ τ ∘ pair B A) =
        entropy U + entropy (U + V) + entropy (U - V) + entropy V := Fin.sum_univ_four _
    have apart := calc entropy U + entropy V
      _ = entropy (pair U V) := (pairs.entropy_prodMap (ζ' ∘ ·) (ζ' ∘ ·)).symm
      _ = entropy (τ ∘ pair B A) := entropy_comp_injective (X := τ ∘ pair B A)
          (Equiv.sumArrowEquivProdArrow κ κ ℤ).injective
    set bound := card κ * (t / 2 * Real.log 2 + Real.log (√2 * s) + 5)
    have difference : ⟪y, 1⟫ + entropy (U - V) ≤ bound := mass pairs
    have sum : ⟪y, 1⟫ + entropy (U + V) ≤ bound := by
      have swap : IsBalanced (Prod.map id (Prod.swap ∘ ·) : (κ → Θ × Θ) × (κ → Θ × Θ) → _) :=
        isBalanced_id.prodMap (.of_bijective Prod.swap_bijective.comp_left)
      have sum_eq : U + V = fun o => U o - ζ' ∘ Prod.swap ∘ (halves (B o, A o)).2 := by
        ext o k
        simp only [V, ζ', Pi.add_apply, Pi.sub_apply, comp_apply, Prod.fst_swap, Prod.snd_swap]
        ring
      rw [sum_eq]
      exact mass (pairs.comp swap)
    replace step : ⟪u, 1⟫ + 2 * entropy (τ ∘ pair B A) ≤
        ∑ v, entropy (line v ∘ τ ∘ pair B A) + 2 * ⟪y, 1⟫ :=
      (step hD).trans (by grw [inner_comap_one]; rfl)
    calc ⟪u, 1⟫ + entropy (τ ∘ pair B A)
      _ ≤ (⟪y, 1⟫ + entropy (U + V)) + (⟪y, 1⟫ + entropy (U - V)) := by
          linarith only [step, lines_eq, apart]
      _ ≤ bound + bound := add_le_add sum difference
      _ = _ := by
          push_cast [bound, κ, Leaf.card_eq]
          rw [Real.log_mul (by simp) (by positivity), Real.log_sqrt zero_le_two]
          ring

theorem inner_tree_one_le (hl : l ≤ S.n) : letI κ := Leaf ι t
    ⟪tree X ι P t l, 1⟫ ≤ card κ * (t / 2 * Real.log 2) + S.errorUnit κ ^ 2 := by
  set κ := Leaf ι t
  let q := S.side l
  set ν := S.lengthUnit κ
  have small (θ : ZMod q) : |((θ.cast : ℤ) : ℝ)| ≤ q := abs_leastResidue_le (fun _ : Unit => θ) ()
  obtain ⟨y, below, mass⟩ := exists_tree_le X t P (ι := ι) (s := q) (Λ := 1)
    (Nat.one_le_cast.2 NeZero.one_le) le_rfl (by simpa only [one_pow, one_mul] using small)
    (Finset.expect_le Finset.univ_nonempty fun θ _ => by grw [← sq_abs, small])
  replace below : LeAlong id (tree X ι P t l) y (24 * (2 * √(card κ))) :=
    (below.congr cubeMod_leastResidue).mono (by rw [div_one])
  obtain ⟨B, A, hD⟩ := exists_uniform_pair (κ → ZMod q) (κ → ZMod q)
  have classes := calc card κ * Real.log q
    _ = entropy (B + Neg.neg ∘ A) := by simp [(hD.shear _).fst.entropy_eq]
    _ ≤ entropy fun o => ZMod.cast ∘ B o - ZMod.cast ∘ A o :=
        entropy_le_of_factorsThrough
          (hD.isLocal.comp fun p => leastResidue p.1 - leastResidue p.2) fun _ _ same => by
          simpa [sub_eq_add_neg, coordMod, funext_iff] using congr(cubeMod q $same)
  have light : ⟪y, 1⟫ ≤ card κ * (t / 2 * Real.log 2) + 5 * card κ := by
    linarith only [mass hD, classes]
  have ν_nonneg : 0 ≤ ν := S.lengthUnit_nonneg κ
  have card_le : card κ ≤ √(card κ) * ν := by
    grw [← show √(card κ) ≤ ν by linarith only [S.two_mul_carry_le κ, ν_nonneg],
      Real.mul_self_sqrt (card κ).cast_nonneg]
  have norm_le : ‖(1 : CenteredFamily X (κ → ZMod q))‖ ≤ ν := S.norm_one_le κ X (by omega)
  have budget : 2000 * (2 * √(card κ) * ν) ≤ S.errorUnit κ ^ 2 := S.mul_carry_mul_le κ
  calc ⟪tree X ι P t l, 1⟫
    _ ≤ ⟪y, 1⟫ + 24 * (2 * √(card κ)) * ν := by grw [below.inner_one_le, norm_le]
    _ ≤ card κ * (t / 2 * Real.log 2) + S.errorUnit κ ^ 2 := by
        linarith only [light, card_le, budget, sq_nonneg (S.errorUnit κ)]

end HeightUpperBound
