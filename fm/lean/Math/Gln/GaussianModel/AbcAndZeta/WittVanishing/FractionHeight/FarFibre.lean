import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.PencilLawAtFraction
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.OrdersOfMagnitude
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Interpolation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset ParabolicBundle FiltrationCone Subring
  ModP SpectralMeasure
open scoped NNReal RealInnerProductSpace

noncomputable section

theorem CatZeroCone.inner_coneAdd_smul_self {X : Type*} [CatZeroCone X] (x y : X) (s : ℝ≥0) :
    ⟪x ∔ s • y, y⟫ = ⟪x, y⟫ + s * ‖y‖ ^ 2 := by
  simpa [inner_comm y] using inner_coneAdd_smul_coneAdd_smul (z := y) (x := x)
    (y := 0) (by simp) s 1

namespace DigitHeight.HeightScales

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : HeightScales F n}

local notation "K" => HeightScales.U S ^ 38 + 1

abbrev farFibre (t : 𝓞 F) (Q : ℕ) (ω : S.Cone) (z : Fin K → S.Cone) : S.Cone :=
  harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ (·.elim ω z) ((t : F) / Q : F)

theorem farFibre_eq_coneAdd {t : 𝓞 F} {Q : ℕ} (far : HasDominantDenominator t Q) {κ : Type}
    [Fintype κ] [DecidableEq κ] {P : PolynomialCoords κ} {W : SampleSpace → κ → 𝓞 F}
    (hW : IsLocal W) {a C : κ → DigitProfile}
    (full : ∀ s : 𝓞 F, S.HasFullNorm a (P.randomTaylorCoeffs W s)) (ha : P.IsInterlaced a)
    (hC : P.IsSaturatedBy a C) (compact : ∀ x, (C x).IsCompactlySupported) {ω : S.Cone}
    [IsCentered ω] (absorbs : S.AbsorbsTranslation C W (S.reduce ω)) :
    letI ζ (s : 𝓞 F) := S.digitPoint a (P.randomTaylorCoeffs W s)
    ⟪ζ t, ω⟫ ≤ profileInner a C →
      farFibre t Q ω (fun v => ζ (-((v : ℕ) + 1) * Q)) = ω ∔ (K : ℝ≥0) • ζ t := by
  classical
  have ne : (Q : F) ≠ 0 := mod_cast far.pos.ne'
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![Q, 0; 0, 1] (by simpa using ne)
  let ν : Option (Fin K) ↪ OnePoint F :=
    ⟨(γ • farMarkedPoint F ·), (MulAction.injective γ).comp farMarkedPoint_injective⟩
  let node (i : Fin K) : 𝓞 F := -((i : ℕ) + 1) * Q
  have integral (v) : ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
    cases v <;>
      simp [ν, γ, node, farMarkedPoint, OnePoint.smul_infty_eq_ite,
        OnePoint.smul_some_eq_ite, mul_comm]
  have moved : γ • (((t : F) / Q : F) : OnePoint F) = (t : F) := by
    simp [γ, OnePoint.smul_some_eq_ite, mul_div_cancel₀, ne]
  have off : ↑(t : F) ∉ Set.range ν := fun ⟨v, eq⟩ =>
    far.notMem_range_farMarkedPoint ⟨v, MulAction.injective γ (eq.trans moved.symm)⟩
  intro le
  rw [farFibre, harderNarasimhanFibre_mobius ν _ _ γ fun _ => rfl, moved]
  simpa only [Fintype.card_fin, Nat.cast_succ, Nat.cast_pow] using
    harderNarasimhanFibre_eq_coneAdd hW full ha hC compact absorbs le integral off

def htSubExcess (c : ℝ≥0) (a : ℕ) (ω y : S.Cone) : ℝ :=
  lipschitzHeight (c * S.Λ) 0 y - (S.divisorPairing a).excess y ω

theorem htSubExcess_eq (c a) (ω y : S.Cone) : htSubExcess c a ω y =
    lipschitzHeight (c * S.Λ) 0 y - ((S.divisorPairing a).pair y ω - Real.log a * ⟪y, ω⟫) := by
  simp only [htSubExcess, BusemannPairing.excess, map_natCast, meanLogAbs_natCast]

theorem htSubExcess_one (c) (ω y : S.Cone) : htSubExcess c 1 ω y =
    lipschitzHeight (c * S.Λ) 0 y := by
  rw [htSubExcess_eq, Nat.cast_one]
  simpa using (S.divisorPairing 1).abs_pair_le y ω

theorem neg_htSubExcess_le {a : ℕ} (log_le : Real.log a ≤ S.U * S.J) {ω : S.Cone}
    (low : S.ht ω ≤ S.J / S.U ^ 24) (short : ‖ω‖ ≤ S.U ^ 2) (y) :
    -htSubExcess 1 a ω y ≤ S.J / S.U ^ 11 * ‖y‖ := by
  rw [htSubExcess, one_mul, neg_sub, sub_le_iff_le_add']
  exact excess_le (by simpa [meanLogAbs_natCast]) low short S.scales.le_monomial

theorem htSubExcess_le_of_farFibre_eq {t : 𝓞 F} {Q a m : ℕ}
    (far : HasDominantDenominator t Q) (a_pos : 0 < a) (m_pos : 0 < m)
    (apart : ∀ v : Fin K, IsCoprime (a : 𝓞 F) (t + (v + 1 : ℕ) * Q))
    (log_le : Real.log a + Real.log Q ≤ S.U * S.J) {ω ξ x : S.Cone} {z}
    (x_eq : x = ξ ∔ (m / K : ℝ≥0) • ω) (x_le : ‖x‖ ≤ S.U ^ 2)
    (fibre : farFibre t Q ((m : ℝ≥0) • ω) z = (K : ℝ≥0) • x)
    (norm_eq : ∀ v, ‖z v‖ ^ 2 = ‖ξ‖ ^ 2) (inner_eq : ∀ v, ⟪z v, ω⟫ = ⟪ξ, ω⟫)
    (tame : ∀ v : Option _, letI p := v.elim ((m : ℝ≥0) • ω) z
      ‖p‖ ≤ S.U ^ 2 ∧ dist p (p.truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U))
    {c : ℝ≥0} (c_le : c ≤ S.U ^ 13) {h : ℝ}
    (infty : lipschitzHeight ((c + S.U ^ 11) * S.Λ) 0 ((m : ℝ≥0) • ω) ≤ S.θ)
    (finite : ∀ v, htSubExcess (c + S.U ^ 11) a ω (z v) ≤ h) :
    htSubExcess c (a * Q ^ m) ω x + (S.divisorPairing (t + Q)).defect x (z 0) ≤ h + S.θ := by
  simp only [htSubExcess_eq, inner_eq] at finite ⊢
  set H := lipschitzHeight (A := S.toFiltrationCone) ((c + S.U ^ 11) * S.Λ) 0
  set k : ℝ := K with k_eq
  set b := (S.divisorPairing a).pair
  set b' := (S.divisorPairing (a * Q ^ m : ℕ)).pair
  let P (v : Fin K) := S.divisorPairing (t + (v + 1 : ℕ) * Q)
  let p (v : Option (Fin K)) := v.elim ((m : ℝ≥0) • ω) z
  let w := (K : ℝ≥0) • x
  let loss := (c + S.U ^ 11) * S.Λ * ((k + 1) * (4 * S.U * Real.exp (-S.U))) +
    72 * ((k + 1) * S.U ^ 3) ^ 2 * k ^ 2
  have law : lipschitzHeight (c * S.Λ) 0 w ≤ ∑ v, (H (p v) - b (p v) ω) + b' w ω +
      ∑ v, (P v).pair w (z v) - Real.log Q * ‖w‖ ^ 2 + loss := by
    have short (v) : ‖p v‖ ≤ (S.U ^ 3 : ℝ≥0) :=
      (tame v).1.trans (S.scales.le_monomial (y := S.U ^ 3))
    have general :=
      lipschitzHeight_farMarkedPoint_le (Λ := c * S.Λ) (G := S.U ^ 11 * S.Λ) (R := S.U ^ 3)
      far a_pos apart m_pos ω z short <| by
        grw [log_le]
        push_cast
        exact S.scales.le_monomial
    grw [show harderNarasimhanFibre _ _ _ = w from fibre, ← add_mul, (tame _).2] at general
    simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at general
    push_cast at general
    rw [sum_sub_distrib]
    linear_combination general
  have homogeneous : k * lipschitzHeight (c * S.Λ) 0 x ≤ H ((m : ℝ≥0) • ω) - m * b ω ω +
      ∑ v, (H (z v) - b (z v) ω) + k * b' x ω + k * ∑ v, (P v).pair x (z v) -
        Real.log Q * (k * ‖x‖) ^ 2 + loss := by
    simpa [-sum_sub_distrib, w, p, b, b', k, lipschitzHeight_smul, BusemannPairing.smul_left,
      EuclideanCone.norm_smul, mul_sum] using law
  have heights : ∑ v, (H (z v) - b (z v) ω) ≤ k * (h - Real.log a * ⟪ξ, ω⟫) := by
    grw [show ∀ v, H (z v) - b (z v) ω ≤ h - Real.log a * ⟪ξ, ω⟫ from fun v => by linarith [finite v]]
    simp [k, mul_sub]
  have at_infty : H ((m : ℝ≥0) • ω) - m * b ω ω ≤ S.θ - m * (Real.log a * ‖ω‖ ^ 2) := by
    have acute : Real.log a * ‖ω‖ ^ 2 ≤ b ω ω := by
      simpa [inner_self, meanLogAbs_natCast] using (S.divisorPairing a).inner_le ω ω
    grw [infty, acute]
  let N := (‖x‖ ^ 2 + ‖ξ‖ ^ 2) / 2
  have pairing (v) : (P v).pair x (z v) + (P v).defect x (z v) ≤ (Real.log Q + k) * N := by
    have weight_le : meanLogAbs ((t + (v + 1 : ℕ) * Q : 𝓞 F) : F) ≤ Real.log Q + k := by
      simpa [k, add_comm] using le_of_abs_le (far.abs_meanLogAbs_evalLocalParameter_sub_le (some v))
    grw [BusemannPairing.defect, add_sub_cancel, weight_le, norm_eq]
  have pairings : ∑ v, (P v).pair x (z v) + (P 0).defect x (z 0) ≤ k * ((Real.log Q + k) * N) := by
    grw [single_le_sum (f := fun v => (P v).defect x (z v))
      (fun _ _ => BusemannPairing.defect_nonneg ..) (mem_univ 0), ← sum_add_distrib, pairing]
    simp [k]
  have norm_x : (k * ‖x‖) ^ 2 = (k * ‖ξ‖) ^ 2 + (m * ‖ω‖) ^ 2 + 2 * (k * m * ⟪ξ, ω⟫) := by
    rw [mul_pow, x_eq, norm_coneAdd_sq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right]
    push_cast [← k_eq]
    field
  have inner_x : k * ⟪x, ω⟫ = k * ⟪ξ, ω⟫ + m * ‖ω‖ ^ 2 := by
    rw [x_eq, inner_coneAdd_smul_self]
    push_cast [← k_eq]
    field
  have log_eq : Real.log (a * Q ^ m : ℕ) = Real.log a + m * Real.log Q := by
    simp [Real.log_mul, a_pos.ne', far.pos.ne']
  have errors : loss + k ^ 3 * N + Real.log Q * (m * ‖ω‖) ^ 2 / 2 ≤ S.U ^ 38 * S.θ := by
    have c_bounded :=
      S.scales.boundedBy_of_nonneg_of_le (y := c) (mod_cast c_le : _ ≤ (S.U ^ 13 : ℝ))
    have J_pos := S.J_pos
    have ω_le : m * ‖ω‖ ≤ S.U ^ 2 := (EuclideanCone.norm_smul ..).ge.trans (tame none).1
    simp only [loss, N, k_eq, ← norm_eq 0]
    grw [ω_le, x_le, show ‖z 0‖ ≤ _ from (tame (some 0)).1,
      (le_add_of_nonneg_left (by positivity)).trans log_le]
    · exact S.scales.le_monomial
    all_goals positivity [norm_nonneg ω, norm_nonneg x, norm_nonneg (z 0)]
  rw [log_eq, show t + Q = t + ((0 : Fin K) + 1 : ℕ) * Q by simp]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < k)
  calc k * (lipschitzHeight (c * S.Λ) 0 x - (b' x ω - (Real.log a + m * Real.log Q) * ⟪x, ω⟫) +
        (P 0).defect x (z 0))
    _ ≤ H ((m : ℝ≥0) • ω) - m * b ω ω + ∑ v, (H (z v) - b (z v) ω) +
          k * (∑ v, (P v).pair x (z v) + (P 0).defect x (z 0)) - Real.log Q * (k * ‖x‖) ^ 2 +
          (Real.log a + m * Real.log Q) * (k * ⟪x, ω⟫) + loss := by linear_combination homogeneous
    _ ≤ S.θ - m * (Real.log a * ‖ω‖ ^ 2) + k * (h - Real.log a * ⟪ξ, ω⟫) +
          k * (k * ((Real.log Q + k) * N)) - Real.log Q * (k * ‖x‖) ^ 2 +
          (Real.log a + m * Real.log Q) * (k * ⟪ξ, ω⟫ + m * ‖ω‖ ^ 2) + loss := by
        grw [at_infty, heights, pairings, inner_x]
    _ = k * h + S.θ + (loss + k ^ 3 * N + Real.log Q * (m * ‖ω‖) ^ 2 / 2) := by
        linear_combination -Real.log Q / 2 * norm_x
    _ ≤ k * h + S.θ + S.U ^ 38 * S.θ := by grw [errors]
    _ = k * (h + S.θ) := by
        rw [k_eq]
        ring

end DigitHeight.HeightScales
