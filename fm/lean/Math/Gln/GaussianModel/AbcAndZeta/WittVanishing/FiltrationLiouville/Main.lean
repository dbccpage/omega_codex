import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.OrdersOfMagnitude
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField EuclideanCone CatZeroCone RealFiltration EuclideanCone.Ultralimit FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : HeightScales F n} {u v : 𝓞 F}
  {η ζ ξ ξ' T T' Y K : S.Cone}

local notation "ν" v:max => meanLogAbs ((v : 𝓞 F) : F)

variable (u η T) in
def residualHeight : ℝ := S.ht T + S.J / S.U ^ 2 * ‖T‖ - (S.divisorPairing u).excess T η

local notation "c" => residualHeight u η
local notation "c₀" => residualHeight u 0

theorem residualHeight_zero : c₀ T = S.ht T + S.J / S.U ^ 2 * ‖T‖ := by
  simp [residualHeight, BusemannPairing.excess, BusemannPairing.zero_right]

theorem residualHeight_le_zero : c T ≤ c₀ T :=
  (sub_le_self _ (sub_nonneg.2 (BusemannPairing.inner_le ..))).trans_eq residualHeight_zero.symm

theorem residualHeight_sup_and_inf_le : c₀ (T ⊔ T') ≤ c₀ T + c₀ T' ∧
    c₀ (T ⊓ T') ≤ c₀ T + c₀ T' := by
  have J_pos := S.J_pos
  simp only [residualHeight_zero, ht]
  constructor
  · grw [lipschitzHeight_sup_le, norm_sup_le, mul_add, add_add_add_comm]
  · grw [lipschitzHeight_inf_le, norm_inf_le, mul_add, add_add_add_comm]

theorem residualHeight_translate_le {l : ℝ} (hl : |l| ≤ S.U ^ 2) :
    c (T.translate l) ≤ c T + S.J := by
  have J_pos := S.J_pos
  have norm_le : ‖T.translate l‖ ≤ ‖T‖ + S.U ^ 2 := by
    grw [Ultralimit.translate, norm_coneAdd_le, isConeEmbedding_ofConst.norm_map, norm_const, ← hl]
    simp
  have unit : S.J / S.U ^ 2 * S.U ^ 2 ≤ S.J := S.scales.le_monomial
  grw [residualHeight, excess_translate_left, ht, lipschitzHeight_translate_le, norm_le,
    residualHeight]
  linarith

variable (hu : meanLogAbs (u : F) ≤ S.U * S.J) (low : S.ht η ≤ S.J / S.U ^ 24)
  (short : ‖η‖ ≤ S.U ^ 2)
include hu low short

theorem mul_norm_le_residualHeight : S.J / S.U ^ 2 / 2 * ‖T‖ ≤ c T := by
  have nonneg := norm_nonneg T
  grw [residualHeight, excess_le hu low short (Λ := S.Λ) S.scales.le_monomial,
    (S.scales.le_monomial : S.J / S.U ^ 11 ≤ S.J / S.U ^ 2 / 2)]
  exact le_of_eq (by ring)

variable (coprime : IsCoprime u v) (hv : meanLogAbs (v : F) ≤ S.U * S.J) (hξ : ‖ξ‖ ≤ S.U ^ 2)
include coprime hv hξ

theorem residualHeight_inf_add_le :
    c (T ⊓ T') + submodularGap ((S.divisorPairing v).pair · ξ) T T' +
      ν u * submodularGap (⟪·, η⟫) T T' ≤ 2 * (c T + c T') := by
  let B (y) := (S.divisorPairing u).pair y η + (S.divisorPairing v).pair y ξ
  let G := S.Λ / 5
  have J_pos := S.J_pos
  have size_le : ν u * ‖η‖ + ν v * ‖ξ‖ ≤ G := by
    have η_nonneg := norm_nonneg η
    have ξ_nonneg := norm_nonneg ξ
    grw [hu, hv, short, hξ]
    exact S.scales.le_monomial (y := S.Λ / 5)
  have moved : IsLocalSum G B := isLocalSum_divisorPairing_add coprime size_le
  have submodular : S.ht (T ⊓ T') + lipschitzHeight G 0 (T ⊔ T') + submodularGap B T T' ≤
      lipschitzHeight (S.Λ + 4 * G) 0 T + lipschitzHeight (S.Λ + 4 * G) 0 T' := by
    have meet : S.ht (T ⊓ T') - B (T ⊓ T') ≤ lipschitzHeight (S.Λ + G) B (T ⊓ T') :=
      moved.lipschitzHeight_sub_le
    have join : lipschitzHeight G 0 (T ⊔ T') - B (T ⊔ T') ≤ lipschitzHeight (G + G) B (T ⊔ T') :=
      moved.lipschitzHeight_sub_le
    have sum : lipschitzHeight (S.Λ + G) B (T ⊓ T') + lipschitzHeight (G + G) B (T ⊔ T') ≤
        lipschitzHeight (S.Λ + G + (G + G)) B T + lipschitzHeight (S.Λ + G + (G + G)) B T' :=
      lipschitzHeight_inf_add_sup_le
    have back (y) :
        lipschitzHeight (S.Λ + G + (G + G)) B y ≤ lipschitzHeight (S.Λ + 4 * G) 0 y - B y := by
      rw [← add_assoc]
      exact moved.lipschitzHeight_le_sub (le_of_eq (by ring))
    unfold submodularGap
    linarith [back T, back T']
  let e (y) := (S.divisorPairing u).excess y η
  let ε := S.J / S.U ^ 2
  have concave (y) : lipschitzHeight (S.Λ + 4 * G) 0 y + lipschitzHeight G 0 y ≤ 2 * S.ht y :=
    lipschitzHeight_add_le_two_mul (by push_cast [G]; ring)
  have general (y) : e y ≤ lipschitzHeight G 0 y + ε / 2 * ‖y‖ := by
    have nonneg := norm_nonneg y
    grw [← (S.scales.le_monomial : S.J / S.U ^ 11 ≤ S.J / S.U ^ 2 / 2)]
    exact excess_le hu low short (S.scales.le_monomial (y := S.Λ / 5))
  calc _ = S.ht (T ⊓ T') + e (T ⊔ T') + submodularGap B T T' + ε * ‖T ⊓ T'‖ - (e T + e T') := by
        simp only [residualHeight, submodularGap, B, e, BusemannPairing.excess]
        ring
    _ ≤ 2 * (S.ht T - e T) + 2 * (S.ht T' - e T') +
        (ε / 2 * (‖T‖ + ‖T'‖ + ‖T ⊔ T'‖) + ε * ‖T ⊓ T'‖) := by
        linarith only [submodular, concave T, concave T', general T, general T', general (T ⊔ T')]
    _ ≤ 2 * (c T + c T') := by
        grw [norm_sup_le, norm_inf_le, residualHeight, residualHeight]
        linarith

theorem mul_relMean_le {r : ℝ≥0} (η_eq : η = r • ζ) (low' : S.ht ξ ≤ S.J / S.U ^ 24)
    (congruent : (S.divisorPairing v).defect ξ' ξ ≤ S.J / S.U ^ 7) {a a' l l' l'' : ℝ}
    (T_le : T ≤ ζ.translate l ⊓ ξ'.translate a) (heavy : (T ⊔ Y) ⊓ ζ.translate l' ≤ Y)
    (mem : K ∈ Set.Icc (Y ⊓ ζ.translate l'' ⊔ Y ⊓ ξ.translate a') Y) :
    ((a' - a) * ν v - (l - l'') * (r * ν u)) * (T ⊓ Y).relMean K ≤
      3 * ((l - l') * (r * ν u)) * T.relMean Y + (6 * c T + 7 * c₀ Y + 2 * c₀ K) := by
  obtain ⟨weights, below⟩ := le_inf_iff.1 T_le
  obtain ⟨hyp397, order⟩ := sup_le_iff.1 mem.1
  let P := S.divisorPairing v
  have cut {T K ξ l'} (hξ : ‖ξ‖ ≤ S.U ^ 2) (le : T ≤ ζ.translate l)
      (inf_le : (T ⊔ K) ⊓ ζ.translate l' ≤ K) : c (T ⊓ K) + submodularGap (P.pair · ξ) T K ≤
        2 * (c T + c₀ K) + (l - l') * (r * ν u) * T.relMean K := by
    have slope : (l' - l) * T.relMean K ≤ submodularGap (⟪·, ζ⟫) T K :=
      mul_relMean_le_submodularGap_inner le inf_le
    have gap_eq : submodularGap (⟪·, η⟫) T K = r * submodularGap (⟪·, ζ⟫) T K := by
      simp only [η_eq, submodularGap, EuclideanCone.inner_smul_right, mul_add, mul_sub]
    have nonneg := meanLogAbs_nonneg u
    have meet : c (T ⊓ K) + submodularGap (P.pair · ξ) T K + ν u * submodularGap (⟪·, η⟫) T K ≤
        2 * (c T + c₀ K) := by
      grw [residualHeight_inf_add_le hu low short coprime hv hξ, residualHeight_le_zero (T := K)]
    linear_combination meet - ν u * gap_eq + r * ν u * slope
  have first : c (T ⊓ Y) ≤ 2 * (c T + c₀ Y) + (l - l') * (r * ν u) * T.relMean Y := by
    simpa [submodularGap, BusemannPairing.zero_right] using cut (ξ := 0) (by simp) weights heavy
  set Z := T ⊓ Y
  have inside : Z ⊔ K ≤ Y := sup_le inf_le_right mem.2
  have second : c (Z ⊓ K) + submodularGap (P.pair · ξ) Z K ≤
      2 * (c Z + c₀ K) + (l - l'') * (r * ν u) * Z.relMean K :=
    cut hξ (inf_le_of_left_le weights) ((inf_le_inf_right _ inside).trans hyp397)
  have gain : (a' - a) * ν v * Z.relMean K ≤ submodularGap (P.pair · ξ) Z K + P.excess Y ξ +
      dist Z (Z ⊓ K) * √(ν v * (2 * P.defect ξ' ξ)) :=
    mul_relMean_le_submodularGap v (inf_le_of_left_le below) inside order
  have J_pos := S.J_pos
  have general : P.excess Y ξ ≤ c₀ Y := by
    rw [residualHeight_zero, ← sub_nonneg]
    exact (mul_norm_le_residualHeight hv low' hξ).trans' (by positivity [norm_nonneg Y])
  have root_le : √(ν v * (2 * P.defect ξ' ξ)) ≤ S.J / S.U ^ 2 / 2 := by
    have nonneg := P.defect_nonneg ξ' ξ
    rw [Real.sqrt_le_left (by positivity)]
    grw [hv, congruent]
    exact S.scales.le_monomial
  have moved : dist Z (Z ⊓ K) * √(ν v * (2 * P.defect ξ' ξ)) ≤ c Z + c (Z ⊓ K) := by
    grw [root_le, dist_triangle_right _ _ 0, ← norm_def, ← norm_def, mul_comm, mul_add,
      mul_norm_le_residualHeight hu low short, mul_norm_le_residualHeight hu low short]
  calc _ ≤ 3 * c Z + (c₀ Y + 2 * c₀ K) := by linear_combination second + gain + general + moved
    _ ≤ _ := by linear_combination 3 * first

end DigitHeight.HeightScales
