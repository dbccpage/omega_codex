import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RiemannRochSpace

namespace PadicSections
namespace Y

open B

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

omit [IsAlgClosed K] in
theorem divisor_deg_add₂₀ (D E : HDiv K F) : (D + E).deg = D.deg + E.deg :=
  (degHom K F).map_add D E

omit [IsAlgClosed K] in
theorem divisor_deg_sub₁₆ (D E : HDiv K F) : (D - E).deg = D.deg - E.deg :=
  (degHom K F).map_sub D E

theorem riemannRochSpace_eq_bot_of_deg_neg₃ (hF : IsFunField K F) (E : HDiv K F) (hE : E.deg < 0) : LSp E = ⊥ := by
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := V.CBaseT_base K F hF
  have hDP := V.principalDegreeZeroOfBaseFacts_holds V.CBaseT_base PadicSections.K.riemannRoch_algClosed K F hF
  rw [LSp, Submodule.span_eq_bot]
  intro h hh
  by_contra h0
  obtain ⟨Dh, hDh⟩ := hdiv h h0
  have hdeg0 : Dh.deg = 0 := hDP Dh ⟨h, h0, hDh⟩
  have hge : 0 ≤ Dh + E := fun V => by
    obtain ⟨t, ht⟩ := hunif V
    have h1 := hh V t ht
    rw [hDh V t ht] at h1
    by_contra hlt
    have hlt' : Dh V < -E V := by
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, not_le] at hlt
      linarith
    exact absurd h1 (not_le.2
      (zpow_lt_zpow_right_of_lt_one₀ (valuation_unif_pos₄ V ht) ht.1 hlt'))
  have h2 := V.divisor_deg_nonneg₂ hge
  rw [divisor_deg_add₂₀, hdeg0] at h2
  linarith

theorem pow_succ_mem_riemannRochSpace_exact_pole (hF : IsFunField K F) {W W' : HPlace K F} (hne : W' ≠ W) {f : F}
    (hf : IsDivOf K F f (Finsupp.single W' 1 - Finsupp.single W 1)) (n : ℕ) :
    f ^ (n + 1) ∈ LSp (Finsupp.single W ((n : ℤ) + 1)) ∧
      f ^ (n + 1) ∉ LSp (Finsupp.single W (n : ℤ)) := by
  classical
  have hv : ∀ (V : HPlace K F) (t : F), IsUnif V t →
      V.1.valuation (f ^ (n + 1)) =
        V.1.valuation t ^ ((Finsupp.single W' 1 - Finsupp.single W 1 : HDiv K F) V * ((n : ℤ) + 1)) := by
    intro V t ht
    rw [map_pow, hf V t ht, zpow_mul]
    norm_cast
  constructor
  · refine Submodule.subset_span (fun V t ht => ?_)
    rw [hv V t ht]
    apply valuation_unif_zpow_antitone V ht
    rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · intro hmem
    obtain ⟨t, ht⟩ := (V.CBaseT_base K F hF).2.1 W
    have h1 := Loc_inL hmem W t ht
    rw [hv W t ht] at h1
    have hW : (Finsupp.single W' 1 - Finsupp.single W 1 : HDiv K F) W = -1 := by
      simp [hne]
    rw [hW, Finsupp.single_eq_same] at h1
    have hlt : -1 * ((n : ℤ) + 1) < -(n : ℤ) := by omega
    exact absurd h1 (not_le.2 (zpow_lt_zpow_right_of_lt_one₀ (valuation_unif_pos₄ W ht) ht.1 hlt))

theorem not_principal_place_sub_place_of_one_le_genus (hF : IsFunField K F) (g : ℕ) (hg : IsGenus K F (g : ℤ)) (hg1 : 1 ≤ g)
    {W W' : HPlace K F} (hne : W' ≠ W)
    (hP : Finsupp.single W' (1 : ℤ) - Finsupp.single W 1 ∈ Prin K F) : False := by
  classical
  obtain ⟨f, -, hf⟩ := hP
  obtain ⟨-, -, -, hL0, -, hd, -⟩ := V.CBaseT_base K F hF
  have hchain : ∀ n : ℕ,
      (n : ℤ) + 1 ≤ (Module.finrank K (LSp (Finsupp.single W (n : ℤ))) : ℤ) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, hL0]; norm_num
    | succ n ih =>
      obtain ⟨h1, h2⟩ := pow_succ_mem_riemannRochSpace_exact_pole hF hne hf n
      have hle : LSp (Finsupp.single W (n : ℤ)) ≤ LSp (Finsupp.single W ((n : ℤ) + 1)) :=
        Loc_LSp_mono (fun V => by
          rw [Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> omega)
      have hlt : LSp (Finsupp.single W (n : ℤ)) < LSp (Finsupp.single W ((n : ℤ) + 1)) :=
        lt_of_le_of_ne hle (fun heq => h2 (heq ▸ h1))
      have := (hg.1 (Finsupp.single W ((n : ℤ) + 1))).1
      have h3 := Submodule.finrank_lt_finrank_of_lt hlt
      push_cast
      omega
  obtain ⟨Kc, hRR⟩ := PadicSections.K.riemannRoch_algClosed K F hF g hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Kc.deg < n := ⟨Kc.deg.toNat + 1, by omega⟩
  have h1 := hRR (Finsupp.single W (n : ℤ))
  have hneg : (Kc - Finsupp.single W (n : ℤ)).deg < 0 := by
    rw [divisor_deg_sub₁₆, V.divisor_deg_single₁₁, hd W]
    simp only [Nat.cast_one, mul_one]
    omega
  rw [riemannRochSpace_eq_bot_of_deg_neg₃ hF _ hneg, finrank_bot, V.divisor_deg_single₁₁, hd W] at h1
  have h2 := hchain n
  simp only [Nat.cast_one, mul_one, Nat.cast_zero, sub_zero] at h1
  omega

end Y
end PadicSections
