import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TorsionTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
  {χ χ' : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC} {τ τ' : PS m CC →ₗ[CC] PS m CC}

theorem exists_norm_linearForm_le (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) : ∃ B, 0 ≤ B ∧ ∀ i a, ‖β i a‖ ≤ B :=
  ⟨∑ i, ∑ l, ‖β i (Pi.single l 1)‖, by positivity, fun i a => by
    have := W71.Fn.fn_beta_le hio (lin i) a (e := 1) fun l => PadicInt.norm_le_one _
    rw [one_mul] at this
    exact this.trans (Finset.single_le_sum (f := fun i => ∑ l, ‖β i (Pi.single l 1)‖)
      (fun i _ => by positivity) (Finset.mem_univ i))⟩

theorem exists_norm_weight_mul_linearForm_le (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 ≤ r i)
    (w : Fin (m + 1) → ℤ) : ∃ B, ∀ i a, ‖(w i : CC) * β i a‖ * r i ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_linearForm_le hio lin
  refine ⟨B * ∑ i, r i, fun i a => mul_le_mul ?_ (Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ i))
    (hr i) hB0⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one CC _)).trans (hB i a)

theorem seriesEuler_mem_Hl (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 ≤ r i)
    (w : Fin (m + 1) → ℤ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : WeightedEulerOperator w f ∈ HolomorphicFunctions β r := by
  obtain ⟨B, hB⟩ := exists_norm_weight_mul_linearForm_le hio lin hr w
  exact hf.elim fun _ hK => ⟨_, hle_seriesEuler_max_mul hr w hB hK⟩

theorem pderiv_mem_Hl (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 < r i)
    (j : Fin (m + 1)) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : MvPowerSeries.pderiv (R := CC) j f ∈ HolomorphicFunctions β r := by
  obtain ⟨B, -, hB⟩ := exists_norm_linearForm_le hio lin
  exact hf.elim fun _ hK => ⟨_, HLe_pderiv (fun i => (hr i).le) j (hr j) (hB j) hK⟩

theorem nle_fractionEuler_max_mul (hr : ∀ i, 0 ≤ r i) (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) {B : ℝ}
    (hB : ∀ i a, ‖(w i : CC) * β i a‖ * r i ≤ B) {x : LeafSeriesFractionField m CC} {K : ℝ} (hK : 0 ≤ K) (hx : NLe β r x K) :
    NLe β r (EulerDerivationFractionField w x) (max B 1 * K) := by
  obtain ⟨a, g, e, hg⟩ := hx
  have hs : ∀ n : ℕ, EulerDerivationFractionField w (sK m CC ^ n) = n * sK m CC ^ n := fun n => by
    induction n with
    | zero => simp [GaussPointLeaf.fractionEuler_one]
    | succ n ih => rw [pow_succ, GaussPointLeaf.fractionEuler_mul, ih, GaussPointLeaf.fractionEuler_sK w hw]; push_cast; ring
  have hK' : 0 ≤ K * r 0 ^ a := mul_nonneg hK (pow_nonneg (hr 0) a)
  refine ⟨a, WeightedEulerOperator w g - MvPowerSeries.C (a : CC) * g, ?_, ?_⟩
  · have := congrArg (EulerDerivationFractionField w) e
    rw [GaussPointLeaf.fractionEuler_mul, hs, GaussPointLeaf.fractionEuler_toFraction] at this
    rw [map_sub, map_mul, map_natCast, map_natCast, ← this, ← e]; ring
  · have h2 := HLe_mono (HLe_C_mul hr (a : CC) hg) (mul_le_mul_of_nonneg_right
      ((IsUltrametricDist.norm_natCast_le_one CC a).trans (le_max_right B 1)) hK')
    have := HLe_sub hr (hle_seriesEuler_max_mul hr w hB hg) h2
    rwa [max_self, ← mul_assoc] at this

theorem norm_addChar_eq_one_of_trivial_on_small (S : thickLeafComponentSetting io β r Ξ) (hχ : ∀ a, (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → χ a = 1)
    (a : Fin (m + 1) → Fin h → ℤ_[p]) : ‖χ a‖ = 1 := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) (Set_nn S) (fun (_ : Unit) i => β i (a i)) (half_pos hom)
  have h1 := hχ ((p ^ k : ℕ) • a) fun i => by
    have e : β i (((p ^ k : ℕ) • a) i) = (p ^ k : ℕ) • β i (a i) :=
      map_nsmul (AddMonoidHom.mk' (β i) (Set_add S i)) _ _
    rw [e]; exact (hk () i).trans_lt (half_lt_self hom)
  rw [AddChar.map_nsmul_eq_pow] at h1
  have h2 := congrArg norm h1
  rw [norm_pow, norm_one] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos k).ne').mp h2

theorem exists_isometric_translation_ringEquiv (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (χ : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC)
    (hχ : ∀ a, (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → χ a = 1) :
    ∃ (τ : PS m CC →ₗ[CC] PS m CC) (e : thickLeafHolomorphicSubring β r (Set_nn S) (Set_add S) ≃+* thickLeafHolomorphicSubring β r (Set_nn S) (Set_add S)),
      isCharacterTranslation β r χ τ ∧ (∀ f, (e f : PS m CC) = τ f) ∧ ∀ f ∈ HolomorphicFunctions β r, ∀ K, HLe β r (τ f) K ↔ HLe β r f K := by
  have hχ' : ∀ a, (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → χ⁻¹ a = 1 := fun a ha => by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, hχ a ha, inv_one]
  obtain ⟨τ, hτ⟩ := exists_characterTranslation S hG χ hχ
  obtain ⟨τ', hτ'⟩ := exists_characterTranslation S hG χ⁻¹ hχ'
  have n1 := fun a => (norm_addChar_eq_one_of_trivial_on_small S hχ a).le
  have n2 := fun a => (norm_addChar_eq_one_of_trivial_on_small S hχ' a).le
  refine ⟨τ, { toFun := fun f => ⟨τ f, f.2.elim fun K hK => ⟨K, Tr_HLe hτ (Set_nn S) n1 hK⟩⟩
               invFun := fun f => ⟨τ' f, f.2.elim fun K hK => ⟨K, Tr_HLe hτ' (Set_nn S) n2 hK⟩⟩
               left_inv := fun f => Subtype.ext (characterTranslation_left_inv hτ hτ' (inv_mul_cancel χ) f.2)
               right_inv := fun f => Subtype.ext (characterTranslation_left_inv hτ' hτ (mul_inv_cancel χ) f.2)
               map_mul' := fun f g => Subtype.ext (characterTranslation_mul hτ (Set_add S) f.2 g.2)
               map_add' := fun f g => Subtype.ext (map_add τ _ _) }, hτ, fun _ => rfl,
    fun f hf K => ⟨fun h1 => ?_, Tr_HLe hτ (Set_nn S) n1⟩⟩
  rw [← characterTranslation_left_inv hτ hτ' (inv_mul_cancel χ) hf]
  exact Tr_HLe hτ' (Set_nn S) n2 h1

def coordinateAddChar (j : Fin (m + 1)) (ψ : AddChar (Fin h → ℤ_[p]) CC) : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC :=
  ψ.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ => Fin h → ℤ_[p]) j)

theorem coordinateAddChar_apply (j : Fin (m + 1)) (ψ : AddChar (Fin h → ℤ_[p]) CC) (a : Fin (m + 1) → Fin h → ℤ_[p]) :
    coordinateAddChar j ψ a = ψ (a j) := rfl
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
