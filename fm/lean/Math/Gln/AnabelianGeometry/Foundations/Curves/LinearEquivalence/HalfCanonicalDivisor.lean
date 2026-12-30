import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem formIn_smul_iff {f : F} {Df E : HDiv k F} (hf0 : f ≠ 0) (hf : IsDivOf k F f Df)
    (ω : KaehlerDifferential k F) : FormIn E (f • ω) ↔ FormIn (E + Df) ω := by
  constructor
  · intro h V τ hτ
    obtain ⟨h1, e, hv⟩ := h V τ hτ
    refine ⟨f⁻¹ * h1, ?_, ?_⟩
    · rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hf0, one_smul]
    · have hne := Voc_unif_ne_zero V hτ
      have e2 : -((E + Df) V) = -(Df V) + -(E V) := by rw [Finsupp.add_apply]; ring
      rw [map_mul, map_inv₀, hf V τ hτ, e2, zpow_add₀ hne, zpow_neg]
      exact mul_le_mul' le_rfl hv
  · intro h V τ hτ
    obtain ⟨h1, e, hv⟩ := h V τ hτ
    refine ⟨f * h1, ?_, ?_⟩
    · rw [e, smul_smul]
    · have hne := Voc_unif_ne_zero V hτ
      rw [map_mul, hf V τ hτ]
      have e2 : -(E V) = Df V + (-((E + Df) V)) := by rw [Finsupp.add_apply]; ring
      rw [e2, zpow_add₀ hne]
      exact mul_le_mul' le_rfl hv

theorem formDivIs_smul {f : F} {Df K : HDiv k F} {ω : KaehlerDifferential k F} (hf0 : f ≠ 0)
    (hf : IsDivOf k F f Df) (hω : ∀ E : HDiv k F, FormIn E ω ↔ -K ≤ E) :
    FormDivIs (f • ω) (Df + K) := by
  intro E
  rw [formIn_smul_iff hf0 hf, hω, Finsupp.le_def, Finsupp.le_def]
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact forall_congr' fun V => by omega

theorem differential_sq_char_two [CharP F 2] (a : F) : dd (k := k) (a ^ 2) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  show KaehlerDifferential.D k F (a ^ 2) = 0
  rw [sq, Derivation.leibniz, ← add_smul, ← two_mul, h2, zero_mul, zero_smul]

theorem dd_of_charP_two [CharP F 2] (g : Fin 2 → F) (τ : F) :
    dd (k := k) (∑ j : Fin 2, g j ^ 2 * τ ^ (j : ℕ)) = g 1 ^ 2 • dd (k := k) τ := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one]
  have e1 := differential_sq_char_two (k := k) (g 0)
  have e2 := differential_sq_char_two (k := k) (g 1)
  show KaehlerDifferential.D k F (g 0 ^ 2 + g 1 ^ 2 * τ) = g 1 ^ 2 • KaehlerDifferential.D k F τ
  rw [Derivation.map_add, Derivation.leibniz]
  simp only [dd] at e1 e2
  rw [e1, e2, smul_zero, add_zero, zero_add]

end

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field F] [Algebra k F]

theorem even_divisor_differential (hF : IsFunField k F) {t : F} {Z : HDiv k F}
    (hZ : FormDivIs (dd (k := k) t) Z) (V : HPlace k F) : Even (Z V) := by
  have hq : (2 : ℕ).Prime := Nat.prime_two
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
  have hFr := PadicSections.K.frobenius_uniformizerPowersSpan_holds 2
  have hDi := PadicSections.K.valueZPowUniformizer_holds 2
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} 2 (PadicSections.K.frobeniusTermOrderGe_holds 2) (PadicSections.K.infiniteOrderEqZero_holds 2)
  have hDt := dUniformizerNeZeroImplication_holds.{0} 2 hFr hDU
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  have h0 : FormIn (-Z) (dd (k := k) t) := (hZ (-Z)).2 (by simp)
  have h1 : FormIn (-Z - Finsupp.single V 1) (dd (k := k) t) := by
    intro W τ hτ
    obtain ⟨h, e, hv⟩ := h0 W τ hτ
    by_cases hW : W = V
    · subst hW
      obtain ⟨g, hg⟩ := hFr k F hq hF W τ hτ t
      have e2 : dd (k := k) t = g 1 ^ 2 • dd (k := k) τ := by rw [hg]; exact dd_of_charP_two g τ
      have hh : h = g 1 ^ 2 :=
        smul_left_injective F (hDt k F hq hF W τ hτ) (e.symm.trans e2)
      refine ⟨h, e, ?_⟩
      by_cases hg1 : g 1 = 0
      · rw [hh, hg1]; simp
      obtain ⟨m, hm⟩ := hDi k F hq hF W τ hτ (g 1) hg1
      have hvt := zero_lt_iff.2 (Voc_unif_ne_zero W hτ)
      rw [hh, map_pow, hm, ← zpow_natCast, ← zpow_mul] at hv ⊢
      rw [zpow_le_zpow_iff_right_of_lt_one₀ hvt hτ.1] at hv ⊢
      simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same] at hv ⊢
      obtain ⟨r, hr⟩ := hodd
      push_cast at hv ⊢
      omega
    · refine ⟨h, e, ?_⟩
      have e3 : (Finsupp.single V (1 : ℤ)) W = 0 := by
        classical
        rw [Finsupp.single_apply, if_neg (Ne.symm hW)]
      rw [Finsupp.sub_apply, e3, sub_zero]
      exact hv
  have h3 := (hZ _).1 h1
  have h4 := Finsupp.le_def.1 h3 V
  simp at h4
  omega

theorem exists_exact_differential_even_divisor (hF : IsFunField k F) :
    ∃ (t : F) (BB : HDiv k F), FormDivIs (dd (k := k) t) (2 • BB) ∧ IsHalfCanonicalDivisor BB := by
  have hq : (2 : ℕ).Prime := Nat.prime_two
  have hFr := PadicSections.K.frobenius_uniformizerPowersSpan_holds 2
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} 2 (PadicSections.K.frobeniusTermOrderGe_holds 2) (PadicSections.K.infiniteOrderEqZero_holds 2)
  have hDt := dUniformizerNeZeroImplication_holds.{0} 2 hFr hDU
  obtain ⟨⟨g, hg⟩, hU, hDv, -, hI, -, hrk⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨K, ω, hω0, hωK, -, hRR⟩ := PadicSections.V.riemannRoch_form_divisor k F hF g hg
  obtain ⟨P⟩ : Nonempty (HPlace k F) := inferInstance
  obtain ⟨t, ht⟩ := hU P
  have hdt := hDt k F hq hF P t ht
  obtain ⟨f, hf⟩ := (finrank_eq_one_iff_of_nonzero' ω hω0).1 hrk (dd (k := k) t)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hdt (by rw [← hf, zero_smul])
  obtain ⟨Df, hDf⟩ := hDv f hf0
  have hZ : FormDivIs (dd (k := k) t) (Df + K) := by
    rw [← hf]; exact formDivIs_smul hf0 hDf hωK
  have hev := fun V => even_divisor_differential hF hZ V
  let BB : HDiv k F := Finsupp.mapRange (fun n : ℤ => n / 2) (by norm_num) (Df + K)
  have h2 : 2 • BB = Df + K := by
    ext V
    simp only [BB, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    obtain ⟨r, hr⟩ := hev V
    rw [hr]; push_cast; omega
  refine ⟨t, BB, by rw [h2]; exact hZ, (g : ℤ), fun D => ⟨(hg.1 D).1, ?_⟩⟩
  have e : 2 • BB - D = (K - D) + Df := by rw [h2]; abel
  rw [e, finrank_LSp_add_of_mem_prin ⟨f, hf0, hDf⟩]
  exact hRR D

end

end G
end PadicSections
