import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.Norm
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.ThetaRegularity

section arith
variable {k : Type} [Field k] [NumberField k]

theorem cnt_span (w : HeightOneSpectrum (𝓞 k)) {x : k} (x0 : x ≠ 0) :
    FractionalIdeal.count k w (FractionalIdeal.spanSingleton (𝓞 k)⁰ x) = -WithZero.log (w.valuation k x) := by
  have hi : ∀ r : 𝓞 k, r ≠ 0 → FractionalIdeal.count k w (FractionalIdeal.spanSingleton (𝓞 k)⁰ (r : k)) =
      -WithZero.log (w.valuation k (r : k)) := fun r r0 => by
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe k w (by simpa using r0),
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg w r0, WithZero.log_exp, neg_neg]
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) x
  have s0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have r0 : r ≠ 0 := fun h => x0 (by simp [h])
  have h := FractionalIdeal.count_mul k w (I := FractionalIdeal.spanSingleton (𝓞 k)⁰ ((r : k) / s))
    (I' := FractionalIdeal.spanSingleton (𝓞 k)⁰ (s : k)) (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact x0)
    (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; simpa using s0)
  rw [FractionalIdeal.spanSingleton_mul_spanSingleton, div_mul_cancel₀ _ (by simpa using s0), hi r r0, hi s s0] at h
  show FractionalIdeal.count k w (FractionalIdeal.spanSingleton _ ((r : k) / (s : k))) = -WithZero.log (w.valuation k ((r : k) / (s : k)))
  rw [map_div₀, WithZero.log_div (by simpa using r0) (by simpa using s0)]
  omega

theorem cg_rep : ∃ M : ℕ, 0 < M ∧ ∀ J : (FractionalIdeal (𝓞 k)⁰ k), J ≠ 0 → ∃ α : k, α ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 k),
    FractionalIdeal.count k w J - FractionalIdeal.count k w (FractionalIdeal.spanSingleton (𝓞 k)⁰ (M : k)) ≤
      FractionalIdeal.count k w (FractionalIdeal.spanSingleton (𝓞 k)⁰ α) ∧
    FractionalIdeal.count k w (FractionalIdeal.spanSingleton (𝓞 k)⁰ α) ≤ FractionalIdeal.count k w J := by
  have hrep : ∀ c : ClassGroup (𝓞 k), ∃ R : (Ideal (𝓞 k))⁰, ClassGroup.mk0 R = c := fun c => ClassGroup.mk0_surjective c
  choose R hR using hrep
  let M : ℕ := ∏ c : ClassGroup (𝓞 k), Ideal.absNorm (R c : Ideal (𝓞 k))
  have hRne : ∀ c, (R c : Ideal (𝓞 k)) ≠ ⊥ := fun c => by
    have := (R c).2
    exact fun h => by rw [h] at this; exact zero_notMem_nonZeroDivisors this
  have hM0 : ∀ c, 0 < Ideal.absNorm (R c : Ideal (𝓞 k)) := fun c =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hRne c)
  have hMpos : 0 < M := Finset.prod_pos fun c _ => hM0 c
  have hMmem : ∀ c, (M : 𝓞 k) ∈ (R c : Ideal (𝓞 k)) := by
    intro c
    have hd : Ideal.absNorm (R c : Ideal (𝓞 k)) ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    obtain ⟨e, he⟩ := hd
    rw [show (M : 𝓞 k) = (Ideal.absNorm (R c : Ideal (𝓞 k)) : 𝓞 k) * (e : 𝓞 k) by rw [he]; push_cast; ring]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  refine ⟨M, hMpos, fun J hJ => ?_⟩
  obtain ⟨a, aI, ha0, hJa⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ∈ (Ideal (𝓞 k))⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl
    apply hJ; rw [hJa]; simp
  set c := ClassGroup.mk0 ⟨aI, haI⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := (ClassGroup.mk0_eq_mk0_iff (I := ⟨aI, haI⟩) (J := R c)).1 (hR c).symm
  have hx' : ((x : 𝓞 k) : k) ≠ 0 := by simpa using hx
  have hy' : ((y : 𝓞 k) : k) ≠ 0 := by simpa using hy
  have ha' : ((a : 𝓞 k) : k) ≠ 0 := by simpa using ha0
  have h2 := congrArg (fun I : Ideal (𝓞 k) => (I : (FractionalIdeal (𝓞 k)⁰ k))) hxy
  simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at h2
  set α : k := ((a : 𝓞 k) : k)⁻¹ * ((y : 𝓞 k) : k) / ((x : 𝓞 k) : k) with hα
  have e1 : J = FractionalIdeal.spanSingleton (𝓞 k)⁰ α * ((R c : Ideal (𝓞 k)) : (FractionalIdeal (𝓞 k)⁰ k)) := by
    rw [hJa]
    calc FractionalIdeal.spanSingleton (𝓞 k)⁰ (algebraMap (𝓞 k) k a)⁻¹ * (aI : (FractionalIdeal (𝓞 k)⁰ k))
        = FractionalIdeal.spanSingleton (𝓞 k)⁰ (((a : 𝓞 k) : k)⁻¹ * ((x : 𝓞 k) : k)⁻¹) *
            (FractionalIdeal.spanSingleton (𝓞 k)⁰ (algebraMap (𝓞 k) k x) * (aI : (FractionalIdeal (𝓞 k)⁰ k))) := by
          rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
          congr 2
          show ((a : 𝓞 k) : k)⁻¹ = ((a : 𝓞 k) : k)⁻¹ * ((x : 𝓞 k) : k)⁻¹ * ((x : 𝓞 k) : k)
          field_simp
      _ = _ := by
          rw [h2, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
          congr 2
          show ((a : 𝓞 k) : k)⁻¹ * ((x : 𝓞 k) : k)⁻¹ * ((y : 𝓞 k) : k) = α
          rw [hα]; field_simp
  have hα0 : α ≠ 0 := by rw [hα]; exact div_ne_zero (mul_ne_zero (inv_ne_zero ha') hy') hx'
  have hsp : FractionalIdeal.spanSingleton (𝓞 k)⁰ α ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hα0
  have hRc : ((R c : Ideal (𝓞 k)) : (FractionalIdeal (𝓞 k)⁰ k)) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 (hRne c)
  refine ⟨α, hα0, fun w => ?_⟩
  have hc := FractionalIdeal.count_mul k w hsp hRc
  rw [← e1] at hc
  have h0 := FractionalIdeal.count_coe_nonneg k w (R c : Ideal (𝓞 k))
  have hM : FractionalIdeal.count k w ((R c : Ideal (𝓞 k)) : (FractionalIdeal (𝓞 k)⁰ k)) ≤
      FractionalIdeal.count k w (FractionalIdeal.spanSingleton (𝓞 k)⁰ (M : k)) := by
    refine FractionalIdeal.count_mono k w ?_ ?_
    · rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact_mod_cast hMpos.ne'
    · rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_coeIdeal]
      exact ⟨(M : 𝓞 k), hMmem c, by simp⟩
  constructor <;> omega
end arith

section core
open ArtinGalois.SliceCentralCharacter DworkFamily.St

theorem v_eq_of_norm {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {x y : v.adicCompletion k}
    (h : ‖x‖ = ‖y‖) : Valued.v x = Valued.v y :=
  le_antisymm ((Valued.toNormedField.norm_le_iff).1 h.le) ((Valued.toNormedField.norm_le_iff).1 h.ge)

theorem le_one_iff_log {y : WithZero (Multiplicative ℤ)} (hy : y ≠ 0) : y ≤ 1 ↔ WithZero.log y ≤ 0 := by
  rw [WithZero.log_le_iff_le_exp hy, WithZero.exp_zero]

variable {k : Fld} [NumberField k] [IsCMField k]

theorem valuation_complexConj (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (b : k) (w : RamanujanSelberg.Pl k) :
    w.valuation k (IsCMField.complexConj k b) = (ArtinGalois.PW.conjOf w).valuation k b := by
  have h := (hcs k g.c g.hc).2 (algebraMap k (RamanujanSelberg.Ad k) b) w
  rw [g.hc.2 b] at h
  have h2 := ArtinGaloisProofs.CentralCharacterTotallyReal.val_eq (ArtinGaloisProofs.g1true.absNorm_conjOf w) _ _ h
  rw [show (algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k b)).2 w = ((IsCMField.complexConj k b : k) : w.adicCompletion k) from rfl,
    show (algebraMap k (RamanujanSelberg.Ad k) b).2 (ArtinGalois.PW.conjOf w) = ((b : k) : (ArtinGalois.PW.conjOf w).adicCompletion k) from rfl] at h2
  rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h2

theorem valuation_mul_conj_eq_one (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) (w : RamanujanSelberg.Pl k) :
    Valued.v (z.val.2 w) * Valued.v (z.val.2 (ArtinGalois.PW.conjOf w)) = 1 := by
  have h1 := congrArg (fun a : RamanujanSelberg.Ad k => a.2 w) hz
  change z.val.2 w * (g.c z.val).2 w = 1 at h1
  have h := (hcs k g.c g.hc).2 z.val w
  have h2 := ArtinGaloisProofs.CentralCharacterTotallyReal.val_eq (ArtinGaloisProofs.g1true.absNorm_conjOf w) _ _ h
  rw [← h2, ← map_mul, h1, map_one]

theorem z_ne (z : (RamanujanSelberg.Ad k)ˣ) (w : RamanujanSelberg.Pl k) : z.val.2 w ≠ 0 := by
  have h1 := congrArg (fun a : RamanujanSelberg.Ad k => a.2 w) z.mul_inv
  change z.val.2 w * (z⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w = 1 at h1
  exact left_ne_zero_of_mul_eq_one h1

theorem z_cof (z : (RamanujanSelberg.Ad k)ˣ) : ∀ᶠ w in Filter.cofinite, Valued.v (z.val.2 w) = 1 := by
  have h1 : ∀ᶠ w in Filter.cofinite, z.val.2 w ∈ HeightOneSpectrum.adicCompletionIntegers k w := z.val.2.2
  have h2 : ∀ᶠ w in Filter.cofinite, (z⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w ∈ HeightOneSpectrum.adicCompletionIntegers k w :=
    (z⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2.2
  filter_upwards [h1, h2] with w hw1 hw2
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hw1 hw2
  have h3 := congrArg (fun a : RamanujanSelberg.Ad k => a.2 w) z.mul_inv
  change z.val.2 w * (z⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w = 1 at h3
  have h4 : Valued.v (z.val.2 w) * Valued.v ((z⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w) = 1 := by rw [← map_mul, h3, map_one]
  refine le_antisymm hw1 ?_
  by_contra hlt
  push Not at hlt
  have : Valued.v (z.val.2 w) * Valued.v ((z⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w) < 1 :=
    mul_lt_one_of_lt_of_le hlt hw2
  rw [h4] at this
  exact lt_irrefl _ this
end core

section core2
open ArtinGalois.SliceCentralCharacter DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k]

theorem vne {w : RamanujanSelberg.Pl k} {y : k} (hy : y ≠ 0) : w.valuation k y ≠ 0 := (Valuation.ne_zero_iff _).2 hy

theorem core (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) : ∃ M : ℕ, 0 < M ∧ ∀ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 →
    ∃ ζ : k, ζ ≠ 0 ∧ ζ * IsCMField.complexConj k ζ = 1 ∧ ∀ (L : ℕ) (x : k), 0 < L →
      (∀ w : RamanujanSelberg.Pl k, Valued.v ((L : w.adicCompletion k) * (z.val.2 w * (x : w.adicCompletion k))) ≤ 1) →
        ((M * L : ℕ) : k) * ζ * x ∈ (algebraMap (𝓞 k) k).range := by
  obtain ⟨M, hM, hcg⟩ := cg_rep (k := k)
  refine ⟨M, hM, fun z hz => ?_⟩
  let lz : RamanujanSelberg.Pl k → ℤ := fun w => WithZero.log (Valued.v (z.val.2 w))
  let m : RamanujanSelberg.Pl k → ℤ := fun w => min 0 (-lz w)
  have hm_cof : ∀ᶠ w in Filter.cofinite, m w = 0 := (z_cof z).mono fun w hw => by
    show min 0 (-WithZero.log (Valued.v (z.val.2 w))) = 0
    rw [hw]; simp
  let J : (FractionalIdeal (𝓞 k)⁰ k) := ∏ᶠ w : RamanujanSelberg.Pl k, ((w.asIdeal : Ideal (𝓞 k)) : (FractionalIdeal (𝓞 k)⁰ k)) ^ (m w)
  have hJc : ∀ w, FractionalIdeal.count k w J = m w := fun w => FractionalIdeal.count_finprod k w m hm_cof
  have hJ0 : J ≠ 0 := by
    show ∏ᶠ w : RamanujanSelberg.Pl k, ((w.asIdeal : Ideal (𝓞 k)) : (FractionalIdeal (𝓞 k)⁰ k)) ^ (m w) ≠ 0
    have hfin : {w : RamanujanSelberg.Pl k | ¬ m w = 0}.Finite := Filter.eventually_cofinite.1 hm_cof
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · exact Finset.prod_ne_zero_iff.2 fun w _ => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 w.ne_bot)
    · intro w hw
      rw [Finset.mem_coe, hfin.mem_toFinset]
      intro h
      apply hw
      show ((w.asIdeal : Ideal (𝓞 k)) : (FractionalIdeal (𝓞 k)⁰ k)) ^ (m w) = 1
      rw [h, zpow_zero]
  obtain ⟨α, hα0, hα⟩ := hcg J hJ0
  have hc0 : IsCMField.complexConj k α ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsCMField.complexConj k).injective]; exact hα0
  refine ⟨α / IsCMField.complexConj k α, div_ne_zero hα0 hc0, ?_, ?_⟩
  · rw [map_div₀, IsCMField.complexConj_apply_apply]
    field_simp
  · intro L x hL hx
    by_cases x0 : x = 0
    · rw [x0, mul_zero]; exact zero_mem _
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    have hM0 : ((M : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have hL0 : ((L : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    have hA := hα w
    have hB := hα (ArtinGalois.PW.conjOf w)
    rw [hJc, cnt_span w hα0, cnt_span w hM0] at hA
    rw [hJc, cnt_span _ hα0, cnt_span _ hM0] at hB
    have hC : lz w + lz (ArtinGalois.PW.conjOf w) = 0 := by
      have h := valuation_mul_conj_eq_one hcs g z hz w
      have := congrArg WithZero.log h
      rw [WithZero.log_mul (map_ne_zero _ |>.2 (z_ne z w)) (map_ne_zero _ |>.2 (z_ne z _)), WithZero.log_one] at this
      exact this
    have hD := valuation_complexConj hcs g α w
    have hE := hx w
    have e1 : ((L : ℕ) : w.adicCompletion k) = (((L : ℕ) : k) : w.adicCompletion k) := by
      rw [← map_natCast (algebraMap k (w.adicCompletion k))]; rfl
    rw [e1, map_mul, map_mul, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hE
    have hz0 : Valued.v (z.val.2 w) ≠ 0 := (map_ne_zero _).2 (z_ne z w)
    rw [le_one_iff_log (mul_ne_zero (vne hL0) (mul_ne_zero hz0 (vne x0))), WithZero.log_mul (vne hL0) (mul_ne_zero hz0 (vne x0)),
      WithZero.log_mul hz0 (vne x0)] at hE
    rw [Nat.cast_mul, map_mul, map_mul, map_mul, map_div₀, hD]
    have hV' : (ArtinGalois.PW.conjOf w).valuation k α ≠ 0 := vne hα0
    rw [le_one_iff_log (mul_ne_zero (mul_ne_zero (mul_ne_zero (vne hM0) (vne hL0)) (div_ne_zero (vne hα0) hV')) (vne x0)),
      WithZero.log_mul (mul_ne_zero (mul_ne_zero (vne hM0) (vne hL0)) (div_ne_zero (vne hα0) hV')) (vne x0),
      WithZero.log_mul (mul_ne_zero (vne hM0) (vne hL0)) (div_ne_zero (vne hα0) hV'),
      WithZero.log_mul (vne hM0) (vne hL0), WithZero.log_div (vne hα0) hV']
    have hmw : m w = min 0 (-lz w) := rfl
    have hmw' : m (ArtinGalois.PW.conjOf w) = min 0 (-lz (ArtinGalois.PW.conjOf w)) := rfl
    have hlz : lz w = WithZero.log (Valued.v (z.val.2 w)) := rfl
    omega
end core2

end ArtinGaloisProofs.ThetaRegularity
