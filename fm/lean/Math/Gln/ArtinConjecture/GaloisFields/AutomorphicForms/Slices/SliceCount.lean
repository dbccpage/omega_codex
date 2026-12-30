import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.IdealCount
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem one_le_Q {k : Fld} [NumberField k] [IsCMField k] (s : ValuationSlice k) (hs : ∀ v, 0 ≤ s v) : 1 ≤ s.Q := by
  rw [Q_eq]
  simpa using Finset.prod_le_prod₀ (s := s.support) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun v _ => one_le_zpow₀ (q_one_lt v.1).le (hs v))

theorem slCnt : ArtinGalois.AutomorphicHeckeAnalysis.SlCnt := by
  intro k _ _ g n j hk
  obtain ⟨Ck, hCk, hcount⟩ := ideal_count (k := k)
  refine ⟨((2 * n * Module.finrank ℚ k + 1 : ℕ) : ℝ), 0, fun M₀ _ => ⟨0, fun κ _ l Φa ha M h1 h2 =>
    ⟨Ck, fun Φf B Lv y hB hdep hsz r hr x hx => ?_⟩⟩⟩
  obtain ⟨hinv, hC2⟩ := conjStd k g.c g.hc
  obtain ⟨h1r, hrn⟩ := Finset.mem_Icc.mp hr
  have hL := hsz.pos
  set U : Set (ValuationSlice k) := {t : ValuationSlice k | (∀ v, RamanujanSelberg.q v.1 ^ (-t v) * lam r Lv v ≤ 1) ∧ t.Q ≤ x} with hU
  have hSU : {t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x} ⊆ U := by
    rintro t ⟨ht, hQ⟩
    obtain ⟨a, b, hsl, hΦ⟩ := slice_point g Φa Φf M t ht
    obtain ⟨z, hz, hb⟩ := loc_bound g hinv hC2 hr a b Φf B Lv y hsz hΦ
    refine ⟨fun v => ?_, hQ⟩
    have := place_bound g a Lv z hz hb v
    rw [hsl v] at this
    exact this
  set e : ValuationSlice k := eS (k := k) r hL h1r with he
  have hnn : ∀ t ∈ U, ∀ v, 0 ≤ (t + e) v := fun t ht v => by
    rw [Finsupp.add_apply]; exact lower r hL h1r t ht.1 v
  have hinj : Set.InjOn (fun t => SliceIdeal (t + e)) U := fun t ht t' ht' h =>
    add_right_cancel (Id_inj (hnn t ht) (hnn t' ht') h)
  have hQe := Q_eS_le_level_pow (k := k) r hL h1r
  have he0 : ∀ v, 0 ≤ e v := fun v => by rw [he, sliceExponent_apply]; positivity
  have hQe1 : 1 ≤ e.Q := one_le_Q e he0
  have himg : (fun t => SliceIdeal (t + e)) '' U ⊆ {I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ x * e.Q} := by
    rintro _ ⟨t, ht, rfl⟩
    show (Ideal.absNorm (SliceIdeal (t + e)) : ℝ) ≤ x * e.Q
    rw [absNorm_Id _ (hnn t ht), Q_add]
    exact mul_le_mul_of_nonneg_right ht.2 (by linarith)
  have hY : 1 ≤ x * e.Q := by nlinarith
  obtain ⟨hfin, hcard⟩ := hcount (x * e.Q) hY
  have hUfin : U.Finite := Set.Finite.of_finite_image (hfin.subset himg) hinj
  refine ⟨hUfin.subset hSU, ?_⟩
  have hLv : (1 : ℝ) ≤ Lv := by exact_mod_cast hL
  have hm : x * (Lv : ℝ) ^ (2 * r * Module.finrank ℚ k) ≤ ((Lv : ℝ) * x) ^ (2 * n * Module.finrank ℚ k + 1) := by
    rw [mul_pow, mul_comm x]
    apply mul_le_mul
    · exact pow_le_pow_right₀ hLv (by nlinarith)
    · exact le_self_pow₀ hx (by omega)
    · linarith
    · positivity
  calc (({t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.ncard : ℕ) : ℝ) ≤ (U.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hSU hUfin)
    _ = (((fun t => SliceIdeal (t + e)) '' U).ncard : ℝ) := by rw [hinj.ncard_image]
    _ ≤ ({I : Ideal (𝓞 k) | (Ideal.absNorm I : ℝ) ≤ x * e.Q}.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard himg hfin)
    _ ≤ Ck * (x * e.Q) := hcard
    _ ≤ Ck * (x * (Lv : ℝ) ^ (2 * r * Module.finrank ℚ k)) := by gcongr
    _ ≤ Ck * ((Lv : ℝ) * x) ^ (((2 * n * Module.finrank ℚ k + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; gcongr

theorem sliceN_of' (hB : ArtinGalois.AutomorphicHeckeAnalysis.SlLoc) (hD : ArtinGalois.AutomorphicHeckeAnalysis.SlSum) : ArtinGalois.SliceCentralCharacter.SliceN :=
  assemble (slMin_of conjStd) hB slCnt hD

end ArtinGaloisProofs.SliceMinorEstimates
