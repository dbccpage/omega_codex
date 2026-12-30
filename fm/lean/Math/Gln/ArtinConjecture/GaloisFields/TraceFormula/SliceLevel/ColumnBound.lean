import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.Reduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.DenominatorSize
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW ArtinGalois.FieldTowers

theorem KL_one {k : Fld} [NumberField k] [IsCMField k] {L₀ : ℕ} (hL : 0 < L₀) (R : ℕ) : 1 ≤ DivisorPlacesNormProduct (k := k) L₀ R hL := by
  unfold DivisorPlacesNormProduct
  calc (1 : ℝ) = ∏ _v ∈ (divSet_finite (k := k) hL).toFinset, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ =>
        one_le_inv₀ (pow_pos (l_pos hL v.1) _) |>.2 (pow_le_one₀ (l_pos hL v.1).le (l_le_one _ _))

theorem vOf_self {k : Fld} [NumberField k] [IsCMField k] (v : (places k).V) : vOf v.1 = v :=
  (vOf_eq_iff v.1 v).2 (Or.inl rfl)

end ArtinGaloisProofs.SliceLevelBound

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGaloisProofs.SliceLevelBound

theorem sliceColumnBound_holds : SliceColumnBound := by
  intro k _ _ k' L K _ _ hS T gc hB g R
  refine ⟨((2 * R ^ 2 : ℕ) : ℝ), ((2 : ℕ) : ℝ), fun n O hRn => ⟨0, fun κ _ Tw hTw S hW => ?_⟩⟩
  obtain ⟨L₀, hL₀, hsup⟩ := hW.1
  have hcj := ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc
  have hcc : ∀ x, g.c (g.c x) = x := hcj.1
  have hcs : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖ := hcj.2
  refine ⟨(L₀ : ℝ) ^ (2 * R) * DivisorPlacesNormProduct (k := k) L₀ R hL₀, fun i r hr t => ?_⟩
  obtain ⟨h1, hrR⟩ := Finset.mem_Icc.1 hr
  have hr2 : 2 * r ≤ 2 * n + 1 := by omega
  have hT1 : 1 ≤ Tw.T i.1 := tOne Tw i.1
  have hT0 : 0 < Tw.T i.1 := lt_of_lt_of_le one_pos hT1
  have hM1 : 1 ≤ max 1 (t.Q * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) := le_max_left _ _
  have hK1 : 1 ≤ (L₀ : ℝ) ^ (2 * R) * DivisorPlacesNormProduct (k := k) L₀ R hL₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hL₀)) (KL_one hL₀ R)
  have hrw : ∀ (X : ℝ), (L₀ : ℝ) ^ (2 * R) * DivisorPlacesNormProduct (k := k) L₀ R hL₀ * Tw.T i.1 ^ ((2 * R ^ 2 : ℕ) : ℝ) *
      max 1 (t.Q * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ ((2 : ℕ) : ℝ) =
      (L₀ : ℝ) ^ (2 * R) * DivisorPlacesNormProduct (k := k) L₀ R hL₀ * Tw.T i.1 ^ (2 * R ^ 2) *
      max 1 (t.Q * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ 2 := by
    intro _; rw [Real.rpow_natCast, Real.rpow_natCast]
  by_cases hex : ∃ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
      (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) ∧
      S.Φ i 0 (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k _))) (emb _ r a * uB g _ r b)) ≠ 0
  · have pf : ∀ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
        (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) →
        S.Φ i 0 (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k _))) (emb _ r a * uB g _ r b)) ≠ 0 →
        (∀ (m : Fin r) (u : RamanujanSelberg.Pl k), ‖((L₀ ^ (2 * r) : ℕ) : u.adicCompletion k) * (b.2 (zq hr2 h1 m)).2 u‖ ≤
          RamanujanSelberg.q u ^ SliceDeterminantExponent Tw.Sd i.1 n r t (vOf u)) ∧
        (∀ u : RamanujanSelberg.Pl k, ‖(L₀ : u.adicCompletion k)‖ ^ (2 * r) ≤ RamanujanSelberg.q u ^ SliceDeterminantExponent Tw.Sd i.1 n r t (vOf u)) := by
      intro a b hsl hne
      set s := g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k (RamanujanSelberg.Ad k)))) (emb (2 * n + 1) r a * uB g (2 * n + 1) r b)
      have hInS : g.InAdelicSymmetricSpace s := act_mem_symmetricSpace_of_involutive hcc (blockSwapMatrix_mem_symmetricSpace hr2) _
      have hf : S.Φf i 0 s ≠ 0 := by
        intro h0; apply hne; unfold Sys.Φ; simp only [Pi.mul_apply]; rw [h0, mul_zero]
      obtain ⟨z, hz, hbd⟩ := hsup i s hInS hf
      exact point_facts hcs Tw.Sd i.1 n r hr2 h1 L₀ hL₀ t a b hsl z.val hz hbd
    obtain ⟨a₀, b₀, hsl₀, hne₀⟩ := hex
    have hF2 : ∀ v : (places k).V, ‖(L₀ : v.1.adicCompletion k)‖ ^ (2 * r) ≤ RamanujanSelberg.q v.1 ^ SliceDeterminantExponent Tw.Sd i.1 n r t v := by
      intro v; have := (pf a₀ b₀ hsl₀ hne₀).2 v.1; rwa [vOf_self] at this
    refine ⟨Lzf Tw.Sd i.1 n r L₀ t, ?_, ?_, ?_⟩
    · unfold Lzf
      exact Nat.mul_pos (pow_pos hL₀ _) (Finset.prod_pos fun v _ =>
        pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v.1)) _)
    · rw [hrw 0]
      have := denominator_le Tw.Sd i.1 n r L₀ R hr2 hrR hL₀ t hF2
      exact this
    · intro a b hsl hne q hq1 hq2 v
      set m : Fin r := ⟨q.1.1.val, hq1⟩ with hm
      have hqe : q = zq hr2 h1 m := Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hq2))
      have hb : b.2 q = b.2 (zq hr2 h1 m) := congrArg b.2 hqe
      rw [hb]
      have := norm_denominator_mul_le_one Tw.Sd i.1 n r L₀ hr2 t v ((b.2 (zq hr2 h1 m)).2 v) ((pf a b hsl hne).1 m v)
      exact Valued.toNormedField.norm_le_one_iff.1 this
  · refine ⟨1, one_pos, ?_, fun a b hsl hne => absurd ⟨a, b, hsl, hne⟩ hex⟩
    rw [hrw 0]
    push_cast
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hK1 (one_le_pow₀ hT1) zero_le_one (le_trans zero_le_one hK1))
          (one_le_pow₀ hM1) zero_le_one (mul_nonneg (le_trans zero_le_one hK1) (pow_nonneg hT0.le _))

end ArtinGalois.AutomorphicHeckeAnalysis
