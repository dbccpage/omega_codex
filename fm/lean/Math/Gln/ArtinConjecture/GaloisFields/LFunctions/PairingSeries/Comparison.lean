import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.bridgeJ
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

section
variable {F : Type} [Field F] [NumberField F]

lemma one_le_q (v : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  simp only [RamanujanSelberg.q]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)

lemma bd_mono {ϑ ϑ' : ℝ} (hle : ϑ' ≤ ϑ) {a : ArtinGalois.Pair.Dat F} (h : ArtinGalois.Pair.Bd ϑ a) : ArtinGalois.Pair.Bd ϑ' a := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun v m hm => (hC v m hm).trans ?_⟩
  have hq := one_le_q v
  apply mul_le_mul (le_max_left _ _) _ (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)
  exact Real.rpow_le_rpow_of_exponent_le hq (by
    apply mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

def tw (b : ArtinGalois.Pair.Dat F) (t : ℝ) : ArtinGalois.Pair.Dat F :=
  fun v m => b v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I) * m)

lemma norm_tw (b : ArtinGalois.Pair.Dat F) (t : ℝ) (v : RamanujanSelberg.Pl F) (m : ℕ) : ‖tw b t v m‖ = ‖b v m‖ := by
  have hq : (0 : ℝ) < RamanujanSelberg.q v := by linarith [one_le_q v]
  simp [tw, Complex.norm_cpow_eq_rpow_re_of_pos hq]

lemma bd_tw {ϑ : ℝ} {b : ArtinGalois.Pair.Dat F} (h : ArtinGalois.Pair.Bd ϑ b) (t : ℝ) : ArtinGalois.Pair.Bd ϑ (tw b t) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun v m hm => by rw [norm_tw]; exact hC v m hm⟩

lemma conv_tw {b : ArtinGalois.Pair.Dat F} (h : ArtinGalois.Pair.Conv b) (t : ℝ) : ArtinGalois.Pair.Conv (tw b t) := by
  intro x hx
  convert h x hx using 1
  funext p
  simp [ArtinGalois.Pair.term, norm_tw]

lemma ae_refl (a : ArtinGalois.Pair.Dat F) : ArtinGalois.Pair.EqAtAlmostAllPlaces a a := Eventually.of_forall fun _ _ _ => rfl

lemma ae_symm {a b : ArtinGalois.Pair.Dat F} (h : ArtinGalois.Pair.EqAtAlmostAllPlaces a b) : ArtinGalois.Pair.EqAtAlmostAllPlaces b a :=
  h.mono fun _ hv m hm => (hv m hm).symm

end

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

lemma ae_phi (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) : ArtinGalois.Pair.EqAtAlmostAllPlaces (inducedTwistDatum T) T.φd := by
  filter_upwards [T.Sig.finite_toSet.compl_mem_cofinite] with v hv m hm
  simp only [Set.mem_compl_iff, Finset.mem_coe] at hv
  simp [inducedTwistDatum, hv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma ae_root (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) : ArtinGalois.Pair.EqAtAlmostAllPlaces (rootD f) (ArtinGalois.Pair.cuspFormDatum f) := by
  filter_upwards [hf] with v hv m hm
  simp [rootD, ArtinGalois.Pair.cuspFormDatum, ArtinGalois.Pair.ps, ArtinGalois.Pair.sat, roots, dif_pos hv]

end ArtinGaloisProofs.bridgeJ

namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGaloisProofs.bridgeJ

theorem bridge102J_holds : ArtinGalois.PW.Bridge102J := by
  unfold ArtinGalois.PW.Bridge102J ArtinGalois.PW.Bridge102
  intro hT hS' hA hN k k' L K _ _ _ _ hS T hb hC
  obtain ⟨hA1, hA2⟩ := hA k k' L K hS T hb
  obtain ⟨⟨ϑ₀, hϑ₀, hBp, hBd⟩, hcp, hroot, hform, hnorm⟩ := hN k k' L K hS T hb
  obtain ⟨⟨G₀, hG₀⟩, hex, hpos⟩ := hC
  have hG₀' := (hA1 G₀).1 hG₀
  have hpp := hT k (inducedTwistDatum T) (inducedTwistDatum T) T.φd T.φd ϑ₀ hϑ₀ hBp hBp hBd hBd hcp hcp (ae_phi T) (ae_phi T)
  show (∃ G, ArtinGalois.Pair.Cont T.φd T.φd G) ∧
    (∀ π : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph π.φ → ∃ G, ArtinGalois.Pair.Cont T.φd (ArtinGalois.Pair.cuspFormDatum π) G) ∧
    ((∀ (π : RamanujanSelberg.Form k) G (t : ℝ), ArtinGalois.Aut.Sph π.φ → ArtinGalois.Pair.Cont T.φd (ArtinGalois.Pair.cuspFormDatum π) G →
      0 ≤ meromorphicOrderAt G (t * I)) →
    ∀ G, ArtinGalois.Pair.Cont T.φd T.φd G → 0 ≤ meromorphicOrderAt G 0)
  refine ⟨hpp.1 ⟨G₀, hG₀'⟩, ?_, ?_⟩
  · intro f hf
    obtain ⟨π, t, hπ⟩ := hnorm f hf
    obtain ⟨ϑ₁, hϑ₁, hBr, -, hcr⟩ := hroot π
    obtain ⟨ϑ₂, hϑ₂, hBf, -⟩ := hform f hf
    obtain ⟨G, hG⟩ := hex π
    have hG' := (hS' k (inducedTwistDatum T) (rootD π.out.1) t G).1 ((hA2 π G).1 hG)
    exact (hT k (inducedTwistDatum T) (tw (rootD π.out.1) t) T.φd (ArtinGalois.Pair.cuspFormDatum f) (min ϑ₀ (min ϑ₁ ϑ₂))
      (lt_min hϑ₀ (lt_min hϑ₁ hϑ₂)) (bd_mono (min_le_left _ _) hBp)
      (bd_tw (bd_mono ((min_le_right _ _).trans (min_le_left _ _)) hBr) t)
      (bd_mono (min_le_left _ _) hBd)
      (bd_mono ((min_le_right _ _).trans (min_le_right _ _)) hBf)
      hcp (conv_tw hcr t) (ae_phi T) (ae_symm hπ)).1 ⟨_, hG'⟩
  · intro hyp G hG
    have key := hpp.2 G₀ G hG₀' hG 0
    simp only [Complex.ofReal_zero, zero_mul] at key
    rw [← key]
    refine hpos (fun π G₁ t h₁ => ?_) G₀ hG₀
    obtain ⟨ϑ₁, hϑ₁, hBr, hBf, hcr⟩ := hroot π
    have hf : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
    have h₁' := (hA2 π G₁).1 h₁
    have hh := hT k (inducedTwistDatum T) (rootD π.out.1) T.φd (ArtinGalois.Pair.cuspFormDatum π.out.1) (min ϑ₀ ϑ₁) (lt_min hϑ₀ hϑ₁)
      (bd_mono (min_le_left _ _) hBp) (bd_mono (min_le_right _ _) hBr) (bd_mono (min_le_left _ _) hBd)
      (bd_mono (min_le_right _ _) hBf) hcp hcr (ae_phi T) (ae_root _ hf)
    obtain ⟨G₂, h₂⟩ := hh.1 ⟨G₁, h₁'⟩
    rw [hh.2 G₁ G₂ h₁' h₂ t]
    exact hyp _ G₂ t hf h₂

end ArtinGalois.PW
