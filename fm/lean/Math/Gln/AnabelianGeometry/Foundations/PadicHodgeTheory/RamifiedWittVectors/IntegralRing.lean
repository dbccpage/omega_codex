import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.IntegersFiniteFree
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.IntegersInclusion
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.RootOfUnityGenerator
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.ResidueDecomposition
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.TensorConstruction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.WittVectorsStrict
noncomputable section
open Classical
namespace PadicSections.G.RamifiedWittIntegralRing
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions PadicSections.G.LocalIntegersPadicAlgebra PadicSections.G.WittVectorPadicAlgebra PadicSections.G.LocalIntegersBasic

set_option maxHeartbeats 4000000 in
theorem int_of : PadicSections.G.LocalFieldIntegersDefinitions.Int := by
  intro l _ B _ _ O sh θ₀ k ϖ q hT hU
  have := PadicSections.G.TiltIntegersPerfect.valuationSubring_charP₂ (l := l) O
  have := PadicSections.G.TiltIntegersPerfect.valuationSubring_perfectRing O sh hT.mem hT.perf
  obtain ⟨f, hf, hqf⟩ := hU.2.2.1
  have hq2 : 2 ≤ q := by
    rw [hqf]
    calc 2 ≤ l := (Fact.out : l.Prime).two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ f := Nat.pow_le_pow_right (Fact.out : l.Prime).pos hf
  obtain ⟨ζc, hζk, hζq, hζn, hgen⟩ := PadicSections.G.RootOfUnityGenerator.gen k q hq2
  have hζ0 : ζc ≠ 0 := by rintro rfl; rw [norm_zero] at hζn; exact zero_ne_one hζn
  have hqs : ∀ {R : Type} [Monoid R] (x : R), x ^ q = x ^ (q - 1) * x := by
    intro R _ x; rw [← pow_succ]; congr 1; omega
  have hζ1 : ζc ^ (q - 1) = 1 := by
    have : ζc ^ (q - 1) * ζc = 1 * ζc := by rw [← hqs, hζq, one_mul]
    exact mul_right_cancel₀ hζ0 this
  obtain ⟨zb, hzbq, hzbs⟩ := PadicSections.G.TiltFrobeniusLifting.exists_pow_eq_self_and_sharp_eq hT f hf ζc (by rw [← hqf]; exact hζq) hζn
  have hzb0 : zb ≠ 0 := by
    rintro rfl
    have : sh ((0 : O) : B) = 0 := by simp
    rw [this] at hzbs; exact hζ0 hzbs.symm
  have hzb1 : zb ^ (q - 1) = 1 := by
    have : zb ^ (q - 1) * zb = 1 * zb := by rw [← hqs, hqf, hzbq, one_mul]
    exact mul_right_cancel₀ hzb0 this
  let ζ : LocalFieldIntegerSubring k := mkInteger ζc hζk hζn.le
  have hζv : ((ζ : k.1) : ℂ_[l]) = ζc := rfl
  have hζM : ζ ^ (q - 1) = 1 := integers_ext (by rw [cpow, hζv, hζ1]; rfl)
  obtain ⟨nu, hnu⟩ := PadicSections.G.PadicUnitPowSubOne.exists_inverse_pow_sub_one (l := l) f hf
  rw [← hqf] at hnu
  have hq' : ∀ a ∈ k.1, ‖a‖ ≤ 1 → ‖a ^ (l ^ f) - a‖ < 1 := by
    intro a ha h; rw [← hqf]; exact (hU.2.2.2 a ha).2 h
  let ρ := PadicSections.G.ResidueMapToTilt.rho hT f hf hq'
  letI := integersPadicIntAlgebra k
  letI := wAlg (l := l) O
  letI := oAlg (l := l) O
  letI := cAlg (l := l)
  obtain ⟨hPicZeroTorsionFree, hFin⟩ := PadicSections.G.LocalIntegersFiniteFree.integers_free_finite_padicInt l k
  let θ0 := θA θ₀ hT.th.2
  let ι := ιA k
  let pr0 := wittConstantCoeffAlgHom (l := l) O
  let ρ' := ρA k ρ
  let te0 : O →* WittVector l O := WittVector.teichmuller l
  have hθ0 : ∀ x, θ0 x = θ₀ x := fun x => rfl
  have hpr0 : ∀ x, pr0 x = WittVector.constantCoeff x := fun x => rfl
  have hρ' : ∀ c, ρ' c = ρ c := fun c => rfl
  have hstr : ∀ b, pr0 (te0 b) = b := fun b => WittVector.teichmuller_coeff_zero l b
  have hιζ : ι ζ = θ0 (te0 zb) := by
    rw [ιA_apply, hζv, hθ0, hT.th.1, hzbs]
  have hρζ : ρ' ζ = pr0 (te0 zb) := by
    rw [hstr, hρ']
    exact PadicSections.G.ResidueMapToTilt.rho_eq hT f hf hq' ζ zb ⟨hzbq, by rw [hzbs, hζv, sub_self, norm_zero]; exact one_pos⟩
  let w : LocalFieldIntegerSubring k := ⟨ϖ, hU.2.1.le⟩
  obtain ⟨e, he, uu, vv, huv, hπ⟩ := lunit ϖ q hU
  have hρπ : ρ' w = 0 := by
    rw [hρ']
    refine PadicSections.G.ResidueMapToTilt.rho_eq hT f hf hq' w 0 ⟨zero_pow (by have := (Fact.out : l.Prime).pos; positivity), ?_⟩
    have : sh ((0 : O) : B) = 0 := by simp
    rw [this, zero_sub, norm_neg]; exact hU.2.1
  have hdec := PadicSections.G.ResidueDecomposition.exists_eq_pow_add_uniformizer_mul ϖ q hU ζ (fun z hz hzq hz0 => by rw [hζv]; exact hgen z hz hzq hz0)
  have hlft0 : ∀ g : O →+* O, ∃ G : WittVector l O →ₐ[ℤ_[l]] WittVector l O,
      (∀ a, pr0 (G a) = g (pr0 a)) ∧ ∀ b, G (te0 b) = te0 (g b) := by
    intro g
    refine ⟨mapA O g, fun a => ?_, fun b => ?_⟩
    · show (WittVector.map g a).coeff 0 = g (a.coeff 0)
      rw [WittVector.map_coeff]
    · exact WittVector.map_teichmuller (p := l) g b
  obtain ⟨A, iA, a0, pr, te, θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    PadicSections.G.RamifiedWittTensorConstruction.exists_ramifiedWitt_tensor_ring l te0 ζ zb (q - 1) nu hzb1 hζM (by omega) hnu θ0 ι hιζ pr0 ρ' hρζ hstr hT.th.2
      (fun c => c.2) PadicSections.G.WittVectorAdicCompleteness.wittVector_constantCoeff_eq_zero_iff PadicSections.G.WittVectorAdicCompleteness.witt_eq_zero_of_p_mul_eq_zero PadicSections.G.WittVectorAdicCompleteness.wittVector_eq_zero_of_forall_pow_dvd PadicSections.G.WittVectorAdicCompleteness.witt_exists_adic_sum hlft0
      w uu vv e he hπ huv hρπ hdec
  refine ⟨A, iA, a0, pr, te, θ, w, rfl, ⟨h1, fun b => ⟨(h2 b).1, (h2 b).2.trans (hT.th.1 b)⟩, h3, h4, h5, h6, h7, h8⟩⟩
end PadicSections.G.RamifiedWittIntegralRing
