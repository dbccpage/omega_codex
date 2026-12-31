import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart04
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4J
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

theorem le_pow_mono {K x C C' : ℝ} {a : ℝ} (hx : 1 ≤ x) (hC : C ≤ C') (h : a ≤ K * x ^ C) :
    a ≤ max K 0 * x ^ C' :=
  h.trans ((mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg (zero_le_one.trans hx) C)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hC) (le_max_right K 0)))

theorem one_le_three {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 ≤ r) : 1 ≤ p * q * (1 + r) := by
  have h1 : 1 ≤ p * q := one_le_mul_of_one_le_of_one_le hp hq
  exact one_le_mul_of_one_le_of_one_le h1 (by linarith)

theorem join (h2 : FirstEstimateOfUniformBridge) (h3 : SecondEstimateOfBridge) (hd : MajorantBound) (hq : UniformLocalLanglandsBridge) : RankinSelbergGrowthBounds := by
  intro p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K _ _ _ _ hS T hB
  have hq1 : A4q := by
    intro k k' L K _ _ _ _ hS T hB R e he Tw n gc D
    obtain ⟨a, ε, r, hr, h⟩ := hq k k' L K hS T hB
    obtain ⟨K₀, hK⟩ := h R e he Tw n gc D
    refine ⟨K₀, fun π π' h1 h2 => ?_⟩
    obtain ⟨Q, hQ1, hQ2, hE⟩ := hK π π' h1 h2
    exact ⟨Q, hQ1, hQ2, a, ε, r, hr, hE⟩
  have hc2 : FirstEstimateOfBridge := fun _ => h2 hq
  obtain ⟨A₂, H2⟩ := h2 hq p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨A₃, H3⟩ := h3 hq1 hc2 hd p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  refine ⟨max A₂ A₃, fun A hA => ?_⟩
  obtain ⟨C₂, hC₂, H2⟩ := H2 A ((le_max_left _ _).trans hA)
  obtain ⟨C₃, hC₃, H3⟩ := H3 A ((le_max_right _ _).trans hA)
  refine ⟨C₂, hC₂, fun C₁ Tw n gc D => ?_⟩
  exact ⟨H2 C₁ Tw n gc D, H3 C₁ Tw n gc D⟩

end ArtinGaloisProofs.a4J

namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.a4J

theorem rankinSelbergAssemblyReduced_holds : ArtinGalois.PW.RankinSelbergAssemblyReduced := by
  unfold ArtinGalois.PW.RankinSelbergAssemblyReduced
  intro ha hb h2 h3 hd he1 he2 he3 hq hRS hL1 hB41 hMd hMdB m p1 p2 p3 p4 p5 p6 p7 p8 p9
    k k' L K _ _ _ _ hS T hB
  have hb' := hb hMd hMdB
  have hd' := hd hRS
  have hc' := join h2 h3 hd' hq
  have he1' := he1 hb'
  obtain ⟨Aa, Ha⟩ := ha hB41 p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨Ab, Hb⟩ := hb' p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨Ac, Hc⟩ := hc' p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨Ad, Hd⟩ := hd' p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨A1, H1⟩ := he1' m p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨A2, H2⟩ := he2 hb' hc' he1' m p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  obtain ⟨A3, H3⟩ := he3 hL1 hb' m p1 p2 p3 p4 p5 p6 p7 p8 p9 k k' L K hS T hB
  refine ⟨Aa + Ab + Ac + Ad + A1 + A2 + A3, fun A hA => ?_⟩
  obtain ⟨Ca, hCa, Ha⟩ := Ha A (by omega)
  obtain ⟨Cb, hCb, Hb⟩ := Hb A (by omega)
  obtain ⟨Cc, hCc, Hc⟩ := Hc A (by omega)
  obtain ⟨Cd, hCd, Hd⟩ := Hd A (by omega)
  obtain ⟨C1, hC1, H1⟩ := H1 A (by omega)
  obtain ⟨C2, hC2, H2⟩ := H2 A (by omega)
  obtain ⟨C3, hC3, H3⟩ := H3 A (by omega)
  refine ⟨Ca + Cc + Cd + C3, by linarith, fun C₁ Tw n gc D => ?_⟩
  have la : Ca ≤ Ca + Cc + Cd + C3 := by linarith
  have lc : Cc ≤ Ca + Cc + Cd + C3 := by linarith
  have ld : Cd ≤ Ca + Cc + Cd + C3 := by linarith
  have l3 : C3 ≤ Ca + Cc + Cd + C3 := by linarith
  obtain ⟨hr, hst, Kn, hn⟩ := Ha C₁ Tw n gc D
  obtain ⟨b41, hol, summ, heq⟩ := Hb C₁ Tw n gc D
  obtain ⟨b42, b43⟩ := Hc C₁ Tw n gc D
  obtain ⟨b, r, G, Kg, hrC, hbm, b0, b1, hG, hGb, hGe⟩ := Hd C₁ Tw n gc D
  obtain ⟨Kb, hKb, hbr⟩ := H3 C₁ Tw n gc D
  exact
    { rank := hr
      star := hst
      count := ⟨max Kn 0, fun Q hQ => ⟨(hn Q hQ).1, le_pow_mono hQ la (hn Q hQ).2⟩⟩
      b41 := b41
      hol := hol
      summ := summ
      eq := heq
      b42 := by
        intro ε hε
        obtain ⟨K', hK'⟩ := b42 ε hε
        refine ⟨max K' 0, fun π π' h h' z hz => le_pow_mono ?_ ?_ (hK' π π' h h' z hz)⟩
        · exact one_le_three (hr π).2 (hr π').2 (norm_nonneg z)
        · exact add_le_add_left (mul_le_mul_of_nonneg_right lc (le_max_right _ _)) _
      b43 := b43
      maj := ⟨b, r, G, max Kg 0, hrC.trans ld, hbm, b0, b1, hG,
        fun z hz => le_pow_mono (le_add_of_nonneg_right (norm_nonneg z)) ld (hGb z hz), hGe⟩
      zero_repulsion := H1 C₁ Tw n gc D
      pairing_lower_bound := H2 C₁ Tw n gc D
      brumleyBound₂ := by
        refine ⟨Kb, hKb, fun π π' h h' t => le_trans ?_ (hbr π π' h h' t)⟩
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (one_le_three (hr π).2 (hr π').2 (abs_nonneg t)) (neg_le_neg l3)) hKb.le }

end ArtinGalois.PW
