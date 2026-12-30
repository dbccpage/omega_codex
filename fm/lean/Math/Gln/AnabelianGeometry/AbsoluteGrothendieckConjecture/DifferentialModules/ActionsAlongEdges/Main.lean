import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.ConstantDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SchwarzLemma.PolynomialValueNorms

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem up_main (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
    (μ0 : ℝ) (r : ℕ) (hL : LinkStatement CC μ0 r) (hCP : PolynomialExistsApproxUnique CC μ0 r) (hEd : EdgePolynomialExists CC μ0 r)
    (hExt : ExtensionStatement CC μ0 r) (hSym : SymAuxiliaryStatement CC μ0 r) : TransferStatement CC μ0 r := by
  intro m S Γ lam h0 h1
  refine ⟨fun z z' hn ha hA => ?_, fun a n' hsep hs x hx z z' ha hn ha' hn' => ?_⟩
  · refine con_walk z' (fun w => (S.pt w).Acts Γ lam) ?_ z hn.symm ha hA
    intro w w1 i hadj hi _ _ hw
    obtain ⟨B, hB⟩ := (S.ed w i hi).gauge
    obtain ⟨B', hB'⟩ := (S.tg w i hi w1 hadj).gauge
    exact (hL _ _ _ (S.ed w i hi).ι (S.tg w i hi w1 hadj).φ (S.ed w i hi).al (S.ed w i hi).D (S.ed w i hi).A B B'
      (S.tg w i hi w1 hadj).φ_le (S.ed w i hi).embeddingAlgebraMap (S.tg w i hi w1 hadj).phi_algebraMap₂ (S.ed w i hi).ι_D
      (S.tg w i hi w1 hadj).φ_D hB hB').1 Γ lam h0 h1 hw
  · obtain ⟨l, hl, -⟩ := AbsoluteGrothendieck.exists_norm_btwn_of_isAlgClosed (K := CC) h0.le (lt_add_one lam)
    have hl0 : 0 < ‖l‖ := h0.trans hl
    have C : discScaleHypotheses μ0 r Γ x l lam (lam / ‖l‖) :=
      ⟨hCP, hEd, hExt, hSym, div_pos h0 hl0, (div_lt_one hl0).2 hl, h0, h1, hl,
        div_le_div_of_nonneg_right h1 hl0.le, hsep, hx⟩
    obtain ⟨PR, hm, -, hcp, -⟩ := hEd _ (S.dk (con_z0 n') (con_z0_a n')) Γ x l lam h0 h1 hl hsep hx
      (hs (con_z0 n') (fun _ => le_top) le_rfl)
    obtain ⟨P, hP⟩ := exists_charPoly_of_discScale C (S.pt z)
    obtain ⟨P', hP'⟩ := exists_charPoly_of_discScale C (S.pt z')
    rw [← ((hCP _ x l lam h1 hl).2.1 P hP).2.2.2, ← ((hCP _ x l lam h1 hl).2.1 P' hP').2.2.2,
      con_deg S C hs PR hm hcp z ha hn P hP, con_deg S C hs PR hm hcp z' ha' hn' P' hP']

end
end AbsoluteGrothendieck.DifferentialModuleFamily
