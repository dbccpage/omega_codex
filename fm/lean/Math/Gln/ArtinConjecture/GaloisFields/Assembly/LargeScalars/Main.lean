import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.LargeScalars

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.Lift
open ArtinSoluble.Main (Cond Data Middle MiddleAt FamilyTheorems ImpLarge)
noncomputable section

namespace ArtinGaloisProofs.BaseDataAssembly

theorem base_ext (B B₀ : ArtinGalois.Fam.Base) (hp : B.p = B₀.p) (hb : B.b = B₀.b) (hκ : B.κ = B₀.κ) (hi : HEq B.iC B₀.iC)
    (hj : HEq B.jp B₀.jp) (hE : B.E = B₀.E) : B = B₀ := by
  cases B
  cases B₀
  dsimp only at hp hb hκ hi hj hE
  subst hp hb hκ hE
  cases eq_of_heq hi
  cases eq_of_heq hj
  rfl

theorem base_data_eq_of_heq {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] (hp : p = p') {d1 e1 : I1} {d2 : I2 d1} {e2 : I2 e1}
    {d3 : I3 p d1 d2} {e3 : I3 p' e1 e2} {d4 : I4 d3} {e4 : I4 e3} (h1 : d1 = e1) (h2 : HEq d2 e2) (h3 : HEq d3 e3)
    (h4 : HEq d4 e4) : d3.b = e3.b ∧ d4.κ = e4.κ ∧ HEq d3.ι e3.ι ∧ HEq d3.j e3.j ∧ d2.E = e2.E := by
  subst hp h1
  cases eq_of_heq h2
  cases eq_of_heq h3
  cases eq_of_heq h4
  exact ⟨rfl, rfl, .rfl, .rfl, rfl⟩

theorem base_eq (B B₀ : ArtinGalois.Fam.Base) (Δ : Data B) (Δ₀ : Data B₀) (hp : B.p = B₀.p) (h1 : Δ.d1 = Δ₀.d1)
    (h2 : HEq Δ.d2 Δ₀.d2) (h3 : HEq Δ.d3 Δ₀.d3) (h4 : HEq Δ.d4 Δ₀.d4) : B = B₀ := by
  obtain ⟨hb, hκ, hi, hj, hE⟩ := base_data_eq_of_heq hp h1 h2 h3 h4
  obtain ⟨a1, a2, a3, a4, a5⟩ := Δ.base
  obtain ⟨c1, c2, c3, c4, c5⟩ := Δ₀.base
  exact base_ext B B₀ hp (a1.trans (hb.trans c1.symm)) (a2.trans (hκ.trans c2.symm))
    ((heq_of_eq a3).trans (hi.trans (heq_of_eq c3.symm))) ((heq_of_eq a4).trans (hj.trans (heq_of_eq c4.symm)))
    (a5.trans (hE.trans c5.symm))

end ArtinGaloisProofs.BaseDataAssembly

namespace ArtinGalois.LargeScalars

theorem largeScalars_assembly_holds : ArtinGalois.LargeScalars.LargeScalarsImplication := by
  unfold ArtinGalois.LargeScalars.LargeScalarsImplication
  intro hD hL hI C hF hM p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hι
  by_cases hex : ∃ (B : ArtinGalois.Fam.Base) (Δ : Data B), B.p = p ∧ Δ.d1 = d1 ∧ HEq Δ.d2 d2 ∧ HEq Δ.d3 d3 ∧ HEq Δ.d4 d4
  · obtain ⟨B₀, Δ₀, hp, k1, k2, k3, k4⟩ := hex
    subst hp
    obtain ⟨E₀, hfin, hlarge⟩ := hL hF B₀ d1 d2 d3 d4 d5 d6 d7 d8 d9 hι
    refine ⟨E₀, hfin, ?_⟩
    intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQP auxDataAdmissible
    obtain ⟨B, Δ, hp, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
      hD B₀.p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hι
    have hB : B = B₀ := ArtinGaloisProofs.BaseDataAssembly.base_eq B B₀ Δ Δ₀ hp (g1.trans k1.symm) (g2.trans k2.symm) (g3.trans k3.symm)
      (g4.trans k4.symm)
    subst hB
    subst g1
    cases eq_of_heq g2
    cases eq_of_heq g3
    cases eq_of_heq g4
    cases eq_of_heq g5
    cases eq_of_heq g6
    cases eq_of_heq g7
    cases eq_of_heq g8
    cases eq_of_heq g9
    cases eq_of_heq g10
    cases eq_of_heq g11
    exact hI B Δ hF (hM B Δ hC) ⟨E₀, hfin⟩ (hlarge Δ rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl ⟨E₀, hfin⟩ le_rfl)
      S x₀ x₁ r₀ r₁ hE hAt Q hQP auxDataAdmissible
  · refine ⟨⊥, inferInstance, ?_⟩
    intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQP auxDataAdmissible
    obtain ⟨B, Δ, hp, g1, g2, g3, g4, -⟩ := hD p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hι
    exact absurd ⟨B, Δ, hp, g1, g2, g3, g4⟩ hex

end ArtinGalois.LargeScalars
