import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.BaseExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.FoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.BaseExistence₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane

noncomputable section

theorem baseOverPointExists_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : BaseOverPointExistsAtEveryPrime p := by
  classical
  intro hEx hEmb hBase X M z
  obtain ⟨-, act, c, up, U, hP, hX, ⟨hHT, H0, H1, n1, c', hGal, hSen⟩, hcz, -⟩ :=
    ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨G⟩ := hEx.2.1 (M.d + 1 + M.e)
  let N : Matrix (Fin (M.d + 1 + M.e)) (Fin (M.d + 1)) ℂ_[p] :=
    Matrix.of fun l k => if l = Fin.castAdd M.e k then 1 else 0
  have hN : ∀ l k, ‖N l k‖ ≤ 1 := by
    intro l k
    simp only [N, Matrix.of_apply]
    split_ifs <;> simp
  have hNN : N.transpose * N = 1 := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, N, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.one_apply, Fin.castAdd_inj]
  obtain ⟨φ, h1, h2, h3, -⟩ := (hEmb _ _ z.G G 1 N N.transpose hN (fun k l => hN l k) hNN).1
  obtain ⟨Γ, iG, iT, iTG, iA, S, O, e1, e2, e3, e4, e5, e6, e7, -⟩ :=
    hBase (AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch.two_le_prime_of_freeCover_context_atEveryPrime X) M.d M.e act c up hHT _ G (Fin.castAddEmb M.e)
  obtain ⟨ρ, hρ⟩ := AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.Ch.exists_rep_toV_eq_act act hHT.1 act.G le_rfl
  exact ⟨{
    act := act, c := c, up := up, U := U, pair := hP, fox := hX, ht := hHT, H0 := H0, H1 := H1, n1 := n1
    c' := c', gal := hGal, sen := hSen, c_eq := hcz, G := G, φ := φ, φ_norm := h1
    mapCompEmbedding := fun a => (h2 a).trans (congrArg G.io (one_smul (padicAbsGaloisGroup p) a))
    φ_θ := fun j => by
      rw [h3, Finset.sum_eq_single (Fin.castAdd M.e j)]
      · simp [N]
      · intro l _ hl
        simp [N, hl]
      · simp
    Γ := Γ, S := S, O := O, io_eq := e1, hN := e2, hD := e3, hM := e4, hF := e5, ta_eq := e6, θ_fix := e7
    actB := ρ.comp (O.res.codRestrict act.G O.res_mem)
    actB_eq := fun σ a => hρ ⟨O.res σ, O.res_mem σ⟩ a }⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.BaseExistence₂

end
