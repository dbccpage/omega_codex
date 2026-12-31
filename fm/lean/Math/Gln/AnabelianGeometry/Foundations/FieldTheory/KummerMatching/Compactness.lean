import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Statements

noncomputable section

namespace PadicSections
namespace G

open HE in
theorem uniform_conjugator_compactness : PadicSections.G.UniformConjugatorCompactness := by
  intro p l _ hl hpl K _ D hR io ch t m e1 MD hCo m' hm' g hg x hx
  have hC01 := hCo.2.1.2.1
  have : CompactSpace (HE.RatFuncZModGaloisGroup p) := hC01.isProfinite₂.2.1
  let S : ℕ → Set (HE.RatFuncZModGaloisGroup p) := fun n => {c | (g, c⁻¹ * x * c) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' (n + 1)}
  have hdec : ∀ n, S (n + 1) ⊆ S n := by
    intro n c hc
    exact ((hCo.2.2.2.2.1.1 m' (n + 1) m' (n + 1 + 1) hm' le_rfl (Nat.le_succ _)).1) hc
  have hne : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨c, y, hy, hxy⟩ := (hCo.2.2.2.1 m' (n + 1) hm' g (hg (n + 1) (Nat.le_add_left 1 n)) x).1 hx
    refine ⟨c, ?_⟩
    show (g, c⁻¹ * x * c) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' (n + 1)
    have : c⁻¹ * x * c = y := by rw [hxy]; group
    rw [this]
    exact hy
  have hcl : ∀ n, IsClosed (S n) := by
    intro n
    have hc : Continuous (fun c : HE.RatFuncZModGaloisGroup p => ((g, c⁻¹ * x * c) : HE.GK K × HE.RatFuncZModGaloisGroup p)) :=
      continuous_const.prodMk ((continuous_inv.mul continuous_const).mul continuous_id)
    exact ((hCo.2.2.1 m' (n + 1) hm').1).preimage hc
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdec hne
    (hcl 0).isCompact hcl
  refine ⟨c, fun b hb => ?_⟩
  have h := Set.mem_iInter.1 hc (b - 1)
  have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hb
  simpa [S, hb'] using h

end G
end PadicSections
