import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.VertexRelation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {n k : ℕ}

theorem over_unique_of_connected (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) {P : Type} [Group P]
    (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P) (a a' : (F →* P) × (Fin (G.r + 1) → P))
    (h1 : IsLocallyConstant a.1) (h1' : IsLocallyConstant a'.1) (h0 : a.2 0 = 1) (h0' : a'.2 0 = 1)
    (hO : G.Over φ s a.1 a.2) (hO' : G.Over φ s a'.1 a'.2) : a = a' := by
  classical
  let B : Fin (G.r + 1) → F → P := fun v f => a.1 f * a.2 v * (a'.1 f * a'.2 v)⁻¹
  have hd : ∀ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G.D v, B v (f * d) = B v f := by
    intro v f d hd
    have e1 : a.1 (f * d) * a.2 v = a.1 f * a.2 v * φ v ⟨d, hd⟩ := by
      rw [map_mul, show a.1 d = _ from hO.1 v ⟨d, hd⟩]; group
    have e2 : a'.1 (f * d) * a'.2 v = a'.1 f * a'.2 v * φ v ⟨d, hd⟩ := by
      rw [map_mul, show a'.1 d = _ from hO'.1 v ⟨d, hd⟩]; group
    show a.1 (f * d) * a.2 v * (a'.1 (f * d) * a'.2 v)⁻¹ = a.1 f * a.2 v * (a'.1 f * a'.2 v)⁻¹
    rw [e1, e2]; group
  have he : ∀ (e : Fin k) (f : F), B (G.vo e) (f * G.t e) = B (G.vt e) f := by
    intro e f
    have e1 : a.1 (f * G.t e) * a.2 (G.vo e) = a.1 f * a.2 (G.vt e) * s e := by
      rw [map_mul, hO.2 e]; group
    have e2 : a'.1 (f * G.t e) * a'.2 (G.vo e) = a'.1 f * a'.2 (G.vt e) * s e := by
      rw [map_mul, hO'.2 e]; group
    show a.1 (f * G.t e) * a.2 (G.vo e) * (a'.1 (f * G.t e) * a'.2 (G.vo e))⁻¹ =
      a.1 f * a.2 (G.vt e) * (a'.1 f * a'.2 (G.vt e))⁻¹
    rw [e1, e2]; group
  have hB : ∀ v f, B v f = 1 := by
    intro v f
    have := hC (fun v f => if B v f = 1 then 1 else 0)
      (fun v => show IsLocallyConstant ((fun x => if x = 1 then (1 : ZMod p) else 0) ∘ B v) from
        (h1.comp₂ h1' (fun x y => x * a.2 v * (y * a'.2 v)⁻¹)).comp _)
      (fun v f d hd' => by simp only [hd v f d hd']) (fun e f => by simp only [he e f]) v 0 f 1
    have hB0 : B 0 1 = 1 := by
      show a.1 1 * a.2 0 * (a'.1 1 * a'.2 0)⁻¹ = 1
      rw [h0, h0', map_one, map_one]; group
    simp only [hB0, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact zero_ne_one this
  have hq : a.2 = a'.2 := funext fun v => by
    have := hB v 1
    simp only [B, map_one, one_mul] at this
    exact mul_inv_eq_one.1 this
  have hψ : a.1 = a'.1 := MonoidHom.ext fun f => by
    have := hB 0 f
    simp only [B, h0, h0', mul_one] at this
    exact mul_inv_eq_one.1 this
  exact Prod.ext hψ hq

theorem ps_conn_add (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) (l : F → ZMod p) (q : Fin (G.r + 1) → ZMod p)
    (hl : ps_Add l) (hlc : IsLocallyConstant l) (hq0 : q 0 = 0)
    (hd : ∀ v : Fin (G.r + 1), ∀ d ∈ G.D v, l d = 0) (he : ∀ e : Fin k, l (G.t e) = q (G.vt e) - q (G.vo e)) :
    l = 0 ∧ q = 0 := by
  have hB := hC (fun v f => l f + q v) (fun v => hlc.add (IsLocallyConstant.const _))
    (fun v f d h => by show l (f * d) + q v = l f + q v; rw [hl, hd v d h, add_zero])
    (fun e f => by show l (f * G.t e) + q (G.vo e) = l f + q (G.vt e); rw [hl, he e]; ring)
  have h00 : l 1 + q 0 = 0 := by rw [ps_add_one hl, hq0, add_zero]
  have hq : q = 0 := funext fun v => by
    have := hB v 0 1 1
    rw [h00, ps_add_one hl, zero_add] at this
    exact this
  refine ⟨funext fun f => ?_, hq⟩
  have := hB 0 0 f 1
  rw [h00, hq0, add_zero] at this
  exact this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
