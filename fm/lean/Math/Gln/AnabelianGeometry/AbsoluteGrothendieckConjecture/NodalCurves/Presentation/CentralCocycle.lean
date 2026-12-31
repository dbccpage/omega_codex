import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.PrimeOrderCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CentralSubgroup

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {P : Type} [Group P]
theorem ps_cm {c : P} (hc : c ∈ Subgroup.center P) (y : P) : c * y = y * c :=
  (Subgroup.mem_center_iff.1 hc y).symm

theorem mul_center_mul_comm {c : P} (hc : c ∈ Subgroup.center P) (x y : P) : x * c * y = x * y * c := by
  rw [mul_assoc, ps_cm hc, ← mul_assoc]
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n k : ℕ} {x : Fin n → F}

theorem central_defect_mul (G : CuspidalGraphOfGroups F k n) {P : Type} [Group P] (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (ψ : F →* P)
    (q : Fin (G.r + 1) → P) (W : ∀ v : Fin (G.r + 1), G.D v → P)
    (hW : ∀ v d, W v d = (q v * φ v d * (q v)⁻¹)⁻¹ * ψ d) (hc : ∀ v d, W v d ∈ Subgroup.center P)
    (v : Fin (G.r + 1)) (d d' : G.D v) : W v (d * d') = W v d * W v d' := by
  have hψW : ∀ d : G.D v, ψ d = q v * φ v d * (q v)⁻¹ * W v d := fun d => by rw [hW]; group
  have key : ψ ((d * d' : G.D v) : F) = q v * φ v (d * d') * (q v)⁻¹ * (W v d * W v d') := by
    rw [Subgroup.coe_mul, map_mul, hψW d, hψW d', map_mul]
    calc q v * φ v d * (q v)⁻¹ * W v d * (q v * φ v d' * (q v)⁻¹ * W v d')
        = q v * φ v d * (q v)⁻¹ * (W v d * (q v * φ v d' * (q v)⁻¹)) * W v d' := by group
      _ = q v * φ v d * (q v)⁻¹ * ((q v * φ v d' * (q v)⁻¹) * W v d) * W v d' := by rw [ps_cm (hc v d)]
      _ = _ := by group
  rw [hψW (d * d')] at key
  exact mul_left_cancel key

theorem ps_Wedge (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) {P : Type} [Group P] (φ : ∀ v : Fin (G.r + 1), G.D v →* P)
    (s : Fin k → P) (hCmp : G.Cmp φ s) (ψ : F →* P) (q : Fin (G.r + 1) → P)
    (W : ∀ v : Fin (G.r + 1), G.D v → P)
    (hW : ∀ v d, W v d = (q v * φ v d * (q v)⁻¹)⁻¹ * ψ d) (hc : ∀ v d, W v d ∈ Subgroup.center P)
    (e : Fin k) (We : P) (hWe : We = (q (G.vx (Sum.inl (e, true))) * s e * (q (G.vx (Sum.inl (e, false))))⁻¹)⁻¹ * ψ (G.t e))
    (hWec : We ∈ Subgroup.center P) :
    W (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false))) * W (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true))) = 1 := by
  set Wo := W (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false))) with hWo
  set Wt := W (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true))) with hWt
  have hT : ψ (G.t e) = q (G.vx (Sum.inl (e, true))) * s e * (q (G.vx (Sum.inl (e, false))))⁻¹ * We := by rw [hWe]; group
  have hYo : ψ (G.y (Sum.inl (e, false))) = q (G.vx (Sum.inl (e, false))) * φ (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false))) *
      (q (G.vx (Sum.inl (e, false))))⁻¹ * Wo := by rw [hWo, hW]; group; rfl
  have hYt : ψ (G.y (Sum.inl (e, true))) = q (G.vx (Sum.inl (e, true))) * φ (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true))) *
      (q (G.vx (Sum.inl (e, true))))⁻¹ * Wt := by rw [hWt, hW]; group; rfl
  have hrel : ψ (G.t e) * ψ (G.y (Sum.inl (e, false))) * (ψ (G.t e))⁻¹ * ψ (G.y (Sum.inl (e, true))) = 1 := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, hS.2.1 e, map_one]
  have hcmp := hCmp e
  have hco := hc (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false)))
  rw [hT, hYo, hYt] at hrel
  rw [← hWo] at hco
  set B := q (G.vx (Sum.inl (e, true))) * s e * (q (G.vx (Sum.inl (e, false))))⁻¹
  set Ao := q (G.vx (Sum.inl (e, false))) * φ (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false))) * (q (G.vx (Sum.inl (e, false))))⁻¹
  set At := q (G.vx (Sum.inl (e, true))) * φ (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true))) * (q (G.vx (Sum.inl (e, true))))⁻¹
  have h1 : B * We * (Ao * Wo) * (B * We)⁻¹ * (At * Wt) = B * Ao * B⁻¹ * At * (Wo * Wt) := by
    calc B * We * (Ao * Wo) * (B * We)⁻¹ * (At * Wt)
        = B * (We * (Ao * Wo)) * We⁻¹ * B⁻¹ * (At * Wt) := by group
      _ = B * ((Ao * Wo) * We) * We⁻¹ * B⁻¹ * (At * Wt) := by rw [ps_cm hWec]
      _ = B * Ao * (Wo * B⁻¹) * (At * Wt) := by group
      _ = B * Ao * (B⁻¹ * Wo) * (At * Wt) := by rw [ps_cm hco]
      _ = B * Ao * B⁻¹ * (Wo * At) * Wt := by group
      _ = B * Ao * B⁻¹ * (At * Wo) * Wt := by rw [ps_cm hco]
      _ = _ := by group
  have h2 : B * Ao * B⁻¹ * At = q (G.vx (Sum.inl (e, true))) * (s e * φ (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false))) * (s e)⁻¹ *
      φ (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true)))) * (q (G.vx (Sum.inl (e, true))))⁻¹ := by
    simp only [B, Ao, At]; group
  rw [h1, h2] at hrel
  have h3 : s e * φ (G.vx (Sum.inl (e, false))) (G.yD (Sum.inl (e, false))) * (s e)⁻¹ * φ (G.vx (Sum.inl (e, true))) (G.yD (Sum.inl (e, true))) = 1 :=
    hcmp
  rw [h3, mul_one, mul_inv_cancel, one_mul] at hrel
  exact hrel

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
