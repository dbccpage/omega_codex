import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGenerators

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  {k n G0 : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} {A B : Fin G0 → (⊤ : Subgroup D)} {i i' : F →* D}
  {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem doubleGraph_universal_property (hD : Dbl p x A B i i' r t c0) (hPr : G.Pres p) (dj : Fin n → F)
    (hdj : ∀ j, dj j * G.y (Sum.inr j) * (dj j)⁻¹ = x j) (P : Type) [Group P] [Finite P] (hPg : IsPGroup p P)
    (φ : ∀ v, doubleVertexGroup G i i' v →* P) (s : Fin (k + k + n) → P) (hφ : ∀ v, IsLocallyConstant (φ v))
    (hs : ∀ E, s E * φ _ ⟨doubleGraphOriginGenerator G i i' E, doubleGraphOriginGenerator_mem G i i' E⟩ * (s E)⁻¹ * φ _ ⟨doubleGraphTargetGenerator G i i' E, doubleGraphTargetGenerator_mem G i i' E⟩ = 1) :
    ∃ (ψ : D →* P) (q : Fin (G.r + 1 + (G.r + 1)) → P), IsLocallyConstant ψ ∧
      (∀ v (d : doubleVertexGroup G i i' v), ψ d = q v * φ v d * (q v)⁻¹) ∧
      ∀ E, ψ (doubleGraphEdgeElement G i i' t dj E) = q (doubleGraphEdgeTarget G E) * s E * (q (doubleGraphEdgeOrigin G E))⁻¹ := by
  letI : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have hwL : ∀ a, ∀ d ∈ G.D a, i d ∈ doubleVertexGroup G i i' (Fin.castAdd (G.r + 1) a) := fun a d hd => by
    rw [doubleVertexGroup_castAdd]; exact ⟨d, hd, rfl⟩
  have hwR : ∀ a, ∀ d ∈ G.D a, i' d ∈ doubleVertexGroup G i i' (Fin.natAdd (G.r + 1) a) := fun a d hd => by
    rw [doubleVertexGroup_natAdd]; exact ⟨d, hd, rfl⟩
  obtain ⟨⟨a1, q1⟩, ⟨ha1, -, hov1, hovt1⟩, -⟩ := hPr P hPg (fn_res G i _ hwL φ) _
    (fn_res_lc G i _ hD.2.2.1 hwL φ hφ) (doubleGraph_compatible_left G i i' φ s hs hwL)
  obtain ⟨⟨a2, q2⟩, ⟨ha2, -, hov2, hovt2⟩, -⟩ := hPr P hPg (fn_res G i' _ hwR φ) _
    (fn_res_lc G i' _ hD.2.2.2.1 hwR φ hφ) (doubleGraph_compatible_right G i i' φ s hs hwR)
  simp only [fn_res_apply] at hov1 hov2
  have ha1' : IsLocallyConstant a1 := ha1
  have ha2' : IsLocallyConstant a2 := ha2
  obtain ⟨M, hM⟩ : ∃ M : Fin n → P, ∀ j, M j = a1 (dj j) * (q1 (G.vx (Sum.inr j)) *
      (s (Fin.natAdd (k + k) j))⁻¹ * (q2 (G.vx (Sum.inr j)))⁻¹) * (a2 (dj j))⁻¹ := ⟨_, fun _ => rfl⟩
  have hxr : ∀ j, a1 (x j) = M j * a2 (x j) * (M j)⁻¹ := by
    intro j
    have hl := doubleGraph_leg_relation G i i' φ s hs j (hwL _ _ (G.hy _)) (hwR _ _ (G.hy _))
    have h1 : a1 (G.y (Sum.inr j)) = q1 (G.vx (Sum.inr j)) * φ _ ⟨i (G.y (Sum.inr j)), hwL _ _ (G.hy _)⟩ *
        (q1 (G.vx (Sum.inr j)))⁻¹ := hov1 _ (G.yD (Sum.inr j))
    have h2 : a2 (G.y (Sum.inr j)) = q2 (G.vx (Sum.inr j)) * φ _ ⟨i' (G.y (Sum.inr j)), hwR _ _ (G.hy _)⟩ *
        (q2 (G.vx (Sum.inr j)))⁻¹ := hov2 _ (G.yD (Sum.inr j))
    generalize φ _ ⟨i (G.y (Sum.inr j)), _⟩ = X at hl h1
    generalize φ _ ⟨i' (G.y (Sum.inr j)), _⟩ = Y at hl h2
    have hX : X = (s (Fin.natAdd (k + k) j))⁻¹ * Y * s (Fin.natAdd (k + k) j) := by
      calc X = (s (Fin.natAdd (k + k) j))⁻¹ * Y * (s (Fin.natAdd (k + k) j) * X⁻¹ *
            (s (Fin.natAdd (k + k) j))⁻¹ * Y)⁻¹ * s (Fin.natAdd (k + k) j) := by group
        _ = _ := by rw [hl]; group
    rw [← hdj j]
    simp only [map_mul, map_inv]
    rw [h1, h2, hX, hM]
    group
  obtain ⟨ψ, ⟨hψc, hψi, hψi', hψt⟩, -⟩ := hD.2.2.2.2.2.2.2.2.2.1 P (proP_of_finite_isPGroup hPg) a1
    ((MulAut.conj (M c0)).toMonoidHom.comp a2) (fun j => M j * (M c0)⁻¹) ha1'.continuous
    (by have h := (ha2'.comp fun z : P => M c0 * z * (M c0)⁻¹).continuous; exact h) (mul_inv_cancel _) (fun j => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hxr j]; group)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hψi'
  refine ⟨ψ, Fin.append q1 (fun a => M c0 * q2 a), (IsLocallyConstant.iff_continuous ψ).2 hψc,
    fun v d => ?_, fun E => ?_⟩
  · induction v using Fin.addCases with
    | left a =>
      have hd : (d : D) ∈ (G.D a).map i := by rw [← doubleVertexGroup_castAdd]; exact d.2
      obtain ⟨d0, hd0, he⟩ := hd
      simp only [Fin.append_left]
      rw [← he, hψi, hov1 a ⟨d0, hd0⟩, show (⟨i d0, hwL a d0 hd0⟩ : doubleVertexGroup G i i' _) = d from Subtype.ext he]
    | right a =>
      have hd : (d : D) ∈ (G.D a).map i' := by rw [← doubleVertexGroup_natAdd]; exact d.2
      obtain ⟨d0, hd0, he⟩ := hd
      simp only [Fin.append_right]
      rw [← he, hψi', hov2 a ⟨d0, hd0⟩, show (⟨i' d0, hwR a d0 hd0⟩ : doubleVertexGroup G i i' _) = d from Subtype.ext he]
      group
  · induction E using Fin.addCases with
    | left E1 =>
      induction E1 using Fin.addCases with
      | left e =>
        simp only [doubleGraphEdgeElement, doubleGraphEdgeOrigin, doubleGraphEdgeTarget, Fin.append_left]
        rw [hψi, hovt1 e]
      | right e =>
        simp only [doubleGraphEdgeElement, doubleGraphEdgeOrigin, doubleGraphEdgeTarget, Fin.append_left, Fin.append_right]
        rw [hψi', hovt2 e]
        group
    | right j =>
      simp only [doubleGraphEdgeElement, doubleGraphEdgeOrigin, doubleGraphEdgeTarget, Fin.append_left, Fin.append_right, doubleLegJoiningElement, map_inv, map_mul, hψi, hψi', hψt]
      rw [hM j]
      group
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
