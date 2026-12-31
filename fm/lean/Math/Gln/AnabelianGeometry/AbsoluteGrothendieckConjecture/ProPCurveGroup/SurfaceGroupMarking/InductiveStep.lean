import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.LowerCentralSeries

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights

section
variable {P : Type} [Group P]

theorem mk_cen_prod {G : Type} [Group G] {k : ℕ} (z : Fin k → Subgroup.center G) :
    ((∏ i, z i : Subgroup.center G) : G) = (List.ofFn fun i => (z i : G)).prod := by
  rw [← List.prod_ofFn]
  exact mk_map_prod (Subgroup.center G).subtype z

theorem mk_conj_cen {N : Subgroup P} [N.Normal] (A z : P) (hz : (z : P ⧸ N) ∈ Subgroup.center (P ⧸ N)) :
    ((A * z * A⁻¹ : P) : P ⧸ N) = (z : P ⧸ N) := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, Subgroup.mem_center_iff.1 hz,
    mul_inv_cancel_right]

theorem mk_pair {k : ℕ} (hk : 1 ≤ k) (A B δ G : P) (hδ : δ ∈ mk_L P k) (hG : G ∈ mk_L P k) :
    ((A * δ * (B * G⁻¹) * (A * δ)⁻¹ * (B * G⁻¹)⁻¹ : P) : P ⧸ mk_L P (k + 2)) =
      ((⁅δ, B⁆ : P) : P ⧸ mk_L P (k + 2)) * ((⁅G, A⁆ : P) : P ⧸ mk_L P (k + 2)) *
        ((A * B * A⁻¹ * B⁻¹ : P) : P ⧸ mk_L P (k + 2)) := by
  have e : A * δ * (B * G⁻¹) * (A * δ)⁻¹ * (B * G⁻¹)⁻¹ =
      (A * ⁅δ, B * G⁻¹⁆ * A⁻¹) * ((A * B * (A⁻¹ * G⁻¹)) * ⁅G, A⁆ * (A * B * (A⁻¹ * G⁻¹))⁻¹) *
        (A * B * A⁻¹ * B⁻¹) := by
    simp only [commutatorElement_def]; group
  have hG1 : G⁻¹ ∈ mk_L P 1 := (⊤ : Subgroup P).lowerCentralSeries_antitone hk (inv_mem hG)
  rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, mk_conj_cen _ _ (mk_cen (commutator_mem_lowerCentralSeries_succ hδ _)),
    mk_conj_cen _ _ (mk_cen (commutator_mem_lowerCentralSeries_succ hG _)), mk_right_mod (h := B) hδ (by rw [inv_mul_cancel_left]; exact hG1)]

theorem mk_conj_x {N : Subgroup P} [N.Normal] (G x : P) :
    ((G * x * G⁻¹ : P) : P ⧸ N) = ((⁅G, x⁆ : P) : P ⧸ N) * (x : P ⧸ N) := by
  rw [← QuotientGroup.mk_mul]
  congr 1
  simp only [commutatorElement_def]; group

end
end AbsoluteGrothendieck.CurveSurfaceGroup
