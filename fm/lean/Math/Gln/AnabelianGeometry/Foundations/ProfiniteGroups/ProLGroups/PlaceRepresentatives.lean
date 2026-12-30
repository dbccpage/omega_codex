import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.RetractionStatements

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

theorem t2Space_datum_group (D : SdDatum l) : T2Space D.E := by
  rw [IsTopologicalGroup.t2Space_iff_one_closed]
  have h := isClosed_connectedComponent (x := (1 : D.E))
  rwa [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance] at h

theorem conj_eq_self_of_mem_zpowers_closure (D : SdDatum l) {z : D.E}
    (hz : z ∈ (Subgroup.zpowers D.de).topologicalClosure) : z * D.de * z⁻¹ = D.de := by
  have := t2Space_datum_group D
  have hle : (Subgroup.zpowers D.de).topologicalClosure ≤ Subgroup.centralizer {D.de} := by
    apply Subgroup.topologicalClosure_minimal
    · intro x hx
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ((Commute.refl D.de).zpow_right k).eq
    · exact Set.isClosed_centralizer _
  have h := (Subgroup.mem_centralizer_iff.mp (hle hz)) D.de (Set.mem_singleton _)
  rw [← h, mul_inv_cancel_right]

theorem mem_sdJ_of_mem_closure_zpowers (D : SdDatum l) {z : D.E}
    (hz : z ∈ (Subgroup.zpowers D.de).topologicalClosure) : z ∈ sdJ D := by
  have hdeJ : D.de ∈ sdJ D :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hdeJ)
    (Subgroup.isClosed_topologicalClosure _) hz

theorem placeElement_eq_generatorConjugate (D : SdDatum l) (H : Subgroup D.E) (hJ : sdJ D ≤ H) (w : D.E) :
    placeElement₂ H (sdGen D none) w = generatorConjugate D w := by
  have hmem : w * D.de ^ 1 * w⁻¹ ∈ H := by
    rw [pow_one]; exact hJ (generatorConjugate_mem D w)
  have hs : sInf {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H} = 1 := by
    apply le_antisymm
    · exact Nat.sInf_le (show 1 ∈ {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H} from ⟨le_rfl, hmem⟩)
    · exact (Nat.sInf_mem (s := {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H}) ⟨1, le_rfl, hmem⟩).1
  show w * D.de ^ sInf {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H} * w⁻¹ = _
  rw [hs, pow_one]
  rfl

theorem generatorConjugate_conj_of_same_place (D : SdDatum l) (N N' : Subgroup (DatumQuotientGroup D)) [N.Normal] (hle : N' ≤ N)
    {y x : Option (Fin D.r) × D.E}
    (hyx : definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) y x) (hy : y.1 = none) :
    (∃ h ∈ N'.comap (QuotientGroup.mk' (sdJ D)), generatorConjugate D x.2 = h * generatorConjugate D y.2 * h⁻¹) ∧
      cgPt D N x.2 = cgPt D N y.2 := by
  obtain ⟨-, h, hh, z, hz, hx⟩ := hyx
  rw [hy] at hz
  have hz' : z ∈ (Subgroup.zpowers D.de).topologicalClosure := hz
  refine ⟨⟨h, hh, ?_⟩, ?_⟩
  · rw [hx]
    unfold generatorConjugate
    have := conj_eq_self_of_mem_zpowers_closure D hz'
    calc h * y.2 * z * D.de * (h * y.2 * z)⁻¹ = h * y.2 * (z * D.de * z⁻¹) * y.2⁻¹ * h⁻¹ := by
          group
      _ = h * (y.2 * D.de * y.2⁻¹) * h⁻¹ := by rw [this]; group
  · rw [hx]
    unfold cgPt
    have hzJ : ((z : D.E) : DatumQuotientGroup D) = 1 := (QuotientGroup.eq_one_iff _).2 (mem_sdJ_of_mem_closure_zpowers D hz')
    have hhN : ((h : D.E) : DatumQuotientGroup D) ∈ N := hle hh
    have e1 : ((h * y.2 * z : D.E) : DatumQuotientGroup D) = (h : DatumQuotientGroup D) * (y.2 : DatumQuotientGroup D) := by
      rw [QuotientGroup.mk_mul, hzJ, mul_one, QuotientGroup.mk_mul]
    rw [e1, QuotientGroup.mk_mul]
    have e2 : (((h : D.E) : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 hhN
    rw [e2, one_mul]

end G
end PadicSections

end
