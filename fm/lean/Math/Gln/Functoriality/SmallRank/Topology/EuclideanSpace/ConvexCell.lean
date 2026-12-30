import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
section
noncomputable section
namespace UniformisedCohomology
namespace ConvexOpenCell
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_homeo_zero (W : Set V) (ho : IsOpen W) (hc : Convex ℝ W) (h0 : (0 : V) ∈ W) :
    Nonempty (W ≃ₜ V) := by
  have hn : W ∈ nhds (0 : V) := ho.mem_nhds h0
  have hg : Continuous (gauge W) := continuous_gauge hc hn
  have hab : Absorbent ℝ W := absorbent_nhds_zero hn
  have hnn : ∀ x, 0 ≤ gauge W x := gauge_nonneg
  have hlt : ∀ x, gauge W x < 1 ↔ x ∈ W := fun x => by
    have := setOfPred_gauge_lt_one_eq_self_of_isOpen hc h0 ho
    exact (Set.ext_iff.1 this x)
  have hsm : ∀ (c : ℝ) (x : V), 0 ≤ c → gauge W (c • x) = c * gauge W x := fun c x h => by
    simpa using gauge_smul_of_nonneg (s := W) h x
  have hpos : ∀ x : W, 0 < 1 - gauge W x := fun x => sub_pos.2 ((hlt x).2 x.2)
  have hpos' : ∀ y, 0 < 1 + gauge W y := fun y => by linarith [hnn y]
  have hin : ∀ y, (1 + gauge W y)⁻¹ • y ∈ W := fun y => by
    rw [← hlt, hsm _ _ (inv_nonneg.2 (hpos' y).le), inv_mul_lt_iff₀ (hpos' y)]
    linarith
  refine ⟨{ toFun := fun x => (1 - gauge W x)⁻¹ • (x : V)
            invFun := fun y => ⟨(1 + gauge W y)⁻¹ • y, hin y⟩
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro x
    have h := hpos x
    apply Subtype.ext
    simp only
    rw [hsm _ _ (inv_nonneg.2 h.le), smul_smul]
    have : (1 + (1 - gauge W x)⁻¹ * gauge W x)⁻¹ * (1 - gauge W x)⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  · intro y
    have h := hpos' y
    simp only
    rw [hsm _ _ (inv_nonneg.2 h.le), smul_smul]
    have : (1 - (1 + gauge W y)⁻¹ * gauge W y)⁻¹ * (1 + gauge W y)⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  · refine Continuous.smul (Continuous.inv₀ ?_ fun x => (hpos x).ne') continuous_subtype_val
    exact continuous_const.sub (hg.comp continuous_subtype_val)
  · refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun y => (hpos' y).ne') continuous_id) _
    exact continuous_const.add hg

end ConvexOpenCell

theorem ConvexOpenCell.convexCellAux (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V)
    (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty) :
    Nonempty (U ≃ₜ (Fin (Module.finrank ℝ V) → ℝ)) := by
  obtain ⟨a, ha⟩ := hne
  let W : Set V := (fun x => a + x) ⁻¹' U
  have hW : IsOpen W := ho.preimage (continuous_const.add continuous_id)
  have hcW : Convex ℝ W := hc.translate_preimage_right a
  obtain ⟨e⟩ := ConvexOpenCell.exists_homeo_zero W hW hcW (by simpa [W] using ha)
  let t : U ≃ₜ W :=
    { toFun := fun x => ⟨x - a, by simp [W]⟩
      invFun := fun y => ⟨a + y, y.2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hr : Module.finrank ℝ V = Module.finrank ℝ (Fin (Module.finrank ℝ V) → ℝ) := by simp
  exact ⟨(t.trans e).trans (ContinuousLinearEquiv.ofFinrankEq hr).toHomeomorph⟩

end UniformisedCohomology
end
end
section
namespace UniformisedCohomology
theorem convexCell : ConvexCell := fun V _ _ _ U ho hc hne => ConvexOpenCell.convexCellAux V U ho hc hne
end UniformisedCohomology
end
