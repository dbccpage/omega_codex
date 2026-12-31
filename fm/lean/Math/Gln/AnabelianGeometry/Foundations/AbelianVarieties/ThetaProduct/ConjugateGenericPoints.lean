import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FieldLatticeInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductGaloisAction

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem map_fixed (L : IntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ L, σ a = a) :
    L.map σ.toAlgHom = L := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show σ y ∈ L
    rw [hσ y hy]; exact hy
  · intro hx
    exact ⟨x, hx, hσ x hx⟩

theorem gen_smul (T : ThetaVarietyData K Ω) (n : ℕ) (L : IntermediateField K Ω) (hL : Algebra.trdeg K L < Cardinal.aleph0)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ L, σ a = a) (X : T.M)
    (hfl : T.fl (σ • X) = (T.fl X).map σ.toAlgHom) : T.Gen n L (σ • X) ↔ T.Gen n L X := by
  rw [ThetaProductGenericPoints.gen_iff T n L hL, ThetaProductGenericPoints.gen_iff T n L hL, hfl]
  have : L ⊔ (T.fl X).map σ.toAlgHom = (L ⊔ T.fl X).map σ.toAlgHom := by
    rw [IntermediateField.map_sup, map_fixed L σ hσ]
  rw [this, ← (IntermediateField.equivMap (L ⊔ T.fl X) σ.toAlgHom).trdeg_eq]

variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem sigma_part (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (X Y : (ThetaVarietyData.prod T T').M)
    (hX : (ThetaVarietyData.prod T T').Gen (h + h') L X) (hY : (ThetaVarietyData.prod T T').Gen (h + h') L Y) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = a) ∧ σ • X - Y ∈ (ThetaVarietyData.prod T T').Λ := by
  have g1X := ThetaProductPointSplitting.gen_fst T T' hT hT' L hL X hX
  have g1Y := ThetaProductPointSplitting.gen_fst T T' hT hT' L hL Y hY
  obtain ⟨-, -, -, hσ⟩ := (hT.o6d L hL X.1 g1X).2 Y.1
  obtain ⟨σ1, hσ1L, hσ1⟩ := hσ g1Y
  have hf1 : Algebra.trdeg K (T.fl Y.1) < Cardinal.aleph0 :=
    (hT.o5b Y.1).trans_lt (Cardinal.natCast_lt_aleph0 (n := h))
  obtain ⟨-, -, c3, -⟩ := c0_of p K k Ω hp hU
  obtain ⟨L1, hL1, hle, halg⟩ := c3 L (T.fl Y.1) hL.2 hf1
  have gY2 := ThetaProductPointSplitting.gen_over T T' hT hT' L hL Y hY L1 hL1 hle halg
  let Z : (ThetaVarietyData.prod T T').M := σ1 • X
  have hZ : (ThetaVarietyData.prod T T').Gen (h + h') L Z :=
    (gen_smul (ThetaVarietyData.prod T T') (h + h') L hL.2 σ1 hσ1L X ((ThetaProductGaloisEquivariance.o4 T T' hT hT' σ1).2.1 X)).2 hX
  have hZ1 : Z.1 - Y.1 ∈ T.Λ := hσ1
  have hflZ : T.fl Z.1 = T.fl Y.1 := ThetaProductPointSplitting.pointField_eq_of_sub_mem_lattice T hT _ _ hZ1
  have gZ2 : T'.Gen h' L1 Z.2 :=
    ThetaProductPointSplitting.gen_over T T' hT hT' L hL Z hZ L1 hL1 (by rw [hflZ]; exact hle) (by rw [hflZ]; exact halg)
  obtain ⟨-, -, -, hσ'⟩ := (hT'.o6d L1 hL1 Z.2 gZ2).2 Y.2
  obtain ⟨σ2, hσ2L1, hσ2⟩ := hσ' gY2
  refine ⟨σ2 * σ1, fun a ha => ?_, ?_⟩
  · show σ2 (σ1 a) = a
    rw [hσ1L a ha]
    exact hσ2L1 a (hle ((le_sup_left : L ≤ L ⊔ T.fl Y.1) ha))
  · rw [mul_smul]
    refine AddSubgroup.mem_prod.2 ⟨?_, hσ2⟩
    have e1 : σ2 • Z.1 - Z.1 ∈ T.Λ := hT.o5e Z.1 σ2 (fun a ha => hσ2L1 a (hle
      ((le_sup_right : T.fl Y.1 ≤ L ⊔ T.fl Y.1) (hflZ ▸ ha))))
    have : σ2 • Z.1 - Y.1 = (σ2 • Z.1 - Z.1) + (Z.1 - Y.1) := by abel
    show σ2 • Z.1 - Y.1 ∈ T.Λ
    rw [this]
    exact T.Λ.add_mem e1 hZ1

end ThetaProductGaloisAction

end PadicSections.G.ThetaVarieties
