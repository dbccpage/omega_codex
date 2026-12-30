import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.AlexanderSpanierSubdivision
set_option autoImplicit false
namespace ArtinGaloisProofs.SubdivisionNaturality
open ArtinGalois.FineTriangulation
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W)

theorem bary_comp {k : ℕ} (t : Fin (k + 1) → V) : bary (⇑L ∘ t) = L (bary t) := by
  simp [bary, map_sum]

theorem coneChain_mapDomain {k : ℕ} (b : V) (c : (Fin (k + 1) → V) →₀ ℤ) :
    coneC (L b) (c.mapDomain (fun s => ⇑L ∘ s)) = (coneC b c).mapDomain (fun s => ⇑L ∘ s) := by
  unfold coneC
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext s
  exact (Fin.comp_cons L b s).symm

theorem main : ∀ (k : ℕ) (t : Fin (k + 1) → V), sdS k (⇑L ∘ t) = (sdS k t).mapDomain (fun s => ⇑L ∘ s) ∧
    hoS k (⇑L ∘ t) = (hoS k t).mapDomain (fun s => ⇑L ∘ s) := by
  intro k
  induction k with
  | zero => intro t; simp [sdS, hoS]
  | succ k ih =>
    intro t
    let M : ((Fin (k + 2) → V) →₀ ℤ) →+ ((Fin (k + 2) → W) →₀ ℤ) :=
      Finsupp.mapDomain.addMonoidHom (fun s => ⇑L ∘ s)
    let M' : ((Fin (k + 1) → V) →₀ ℤ) →+ ((Fin (k + 1) → W) →₀ ℤ) :=
      Finsupp.mapDomain.addMonoidHom (fun s => ⇑L ∘ s)
    have hsd : sdS (k + 1) (⇑L ∘ t) = M (sdS (k + 1) t) := by
      show _ = Finsupp.mapDomain _ _
      simp only [sdS]
      rw [bary_comp, ← coneChain_mapDomain]
      congr 1
      show _ = M' _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, Function.comp_assoc, (ih _).1]
      rfl
    refine ⟨hsd, ?_⟩
    simp only [hoS]
    rw [bary_comp, ← coneChain_mapDomain]
    congr 1
    show _ = M _
    rw [map_sub, map_sub, map_sum, hsd]
    congr 1
    · congr 1
      exact (Finsupp.mapDomain_single).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, Function.comp_assoc, (ih _).2]
      rfl

end ArtinGaloisProofs.SubdivisionNaturality

theorem ArtinGalois.FineTriangulation.sdNat_holds : ArtinGalois.FineTriangulation.SdNat := by
  unfold ArtinGalois.FineTriangulation.SdNat
  intro V W _ _ _ _ L k t
  exact ArtinGaloisProofs.SubdivisionNaturality.main L k t
