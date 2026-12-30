import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.ValuesAsLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitCochains

theorem limCc_at (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc q : ℕ) :
  (∀ (y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc)).X q) (k : ℕ),
      ∃ y', IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y) ∧
  ∀ y : ∀ k, (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)).X q,
    (∀ k, IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q (y k) (y (k + 1))) →
    ∃! y0, ∀ k, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q (y k) y0 := by
  refine ⟨fun y k => ?_, fun y hy => ?_⟩
  · let y1 : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) := y
    refine ⟨((fun σ => ⟨fun g => coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) ((y1 σ).1 g), fun u g => ?_⟩) :
      (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)), fun σ g => rfl⟩
    show coefficientModuleReduction W0 _ ((y1 σ).1 (g * u)) = _
    rw [(y1 σ).2 u g]
    exact qM_coefficientModuleRep D c W0 n j cc k u⁻¹ _
  · let y1 : ∀ k, (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) := y
    choose m hm huniq using fun (σ : Fin q → GL (Fin D.N) D.K) (g : FiniteAdelicGL₁₁ D) =>
      existsUnique_lim D c W0 n j (fun k => (y1 k σ).1 g) (fun k => hy k σ g)
    have hmem : ∀ σ, m σ ∈ Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) := fun σ u g =>
      (huniq σ (g * u) _ fun k => by
        rw [(y1 k σ).2 u g, qM_coefficientModuleRep D c W0 n j cc k u⁻¹]
        exact congrArg _ (hm σ g k)).symm
    refine ⟨((fun σ => ⟨m σ, hmem σ⟩) :
      (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc)),
      fun k σ g => hm σ g k, fun z hz => ?_⟩
    exact funext fun σ => Subtype.ext (funext fun g => huniq σ g _ fun k => hz k σ g)

end ArtinGaloisProofs.InverseLimitCochains

theorem ArtinGalois.Fam.limCc_holds : ArtinGalois.Fam.LimCc := by
  unfold ArtinGalois.Fam.LimCc
  exact ArtinGaloisProofs.InverseLimitCochains.limCc_at
