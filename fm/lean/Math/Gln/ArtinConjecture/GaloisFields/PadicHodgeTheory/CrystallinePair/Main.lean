import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallinePair.FibreProduct
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PairCrystalline

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGaloisProofs.PairCrystallineBlockSum
noncomputable section

theorem ArtinGaloisProofs.PairRingCrystallinity.pairCrys_holds : ArtinGaloisProofs.PairRingCrystallinity.PairCrys := by
  unfold ArtinGaloisProofs.PairRingCrystallinity.PairCrys
  classical
  intro p _ E A _ _ _ _ fdA hres F P _ _ _ η hη0 hηm hkill ρ₁ ρ₂ r w c₁ c₂ h1 h2 ρε hε j hj
  have : FiniteDimensional E (congruentPairs₂ (E := E) η) :=
    Module.Finite.of_injective (congruentPairs₂ (E := E) η).val.toLinearMap Subtype.val_injective
  have : FiniteDimensional E (DualNumber E) := inferInstanceAs (Module.Finite E (E × E))
  have mem : ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j F P, DworkFamily.St.res j γ ∈ Gal F := fun γ hγ => hγ.2
  have hW : ∀ g, ((w g).map fun x => η * algebraMap E A x) = η • (w g).map (algebraMap E A) := fun g => by
    ext i k; simp [smul_eq_mul]
  have d1 : ∀ g ∈ Gal F, (ρ₁ g).val = (ρ₂ g).val + η • ((w g).map (algebraMap E A) * (ρ₂ g).val) := fun g hg => by
    rw [h1 g hg, hW, add_mul, one_mul, Matrix.smul_mul]
  have sq : ∀ g, (1 + η • (w g).map (algebraMap E A)) * (1 - η • (w g).map (algebraMap E A)) = 1 := fun g => by
    rw [add_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hkill η hηm, zero_smul]
    abel
  have d2 : ∀ g ∈ Gal F, (ρ₁ g)⁻¹.val = (ρ₂ g)⁻¹.val + η • (-((ρ₂ g)⁻¹.val * (w g).map (algebraMap E A))) :=
    fun g hg => by
      have e : (ρ₁ g).val * ((ρ₂ g)⁻¹.val * (1 - η • (w g).map (algebraMap E A))) = 1 := by
        rw [h1 g hg, hW, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ρ₂ g).val, Units.mul_inv, Matrix.mul_one, sq]
      rw [Units.inv_eq_of_mul_eq_one_right e, mul_sub, mul_one, Matrix.mul_smul, smul_neg, sub_eq_add_neg]
  have m1 : ∀ g ∈ Gal F, ∀ i k, ∃ a, (ρ₁ g).val i k - (ρ₂ g).val i k = η * a := fun g hg i k =>
    ⟨((w g).map (algebraMap E A) * (ρ₂ g).val) i k, by rw [d1 g hg, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩
  have m2 : ∀ g ∈ Gal F, ∀ i k, ∃ a, (ρ₁ g)⁻¹.val i k - (ρ₂ g)⁻¹.val i k = η * a := fun g hg i k =>
    ⟨(-((ρ₂ g)⁻¹.val * (w g).map (algebraMap E A))) i k, by rw [d2 g hg, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩
  let ρP : Rep p (congruentPairs₂ (E := E) η) := fun g =>
    if hg : g ∈ Gal F then pairUnit (E := E) (ρ₂ g) (ρ₁ g) (m1 g hg) (m2 g hg) else 1
  have vP : ∀ g (hg : g ∈ Gal F), ρP g = pairUnit (E := E) (ρ₂ g) (ρ₁ g) (m1 g hg) (m2 g hg) :=
    fun g hg => dif_pos hg
  have cP : IsCrystallineOverFiniteAlgebra E (congruentPairs₂ (E := E) η) (DworkFamily.St.localGaloisSubgroup j F P) (fun γ => ρP (DworkFamily.St.res j γ)) :=
    crystalline_of_embedding_prod (congruentPairsFst η) (congruentPairsSnd η) (pair_inj η) (fun γ hγ => by rw [vP _ (mem γ hγ)]; rfl)
      (fun γ hγ => by rw [vP _ (mem γ hγ)]; rfl) (c₂ j hj) (c₁ j hj)
  refine ArtinGaloisProofs.GermRepresentationCrystalline.crysA_of_conj_map le_rfl (congruentPairsToDualNumber hres hη0 hηm hkill) (fun x => pairFrobenius_algebraMap hres hη0 hηm hkill x) 1
    (fun γ hγ => ?_) cP
  have hg := mem γ hγ
  rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, hε _ hg, vP _ hg]
  refine Matrix.ext fun i k => ?_
  rw [Matrix.map_apply, pairFrobenius_apply hres hη0 hηm hkill _ (a := ((w (DworkFamily.St.res j γ)).map (algebraMap E A) *
    (ρ₂ (DworkFamily.St.res j γ)).val) i k) ?_]
  · have r2 : ∀ l, residueAlgHom hres ((ρ₂ (DworkFamily.St.res j γ)).val l k) = (r (DworkFamily.St.res j γ)).val l k :=
      fun l => residueAlgHom_eq hres (h2 _ hg l k)
    show _ = TrivSqZeroExt.inl (residueAlgHom hres ((ρ₂ (DworkFamily.St.res j γ)).val i k)) + TrivSqZeroExt.inr _
    rw [r2, add_mul, one_mul, Matrix.add_apply]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [Matrix.mul_apply, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_sum]
    · simp [Matrix.mul_apply, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_sum, map_sum, r2]
  · show (ρ₁ (DworkFamily.St.res j γ)).val i k - (ρ₂ (DworkFamily.St.res j γ)).val i k = _
    rw [d1 _ hg, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
