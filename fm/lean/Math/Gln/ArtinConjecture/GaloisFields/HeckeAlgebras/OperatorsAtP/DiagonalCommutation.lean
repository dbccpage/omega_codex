import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DeterminantConjugation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorCommutation
open ArtinGalois.Fam
open NumberField IsDedekindDomain
section conj
variable {B : Base} {D : Datum B}

lemma inverseNebentypus_congr (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) :
    inverseNebentypus D c n 𝔞 x = inverseNebentypus D c n 𝔞 y := by
  unfold inverseNebentypus normDetCharacter logLowerBlockDet
  simp only [h]

def zd (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) : Fin D.N → w.adicCompletion D.K :=
  fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹

lemma zd_ne {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : π ≠ 0) (j : Fin D.N) : zd w π j ≠ 0 := by
  unfold zd; split_ifs <;> simp [hπ]

lemma blockDet_localComponent_conj_diagonal {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hπ : π ≠ 0) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (zd w π)) t) (u : FiniteAdelicGL₁₁ D) (w' : RamanujanSelberg.Pl D.K) (k : ℕ) :
    lowerBlockDet D k (atW D w' (t * u * t⁻¹)) = lowerBlockDet D k (atW D w' u) := by
  rw [map_mul, map_mul, map_inv]
  by_cases hw : w' = w
  · subst hw; exact blockDet_conj_diagonal k _ _ _ (zd_ne hπ) ht.1
  · rw [ht.2 w' hw]; simp


lemma isZ_pPart {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K} (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (zd w π)) t) : IsUniformiserDiagonalElement ⟨w, hp⟩ π (pPart D t) := by
  refine ⟨fun w' hw' => ?_, ht.1⟩
  have : w'.1 ≠ w := fun h => hw' (Subtype.ext h)
  exact ht.2 _ this

lemma isZ_unique {w : PlP D} {π : w.1.adicCompletion D.K} {g g' : PadicGeneralLinearProduct D} (hg : IsUniformiserDiagonalElement w π g) (hg' : IsUniformiserDiagonalElement w π g') :
    g = g' := by
  funext w'
  by_cases h : w' = w
  · subst h; exact Units.ext (hg.2.trans hg'.2.symm)
  · rw [hg.1 w' h, hg'.1 w' h]

lemma pPart_conj (t u : FiniteAdelicGL₁₁ D) : pPart D (t * u * t⁻¹) = pPart D t * pPart D u * (pPart D t)⁻¹ := by
  funext w'; simp [pPart, map_mul, map_inv]

lemma coefficientRep_mul_apply {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (a b : PadicGeneralLinearProduct D) (x : AmbientWeightTensorSpace W) : WeylModulePadicRepresentation W a (WeylModulePadicRepresentation W b x) = WeylModulePadicRepresentation W (a * b) x := by
  rw [map_mul]; rfl

lemma baseChange_comm_of_comp_eq {O A L : Type} [CommRing O] [CommRing A] [Algebra O A] [AddCommMonoid L] [Module O L]
    (F G G' : L →ₗ[O] L) (h : F ∘ₗ G = G' ∘ₗ F) (v : TensorProduct O A L) :
    F.baseChange A (G.baseChange A v) = G'.baseChange A (F.baseChange A v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp, LinearMap.comp_apply]

lemma twAct_eq {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (DworkFamily.St.Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (u : U)
    (h : ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) :
    twAct Lt A act ε u = (ε u : A) • LinearMap.baseChange A (((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict h) :=
  dif_pos h

lemma scAct_eq {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (DworkFamily.St.Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] (r : DworkFamily.St.Ql B.p) (g : PadicGeneralLinearProduct D) (h : ∀ x ∈ Lt, (r • WeylModulePadicRepresentation W g) x ∈ Lt) :
    scAct D Lt A r g = LinearMap.baseChange A (((r • WeylModulePadicRepresentation W g).restrictScalars O).restrict h) :=
  dif_pos h

lemma comm_abs {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (DworkFamily.St.Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) (A : Type)
    [CommRing A] [Algebra O A] {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (u u' : U) (r : DworkFamily.St.Ql B.p) (g : PadicGeneralLinearProduct D)
    (hpres : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) (hε : ε u' = ε u) (hact : act u' = g * act u * g⁻¹)
    (v : TensorProduct O A Lt) :
    scAct D Lt A r g (twAct Lt A act ε u v) = twAct Lt A act ε u' (scAct D Lt A r g v) := by
  by_cases hs : ∀ x ∈ Lt, (r • WeylModulePadicRepresentation W g) x ∈ Lt
  · rw [scAct_eq Lt A r g hs, twAct_eq Lt A act ε u (hpres u), twAct_eq Lt A act ε u' (hpres u')]
    simp only [LinearMap.smul_apply, map_smul, hε]
    congr 1
    refine baseChange_comm_of_comp_eq _ _ _ ?_ v
    apply LinearMap.ext; intro x; apply Subtype.ext
    show (r • WeylModulePadicRepresentation W g) (WeylModulePadicRepresentation W (act u) x.1) = WeylModulePadicRepresentation W (act u') ((r • WeylModulePadicRepresentation W g) x.1)
    rw [hact, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, coefficientRep_mul_apply, coefficientRep_mul_apply, inv_mul_cancel_right]
  · unfold scAct; rw [dif_neg hs]; simp

theorem comm_z (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (htw : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (zd w π)) t) :
    Comm D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t (normalizedActionOnCoefficients D c W0 n 𝔞 w π) := by
  intro u hu v
  have hρ : ∀ u', coefficientModuleRep D c W0 n 𝔞 cc u' = twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
      (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) u' := by
    intro u'; unfold coefficientModuleRep twRep; rw [dif_pos ⟨htw.2.1, htw.2.2⟩]; rfl
  rw [hρ, hρ]
  unfold normalizedActionOnCoefficients
  split_ifs with hp
  swap
  · simp
  have hε : inverseNebentypus D c n 𝔞 (t * u * t⁻¹) = inverseNebentypus D c n 𝔞 u :=
    inverseNebentypus_congr c n 𝔞 _ _ (blockDet_localComponent_conj_diagonal hπ ht u)
  have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
    isZ_unique (Classical.epsilon_spec ⟨_, isZ_pPart hp ht⟩) (isZ_pPart hp ht)
  exact comm_abs _ _ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) u ⟨_, hu⟩ _ _ htw.1 hε
    (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact pPart_conj _ _) v

end conj
end ArtinGaloisProofs.UOperatorCommutation
