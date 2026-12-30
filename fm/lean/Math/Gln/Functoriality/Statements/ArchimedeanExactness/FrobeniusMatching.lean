import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.FrobeniusMatchingOnModel
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open RamanujanSelberg.AlgebraicClosureModel (Φ Φ_app T T_smul T_alg)
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]

theorem norm_eq (σ : k ≃+* F) (u : AutomorphicTensorProduct.Pl k) (v : RamanujanSelberg.Pl F) (e : plE σ v = u) :
    Ideal.absNorm v.asIdeal = Nat.card (𝓞 k ⧸ u.asIdeal) := by
  subst e
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ) ?_).toEquiv).symm
  have : (plE σ v).asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingEquiv σ : 𝓞 k →+* 𝓞 F) := Ideal.ext (over_placeTransport σ v)
  rw [this]
  exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv σ : 𝓞 k →+* 𝓞 F)
    (RingOfIntegers.mapRingEquiv σ).surjective _).symm

theorem sat_at {N : ℕ} (σ : k ≃+* F) (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (j : AlgebraicClosure F ≃+* Qb)
    (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (A : AutomorphicTensorProduct.Isob k) (hM : WeilDeligneDictionary.IsGaloisRepTransport σ j r ρ) (w : SolubleTowers.PrimeWithFrobenius k) (v : RamanujanSelberg.Pl F) (e : plE σ v = w.v)
    (H : ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F)), P.IsPrime → P.under (𝓞 F) = v.asIdeal →
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → satI A (plE σ v) = (r g⁻¹).val.charpoly.roots) :
    satI A w.v = (ρ w.g).charpoly.roots := by
  have hh : ∀ x : F, (((σ.symm x : k) : Qb)) = j (algebraMap F _ x) := fun x => by
    have := hM.1 (σ.symm x)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  let ph := Φ j σ.symm hh
  let Q : Ideal (𝓞 (AlgebraicClosure F)) := w.P.comap (T j).toRingHom
  have hQ : ∀ x, T j x ∈ w.P ↔ x ∈ Q := fun x => by simp [Q, Ideal.mem_comap]
  have hp : Q.IsPrime := by
    haveI := w.hP.isPrime
    exact Ideal.comap_isPrime _ _
  have hu : Q.under (𝓞 F) = v.asIdeal := by
    ext x
    have e1 := T_alg j σ.symm hh x
    have e2 := over_placeTransport σ v (RingOfIntegers.mapRingHom (σ.symm : F →+* k) x)
    rw [e] at e2
    have e3 : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (σ.symm : F →+* k) x) = x :=
      Subtype.ext (σ.apply_symm_apply _)
    rw [e3] at e2
    rw [← e2]
    change algebraMap _ _ x ∈ Q ↔ _
    rw [← hQ, e1]
    rfl
  have hF : IsFrob k w.P (w.g⁻¹ : Gal k) := by
    have i := SolubleTowers.FrobeniusMatching.deg_zpow w.P w.hP w.mem (-1)
    have m : ((w.g⁻¹ : Gal k) : G) ∈ WW k w.P := inv_mem w.mem
    refine ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt k w.P w.hP) _ m).2).1 ?_
    have : deg k w.P ((w.g⁻¹ : Gal k) : G) = 1 := by
      simpa [w.dg] using i
    exact this
  have hq : Ideal.absNorm v.asIdeal = GaloisComparison.qq k w.P := (norm_eq σ w.v v e).trans rfl
  have hf : ∀ x : 𝓞 (AlgebraicClosure F), ph w.g⁻¹ • x - x ^ Ideal.absNorm v.asIdeal ∈ Q := fun x => by
    rw [← hQ, map_sub, T_smul j σ.symm hh, map_pow, hq]
    exact hF.2 (T j x)
  have h := H Q (ph w.g⁻¹) hp hu hf
  have e5 : (ph w.g⁻¹)⁻¹ = ph w.g := by rw [map_inv, inv_inv]
  have e4 : (r (ph w.g⁻¹)⁻¹).val = ρ w.g := by
    rw [e5]
    exact (hM.2 w.g (ph w.g) fun z => Φ_app j σ.symm hh w.g z).symm
  rw [e4, e] at h
  exact h
end ArchimedeanWeilGroup.FrobeniusMatchingOnModel
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
theorem trG : TrG := by
  intro k _ F _ _ σ N r j ρ A hM hfl hU hE
  have fin := Filter.eventually_cofinite.1 hE
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.off_place (F := k) (fin.toFinset.image (plE σ))
  refine SolubleTowers.FrobeniusMatching.matchesAlmostEverywhere_of_frobenius_eigenvalues A (fun g => (ρ g).trace) ρ hfl (fun _ => rfl) hU B fun w o i => ?_
  obtain ⟨v, e⟩ := (plE σ).surjective w.v
  have hv : ¬ ¬ _ := fun c => hB w.P w.hP o (Finset.mem_image.2 ⟨v, fin.mem_toFinset.2 c, e⟩)
  have s := FrobeniusMatchingOnModel.sat_at σ r j ρ A hM w v e (not_not.1 hv)
  rw [s, ← AutomorphicRepresentationsGL.tr_pow]
  show _ = (ρ (w.g ^ i)).trace
  rw [map_pow]
end ArchimedeanWeilGroup
end
