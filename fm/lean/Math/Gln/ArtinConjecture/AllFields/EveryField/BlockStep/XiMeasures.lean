import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.EulerFactorValue.Nonvanishing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MeasuresModuloTorsion.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LevelGroup.TransitionMaps
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T T' : F.Lev} {O O' : Type} [CommRing O] [CommRing O']

theorem toG_eq_one_iff {g} : toG T g = 1 ↔ IsOfFinOrder (T.toCl g) := ArtinAllFieldsProofs.LevelGroupCoordinates.toG_eq_one_iff_isOfFinOrder
theorem exists_lower (le : T ≤ T') : ∃ π : ClassGroupModTorsion T' →ₜ* ClassGroupModTorsion T, ∀ g, π (toG T' g) = toG T g :=
  let ⟨π, h⟩ := ArtinAllFieldsProofs.LevelGroupCoordinates.exists_lower le
  ⟨π, fun g => (h _).trans (congrArg (ClassGroupModTorsion.mk T) (Fld.Lev.Sd.lower_toCl le g))⟩

variable (T) in
theorem exists_coords : ∃ r ≥ 2, ∃ c : ClassGroupModTorsion T ≃ₜ* Multiplicative (Fin r → ℤ_[p]), ∀ (A : Type) [CommRing A] [PComplete p A],
    ∃ e : Iwasawa A (ClassGroupModTorsion T) ≃ₐ[A] MvPowerSeries (Fin r) A, ∀ i, e (of A (c.symm (.ofAdd (Pi.single i 1)))) = 1 + .X i := ArtinAllFieldsProofs.LevelGroupCoordinates.exists_coords T

theorem IsDeepModulus.zeta (h : IsDeepModulus S T) (l : S.Large) : ¬ (p : Iwasawa ℤ_[p] (ClassGroupModTorsion T)) ∣ push _ (ClassGroupModTorsion.mk T) T.zeta := ArtinAllFieldsProofs.LevelGroupCoordinates.not_dvd_push h l

variable [CA.IsCNL O] [PComplete p O] [CA.IsCNL O'] [PComplete p O'] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ}

theorem xi_map (h : ρ.IsRep O T.set) (f : O →+* O') [IsLocalHom f] : Associated (xi T (ρ.map f)) (mapCoeff _ f (xi T ρ)) :=
  ArtinAllFieldsProofs.MeasuresModuloTorsion.xi_map h f

theorem xi_add (h : ρ.IsRep O T.set) {w} (hw : w ∉ T) {φ : F.G} (fr : w.IsFrob F.G φ) {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (e : ∀ g, π (toG _ g) = toG T g) :
    Associated (push O π (xi _ ρ)) ((1 - ρ.twistBy (toG T) φ).det * xi T ρ) :=
  ArtinAllFieldsProofs.MeasuresModuloTorsion.xi_add h hw fr e

theorem IsPair.exists_shift (h : IsPair S ρ χ) (le : S ≤ T) : ∃ e : Iwasawa O (ClassGroupModTorsion T) ≃ₐ[O] Iwasawa O (ClassGroupModTorsion T),
    (∀ μ l, CyclicPatchedModules.IsLetter l → CyclicPatchedModules.integ (e μ) l = CyclicPatchedModules.integ μ fun g => l g * χ⁻¹ g.out) ∧
    Associated (e (xi T (MatRep.ofChar χ))) (mapCoeff _ (padicIntHom p O) (push _ (ClassGroupModTorsion.mk T) T.zeta)) := by
  obtain ⟨π, hπ⟩ := exists_lower le
  exact ArtinAllFieldsProofs.MeasuresModuloTorsion.exists_shift (by simp [h.char]) h.small
    fun g hg => h.level g (by rw [← hπ, hg, map_one])

theorem IsPair.exists_eval (h : IsPair S ρ χ) (le : S ≤ T) : ∃ e : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O, (∀ g, e (of O (toG T g)) = χ⁻¹ g) ∧ (∀ μ, der χ μ 1 = e μ) ∧
    ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ D : Iwasawa O (ClassGroupModTorsion T) →ₗ[O] O, (∀ μ, der χ μ (fun g => (η (toG T g)).toAdd) = D μ) ∧
      ∀ μ ν, D (μ * ν) = D μ * e ν + e μ * D ν := by
  obtain ⟨π, hπ⟩ := exists_lower le
  exact ArtinAllFieldsProofs.XiDerivativeEvaluation.exists_eval h.char h.small fun g hg => h.level g (by rw [← hπ, hg, map_one])

theorem IsGood.simple [IsDomain O] (g : IsGood S T ρ χ) (h : IsPair S ρ χ) (z : der χ (xi S ρ) 1 = 0) (s : Smooth χ (xi S ρ)) :
    der χ (xi T ρ) 1 = 0 ∧ Smooth χ (xi T ρ) := by
  refine S.induction_add (P := fun V => der χ (xi V ρ) 1 = 0 ∧ Smooth χ (xi V ρ)) g.le ⟨z, s⟩ fun V le _ w wT wV ih => ?_
  obtain ⟨φ, fr⟩ := w.exists_isFrob F.K
  obtain ⟨π₀, h₀⟩ := exists_lower le
  obtain ⟨π, hπ⟩ := exists_lower (V.le_add w)
  have hT : ∀ g, toG V g = 1 → χ g = 1 := fun g hg => h.level g (by rw [← h₀, hg, map_one])
  exact ArtinAllFieldsProofs.XiDerivativeEvaluation.simple_up h.char h.small hT π hπ (xi_add (h.rep.mono le) wV (φ := ⟨φ, fr.mem⟩) fr hπ)
    (ArtinAllFieldsProofs.XiDerivativeEvaluation.der_euler_ne h.char h.small hT (g.euler w wT (fun a => wV (le a)) ⟨φ, fr.mem⟩ fr)) ih.1 ih.2

end ArtinAllFields.EF.BlockStep₂
