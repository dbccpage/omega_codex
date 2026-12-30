import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.MeasureRelations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FinitePoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} [CharZero k] {u : 𝔷.Units n S} {x y z : (𝔷.zetaAlphabet r S).L → k}

theorem Times'.eq_zero (dp : S.IsDeep) {g} (h : Times' u g 0 y z) : z = 0 := by
  obtain ⟨B, _, _, φ, f, _, -, -, -, h⟩ := h
  funext ⟨⟨κ, T, U, g, j⟩, ok⟩
  obtain ⟨m, x, x', μ, μ', a, -, c⟩ := h κ T
  refine (c U g j ok).trans ((Fintype.sum_prod_type_right _).trans (Finset.sum_eq_zero fun i _ => ?_))
  simp only [mul_right_comm _ (x' i), ← Finset.sum_mul, mul_right_comm _ (μ _)]
  rw [MeasureRelations.rel_meas φ fun g j => (a U g j ⟨ok.le, ok.reg, fun _ => ZetaOperatorFamily.isLetter dp ok.le⟩).symm, zero_mul]

theorem Times'.times (dp : S.IsDeep) {C : Cut n} {g : C.𝕋₃ (OO W) D.K →+* k} (h : Times' u ((g.comp (C.in₀ _ _).toRingHom).comp (𝔱.fr n S).ι) x y z)
    (ker : rel₀ _ n S ≤ RingHom.ker (g.comp (C.in₀ _ _).toRingHom)) (pr : C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g) {t : Test} {j j'}
    (o : (𝔱.fr C.k S).Occurs (t.tower C.k b S 𝔱) (g.comp (C.in₁ _ _).toRingHom) j)
    (o' : (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j') : ZetaOperatorFamily.Times u g x y z := by
  have := MeasureRelations.noeth dp ker pr o o'
  obtain ⟨Q, _, cnl, π, ψ, su, inj, e⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : ArtinSoluble.CA.IsCNL Q) (π : C.𝕋₃ (OO W) D.K →+* Q) (ψ : Q →+* k),
      Function.Surjective π ∧ Function.Injective ψ ∧ ψ.comp π = g :=
    ⟨_, _, Ser.isCompleteNoetherianLocal_series_quotient (RingHom.ker_ne_top g), Ideal.Quotient.mk _, g.kerLift, Ideal.Quotient.mk_surjective, g.kerLift_injective, RingHom.ext fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : OO (𝔱.fr n S).Λ →+* Q, ∀ a, F a = π (C.in₀ _ _ ((𝔱.fr n S).ι a)) := ⟨(π.comp (C.in₀ _ _).toRingHom).comp (𝔱.fr n S).ι, fun _ => rfl⟩
  have lo : IsLocalHom F := ⟨fun a u => by
    obtain ⟨e, E⟩ := (𝔱.fr n S).exists_equiv
    rw [hF, E] at u
    exact IsUnit.of_map e a ((Ser.isLocalHom_ser _).1 _ ((Ser.isLocalHom_ser _).1 _ ((IsLocalHom.of_surjective π su).1 _ u)))⟩
  refine ⟨Q, _, cnl, π, ψ, F, lo, su, inj, e, hF, fun κ T => ?_⟩
  obtain ⟨B, _, _, φ, f, _, fin, -, E, h⟩ := h
  obtain ⟨m, x, x', μ, μ', a, b, c⟩ := h κ T
  obtain ⟨m, y, y', ν, ν', H⟩ := MeasureRelations.descend f fin φ x x' μ μ' (glob (wildLev D.K) T (u κ).1)
  have k (a) : φ (f a) = ψ (F a) := by rw [hF, ← RingHom.comp_apply φ, E, ← e]; rfl
  have gl {A B : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing B] [ArtinSoluble.CA.IsCNL B] (f : A →+* B) [IsLocalHom f] (b) :
    measureRingMap f (glob (wildLev D.K) T b) = glob (wildLev D.K) T (measureRingMap f b) := (ArtinSoluble.Iwasawa.push_mapCoeff ..).symm
  simp only [k, ← MeasureRelations.coeff_measureMap_apply F, RingHom.map_mul, gl] at H
  exact ⟨m, y, y', fun i => measureRingMap F (ν i), fun i => measureRingMap F (ν' i), fun U g j h => (a U g j h).trans (H U g j).1, fun U g j h => (b U g j h).trans (H U g j).2.1,
    fun U g j h => (c U g j h).trans (H U g j).2.2⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
