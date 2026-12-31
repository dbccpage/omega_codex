import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Zeros
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.MeasureDerivative.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.GoodModulus
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Restriction
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Divisor
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.AtZero
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {Λ O k k' : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k] [Field k']

theorem IsFibre.map [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {Z : ZetaOperators h F Λ} {f : Λ →+* k} (fib : IsFibre S Z f) (a : Λ →+* O) [IsLocalHom a] {j : k →+* k'} {f' : O →+* k'}
    (e : ∀ c, f' (a c) = j (f c)) : IsFibre S (fun T => (Z T).map (mapCoeff _ a)) f' := by
  have hat : ∀ {A : Type} [CommRing A] (φ : k' →+* A) {T : F.Lev} (l : LocallyConstant (ClassGroupModTorsion T) ℤ),
      ZetaOperators.at_ (fun T => (Z T).map (mapCoeff _ a)) (φ ∘ f') l = Z.at_ ((φ.comp j) ∘ f) l := fun φ T l =>
    Matrix.ext fun i i' => by simp [ZetaOperators.at_, ArtinAllFieldsProofs.MeasureDerivativeBaseChange.integral_mapCoeff a, e]
  have hmap : ∀ {T : F.Lev} (l : LocallyConstant (ClassGroupModTorsion T) ℤ),
      ZetaOperators.at_ (fun T => (Z T).map (mapCoeff _ a)) f' l = j.mapMatrix (Z.at_ f l) := fun {T} l =>
    Matrix.ext fun i i' => by simp [ZetaOperators.at_, ArtinAllFieldsProofs.MeasureDerivativeBaseChange.integral_mapCoeff a, e]
  constructor
  · obtain ⟨ℋ, comm, eul⟩ := fib.euler
    refine ⟨j.mapMatrix '' ℋ, ?_, fun T hT w hw hTw φ fr => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, fun ν => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact ((comm x hx).1 y hy).map j.mapMatrix
      · rw [hmap]
        exact ((comm x hx).2 ν).map j.mapMatrix
    · obtain ⟨m, c, h0, hc⟩ := eul T hT w hw hTw φ fr
      refine ⟨m, fun i => ⟨j.mapMatrix (c i).1, _, (c i).2, rfl⟩, ?_, fun l l' hl => ?_⟩
      · exact (congrArg j.mapMatrix h0).trans (map_one _)
      · simp only [hmap, hc l l' hl, map_sum, map_mul]
  · intro T hT η A _ j₂ g hg
    obtain ⟨u, v, huv⟩ := fib.mirror T hT η A (j₂.comp j) (g.comp (mapCoeff _ a))
      (fun c => by simp [hg, e])
    refine ⟨u, v, fun x y hx => ?_⟩
    have hl : ZetaOperators.at_ (fun T => (Z T).map (mapCoeff _ a)) (T := T) (j₂ ∘ f') = Z.at_ ((j₂.comp j) ∘ f) :=
      funext fun l => hat j₂ l
    simp only [hl]
    simpa only [Matrix.map_map, Function.comp_def, RingHom.coe_comp, RingHom.comp_apply, ArtinAllFieldsProofs.MeasureDerivativeBaseChange.mapCoeff_integ] using huv x y hx

theorem no_pole [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
    (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (pair : IsPair S ρ χ) (reg : IsReg S ρ χ g) (sp : (ρ g).charpoly.Splits)
    (zero : der χ (xi S ρ) 1 = 0) (sm : Smooth χ (xi S ρ)) {Z : ZetaOperators h F O} (fib : IsFibre S Z (algebraMap O k)) {c : k} (hc : c ≠ 0)
    {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} (hμ : ∀ T, IsDeepModulus S T → Associated (μ T) (xi T ρ)) {e}
    (idem : IsIdem p (fun ν : Name S => c • Z.at_ (algebraMap O k) ν.l) (fun ν => algebraMap O k (integral (μ ν.T) ν.l)) {ν | IsGood S ν.T ρ χ} e)
    {A : Type} [CommRing A] {j : k →+* A} {x : Iwasawa O (ClassGroupModTorsion S) →+* A} (hj : ∀ a, x (algebraMap O _ a) = j (algebraMap O k a)) (loc : ∀ b, der χ b 1 ≠ 0 → IsUnit (x b)) :
    let ε := (evalWords id (fun ν : Name S => c • Z.at_ (algebraMap O k) ν.l) e).map j
    ε * (Z S).map x * ε ∣ ε * (Z S).map x := by
  intro ε
  have H : ArtinAllFieldsProofs.NoPoleAtZeros.Hyp S ρ χ g Z c μ e := ⟨f1, large, deep, pair, reg, sp, zero, sm, fib, hc, hμ, idem⟩
  obtain ⟨T₀, good₀, sup₀⟩ := ArtinAllFieldsProofs.NoPoleAtZeros.bound H
  obtain ⟨T, hT, goodT, hz⟩ := exists_zeros f1 large deep pair reg sp zero sm good₀
  have sup : ∀ w ∈ e.support, ∀ ν ∈ w, ν.T ≤ T := fun w hw ν hν => le_trans (sup₀ w hw ν hν) hT
  have regT : ArtinAllFieldsProofs.NoPoleAtZeros.RegAt T Z (evalWords id (ArtinAllFieldsProofs.NoPoleAtZeros.lets Z c) e) χ := by
    apply ArtinAllFieldsProofs.NoPoleAtZeros.divisor H goodT
    intro ν hν
    obtain ⟨χ', pairT, hν', zeroT, w, hw, goodw, smw, φ, fr, ez⟩ := hz ν hν
    exact ⟨χ', pairT, hν', zeroT, fun sep => ArtinAllFieldsProofs.NoPoleAtZeros.at_zero H goodT sup pairT zeroT sep hw goodw smw fr ez⟩
  exact ArtinAllFieldsProofs.NoPoleAtZeros.restrict H goodT regT A j x hj loc

end ArtinAllFields.EF.BlockStep₂
