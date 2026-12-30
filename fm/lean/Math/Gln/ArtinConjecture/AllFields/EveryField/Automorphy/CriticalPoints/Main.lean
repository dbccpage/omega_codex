import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.ClosedPointJets
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.LocalSolutions
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Support
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Determinant
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem critAt [Algebra (OO W) C] {𝔱 : ComplexChoices W D} (ov : Over C 𝔱) {B : Bases (OO W) A} {𝔜 V} (un : B.Under 𝔜) (hV : RankInduction₂.IsLocal V (genericBlockIdeal (OO W) D))
    (into : Always A fun a n b S => ∀ m, Into (𝔱.families 𝔜 a n b S) V (𝔜.pt a n) b S m) {χ} (hχ : IsChi C χ)
    (H : ∀ g : ℕ → _, (∀ i, g i ∉ genericParallelLegIdeal (OO W) D) → ∃ v₀ ∈ Gen (OO W) D C, (∀ i, v₀ (g i) ≠ 0) ∧
      ∃ (N : Num (OO W) C) (y : _), N.Λ.val.comp y = v₀.comp (blockAlgHom _ D) ∧ ∀ m, Contains V χ m y) :
    ∀ᶠ S in high A, ∀ (Y) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦], Pins D Y 𝒦 →
      ∃ (E₀ : PField p) (U : Pins D Y 𝒦) (z : _), FiniteDimensional ℚ_[p] E₀ ∧ EveryFieldAutomorphy.CritAt D S E₀ (𝔱.V.Φ S) U z := by
  have s : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩
  have dp : ∀ᶠ S in far A, S.IsDeep := eventually_map.2 (.of_forall (Setting.Cls.Level.isDeep (A := A)))
  filter_upwards [into s, into_plain un hV s, (dp.and ((exists_model ov.le B).and (model_good ov.le B))).filter_mono (inf_le_left : high A ≤ _)]
  rintro S into pl ⟨dp, ex, X', cX', good⟩ Y 𝒦 _ U
  choose u hu pl using pl
  obtain ⟨f, hf, ex⟩ := ex _ (cX'.union (Set.countable_range fun m => toK _ D Empty _ (u m)))
  obtain ⟨v₀, gen, ne, N, y, ey, con⟩ := H f hf
  obtain ⟨z, g, ez, w0, ⟨M⟩⟩ := ex v₀ gen ne
  obtain ⟨fl, par, tri, ord⟩ := good z ⟨g.fin, g.le, fun a h => g.out a (.inl h)⟩ M
  obtain ⟨U, hU⟩ := exists_carried U
  obtain ⟨E₀, fd, ph⟩ := phi ov dp
  have hz := holds hχ (Subtype.ext ((DFunLike.congr_fun ey _).trans w0)) con
  rw [ey, ← ez] at hz
  refine ⟨E₀ ⊔ IntermediateField.normalClosure ℚ_[p] 𝒦 (PadicAlgCl p), U, _, inferInstance, par, tri, ord Y 𝒦 U hU, fun E le L P w ρ m b₀ sol _ _ ez w0 tri tie tr b => ?_⟩
  obtain ⟨δ, mk, eδ, j⟩ := jetsOn ov.le (le_sup_right.trans le) M hz (I := 𝔱.families 𝔜 0 _ 0 S)
    (fun m => ⟨u m, mt (g.out _ (.inr ⟨m, rfl⟩)) (hu m), fun r h => pl m r (into m h)⟩) hU sol ez w0 fl tri tie tr
  have := ph E (le_sup_left.trans le) L P _ _ _ b₀ sol mk j b
  simp only [EveryFieldAutomorphy.Sup₂.SupportContains, eδ] at this
  exact this

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
