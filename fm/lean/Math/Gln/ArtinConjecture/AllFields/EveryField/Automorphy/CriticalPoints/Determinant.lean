import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Determinant.LubinTateCharacter
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalCondition
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem hasDet [Algebra (OO W) C] {𝔱 : ComplexChoices W D} (ov : Over C 𝔱) {𝔜 : Chain (OO W) A} {V 𝔩} (hV : RankInduction₂.IsLocal V 𝔩)
    (h : Always A fun a n b S => ∀ m, Into (𝔱.families 𝔜 a n b S) V (𝔜.pt a n) b S m) : ∃ χ : DetChar (OO W) D, IsChi C χ ∧ ∀ m, χ.ideal ≤ V m := by
  have s : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩
  have lv : ∀ᶠ S in far A, D.IsLevel A.set S := eventually_map.2 (.of_forall Subtype.prop)
  obtain ⟨S, into, lv, U⟩ := ((h s).and ((lv.and (𝔜.base 0 (2 * D.b)).eventually_isUnobstructed).filter_mono (inf_le_left : high A ≤ _))).exists
  have ex : ∀ v : DistinguishedWildPrimes D, ∃ χ : Dec v.1.1 → Ser (OO W) Unit, CriticalDeterminant.IsLT C χ ∧ ∀ g m,
      ((uB (OO W) D).c v g).det - Ser.ev _ (fun _ => (uB (OO W) D).w) (χ (cond (up v.1.1) g g⁻¹)) * ∏ i, (uB (OO W) D).δ v g i ∈ V m := by
    refine 𝔱.V.idx.surjective.forall.2 fun u => ?_
    obtain ⟨χ, c, -⟩ := 𝔱.existsUnique_chi u
    refine ⟨χ, CriticalDeterminant.isLT ov c, fun g m => ?_⟩
    have := c.det_local (𝔜.base 0 _) lv U s.le g ⟨hV.1, hV.ge, hV.flat⟩ (into m)
    rw [𝔱.V.s_eq] at this
    exact this
  choose χ lt det using ex
  refine ⟨⟨fun v g => χ v (cond (up v.1.1) g g⁻¹), ?_⟩, fun R _ _ y _ le nil H => Ideal.span_le.2 ?_, fun m => Ideal.span_le.2 ?_⟩
  · rintro v ⟨u, m⟩ g x (rfl : u = _) e
    obtain rfl := Lo.pull_iff.2 e
    refine ((lt v).par (lt ⟨_, m⟩) _).trans (congrArg (χ ⟨_, m⟩) ?_)
    simp only [Lo.up_base, cond_true]
    cases up v.1.1
    exacts [map_inv (Lo.pull v.1) g, rfl]
  · rintro _ ⟨v, g, rfl⟩
    obtain ⟨K, _, e, pin, d⟩ := H v
    exact (lt v).det le nil pin d g
  · rintro _ ⟨v, g, rfl⟩
    exact det v g m

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
