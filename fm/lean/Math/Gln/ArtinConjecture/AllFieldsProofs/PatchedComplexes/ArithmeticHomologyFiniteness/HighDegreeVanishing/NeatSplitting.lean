import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.LatticeDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.FreeActionOnLattices
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.ModuloRadical
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem chain_splitting_of_isNeatOff (N s : ℕ) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] [IsSt p R] (S : Set (Pl K)), IsLev p S → S.ncard ≤ s →
    ∀ {A : Set (Pos K)}, (A = ∅ ∨ A = .univ) → ∀ V : Rep.{0} R (GA K N), IsMod S V →
    ∀ (U' : Subgroup (GA K N)), IsLevelSubgroup p U' → IsNeatOff S U' → ∀ i < -(e : ℤ),
      ArtinAllFields.OperatorCalculus.RankAt (.id R) (𝟙 (X.valid_sys (S := S) (U := U') (π := indSub (idRel N R S) V) (A := A)).isDifferentialGraded₂.cx) i 0 := by
  obtain ⟨B, hB⟩ := ArtinAllFields.Cx.OfFin.exists_bound N (N + 1) s (deg K)
  refine ⟨B, fun R _ st S lev hs A hA V hV U' lv neat i hi => ?_⟩
  have : IsLocalRing R := st.isLocal
  have : IsArtinianRing R := st.artinian
  obtain ⟨k, hk⟩ := st.nil
  have hk' : ((p ^ k : ℕ) : R) = 0 := by push_cast; exact hk
  letI : Algebra ℤ_[p] R := ((ZMod.castHom (ringChar.dvd hk') R).comp (PadicInt.toZModPow k)).toAlgebra
  have : Module.Projective R (X.sys (coef S U' (indSub (idRel N R S) V)) A).Ch := CoefficientLatticeDecomposition.proj_chains X lv V hV
  have hex : ∀ n > (B : ℤ), ArtinAllFields.Ch.ExactAt (X.sys (coef S U' (indSub (idRel N R S) (CoefficientLatticeDecomposition.quotRep V (Ring.jacobson R)))) A).Ch n :=
    hB p K R _ X S lev st.nil hs le_rfl U' _ A lv (by obtain rfl | rfl := hA <;> exact fun _ m _ _ => m)
      fun Δ fin _ n hn => CoefficientLatticeDecomposition.exactAt_res_of_neat_level X lev lv neat hA Δ (by omega)
  obtain ⟨h, dh, hh⟩ := ArtinAllFields.Cx.Bd.exists_contraction (R₀ := R) (B := B) (X.valid_sys (S := S) (U := U') (π := indSub (idRel N R S) V) (A := A)).isDifferentialGraded₂
    fun n hn x hx hdx => CoefficientLatticeDecomposition.exact_mod_of X V _ lv ⟨hV.1, hV.3⟩ (hex n hn) x hx hdx
  exact CoefficientLatticeDecomposition.rankAt_of_htpy _ h dh i (hh (-i) (by omega))

end ArtinAllFieldsProofs.NeatLevelResolution
