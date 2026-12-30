import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.IsogenyTransport
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.LevelSubgroup
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS

theorem multiplier_of_lineBundle_iso {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} {M : X.A.Modules} {N : Y.A.Modules} (hM : Inv M)
    (hN : Inv N) (θ : Hom X Y) (t : ℕ) (h : LocallyIsomorphicOnBase X (pb (Hom.m θ) N) (tp M t)) :
    Mult (_root_.UnitaryShimuraModels.Cl.cl M hM) (_root_.UnitaryShimuraModels.Cl.cl N hN) θ t := by
  have hs := _root_.UnitaryShimuraModels.Obj.sameCl_of_lIso_of_inv (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ hN) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower hM t) h
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ hN) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower hM t)] at hs
  intro T s x y
  have := hs T s x y
  rwa [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ hN, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app, _root_.UnitaryShimuraModels.Cl.cl_tensorPower hM, _root_.UnitaryShimuraModels.Cl.bil_nsmul] at this

theorem nsmul_val_congr {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {T : SmallScheme₄} {t t' : T ⟶ Sp R} (h : t = t')
    {x : X.Pt t} {x' : X.Pt t'} (hx : x.1 = x'.1) (n : ℕ) : (n • x).1 = (n • x').1 := by
  subst h; have : x = x' := Subtype.ext hx; subst this; rfl

variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem eta_eq {X : AbS Ω D.g} {ι : D.O →+* End X} {M : X.A.Modules} {t : ℕ} (μ : Mark D X ι M t) {y z : D.V}
    (h : y - z ∈ D.Λ) : μ.η y = μ.η z := by
  rw [← sub_eq_zero, ← map_sub]; exact (μ.ker _).2 h

theorem exists_attached_isogeny (hL : HeckeTypeLattices) (hO : IsogenyOfLocalElementCharZero) (lw : LocalDataAtPlace₂ D L w v) (i : Lev D) {j : ℕ} (hj : j ≤ 4)
    (p p' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) (δ : LocalGL4 v) (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) (hr : Rel (lw.inc δ) p p')
    (hu : IsImageAtLevel₃ i p u) (hu' : IsImageAtLevel₃ i p' u') : ∃ φ, IsAttachedIsogeny₂ L.l (lw.inc δ) p p' u u' φ := by
  unfold HeckeTypeLattices at hL; unfold IsogenyOfLocalElementCharZero at hO
  obtain ⟨θ, hθ⟩ := hu
  obtain ⟨θ', hθ'⟩ := hu'
  have hb : IsBoundedDenominator₂ L.l 1 δ := ((hL E v L.l lw.deg).2.1 j hj δ hδ).1
  obtain ⟨φ₀, -, hφ₀⟩ := (hO k D L w E v lw Ω s p p' δ 1 hr hb).1
  obtain ⟨θi, h1, -⟩ := inv_ex θ hθ.1
  refine ⟨Hom.comp θ' (Hom.comp φ₀ θi), θ, θ', hθ, hθ', fun y => ?_⟩
  rw [Hom.comp_app, Hom.comp_app, ← Hom.comp_app θi θ, h1, app_id, hφ₀, pow_one]
