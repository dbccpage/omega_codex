import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ArcCentrePoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ArcThroughCentre
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.MatrixFamilyMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem arc_locus [Big D W] (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W (2 * D.b) S) (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S)), z.IsGen →
    ∀ (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C), Function.Injective e → IsPoint e →
      (∀ c : W, e (algebraMap (OO W) (𝕆 (OO W)) (MC.const W (OO W) c)) = algebraMap ℂ_[p] C (Ints.e c)) →
    ∀ f ∉ 𝔅.P a _ 0 S, ∀ g₀ ∉ centreOf 𝔅 a S, ∃ α : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C⟦X⟧,
      𝔅.P a _ 0 S ≤ RingHom.ker α ∧ α f ≠ 0 ∧ ctr α g₀ ≠ 0 ∧ centreOf 𝔅 a S ≤ RingHom.ker (ctr α) ∧
      α.comp (algebraMap (OO W) _) = (PowerSeries.C : C →+* C⟦X⟧).comp (e.comp (algebraMap (OO W) (𝕆 (OO W)))) ∧
      (∀ i, ctr α ((uP (OO W) D Empty _).t i) = 0) ∧ (∀ i, α ((uP (OO W) D Empty _).t i) ≠ 0) ∧
      ((Ideal.Quotient.mk (RingHom.ker (ctr α))).comp (algebraMap (OO W) (PlainUniversalRingEmpty (OO W) D (2 * D.b)))).Finite ∧
      (∀ r n, ‖PowerSeries.coeff n (α r)‖ ≤ 1) ∧
      (∀ r ∈ maximalIdeal (PlainUniversalRingEmpty (OO W) D (2 * D.b)), ‖PowerSeries.constantCoeff (α r)‖ < 1) ∧
      ∀ (ι₀ : z.R →+* C⟦X⟧) (φ : C⟦X⟧ →+* C⟦X⟧), ι₀.comp z.s.toRingHom = φ.comp α →
        (∀ g, PowerSeries.constantCoeff (φ g) = PowerSeries.constantCoeff g) → (∀ c, φ (PowerSeries.C c) = PowerSeries.C c) →
      (∀ a : Matrix (Fin D.N) (Fin D.N) C, a ∈ Submodule.span C (Set.range fun g => ((z.sol.x g).y).map (ctr ι₀))) ∧
      ∀ u : D.B.PrimesAboveP D.K.K, D.B.place u.emb ∈ D.V →
        (∀ dual i g, ι₀ (An.chars 𝔣 z.g u dual i g) = PowerSeries.C (ctr ι₀ (An.chars 𝔣 z.g u dual i g))) ∧
        IsOrd ((cpt ((z.rep !An.inP u).map ι₀) u).map PowerSeries.constantCoeff) D.h ∧
        V2 ((cpt ((z.rep !An.inP u).map ι₀) u).map PowerSeries.constantCoeff) ⊤ (D.h 0 - D.h ⊤) ∧
        ∃ J : Matrix _ _ C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧
          ∀ g, J * cpt ((z.rep !An.inP u).map ι₀) u g = (cpt ((z.rep !An.inP u).map ι₀) u g).map (PowerSeries.C ·.constantCoeff) * J := by
  filter_upwards [arc_point (𝔫 := 𝔫) 𝔅 a, arc_through (𝔫 := 𝔫) 𝔅 a] with S hPt hTh
  intro 𝔣 z hz C e einj epoint econst f hf g₀ hg₀
  obtain ⟨h, hh, hthr⟩ := hTh 𝔣 z hz f hf
  obtain ⟨q, hqc, hqT, hqW, hqt, hqfin, hq1, hqm, hqrest⟩ :=
    hPt 𝔣 z hz C e einj epoint econst {g₀, h} (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hg₀
      · rw [Finset.mem_singleton.mp hx]; exact hh)
  obtain ⟨α, hαq, hαP, hαf, hαW, hαt, hα1, hαu⟩ :=
    hthr C e einj epoint econst q hqc (hqT h (by simp)) hqW hqt hqfin hq1 hqm
  have hαq' : ∀ r, PowerSeries.constantCoeff (α r) = q r := fun r => RingHom.congr_fun hαq r
  refine ⟨α, hαP, hαf, ?_, ?_, ?_, ?_, hαt, ?_, hα1, ?_, ?_⟩
  · show PowerSeries.constantCoeff (α g₀) ≠ 0
    rw [hαq']
    exact hqT g₀ (by simp)
  · rw [hαq]
    exact hqc
  · rw [hαW, hqW]
  · intro i
    show PowerSeries.constantCoeff (α _) = 0
    rw [hαq']
    exact hqt i
  · rw [hαq]
    exact hqfin
  · intro r hr
    rw [hαq']
    exact hqm r hr
  intro ι φ hιφ hcc hC
  have hιs : ∀ x, ι (z.s x) = φ (α x) := fun x => RingHom.congr_fun hιφ x
  have hq' : (ctr ι).comp z.s.toRingHom = q := by
    ext x
    show PowerSeries.constantCoeff (ι (z.s x)) = q x
    rw [hιs, hcc, hαq']
  obtain ⟨hspan, hord⟩ := hqrest (ctr ι) hq'
  refine ⟨hspan, fun u hu => ?_⟩
  obtain ⟨hch, J, hJ1, hJ⟩ := hαu u hu
  obtain ⟨hO, hV⟩ := hord u hu
  have L1 : (cpt ((z.rep !An.inP u).map ι) u).map PowerSeries.constantCoeff = cpt ((z.rep !An.inP u).map (ctr ι)) u :=
    MonoidHom.ext fun g => Matrix.ext fun i k => rfl
  refine ⟨fun dual i g => ?_, L1 ▸ hO, L1 ▸ hV, ?_⟩
  · show ι (z.s (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g)) =
      PowerSeries.C (PowerSeries.constantCoeff (ι (z.s (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g))))
    rw [hιs, hch dual i g, hC]
    simp
  ·
    set d := !An.inP u with hd
    let F : D.K.G → Matrix (Fin D.N) (Fin D.N) z.R := fun x => Gal.toMat z.sol.t (cond d (z.sol.x x⁻¹).yᵀ (z.sol.x x).y)
    have hrep : z.rep d = asHom F := rfl
    by_cases hF : ∃ ψ : D.K.G →* Matrix (Fin D.N) (Fin D.N) z.R, ⇑ψ = F
    · have hρ : ∀ x, z.rep d x = F x := by
        intro x
        rw [hrep, asHom, dif_pos hF]
        exact congrFun hF.choose_spec x
      have key : ∀ g : u.K.fixingSubgroup, cpt ((z.rep d).map ι) u g =
          (Gal.toMat (α ∘ (uP (OO W) D Empty _).t) (cond d (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)⁻¹).y.map α)ᵀ
            (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α))).map φ := by
        intro g
        show ((z.rep d) ((D.B.loc D.K.K u.emb).toMonoidHom g)).map ι = _
        rw [hρ, toMat_cond_map α φ]
        show (Gal.toMat (z.s.toRingHom ∘ (uP (OO W) D Empty _).t) (cond d (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)⁻¹).y.map z.s.toRingHom)ᵀ
            (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map z.s.toRingHom))).map ι = _
        rw [toMat_cond_map z.s.toRingHom ι, hιφ]
      refine ⟨J.map φ, ?_, fun g => ?_⟩
      · rw [Matrix.map_map]
        have : (PowerSeries.constantCoeff ∘ φ) = PowerSeries.constantCoeff := funext hcc
        rw [this, hJ1]
      · rw [key g, ← Matrix.map_mul, hJ g, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
        congr 2
        funext x
        simp only [Function.comp_apply, hC, hcc]
    · have h1 : ∀ x, z.rep d x = 1 := by
        intro x
        rw [hrep, asHom, dif_neg hF]
        rfl
      have h2 : ∀ g : u.K.fixingSubgroup, cpt ((z.rep d).map ι) u g = 1 := by
        intro g
        show ((z.rep d) ((D.B.loc D.K.K u.emb).toMonoidHom g)).map ι = 1
        rw [h1]
        exact Matrix.map_one _ (map_zero ι) (map_one ι)
      refine ⟨1, Matrix.map_one _ (map_zero _) (map_one _), fun g => ?_⟩
      rw [h2 g, Matrix.map_one _ (by simp) (by simp)]

end ArtinAllFieldsProofs.ArcExistence
