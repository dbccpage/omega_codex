import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
set_option autoImplicit false
open Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NearFormParameters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicParameterComparison

variable {F : Type} [Field F] [NumberField F]

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem conj_eq {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : B * X.val = X.val * A) :
    B = X.val * A * X⁻¹.val := by
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

theorem iso_symm {V U : LocalCorrespondence.WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · rw [conj_eq X hN, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [conj_eq X (hρ w), ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

theorem fix_of_inv {V : LocalCorrespondence.WD x n} (h : V.inv = ⊤) (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) (z : Fin n → ℂ) :
    Matrix.mulVec (V.ρ w) z = z := by
  have hz : z ∈ V.inv := h ▸ Submodule.mem_top
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
  have := hz w hw
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this

theorem unr_of_iso {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (hV : V.Unr) : U.Unr := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨?_, ?_⟩
  · rw [conj_eq X hN, hV.1]
    simp
  · rw [eq_top_iff]
    intro y _
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    intro w hw
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, conj_eq X (hρ w), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, fix_of_inv hV.2 w hw, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem charpoly_eq_of_iso₄ {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (w : x.W) :
    (U.ρ w).charpoly = (V.ρ w).charpoly := by
  obtain ⟨X, -, hρ⟩ := h
  rw [conj_eq X (hρ w)]
  have := Matrix.charpoly_units_conj X (V.ρ w)
  rwa [← Matrix.coe_units_inv] at this

end wd

theorem rep_sat {n : ℕ} {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) {φ0 : RamanujanSelberg.G F n → ℂ} (hm : φ0 ∈ π.V) (h0 : φ0 ≠ 0)
    {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (hs : RamanujanSelberg.Sat v φ0 a) : π.HasSatakeParameters v a := by
  have hW : π.W = ⊥ := hc.2.1
  refine ⟨hs.1, φ0, hm, by rw [hW]; simpa using h0, fun k hk => funext fun g => hs.2.1 k hk g,
    fun ϖ hϖ i hi => ?_⟩
  rw [hW, Submodule.mem_bot, sub_eq_zero]
  funext g
  simp [hs.2.2 ϖ hϖ i hi g]

theorem sat_congr {n : ℕ} {π π' : AutomorphicRepresentation.Rep F n} (hV : π.V = π'.V) (hW : π.W = π'.W) {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (h : π.HasSatakeParameters v a) : π'.HasSatakeParameters v a := by
  obtain ⟨h1, φ, hm, hw, hk, hh⟩ := h
  exact ⟨h1, φ, hV ▸ hm, hW ▸ hw, hk, fun ϖ hϖ i hi => hW ▸ hh ϖ hϖ i hi⟩

theorem satake_of_mem_span (L : Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (f : RamanujanSelberg.Form F) (π : AutomorphicRepresentation.Rep F f.n) (hR : RepOf f π)
    {ψ : RamanujanSelberg.G F f.n → ℂ} (hψ : ψ ∈ SatakeSpan f.φ) (h0 : ψ ≠ 0) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (hsat : RamanujanSelberg.Sat v ψ a) : π.HasSatakeParameters v a := by
  obtain ⟨hc, -, hae⟩ := hR
  have hs : Sph f.φ := hae.mono fun u hu => hu.elim fun b hb => ⟨b, hb.1⟩
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 f.cusp.ne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem f.cusp hs hg0 hψ
  obtain ⟨⟨hcψ, -⟩, -⟩ := ArtinGaloisProofs.F8B_cen.cen_main f.cusp hs hψ h0
  obtain ⟨πA, -, hL⟩ := RamanujanSelberg.down F ⟨f.n, f.pos, ψ, hcψ⟩
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F f.n
  obtain ⟨ρ, hof⟩ := L2.auxiliaryHypotheses₃.up F f.n e he f.pos πA
  obtain ⟨hρc, -, -, -, -, hρs, -⟩ := L2.auxiliaryHypotheses₃.of F f.n e he f.pos ρ πA hof
  have hρ : ∀ u b, RamanujanSelberg.Sat u ψ b → ρ.HasSatakeParameters u b := fun u b hb =>
    (hρs u b).2 ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n ψ πA u hL).1 b hb)
  have hV : π.V = ρ.V := L.ck.1.2.2.1 F f.n π ρ hc hρc (by
    filter_upwards [hae, G.sat] with u hu hg
    obtain ⟨b, hb, hπb⟩ := hu
    exact ⟨b, hπb, hρ u b (hg b hb)⟩)
  exact sat_congr hV.symm (hρc.2.1.trans hc.2.1.symm) (hρ v a hsat)

theorem self_mem_span_of_spherical₂ (f : RamanujanSelberg.Form F) (hs : Sph f.φ) : f.φ ∈ SatakeSpan f.φ :=
  Submodule.subset_span ⟨hs, f.cusp, Eventually.of_forall fun _ _ h => h⟩

theorem near_sat (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) (hN : ArtinGalois.Pair.Near f g) :
    ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ RamanujanSelberg.Sat v g.φ a := by
  have hN' : ∀ᶠ v in cofinite, ∀ m, 0 < m → cuspFormDatum f v m = cuspFormDatum g v m := hN
  filter_upwards [hf, hg, hN'] with v hfa hgb hv
  obtain ⟨a, ha⟩ := hfa
  obtain ⟨b, hb⟩ := hgb
  refine ⟨a, ha, ?_⟩
  have e : a = b := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hb)
    fun m hm => by
      have := hv m hm
      simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hb] at this
      exact this
  exact e ▸ hb

end ArtinGaloisProofs.NearFormParameters
