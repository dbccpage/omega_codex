import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeBound
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ConjugateSequences
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.IntegerApproximation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.AbstractLattice
set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG
noncomputable section
namespace ArtinGaloisProofs.BoundedAbstractLattice

theorem tt_fin (U : At) : Module.Finite (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT := by
  have hO := ArtinGalois.Fam.coefficientRingProperties_holds
  have hS : ArtinGalois.Fam.WeightRingProperties := by
    letI : ArtinGalois.Fam.CanP := ⟨fun _ _ _ _ => True⟩
    exact ArtinGalois.Fam.weightRingImplication_holds hO
  obtain ⟨hd, hn, hi, -⟩ := ArtinGaloisProofs.AnchorFamilyExistence.srRing (D := U.Gr.D) (c := U.c) hO hS
  have := hd
  have := hn
  have := hi
  have := U.Gr.fam.fin
  haveI : CharZero (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) :=
    (U.Gr.fam.x0.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.A)).charZero
  obtain ⟨h1, -⟩ := ArtinGaloisProofs.AnchorFamilyExistence.closure_props (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.A U.Gr.fam.inj
  have := h1
  let g : integralClosure U.Gr.fam.A (FractionRing U.Gr.fam.A) →ₐ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c] U.Gr.fam.TT :=
    { toRingHom := RingHom.id (integralClosure U.Gr.fam.A (FractionRing U.Gr.fam.A))
      commutes' := fun r => IsScalarTower.algebraMap_apply (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.A
        (integralClosure U.Gr.fam.A (FractionRing U.Gr.fam.A)) r }
  exact Module.Finite.of_surjective g.toLinearMap fun x => ⟨x, rfl⟩

theorem conv (U : At) (s : ℕ → G) (h : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF) : s ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F) := by
  have := U.Gr.D.nF
  have h' : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.F ⊓ U.M.S.E.E := h
  rw [OpenSubgroup.mem_inf, U.M.fits.F, U.M.fits.E, ArtinSoluble.toAbsGaloisRat_ofSeq] at h'
  have hEfin : FiniteDimensional ℚ U.B.E := by
    rw [ArtinGaloisProofs.GermPolarization.hE U]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have o1 := IntermediateField.fixingSubgroup_isOpen U.Gr.D.F
  have o2 := IntermediateField.fixingSubgroup_isOpen U.B.E
  have t := ArtinSoluble.tendsto_ultralimit s
  have e1 := t (o1.mem_nhds h'.1)
  have e2 := t (o2.mem_nhds h'.2)
  show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n ∈ Gal (kF U.S.δ U.S.F)
  filter_upwards [e1, e2] with n h1 h2
  show s n ∈ IntermediateField.fixingSubgroup (U.S.F ⊔ IntermediateField.adjoin ℚ {U.S.δ})
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨by rw [← ArtinGaloisProofs.GermPolarization.hF U]; exact h1, by rw [← ArtinGaloisProofs.GermPolarization.hE U]; exact h2⟩

theorem res_scale {p : ℕ} [Fact p.Prime] (E : Cf p) {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
    [Algebra (OE E) A] (hal : ∀ o, algebraMap (OE E) A o = algebraMap E A (toE E o))
    (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A) (a : A) :
    ∃ c : ℕ, ((p : OE E)) ^ c • a ∈ IntegralResidueSubalgebra (OE E) A := by
  obtain ⟨e, he⟩ := hres a
  have hp1 : ‖(p : Ql p)‖ < 1 := by
    rw [ArtinGaloisProofs.NoetherDeuringDescent.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ‖(e : Ql p)‖ + 1)) hp1
  have hn : ‖(p : Ql p) ^ c * (e : Ql p)‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖(p : Ql p)‖ ^ c * ‖(e : Ql p)‖ ≤ (‖(e : Ql p)‖ + 1)⁻¹ * (‖(e : Ql p)‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hmE : (p : Ql p) ^ c * (e : Ql p) ∈ E := E.mul_mem (pow_mem (E.natCast_mem p) c) e.2
  let o : OE E := ⟨_, (ArtinGaloisProofs.NoetherDeuringDescent.mem_integers_iff_mem_and_norm_le_one E _).2 ⟨hmE, hn⟩⟩
  refine ⟨c, o, ?_⟩
  have h1 : algebraMap (OE E) A o = algebraMap E A ((p : E) ^ c) * algebraMap E A e := by
    rw [hal, ← map_mul]; congr 1
  have h2 : ((p : OE E)) ^ c • a = algebraMap E A ((p : E) ^ c) * a := by
    simp only [Algebra.smul_def, hal, map_pow, map_natCast]
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ he

end ArtinGaloisProofs.BoundedAbstractLattice
