import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.GaloisCorrection
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly

theorem sig_norm {p : ℕ} [Fact p.Prime] (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (z : PadicAlgCl p) :
    ‖σ z‖ = ‖z‖ :=
  (spectralNorm_eq_of_equiv σ z).symm

section fin
variable {p : ℕ} [Fact p.Prime] {O O' : Subring (PadicAlgCl p)} [IsO p O] [IsO p O'] (h : O ≤ O')

theorem mv_ext (hO : ∀ x ∈ O, ‖x‖ ≤ 1) (hO' : ∀ x ∈ O', ‖x‖ ≤ 1) (m : ℕ) {R : Type} [CommRing R]
    (φ ψ : MvPowerSeries (Fin m) O' →+* R) (hC : ∀ y, φ (MvPowerSeries.C y) = ψ (MvPowerSeries.C y))
    (hM : ∀ g, φ (MvPowerSeries.map (Subring.inclusion h) g) = ψ (MvPowerSeries.map (Subring.inclusion h) g)) :
    φ = ψ := by
  let _ : Algebra O O' := (Subring.inclusion h).toAlgebra
  have := fin_incl h hO hO'
  have : FaithfulSMul O O' := (faithfulSMul_iff_algebraMap_injective O O').2 (Subring.inclusion_injective h)
  have : Module.Free O O' := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis O O'
  set F := MvPowerSeries.map (σ := Fin m) (Subring.inclusion h)
  refine RingHom.ext fun f => ?_
  have hdec : f = ∑ j, MvPowerSeries.C (b j) *
      F (fun n => b.repr (MvPowerSeries.coeff n f) j : MvPowerSeries (Fin m) O) := by
    refine MvPowerSeries.ext fun n => ?_
    rw [map_sum]
    simp only [MvPowerSeries.coeff_C_mul]
    conv_lhs => rw [← b.sum_repr (MvPowerSeries.coeff n f)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [hdec, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hC]
  exact congrArg _ (hM _)

end fin
section ev
variable [ArtinGalois.Fam.CanP] {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B}

theorem ev_map {c c' : ArtinGalois.Fam.Coef B} (h : c.Ep ≤ c'.Ep) (χ : ArtinGalois.Fam.Arith D) (f' : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c' →+* DworkFamily.St.Ql B.p)
    (hf' : ArtinGalois.Fam.EvSr χ f') :
    ArtinGalois.Fam.EvSr χ (f'.comp (Iwasawa.mapCoeff (ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D) (ArtinGalois.Fam.Coef.inc h))) := by
  refine ⟨fun o => ?_, fun g => ?_, fun n => ?_⟩
  · rw [RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap]
    exact hf'.1 _
  · rw [RingHom.comp_apply, ArtinGalois.Fam.gl, Iwasawa.mapCoeff_of]
    exact hf'.2.1 g
  · obtain ⟨U, hU⟩ := hf'.2.2 n
    refine ⟨U, fun x hx0 => ?_⟩
    have e : Iwasawa.proj U (Iwasawa.mapCoeff (ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D) (ArtinGalois.Fam.Coef.inc h) x) = 0 :=
      (Iwasawa.proj_mapCoeff _ U x).trans ((congrArg (MonoidAlgebra.mapRingHom _ (ArtinGalois.Fam.Coef.inc h)) hx0).trans (map_zero _))
    exact hU _ e

omit [ArtinGalois.Fam.CanP] in
theorem ev_sig {c : ArtinGalois.Fam.Coef B} (χ₀ χ' : ArtinGalois.Fam.Arith D) (g : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c →+* DworkFamily.St.Ql B.p)
    (hg : ArtinGalois.Fam.EvSr χ₀ g) (σ : DworkFamily.St.Ql B.p →+* DworkFamily.St.Ql B.p) (hσn : ∀ z, ‖σ z‖ = ‖z‖)
    (hσo : ∀ o : c.O, σ o = o) (hδ₀ : χ₀.δ = 1) (hμ : ∀ w, (χ'.μ w : DworkFamily.St.Ql B.p) = σ (χ₀.μ w))
    (hδ' : χ'.δ = 1) : ArtinGalois.Fam.EvSr χ' (σ.comp g) := by
  refine ⟨fun o => ?_, fun w => ?_, fun n => ?_⟩
  · rw [RingHom.comp_apply, hg.1 o, hσo]
  · rw [RingHom.comp_apply, hg.2.1 w, hδ₀, hδ', map_mul, hμ]
    simp
  · obtain ⟨U, hU⟩ := hg.2.2 n
    refine ⟨U, fun x hx0 => ?_⟩
    rw [RingHom.comp_apply, hσn]
    exact hU x hx0

end ev

variable [ArtinGalois.Fam.CanP]
section world
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

set_option maxHeartbeats 800000 in
theorem evSr_lift (fi : FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O)
    (x' : (hW.𝓕 i k).TT →+* DworkFamily.St.Ql B.p) (x₀ : (hW.𝓕 i k₀).TT →+* DworkFamily.St.Ql B.p)
    (σ : DworkFamily.St.Ql B.p →+* DworkFamily.St.Ql B.p) (hσn : ∀ z, ‖σ z‖ = ‖z‖) (hx : x'.comp (eT hW i hk) = σ.comp x₀)
    (hO : ∀ o : (hW.c k).O,
      x' (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _ (algebraMap _ (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) o)) = o)
    (χ₀ χ' : ArtinGalois.Fam.Arith (hW.D i)) (hδ₀ : χ₀.δ = 1) (hμ : ∀ g, (χ'.μ g : DworkFamily.St.Ql B.p) = σ (χ₀.μ g))
    (hδ' : χ'.δ = 1) (h₀ : ArtinGalois.Fam.EvSr χ₀ (x₀.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) _))) :
    ArtinGalois.Fam.EvSr χ' (x'.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _)) := by
  obtain ⟨f', hf', -⟩ := ((fi.weightRingProperties₂ B (hW.D i) (hW.c k)).2.2.1 χ').1
  set ι := Iwasawa.mapCoeff (ArtinGalois.Fam.WeightGroup (hW.D i) × ArtinGalois.Fam.Dg (hW.D i)) (ArtinGalois.Fam.Coef.inc (hc hW hk))
  have hxe : ∀ s, x' (algebraMap _ (hW.𝓕 i k).TT (ι s)) = σ (x₀ (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) _ s)) := by
    intro s
    rw [← eT_alg hW fi i hk]
    exact RingHom.congr_fun hx _
  have hA : ArtinGalois.Fam.EvSr χ' (f'.comp ι) := ev_map (hc hW hk) χ' f' hf'
  have hσo : ∀ o : (hW.c k₀).O, σ o = o := by
    intro o
    have e1 := hxe (algebraMap _ _ o)
    have e2 : x₀ (algebraMap _ _ (algebraMap _ (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) o)) = o := h₀.1 o
    rw [Iwasawa.mapCoeff_algebraMap, hO, e2] at e1
    exact e1.symm
  have hB := ev_sig χ₀ χ' _ h₀ σ hσn hσo hδ₀ hμ hδ'
  have hAB := ((fi.weightRingProperties₂ B (hW.D i) (hW.c k₀)).2.2.1 χ').1.unique hA hB
  have key : (x'.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _)).comp (hW.e i k).toRingHom =
      f'.comp (hW.e i k).toRingHom := by
    refine mv_ext hk (norm_le_of_mem hW k₀) (norm_le_of_mem hW k) (𝓦.m i) _ _ (fun y => ?_) (fun g => ?_)
    · let y' : (hW.c k).O := ⟨y.1, by rw [← hW.hk k]; exact y.2⟩
      have e := (hW.he i k).1 y y' rfl
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e, hO]
      exact (hf'.1 y').symm
    · have e := ArtinGalois.ReciprocityTheoremAssembly.m_coord_holds fi B (hW.c k₀) (hW.c k) (𝓦.cf k₀) (𝓦.cf k) (hc hW hk) hk _ (𝓦.m i)
        (hW.bas i).b (hW.e i k₀) (hW.e i k) (hW.hk k₀) (hW.hk k) (hW.he i k₀) (hW.he i k) g
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e]
      rw [hxe]
      exact (RingHom.congr_fun hAB (hW.e i k₀ g)).symm
  have : x'.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _) = f' := by
    refine RingHom.ext fun s => ?_
    obtain ⟨u, rfl⟩ := (hW.e i k).surjective s
    exact RingHom.congr_fun key u
  rw [this]
  exact hf'

end world
end ArtinGaloisProofs.AnchorLifting
