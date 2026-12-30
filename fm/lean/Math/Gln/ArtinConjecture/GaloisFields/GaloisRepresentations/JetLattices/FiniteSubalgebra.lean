import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.ResidueScaling
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.TruncatedPowerSeries
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG
noncomputable section
namespace ArtinGaloisProofs.BoundedAbstractLattice

theorem nil_jet {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
    (hJ : Jet E A) : ∃ k : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal A, a ^ k = 0 := by
  have := hJ.fin
  have : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
  refine ⟨k, fun a ha => ?_⟩
  have := Ideal.pow_mem_pow ha k
  rw [hk] at this
  exact (Submodule.mem_bot _).1 this

theorem sig_coeff (U : At) [ArtinSoluble.PComplete U.B.p U.c.O] (y : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) (m) :
    ∃ o : U.c.O, MvPowerSeries.coeff m (ArtinGaloisProofs.F9_germ.sig U.Gr.D U.c y) = ArtinGaloisProofs.F9_germ.oEp U.c o :=
  ⟨_, by simp only [ArtinGaloisProofs.F9_germ.sig, ArtinGaloisProofs.F9_germ.iwasawaToGerm, RingHom.comp_apply, MvPowerSeries.coeff_map]; rfl⟩

theorem map_X_mem_maximalIdeal (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (hπ : Function.Surjective π) (i : Fin U.Gr.D.r) :
    π (V.j (MvPowerSeries.X i)) ∈ IsLocalRing.maximalIdeal A := by
  have hV := V.hLocal
  have h1 : ¬ IsUnit (V.j (MvPowerSeries.X i)) := fun h => by
    have := (isUnit_of_map_unit V.j _ h)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at this
    exact not_isUnit_zero this
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨z0, hz⟩ := hπ (↑hu.unit⁻¹ : A)
  let z : MvPowerSeries U.Δ.d11.gs U.S.E := z0
  have h2 : IsUnit (1 - V.j (MvPowerSeries.X i) * z) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun h => h1 (isUnit_of_mul_isUnit_left h)
  let πr : MvPowerSeries U.Δ.d11.gs U.S.E →+* A := π.toRingHom
  have h3 := h2.map πr
  rw [map_sub, map_one, map_mul] at h3
  have h4 : πr (V.j (MvPowerSeries.X i)) * πr z = 1 := by
    show π _ * π z0 = 1
    rw [hz]; exact hu.mul_val_inv
  rw [h4, sub_self] at h3
  exact not_isUnit_zero h3

theorem t0_ex (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A] (hJ : Jet U.S.E A)
    (π : (GermOf U V).O →ₐ[U.S.E] A) (hπ : Function.Surjective π) [Algebra (OE U.S.E) A]
    (hal : ∀ o, algebraMap (OE U.S.E) A o = algebraMap U.S.E A (toE U.S.E o)) :
    ∃ T0 : Subalgebra (OE U.S.E) A, (Subalgebra.toSubmodule T0).FG ∧ ∀ t : U.Gr.fam.TT, π (V.j (V.g t)) ∈ T0 := by
  obtain ⟨k, hk⟩ := nil_jet hJ
  let πr : MvPowerSeries U.Δ.d11.gs U.S.E →+* A := π.toRingHom
  let Φ : ArtinGalois.Fam.Germ U.Gr.D U.c →+* A := πr.comp V.j
  have hΦ : ∀ x, Φ x = π (V.j x) := fun _ => rfl
  let B0 : Subalgebra (OE U.S.E) A := Algebra.adjoin (OE U.S.E) (Set.range fun i => Φ (MvPowerSeries.X i))
  have hXB : ∀ i, Φ (MvPowerSeries.X i) ∈ B0 := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hXk : ∀ i, Φ (MvPowerSeries.X i) ^ k = 0 := fun i => hk _ (map_X_mem_maximalIdeal U V π hπ i)
  have hsubalgebraFG : (Subalgebra.toSubmodule B0).FG := fg_adjoin_of_finite (Set.finite_range _) (by
    rintro _ ⟨i, rfl⟩; exact isIntegral_of_nil ⟨k, hXk i⟩)
  have hC : ∀ o : U.c.O, Φ (MvPowerSeries.C (ArtinGaloisProofs.F9_germ.oEp U.c o)) ∈ B0 := by
    intro o
    let o' : OE U.S.E := ⟨(o : Ql U.B.p), (ArtinGaloisProofs.NoetherDeuringDescent.mem_integers_iff_mem_and_norm_le_one U.S.E _).2 ⟨U.hcS o.2.1, (ArtinGaloisProofs.NoetherDeuringDescent.mem_padicIntegers_iff_norm_le_one₆ _).1 o.2.2⟩⟩
    have : Φ (MvPowerSeries.C (ArtinGaloisProofs.F9_germ.oEp U.c o)) = algebraMap (OE U.S.E) A o' := by
      rw [hal, hΦ, V.scal, show toE U.S.E o' = IntermediateField.inclusion U.hcS (ArtinGaloisProofs.F9_germ.oEp U.c o) from rfl,
        ← π.commutes]
      rfl
    rw [this]; exact B0.algebraMap_mem o'
  have hO := ArtinGalois.Fam.coefficientRingProperties_holds
  have hS : ArtinGalois.Fam.WeightRingProperties := by
    letI : ArtinGalois.Fam.CanP := ⟨fun _ _ _ _ => True⟩
    exact ArtinGalois.Fam.weightRingImplication_holds hO
  haveI := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO U.c
  haveI := ArtinGaloisProofs.F9_germ.zW hS U.Gr.D U.c
  obtain ⟨x, -, hx⟩ := V.toGerm
  have hsig := ArtinGaloisProofs.F9_germ.toGerm_sig hx
  have hψ : ∀ s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c, Φ (V.g (algebraMap _ U.Gr.fam.TT s)) ∈ B0 := by
    intro s
    have : V.g (algebraMap _ U.Gr.fam.TT s) = ArtinGaloisProofs.F9_germ.sig U.Gr.D U.c s := DFunLike.congr_fun hsig s
    rw [this]
    refine box_mem Φ k hXk B0 hXB _ fun m => ?_
    obtain ⟨o, ho⟩ := sig_coeff U s m
    rw [ho]; exact hC o
  have hfin := tt_fin U
  obtain ⟨ts, hts⟩ := hfin.fg_top
  let T0 : Subalgebra (OE U.S.E) A := Algebra.adjoin (OE U.S.E)
    (Set.range (fun i => Φ (MvPowerSeries.X i)) ∪ (fun t => Φ (V.g t)) '' (ts : Set U.Gr.fam.TT))
  have hB0T0 : B0 ≤ T0 := Algebra.adjoin_mono Set.subset_union_left
  refine ⟨T0, ?_, ?_⟩
  · refine fg_adjoin_of_finite ((Set.finite_range _).union (ts.finite_toSet.image _)) ?_
    rintro _ (⟨i, rfl⟩ | ⟨t, -, rfl⟩)
    · exact isIntegral_of_nil ⟨k, hXk i⟩
    · have : Module.Finite (OE U.S.E) B0 := Module.Finite.iff_fg.2 hsubalgebraFG
      have : Algebra.IsIntegral (OE U.S.E) B0 := Algebra.IsIntegral.of_finite _ _
      have hint : IsIntegral (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) t := Algebra.IsIntegral.isIntegral t
      let ψB : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c →+* B0 := (Φ.comp (V.g.comp (algebraMap _ U.Gr.fam.TT))).codRestrict B0 hψ
      have h2 : IsIntegral B0 ((Φ.comp V.g) t) := IsIntegral.map_of_comp_eq ψB (Φ.comp V.g) (by ext; rfl) hint
      exact isIntegral_trans _ h2
  · intro t
    show Φ (V.g t) ∈ T0
    have ht : t ∈ Submodule.span (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) (ts : Set U.Gr.fam.TT) := hts ▸ Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    | zero => rw [map_zero, map_zero]; exact T0.zero_mem
    | add y z _ _ hy hz => rw [map_add, map_add]; exact T0.add_mem hy hz
    | smul a y _ hy => rw [Algebra.smul_def, map_mul, map_mul]; exact T0.mul_mem (hB0T0 (hψ a)) hy

end ArtinGaloisProofs.BoundedAbstractLattice
