import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.ClassicalValues
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly ArtinGalois.Fam

section gen
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

theorem nonAbS_pt (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (χ₀ : Arith D)
    (x₀ : 𝓕.TT →+* DworkFamily.St.Ql B.p) (φ₀ : RamanujanSelberg.G D.K D.N → ℂ) (hanc : Anchor χ₀ φ₀) (hAp : 𝓕.Appr χ₀ x₀ fun _ => φ₀) :
    NonAbS D.N fun w => (𝓕.FamilyHeckePolynomial fun _ => w).map x₀ := by
  obtain ⟨Hs, hSys, hNAS⟩ := hanc.2.2.2.2.1
  have hc : RamanujanSelberg.IsCuspForm φ₀ := hanc.2.1.1.1
  have hsph : ArtinGalois.Aut.Sph φ₀ := ArtinGaloisProofs.F8F_rec.sph_of_form hanc.2.1.1
  refine ArtinGaloisProofs.OldPointHeckePolynomials.nonAbS_congr hNAS ?_
  filter_upwards [ArtinGaloisProofs.OldPointHeckePolynomials.off_ae (D := D), hSys] with w hw h3
  obtain ⟨a, ha, h4⟩ := h3
  rw [h4, FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map]
  exact ArtinGaloisProofs.OldPointHeckePolynomials.map_HW_const_eq_satake_poly fi.coefficientRingProperties₂ hAp.2.1 hw ⟨φ₀, ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical hc hsph, hc.ne, ha⟩

theorem norm_le (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (χ : Arith D)
    (x : 𝓕.TT →+* DworkFamily.St.Ql B.p) (hCl : 𝓕.Cl χ x) (u : 𝓕.TT) : ‖x u‖ ≤ 1 := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  exact (((fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ0 𝓕).2.2.2.2.2.2.2.2.2.2.1 χ x u hCl).1

theorem mem_integerRing_of_mem_of_norm_le_one {E : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)} {x : DworkFamily.St.Ql B.p} (h1 : x ∈ E) (h2 : ‖x‖ ≤ 1) :
    x ∈ Oof B E :=
  Subring.mem_inf.2 ⟨h1, by
    show (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) x ≤ 1
    exact_mod_cast h2⟩

end gen
variable [CanP]
section world
variable {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

set_option maxHeartbeats 800000 in
theorem exists_anchor_lift (fi : ArtinGalois.ReciprocityTheoremAssembly.FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O)
    (Q : Ideal (hW.𝓕 i k).TT) (F : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)) (hFd : FiniteDimensional ℚ_[B.p] F)
    (hFn : Normal ℚ_[B.p] F) (χ₀ : Arith (hW.D i)) (x₀ : (hW.𝓕 i k₀).TT →+* DworkFamily.St.Ql B.p)
    (φ₀ : RamanujanSelberg.G (hW.D i).K (hW.D i).N → ℂ) (hanc : Anchor χ₀ φ₀) (hAp : (hW.𝓕 i k₀).Appr χ₀ x₀ fun _ => φ₀)
    (hQ : Q.comap (eT hW i hk) ≤ RingHom.ker x₀) (hval : ∀ u, x₀ u ∈ F) :
    ∃ (χ' : Arith (hW.D i)) (x' : (hW.𝓕 i k).TT →+* DworkFamily.St.Ql B.p) (φ' : RamanujanSelberg.G (hW.D i).K (hW.D i).N → ℂ),
      Anchor χ' φ' ∧ (hW.𝓕 i k).Appr χ' x' (fun _ => φ') ∧ Q ≤ RingHom.ker x' ∧
      (∀ u, x' u ∈ Oof B (F ⊔ (hW.c k).Ep)) ∧
      ∀ w : RamanujanSelberg.Pl (hW.D i).K, Off (hW.D i) (fun _ => w) → ∀ j, x' (((hW.𝓕 i k).FamilyHeckePolynomial fun _ => w).coeff j) ∈ F := by
  obtain ⟨x'', hQx, hx''⟩ := lift_pt hW fi i hk Q x₀ hQ
  have hx₀O : ∀ o : (hW.c k₀).O,
      x₀ (algebraMap _ _ (algebraMap _ (WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) o)) = o := hAp.1.2.2.1
  obtain ⟨σ, hσ⟩ := sig_pt hW fi i hk x'' x₀ hx'' hx₀O
  let s : DworkFamily.St.Ql B.p →+* DworkFamily.St.Ql B.p := σ.toRingEquiv.toRingHom
  have hsn : ∀ z, ‖s z‖ = ‖z‖ := fun z => sig_norm σ z
  have hsF : ∀ z ∈ F, s z ∈ F := by
    intro z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 hFn) σ.toAlgHom ⟨z, hz, rfl⟩
  let x' : (hW.𝓕 i k).TT →+* DworkFamily.St.Ql B.p := s.comp x''
  have hx' : x'.comp (eT hW i hk) = s.comp x₀ := by rw [RingHom.comp_assoc, hx'']
  have hO : ∀ o : (hW.c k).O,
      x' (algebraMap (WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _ (algebraMap _ (WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) o)) = o := hσ
  have hfin : IsOfFinOrder ((Units.map s.toMonoidHom).comp χ₀.μ) := by
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hanc.2.2.1
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    refine MonoidHom.ext fun g => ?_
    simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply]
    rw [← map_pow, ← MonoidHom.pow_apply, e, MonoidHom.one_apply, map_one]
  obtain ⟨χ', hμ', hδ', -⟩ := (fi.weightRingProperties₂ B (hW.D i) (hW.c k)).2.2.2.1 _ 1 hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩)
  have hev := evSr_lift hW fi i hk x' x₀ s hsn hx' hO χ₀ χ' hanc.2.2.2.1 (fun g => by rw [hμ']; rfl) hδ'
    hAp.1.2.2
  have hHk : ∀ w, Off (hW.D i) (fun _ => w) →
      ((hW.𝓕 i k).FamilyHeckePolynomial fun _ => w).map x' = (((hW.𝓕 i k₀).FamilyHeckePolynomial fun _ => w).map x₀).map s := by
    intro w hw
    rw [← map_eT_heckePolynomial hW fi i hk _ hw, Polynomial.map_map, Polynomial.map_map, hx']
  have hNA : NonAbS (hW.D i).N fun w => ((hW.𝓕 i k).FamilyHeckePolynomial fun _ => w).map x' := by
    have h0 := nonAbS_map (nonAbS_pt fi (hW.𝓕 i k₀) χ₀ x₀ φ₀ hanc hAp) s hsn
    refine ArtinGaloisProofs.OldPointHeckePolynomials.nonAbS_congr h0 ?_
    filter_upwards [ArtinGaloisProofs.OldPointHeckePolynomials.off_ae (D := hW.D i)] with w hw
    exact hHk w hw
  have hμfin : IsOfFinOrder χ'.μ := hμ' ▸ hfin
  obtain ⟨φ', hanc', hAp'⟩ := exists_anchor_of_finiteOrder_point fi (hW.𝓕 i k) χ' x' hμfin hδ' hev hNA
  have hHF : ∀ w : RamanujanSelberg.Pl (hW.D i).K, Off (hW.D i) (fun _ => w) → ∀ j,
      x' (((hW.𝓕 i k).FamilyHeckePolynomial fun _ => w).coeff j) ∈ F := by
    intro w hw j
    have := congrArg (fun P : (DworkFamily.St.Ql B.p)[X] => P.coeff j) (hHk w hw)
    simp only [Polynomial.coeff_map] at this
    rw [this]
    exact hsF _ (hval _)
  refine ⟨χ', x', φ', hanc', hAp', fun u hu => ?_, fun u => ?_, hHF⟩
  · rw [RingHom.mem_ker]
    show s (x'' u) = 0
    rw [RingHom.mem_ker.1 (hQx hu), map_zero]
  · have := (hW.c k).fin
    have hVf : FiniteDimensional ℚ_[B.p] ↥(F ⊔ (hW.c k).Ep) := IntermediateField.finiteDimensional_sup _ _
    have hμV : ∀ g, (χ'.μ g : DworkFamily.St.Ql B.p) ∈ F ⊔ (hW.c k).Ep := by
      intro g
      refine le_sup_left (a := F) ?_
      rw [hμ']
      show s (χ₀.μ g : DworkFamily.St.Ql B.p) ∈ F
      refine hsF _ ?_
      have e := hAp.1.2.2.2.1 (g, 1)
      rw [hanc.2.2.2.1, MonoidHom.one_apply, Units.val_one, mul_one] at e
      rw [← e]
      exact hval _
    refine mem_integerRing_of_mem_of_norm_le_one (val_mem fi (hW.𝓕 i k) χ' x' φ' hAp' _ le_sup_right hμV hδ'
      (fun w hw j => le_sup_left (a := F) (hHF w hw j)) u) ?_
    exact norm_le fi (hW.𝓕 i k) χ' x' hAp'.1 u

end world
end ArtinGaloisProofs.AnchorLifting
