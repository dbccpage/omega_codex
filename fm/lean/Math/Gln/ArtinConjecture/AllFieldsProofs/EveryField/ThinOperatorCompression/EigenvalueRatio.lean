import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.ThinProduct
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.CompressionEigenvalues
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.HeckeCommutation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio
open CategoryTheory ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation

variable {R : Type} [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}

theorem val_sum (c : Vec Y j) {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ Y)) : c.val (∑ i ∈ s, f i) = ∑ i ∈ s, c.val (f i) :=
  map_sum ({ toFun := c.val, map_zero' := val_zero' c, map_add' := val_add' c } : (Y ⟶ Y) →+ R) f s

theorem val_actP_comp_actP_eq_sum {B : Type} {M : Type*} [CommRing B] (c : Vec Y j) (κ : B →+* R) (φ : M → (Y ⟶ Y)) (F F' : MonoidAlgebra B M) (f : Y ⟶ Y) :
    c.val (monoidAlgebraChainMap κ φ F ≫ f ≫ monoidAlgebraChainMap κ φ F') = F.coeff.sum fun T a => F'.coeff.sum fun T' a' => κ a * κ a' * c.val (φ T ≫ f ≫ φ T') := by
  simp only [monoidAlgebraChainMap, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, val_sum, val_smul',
    Finset.mul_sum, Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => by ring

end ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio

namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx
variable {X : Ctx W A}
open CategoryTheory ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio.exists_val (γ : X.Gen n b m S) (hZ : ∀ T ∈ X.Z n S, (X.𝔱.fr n S).IsLetter T) (g : X.Poly n S)
    (hu : IsUnit (γ.ev (g * g))) :
    ∃ val : X.Ops n S → γ.R, IsComp X.𝔱 n b S (X.Z n S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) val ∧
      ∀ T : X.polys n S, γ.ev (g * .single T 1 * g) = γ.ev (g * g) * val T.1 := by
  obtain ⟨pt, noeth, ⟨eigr, cr, hcr⟩, e, esupp, eig, c, pr, hc⟩ := γ.comp
  set G := monoidAlgebraChainMap γ.x (fun s : X.polys n S => (X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) s.1) g with hG
  have hφ : ∀ T T' : X.polys n S, (X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) (T * T').1 =
      (X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) T'.1 ≫ (X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) T.1 := fun T T' => op_mul _ _ _ T.1 T'.1
  have hev : ∀ F : X.Poly n S, c.val (monoidAlgebraChainMap γ.x (fun s : X.polys n S => (X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) s.1) F) = γ.ev F := by
    intro F; rw [val_monoidAlgebraChainMap]; simp only [hc]; rfl
  let u : γ.Rˣ := hu.unit
  have hu' : (u : γ.R) = c.val (G ≫ G) := by
    rw [hG, ← monoidAlgebraChainMap_mul _ _ hφ, hev]; rfl
  refine ⟨fun U => (compress c G u hu').val ((X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) U), ⟨pt, noeth, ?_, ?_⟩, ?_⟩
  ·
    have eigV := eigen_compress _ _ _ c hc eig (monoidAlgebraChainMap_mem_opSpan _ _ _ γ.x Subtype.val g) (by
      rintro H ⟨v, i, rfl⟩
      exact homotopy_comm_monoidAlgebraChainMap _ _ _ γ.x Subtype.val g _ fun s => op_htpy _ _ _ _ (hecke_comm_polys _ (X.Z n S) hZ v i s.2)) u hu'
    set Gr := monoidAlgebraChainMap ((residue γ.R).comp γ.x) (fun s : X.polys n S => (X.𝔱.fr n S).op ((X.𝔱.fr n S).ord X.𝔱.𝔫) ((residue γ.R).comp (γ.x.comp (plainDataHom (OO W) D n).toRingHom)) s.1) g with hGr
    let ur : (ResidueField γ.R)ˣ := Units.map (residue γ.R : γ.R →* ResidueField γ.R) u
    have hφr : ∀ T T' : X.polys n S, (X.𝔱.fr n S).op ((X.𝔱.fr n S).ord X.𝔱.𝔫) ((residue γ.R).comp (γ.x.comp (plainDataHom (OO W) D n).toRingHom)) (T * T').1 =
        (X.𝔱.fr n S).op ((X.𝔱.fr n S).ord X.𝔱.𝔫) ((residue γ.R).comp (γ.x.comp (plainDataHom (OO W) D n).toRingHom)) T'.1 ≫ (X.𝔱.fr n S).op ((X.𝔱.fr n S).ord X.𝔱.𝔫) ((residue γ.R).comp (γ.x.comp (plainDataHom (OO W) D n).toRingHom)) T.1 := fun T T' => op_mul _ _ _ T.1 T'.1
    have hur : (ur : ResidueField γ.R) = cr.val (Gr ≫ Gr) := by
      rw [hGr, ← monoidAlgebraChainMap_mul _ _ hφr, val_monoidAlgebraChainMap]
      simp only [hcr, ur, Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, u, Gen.ev, map_finsuppSum, map_mul, Function.comp_apply,
        RingHom.comp_apply]
    refine ⟨fun v hv i T => ?_, compress cr Gr ur hur, fun U => ?_⟩
    · obtain ⟨h1, h2⟩ := eigV v hv i T
      simp only [Function.comp_apply, RingHom.comp_apply] at h1 h2 ⊢
      rw [h1, h2, map_mul]; exact ⟨rfl, rfl⟩
    · rw [compress_val, Function.comp_apply, compress_val, hGr, hG, val_actP_comp_actP_eq_sum, val_actP_comp_actP_eq_sum]
      simp only [← op_mul, hcr, hc, Function.comp_apply, RingHom.comp_apply, map_mul, map_finsuppSum, ur, Units.coe_map_inv,
        MonoidHom.coe_coe]
      try rfl
  · refine ⟨(↑u⁻¹ : γ.R) • (g.coeff.sum fun T a => e.sum fun U b' => g.coeff.sum fun T' a' =>
        Finsupp.single (T.1 * U * T'.1) (γ.x a * b' * γ.x a')), ?_, ?_, ?_⟩
    · have mem : ((↑u⁻¹ : γ.R) • (g.coeff.sum fun T a => e.sum fun U b' => g.coeff.sum fun T' a' =>
          Finsupp.single (T.1 * U * T'.1) (γ.x a * b' * γ.x a'))) ∈ Finsupp.supported γ.R γ.R ((X.𝔱.fr n S).polys (X.Z n S) : Set (X.Ops n S)) :=
        Submodule.smul_mem _ _ (Submodule.finsuppSum_mem _ _ _ _ fun T _ => Submodule.finsuppSum_mem _ _ _ _ fun U hU =>
          Submodule.finsuppSum_mem _ _ _ _ fun T' _ => Finsupp.single_mem_supported _ _
            (mul_mem (mul_mem T.2 (esupp U (Finsupp.mem_support_iff.2 hU))) T'.2))
      exact fun T h => (Finsupp.mem_supported _ _).1 mem h
    · exact eigen_compress _ _ _ c hc eig (monoidAlgebraChainMap_mem_opSpan _ _ _ γ.x Subtype.val g) (by
        rintro H ⟨v, i, rfl⟩
        exact homotopy_comm_monoidAlgebraChainMap _ _ _ γ.x Subtype.val g _ fun s => op_htpy _ _ _ _ (hecke_comm_polys _ (X.Z n S) hZ v i s.2)) u hu'
    · refine ⟨compress c G u hu', ?_, fun U => rfl⟩
      convert compress_isProj c G u hu' pr using 1
      simp only [RankInduction₂.Frame.act, Finsupp.sum, map_smul, map_sum, Finsupp.linearCombination_single]
      simp only [hG, monoidAlgebraChainMap, Finsupp.sum, map_smul, map_sum, Finsupp.linearCombination_single, Preadditive.sum_comp,
        Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul, op_mul, Category.assoc,
        Finsupp.linearCombination_apply]
  · intro T
    beta_reduce
    rw [compress_val]
    have hx : c.val (G ≫ (X.𝔱.fr n S).op (X.𝔱.crit n b S) (γ.x.comp (plainDataHom (OO W) D n).toRingHom) T.1 ≫ G) = γ.ev (g * .single T 1 * g) := by
      rw [hG, ← hev, monoidAlgebraChainMap_mul _ _ hφ, monoidAlgebraChainMap_mul _ _ hφ, monoidAlgebraChainMap_single, map_one, one_smul]
    rw [hx, ← mul_assoc, show γ.ev (g * g) = (u : γ.R) from hu.unit_spec.symm, Units.mul_inv, one_mul]

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio.unit_sq (hl : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke (X.Y n b S)))
    (hZ : ∀ T ∈ X.Z n S, (X.𝔱.fr n S).IsLetter T) (hp : (X.PlainLocus n b S).IsPrime) (γ₁ : X.Gen n b 1 S)
    {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (hle : X.PlainLocus n b S ≤ overK 𝔭) {g : X.Poly n S} (hg : X.UnitAt b 𝔭 g) (γ : X.Gen n b m S) :
    IsUnit (γ.ev (g * g)) := by
  haveI := hp
  have hJ : CompressionHeckePrime X n b S = RankInduction₂.hecke (X.Y n b S) := comap_plainPrime_eq_hecke_ideal
  rw [← hJ] at hl
  obtain ⟨θ, hθ⟩ := hl.exists_hom hZ
  have huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) :=
    by intro k _ φ val H; exact RankInduction₂.Frame.IsLine.unique hl φ H
  obtain ⟨u, -, v, hv, h⟩ := hg
  have ne : CompressionThetaInFunctionField X n b S θ g ≠ 0 := by
    intro h0
    have e := unit_eq huniq θ hθ h γ₁
    rw [h0, mul_zero] at e
    exact mk_ne huniq θ hθ hle hv e.symm
  by_contra hn
  have z : residue γ.R (γ.ev (g * g)) = 0 := (residue_eq_zero_iff _).2 hn
  rw [res_ev huniq θ hθ, map_mul, map_mul, mul_self_eq_zero, map_eq_zero_iff _ (psi γ).injective] at z
  exact ne z

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.EigenvalueRatio.eigenvalueRatio_of_compression (hl : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke (X.Y n b S)))
    (hp : (X.PlainLocus n b S).IsPrime) (γ : X.Gen n b m S) {a₁ aT : PlainUniversalRingEmpty (OO W) D n} (T : X.Ops n S) (h : γ.x aT = γ.x a₁ * γ.val T) :
    (X.𝔱.fr n S).ThU (X.Y n b S) T (plainToLadder _ D n aT) (plainToLadder _ D n a₁) := by
  haveI := hp
  have hJ : CompressionHeckePrime X n b S = RankInduction₂.hecke (X.Y n b S) := comap_plainPrime_eq_hecke_ideal
  have hl' := hl
  rw [← hJ] at hl'
  have huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) :=
    by intro k _ φ val H; exact RankInduction₂.Frame.IsLine.unique hl' φ H
  have hv := congrFun (res_val huniq γ) T
  intro a' b' hth
  have hth' : gen (CompressionHeckePrime X n b S) b' * (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) T = gen (CompressionHeckePrime X n b S) a' := by rw [hJ]; exact hth
  have E4 := congrArg ((psi γ).comp (compressionFunctionFieldMap X n b S)) hth'
  rw [map_mul] at E4
  have g1 := RingHom.congr_fun (phi_gen γ) b'
  have g2 := RingHom.congr_fun (phi_gen γ) a'
  simp only [Function.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom] at hv g1 g2 E4
  have key : aT * plainDataHom _ D n b' - plainDataHom _ D n a' * a₁ ∈ X.PlainLocus n b S := by
    rw [← γ.pt, Ideal.mem_comap, ← residue_eq_zero_iff, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, h, map_mul,
      show residue γ.R (γ.x (plainDataHom (OO W) D n b')) = psi γ (compressionFunctionFieldMap X n b S (gen (CompressionHeckePrime X n b S) b')) from g1.symm,
      show residue γ.R (γ.x (plainDataHom (OO W) D n a')) = psi γ (compressionFunctionFieldMap X n b S (gen (CompressionHeckePrime X n b S) a')) from g2.symm, hv]
    linear_combination residue γ.R (γ.x a₁) * E4
  have e (t) : data (OO W) D.K n t = plainToLadder _ D n (plainDataHom _ D n t) := by rw [← ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap.plainToLadder_comp_dataP]; rfl
  rw [e, e, ← map_mul, ← map_mul, ← map_sub]
  exact key

end Ctx
end ArtinAllFields.EF.Rat
