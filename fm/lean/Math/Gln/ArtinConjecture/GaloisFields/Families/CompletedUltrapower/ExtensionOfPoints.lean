import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.F8_zero

section
variable {p : ℕ} [Fact p.Prime] {A A' K L G : Type} [CommRing A] [CommRing A'] [Field K] [Field L]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p A] [PComplete p A']

theorem char_key {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) (θ : G →* Kˣ) (hθ : IsOfFinOrder θ)
    (ι : A →+* A') (κ : K →+* L) (a0 : A →+* K) (w0 : A' →+* L) (hι : ∀ a, w0 (ι a) = κ (a0 a))
    (f : Iwasawa A G →+* K) (hfA : ∀ a, f (algebraMap A _ a) = a0 a) (hfG : ∀ g, f (Iwasawa.of A g) = θ g)
    (F : Iwasawa A' G →+* L) (hFA : ∀ w, F (algebraMap A' _ w) = w0 w)
    (hFG : ∀ g, F (Iwasawa.of A' g) = κ (θ g)) :
    F.comp (Iwasawa.mapCoeff G ι) = κ.comp f ∧
    ∀ F' : Iwasawa A' G →+* L, (∀ w, F' (algebraMap A' _ w) = w0 w) →
      (∀ g, F' (Iwasawa.of A' g) = κ (θ g)) → F = F' := by
  obtain ⟨M, hM, hθM⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  let U := kerOpenSubgroup θ (isOpen_ker_of_pow e hM θ hθM)
  have hU : ∀ g ∈ U, θ g = 1 := fun g hg => hg
  refine ⟨ringHom_ext_open U (fun g hg => ?_) (fun a => ?_) (fun g => ?_), fun F' hA hG =>
    ringHom_ext_open U (fun g hg => ?_) (fun a => by rw [hFA, hA]) (fun g => by rw [hFG, hG])⟩
  · rw [RingHom.comp_apply, Iwasawa.mapCoeff_of, hFG, hU g hg, Units.val_one, map_one]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap, hFA, hfA, hι]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Iwasawa.mapCoeff_of, hFG, hfG]
  · rw [hFG, hU g hg, Units.val_one, map_one]

theorem exists_char_hom {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) (θ : G →* Kˣ) (hθ : IsOfFinOrder θ)
    (κ : K →+* L) (w0 : A' →+* L) :
    ∃ F : Iwasawa A' G →+* L, (∀ w, F (algebraMap A' _ w) = w0 w) ∧ ∀ g, F (Iwasawa.of A' g) = κ (θ g) := by
  obtain ⟨M, hM, hθM⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  let θ' : G →* Lˣ := (Units.map κ.toMonoidHom).comp θ
  have hθ' : θ' ^ M = 1 := MonoidHom.ext fun g => by
    show (Units.map κ.toMonoidHom (θ g)) ^ M = 1
    rw [← map_pow, show θ g ^ M = 1 from DFunLike.congr_fun hθM g, map_one]
  exact exists_evalHom w0 θ' (isOpen_ker_of_pow e hM θ' hθ')

end

open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

def theta (χ : Arith D) : (WeightGroup D × Dg D) →* (Ql B.p)ˣ :=
  χ.μ.comp (MonoidHom.fst _ _) * χ.δ.comp (MonoidHom.snd _ _)

theorem theta_fin {χ : Arith D} (hμ : IsOfFinOrder χ.μ) : IsOfFinOrder (theta χ) := by
  obtain ⟨a, ha, ha'⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  obtain ⟨b, hb, hb'⟩ := isOfFinOrder_iff_pow_eq_one.1 χ.fδ
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨a * b, Nat.mul_pos ha hb, MonoidHom.ext fun g => ?_⟩
  show (χ.μ g.1 * χ.δ g.2) ^ (a * b) = 1
  have x1 : χ.μ g.1 ^ a = 1 := DFunLike.congr_fun ha' g.1
  have x2 : χ.δ g.2 ^ b = 1 := DFunLike.congr_fun hb' g.2
  rw [mul_pow, pow_mul, x1, one_pow, mul_comm a b, pow_mul, x2, one_pow, mul_one]

theorem one_tmul_mapCoeff (r : WeightDiamondIwasawaAlgebra D c) :
    (1 : 𝓕.TT) ⊗ₜ[WeightDiamondIwasawaAlgebra D c] (algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) r) = 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT r) :=
  (Algebra.TensorProduct.algebraMap_apply' r).symm.trans (Algebra.TensorProduct.algebraMap_apply r)

theorem ultrapowerStructureMap_of (g : WeightGroup D × Dg D) :
    𝓕.sW (ArtinSoluble.Iwasawa.of c.WW g) = 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (ArtinSoluble.Iwasawa.of c.O g)) :=
  (congrArg 𝓕.sW (ArtinSoluble.Iwasawa.mapCoeff_of (oW c) g).symm).trans (one_tmul_mapCoeff 𝓕 _)

variable [IsFiniteZpModule B.p (WeightGroup D × Dg D)] [PComplete B.p c.O] [PComplete B.p c.WW]

theorem existsUnique_ext {d : ℕ} (e : (WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p]))
    (χ : Arith D) (x : 𝓕.TT →+* Ql B.p) (hx : 𝓕.Cl χ x) : ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X := by
  obtain ⟨-, hμ, hfA, hfG, -⟩ := hx
  have hθ := theta_fin hμ
  have hfG' : ∀ g, x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (ArtinSoluble.Iwasawa.of c.O g)) = theta χ g := fun g => hfG g
  obtain ⟨F, hFA, hFG⟩ := exists_char_hom e (theta χ) hθ (cstQ B.p) (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype
  obtain ⟨hcomp, huniq⟩ := char_key e (theta χ) hθ (oW c) (cstQ B.p) (Oof B c.Ep).subtype (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype
    (fun _ => rfl) (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)) hfA hfG' F hFA hFG
  obtain ⟨X, ⟨hX1, hX2⟩, hXu⟩ := existsUnique_lift (R := WeightDiamondIwasawaAlgebra D c) ((cstQ B.p).comp x) F
    ((RingHom.comp_assoc _ _ _).trans hcomp.symm)
  refine ⟨X, ⟨fun t => RingHom.congr_fun hX1 t, fun w => ?_⟩, fun Y hY => hXu Y ⟨RingHom.ext hY.1, ?_⟩⟩
  · exact (RingHom.congr_fun hX2 _).trans (hFA w)
  · refine (huniq (Y.comp 𝓕.sW) hY.2 fun g => ?_).symm
    rw [RingHom.comp_apply, ultrapowerStructureMap_of, hY.1, hfG']

theorem exists_char_point (hS : WeightRingProperties) (θ : (WeightGroup D × Dg D) →* (Ql B.p)ˣ) (hθ : IsOfFinOrder θ) :
    ∃ χ : Arith D, IsOfFinOrder χ.μ ∧ ∃ fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, EvSr χ fS ∧
      ∀ g, fS (ArtinSoluble.Iwasawa.of c.O g) = θ g := by
  have hS' := (hS B D c).2.2
  obtain ⟨M, hM, hM'⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  have hμ : IsOfFinOrder (θ.comp (MonoidHom.inl (WeightGroup D) (Dg D))) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, MonoidHom.ext fun g => DFunLike.congr_fun hM' (g, 1)⟩
  have hδ : IsOfFinOrder (θ.comp (MonoidHom.inr (WeightGroup D) (Dg D))) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, MonoidHom.ext fun g => DFunLike.congr_fun hM' (1, g)⟩
  refine Exists.elim (hS'.2.1 _ _ hμ hδ) fun χ hχ => ⟨χ, Eq.mpr (congrArg IsOfFinOrder hχ.1) hμ, ?_⟩
  refine Exists.elim (hS'.1 χ).1 fun fS hfS => ⟨fS, hfS.1, fun g => ?_⟩
  refine (hfS.1.2.1 g).trans ?_
  rw [hχ.1, hχ.2.1, ← Units.val_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul,
    MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]

theorem exists_point {d : ℕ} (e : (WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p]))
    (hS : WeightRingProperties)
    (hlift : ∀ f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, ∃ x : 𝓕.TT →+* Ql B.p, x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = f)
    (h : WeightDiamondIwasawaAlgebra D c) (hgood : ∀ x : 𝓕.TT →+* Ql B.p, x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h) ≠ 0 → 𝓕.Good x)
    (s : SrW D c) (F : SrW D c →+* PadicComplexUltrapower B.p) (hFA : ∀ w : c.WW, F (algebraMap c.WW _ w) = w.1)
    (hFG : ∀ g, IsOfFinOrder (F (ArtinSoluble.Iwasawa.of c.WW g)))
    (hFq : F (s * ArtinSoluble.Iwasawa.mapCoeff _ (oW c) h) ≠ 0) :
    ∃ X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.ClW X ∧ X (𝓕.sW s) ≠ 0 := by
  obtain ⟨θ, hθ, hθF⟩ := exists_fin_char (cstQ B.p) e F hFG
  refine Exists.elim (exists_char_point (c := c) hS θ hθ) fun χ hχ => Exists.elim hχ.2 fun fS hfS => ?_
  have hk := char_key e θ hθ (oW c) (cstQ B.p) (Oof B c.Ep).subtype (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype
    (fun _ => rfl) fS hfS.1.1 hfS.2 F hFA fun g => (hθF g).symm
  refine Exists.elim (hlift fS) fun x hx => ?_
  have h1 : F (ArtinSoluble.Iwasawa.mapCoeff _ (oW c) h) = cstQ B.p (fS h) := RingHom.congr_fun hk.1 h
  have h2 : F s * cstQ B.p (fS h) ≠ 0 := by rw [← h1, ← map_mul]; exact hFq
  have hne : x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h) ≠ 0 := fun hz =>
    right_ne_zero_of_mul h2 ((congrArg (cstQ B.p) ((RingHom.congr_fun hx h).symm.trans hz)).trans (map_zero _))
  have hev : EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)) := Eq.mpr (congrArg (EvSr χ) hx) hfS.1
  have hcl : 𝓕.Cl χ x := ⟨hgood x hne, hχ.1, hev⟩
  refine Exists.elim (existsUnique_ext 𝓕 e χ x hcl) fun X hX => ⟨X, ⟨χ, x, hcl, hX.1⟩, ?_⟩
  have h3 : F = X.comp 𝓕.sW := hk.2 (X.comp 𝓕.sW) hX.1.2 fun g =>
    ((congrArg X (ultrapowerStructureMap_of 𝓕 g)).trans (hX.1.1 _)).trans
      (congrArg (cstQ B.p) ((RingHom.congr_fun hx _).trans (hfS.2 g)))
  exact fun hz => left_ne_zero_of_mul h2 ((RingHom.congr_fun h3 s).trans hz)

theorem exists_lift_TT (hTinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT))
    (hfin : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) :
    ∃ x : 𝓕.TT →+* Ql B.p, x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = f :=
  @exists_lift (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Ql B.p) _ _ _ _ _ hfin hTinj f

end ArtinGaloisProofs.F8_zero
