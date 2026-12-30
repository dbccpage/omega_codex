import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.TensorAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open Filter ArtinSoluble
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.WeightAlgebraDensity
open ArtinGalois.Fam ArtinGaloisProofs.ClassicalPointsDense

theorem exists_y [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} {T : Type} [CommRing T] (Z : Over b T)
    [PComplete B.p b.c'.O] [PComplete B.p b.c'.WW] [IsFiniteZpModule B.p (WeightGroup D)] [IsFiniteZpModule B.p (WeightGroup D × Dg D)]
    (hS : WeightRingProperties) {m : ℕ} (eW : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (hint : Z.bB.IsIntegral)
    {R : Type} [CommRing R] (eL : Z.bar →+* R) (eR : Iwasawa b.c'.WW (WeightGroup D) →+* R)
    (hLR : ∀ r : WeightIwasawaAlgebra D b.c', eL (Z.bB r) = eR (Iwasawa.mapCoeff (WeightGroup D) (oW b.c') r))
    (Y : R →+* PadicComplexUltrapower B.p)
    (hYA : ∀ o : b.c'.WW, Y (eR (algebraMap b.c'.WW _ o)) = o.1)
    (hYG : ∀ g, IsOfFinOrder (Y (eR (Iwasawa.of b.c'.WW g)))) :
    ∃ (y : Z.bar →+* Ql B.p) (μ : WeightGroup D →* (Ql B.p)ˣ), IsOfFinOrder μ ∧
      Y.comp eL = (cstQ B.p).comp y ∧ (∀ o : b.c'.O, y (Z.bB (algebraMap b.c'.O _ o)) = o) ∧
      ∀ g, y (Z.bB (Iwasawa.of b.c'.O g)) = μ g := by
  let G : WeightIwasawaAlgebra D b.c' →+* PadicComplexUltrapower B.p := (Y.comp eR).comp (Iwasawa.mapCoeff (WeightGroup D) (oW b.c'))
  have hGA : ∀ o : b.c'.O, G (algebraMap b.c'.O _ o) = cstQ B.p (o : Ql B.p) := fun o =>
    (congrArg (fun x => Y (eR x)) (Iwasawa.mapCoeff_algebraMap (oW b.c') o)).trans (hYA (oW b.c' o))
  have hGG : ∀ g, G (Iwasawa.of b.c'.O g) = Y (eR (Iwasawa.of b.c'.WW g)) := fun g =>
    congrArg (fun x => Y (eR x)) (Iwasawa.mapCoeff_of (oW b.c') g)
  obtain ⟨μ, hμ, hμF⟩ := ArtinGaloisProofs.F8_zero.exists_fin_char (cstQ B.p) eW G fun g => by rw [hGG]; exact hYG g
  obtain ⟨M₁, hM₁, hμ1⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  let θ' : WeightGroup D × Dg D →* (Ql B.p)ˣ := μ.comp (MonoidHom.fst _ _)
  have hθ' : IsOfFinOrder θ' := isOfFinOrder_iff_pow_eq_one.2 ⟨M₁, hM₁, MonoidHom.ext fun g => by
    show μ g.1 ^ M₁ = 1
    exact DFunLike.congr_fun hμ1 g.1⟩
  obtain ⟨χ', -, fS', hfS', hfSG'⟩ := ArtinGaloisProofs.F8_zero.exists_char_point (c := b.c') hS θ' hθ'
  have hker : IsOpen (μ.ker : Set (WeightGroup D)) := ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow eW hM₁ μ hμ1
  have hGF : G = (cstQ B.p).comp (fS'.comp (inW D b.c')) := by
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open (ArtinGaloisProofs.F8_zero.kerOpenSubgroup μ hker) (fun g hg => ?_) (fun o => ?_) fun g => ?_
    · refine (hμF g).symm.trans ?_
      rw [show μ g = 1 from MonoidHom.mem_ker.1 hg, Units.val_one, map_one]
    · exact (hGA o).trans (congrArg (cstQ B.p) (((congrArg fS' (inW_algebraMap_eq (c := b.c') o)).trans (hfS'.1 o)).symm))
    · exact (hμF g).symm.trans
        (congrArg (cstQ B.p) (((congrArg fS' (inW_of (c := b.c') g)).trans (hfSG' (g, 1))).symm))
  have hR0 : ∀ r : WeightIwasawaAlgebra D b.c', (Y.comp eL) (Z.bB r) ∈ (cstQ B.p).range := fun r => by
    rw [RingHom.comp_apply, hLR r]
    exact RingHom.mem_range.2 ⟨fS' (inW D b.c' r), (DFunLike.congr_fun hGF r).symm⟩
  have hrange : ∀ z : Z.bar, (Y.comp eL) z ∈ (cstQ B.p).range :=
    mem_range_of_integral (cstQ B.p) Z.bB hint (Y.comp eL) hR0
  have hcinj : Function.Injective (cstQ B.p) := (cstQ B.p).injective
  let e0 : Ql B.p ≃+* (cstQ B.p).range := RingEquiv.ofBijective (cstQ B.p).rangeRestrict
    ⟨fun x x' hx => hcinj (congrArg Subtype.val hx), RingHom.rangeRestrict_surjective _⟩
  let y : Z.bar →+* Ql B.p := e0.symm.toRingHom.comp ((Y.comp eL).codRestrict _ hrange)
  have hy : ∀ z, cstQ B.p (y z) = Y (eL z) := fun z =>
    congrArg Subtype.val (e0.apply_symm_apply ((Y.comp eL).codRestrict _ hrange z))
  have hFc : ∀ r, cstQ B.p (y (Z.bB r)) = G r := fun r => (hy _).trans (congrArg Y (hLR r))
  exact ⟨y, μ, hμ, RingHom.ext fun z => (hy z).symm, fun o => hcinj ((hFc _).trans (hGA o)),
    fun g => hcinj ((hFc _).trans (hμF g).symm)⟩

theorem finish [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} (hZ : 𝓕.IsGoodComponent Z) (hS : WeightRingProperties)
    [PComplete B.p c.O] [PComplete B.p c.WW] [IsFiniteZpModule B.p (WeightGroup D × Dg D)]
    {d : ℕ} (eP : (WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p]))
    (J : Ideal 𝓕.A) (hJ : ∀ (L : Type) [Field L] (y : 𝓕.A →+* L), 𝔊.good L (y.comp 𝓕.π) ↔ ∃ a ∈ J, y a ≠ 0)
    (happ : ∀ (χ : Arith D) (x : 𝓕.A →+* Ql B.p), 𝔊.good (Ql B.p) (x.comp 𝓕.π) → IsOfFinOrder χ.μ →
        EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) →
        ∃ Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ, LimOf χ (x.comp 𝓕.π) Fs ∧ ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, IsInv (Fs n))
    (a : 𝓕.A) (haJ : a ∈ J) (y : Z.bar →+* Ql B.p) (μ : WeightGroup D →* (Ql B.p)ˣ) (hμ : IsOfFinOrder μ)
    (hFA : ∀ o : b.c'.O, y (Z.bB (algebraMap b.c'.O _ o)) = o)
    (hFG : ∀ g, y (Z.bB (Iwasawa.of b.c'.O g)) = μ g) (hne : y (Z.bT a) ≠ 0) :
    ∃ (χ : Arith D) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), 𝓕.ZAppr Z χ y Fs := by
  let F : WeightIwasawaAlgebra D b.c' →+* Ql B.p := y.comp Z.bB
  have hFA' : ∀ o : b.c'.O, F (algebraMap b.c'.O _ o) = o := hFA
  obtain ⟨M₁, hM₁, hμ1⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  let δ : Dg D →* (Ql B.p)ˣ := (Units.map (Oof B b.c'.Ep).subtype.toMonoidHom).comp b.δ
  let θ : WeightGroup D × Dg D →* (Ql B.p)ˣ := μ.comp (MonoidHom.fst _ _) * δ.comp (MonoidHom.snd _ _)
  obtain ⟨M₂, hM₂, hδ1⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  have hθM : θ ^ (M₁ * M₂) = 1 := MonoidHom.ext fun g => by
    have x1 : μ g.1 ^ M₁ = 1 := DFunLike.congr_fun hμ1 g.1
    have x2 : δ g.2 ^ M₂ = 1 := by
      show Units.map _ (b.δ g.2) ^ M₂ = 1
      rw [← map_pow, show b.δ g.2 ^ M₂ = 1 from DFunLike.congr_fun hδ1 g.2, map_one]
    show (μ g.1 * δ g.2) ^ (M₁ * M₂) = 1
    rw [mul_pow, pow_mul, x1, one_pow, mul_comm M₁ M₂, pow_mul, x2, one_pow, mul_one]
  have hθ : IsOfFinOrder θ := isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.mul_pos hM₁ hM₂, hθM⟩
  obtain ⟨χ, hχ, fS, hfS, hfSG⟩ := ArtinGaloisProofs.F8_zero.exists_char_point (c := c) hS θ hθ
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  have hFf : F.comp f = fS := by
    have hG : ∀ g, F (f (Iwasawa.of c.O g)) = θ g := fun g => by
      rw [isTo_of hf, map_mul, hFA']
      show F (Iwasawa.of b.c'.O g.1) * _ = (μ g.1 : Ql B.p) * δ g.2
      rw [show F (Iwasawa.of b.c'.O g.1) = (μ g.1 : Ql B.p) from hFG g.1]
      rfl
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open
      (ArtinGaloisProofs.F8_zero.kerOpenSubgroup θ (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow eP (Nat.mul_pos hM₁ hM₂) θ hθM)) (fun g hg => ?_)
      (fun o => ?_) fun g => (hG g).trans (hfSG g).symm
    · show F (f _) = 1
      rw [hG g, show θ g = 1 from hg, Units.val_one]
    · show F (f _) = _
      rw [isTo_alg hf, hFA']
      exact (hfS.1 o).symm
  have hgood : 𝔊.good (Ql B.p) ((y.comp Z.bT).comp 𝓕.π) := (hJ (Ql B.p) (y.comp Z.bT)).2 ⟨a, haJ, hne⟩
  have hev : EvSr χ (y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A))) := by
    have : y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) = fS := RingHom.ext fun s => by
      rw [← hFf]
      exact congrArg (fun z => y (algebraMap Z.Z Z.bar z)) (hZ.1 f hf s)
    rw [this]; exact hfS
  obtain ⟨Fs, hlim, hinv⟩ := happ χ (y.comp Z.bT) hgood hχ hev
  exact ⟨χ, Fs, hFA, hgood, hχ, hev, hlim, hinv⟩

end ArtinGaloisProofs.WeightAlgebraDensity
