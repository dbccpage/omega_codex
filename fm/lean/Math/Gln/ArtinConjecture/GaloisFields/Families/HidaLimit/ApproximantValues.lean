import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F11_one
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem exists_lift {A R L : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra.IsIntegral A R]
    (hinj : Function.Injective (algebraMap A R)) [Field L] [IsAlgClosed L] (y : A →+* L) :
    ∃ y' : R →+* L, y'.comp (algebraMap A R) = y := by
  have hP : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker y) ⊥
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  let A' := A ⧸ Ideal.comap (algebraMap A R) Q
  let R' := R ⧸ Q
  haveI : (Ideal.comap (algebraMap A R) Q).IsPrime := Ideal.comap_isPrime _ _
  haveI : IsDomain A' := Ideal.Quotient.isDomain _
  haveI : IsDomain R' := Ideal.Quotient.isDomain _
  have hinj' : Function.Injective (algebraMap A' R') := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker] at ha
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.1 ha
  haveI : Algebra.IsIntegral A' R' := Algebra.IsIntegral.quotient
  have hle : Ideal.comap (algebraMap A R) Q ≤ RingHom.ker y := le_of_eq hQP
  let j : A' →+* L := Ideal.Quotient.lift _ y fun a ha => hle ha
  have hj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ha' : y a = 0 := ha
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hQP]
    exact ha'
  letI : Algebra A' L := j.toAlgebra
  haveI : Module.IsTorsionFree A' R' := Module.isTorsionFree_iff_algebraMap_injective.2 hinj'
  haveI : Module.IsTorsionFree A' L := Module.isTorsionFree_iff_algebraMap_injective.2 hj
  haveI : Algebra.IsAlgebraic A' R' := Algebra.IsIntegral.isAlgebraic
  let e : R' →ₐ[A'] L := IsAlgClosed.lift
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => ?_⟩
  have h2 : (Ideal.Quotient.mk Q) (algebraMap A R a) = algebraMap A' R' (Ideal.Quotient.mk _ a) := rfl
  show e (Ideal.Quotient.mk Q (algebraMap A R a)) = y a
  rw [h2, e.commutes]
  rfl

theorem pt_smul {B : Base} {D : Datum B} (c' : Coef B) (x : WeightIwasawaAlgebra D c' →+* Ql B.p)
    (h1 : ∀ o : c'.O, x (algebraMap c'.O _ o) = o) (o : c'.O) (z : WeightIwasawaAlgebra D c') : x (o • z) = o * x z := by
  rw [Algebra.smul_def, map_mul, h1]

set_option maxHeartbeats 800000 in
theorem pt_tendsto {B : Base} {D : Datum B} (c' : Coef B) (x : WeightIwasawaAlgebra D c' →+* Ql B.p) (μ : WeightGroup D →* (Ql B.p)ˣ)
    (hμ : IsOfFinOrder μ) (hμc : Continuous fun g => (μ g : Ql B.p))
    (h1 : ∀ o : c'.O, x (algebraMap c'.O _ o) = o) (h2 : ∀ g, x (ArtinSoluble.Iwasawa.of c'.O g) = μ g)
    {u : ℕ → WeightIwasawaAlgebra D c'} {v : WeightIwasawaAlgebra D c'} (h : IsIwasawaUltralimit B.p u v) : Tendsto (fun n => x (u n)) NatHyperfilter₂ (𝓝 (x v)) := by
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨-, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c'
  obtain ⟨m, hm, hmμ⟩ := hμ.exists_pow_eq_one
  have hpow : ∀ g, (μ g : Ql B.p) ^ m = 1 := fun g => by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hmμ]; rfl
  have hnorm : ∀ g, ‖(μ g : Ql B.p)‖ = 1 := fun g =>
    IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hpow g⟩)
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup (WeightGroup D), ∀ g ∈ U, μ g = 1 := by
    let R : Finset (Ql B.p) := (Polynomial.nthRoots m (1 : Ql B.p)).toFinset.erase 1
    have e : ((μ.ker : Subgroup (WeightGroup D)) : Set (WeightGroup D)) = (fun g => (μ g : Ql B.p)) ⁻¹' (↑R : Set (Ql B.p))ᶜ := by
      ext g
      simp [R, Polynomial.mem_nthRoots hm, hpow g, MonoidHom.mem_ker, ← Units.val_eq_one]
    have ho : IsOpen ((μ.ker : Subgroup (WeightGroup D)) : Set (WeightGroup D)) := by
      rw [e]; exact R.finite_toSet.isClosed.isOpen_compl.preimage hμc
    exact ⟨⟨μ.ker, ho⟩, fun g hg => hg⟩
  have hz : ∀ z, ArtinSoluble.Iwasawa.proj U z = 0 → x z = 0 := by
    intro z hz
    have hz' : z ∈ ArtinSoluble.Iwasawa.augIdeal c'.O (U : Set (WeightGroup D)) := by
      rw [← ArtinSoluble.Iwasawa.ker_proj (p := B.p)]; exact hz
    refine Submodule.span_induction (fun w hw => ?_) (map_zero x)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hz'
    obtain ⟨g, hg, rfl⟩ := hw
    rw [map_sub, map_one, h2, hU g hg, Units.val_one, sub_self]
  have hsm : ∀ (o : c'.O) (z : WeightIwasawaAlgebra D c'), x (o • z) = (o : Ql B.p) * x z := pt_smul c' x h1
  have hle : ∀ a, ‖x a‖ ≤ 1 := by
    intro a
    obtain ⟨a', e1, e2⟩ := ArtinGaloisProofs.AnchorFamilyExistence.decomp U a
    have : x a = x a' := by rw [← sub_eq_zero, ← map_sub]; exact hz _ e1
    rw [this]
    clear e1 this
    induction e2 using Submodule.span_induction with
    | mem w hw => obtain ⟨g, rfl⟩ := hw; rw [h2, hnorm]
    | zero => simp
    | add w w' _ _ hw hw' => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw hw')
    | smul o w _ hw =>
      rw [hsm, norm_mul]
      exact mul_le_one₀ ((Valuation.mem_valuationSubring_iff _ _).1 o.2.2) (norm_nonneg _) hw
  exact ArtinGaloisProofs.AnchorFamilyExistence.tendsto_gen x (fun _ => ⟨U, fun z hz' => by rw [hz z hz', norm_zero]; positivity⟩) hle h

section fam
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A}

set_option maxHeartbeats 800000 in
theorem classicalPoint_of (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z) {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hy : 𝓕.ZAppr Z χ y Fs) (g : WeightGroup D) : y (Z.bB (ArtinSoluble.Iwasawa.of b.c'.O g)) = χ.μ g := by
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  have e1 : inW D c (ArtinSoluble.Iwasawa.of c.O g) = ArtinSoluble.Iwasawa.of c.O ((g, 1) : WeightGroup D × Dg D) := by
    simp [inW, iwasawaAlgebraMap]
    rfl
  have e2 : f (ArtinSoluble.Iwasawa.of c.O ((g, 1) : WeightGroup D × Dg D)) = ArtinSoluble.Iwasawa.of b.c'.O g := by
    rw [← e1, ← RingHom.comp_apply, hf.1]
    simp
  have e3 := hy.2.2.2.1.2.1 ((g, 1) : WeightGroup D × Dg D)
  simp only [RingHom.comp_apply, map_one, Units.val_one, mul_one] at e3
  rw [← e3]
  show y (Z.bB _) = y (algebraMap Z.Z Z.bar (Z.ρ (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (gl ((g, 1) : WeightGroup D × Dg D)))))
  rw [hZ.1 f hf, ← e2]
  rfl

theorem tendsto_approximable_point_of_ultralimit (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z) {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hy : 𝓕.ZAppr Z χ y Fs) {u : ℕ → WeightIwasawaAlgebra D b.c'} {v : WeightIwasawaAlgebra D b.c'} (h : IsIwasawaUltralimit B.p u v) :
    Tendsto (fun n => y (Z.bB (u n))) NatHyperfilter₂ (𝓝 (y (Z.bB v))) :=
  pt_tendsto b.c' (y.comp Z.bB) χ.μ hy.2.2.1 χ.cμ hy.1 (classicalPoint_of hS hZ hy) h

theorem appr_tendsto (hS : WeightRingProperties) {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)} {χ : Arith D} {y : Z.bar →+* Ql B.p}
    {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hy : 𝓕.ZAppr Z χ y Fs) {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    (hyn : ∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)) (s : bT D c) :
    Tendsto (fun n => yn n ((Zn n).bT (prT D c n s))) NatHyperfilter₂ (𝓝 (y (Z.bT (𝓕.π s)))) := by
  obtain ⟨f, hf, hl⟩ := hy.2.2.2.2.1
  refine (hl s).congr' ?_
  filter_upwards [hf, hyn] with n h1 h2
  have e := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS h1.1 h1.2 h2.2
  rw [e]
  rfl
end fam

end ArtinGaloisProofs.F11_one
