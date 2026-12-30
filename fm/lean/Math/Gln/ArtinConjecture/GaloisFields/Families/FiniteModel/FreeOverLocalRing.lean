import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Finite
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelFreeOverLocalRing
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem unit_or_one_sub {B : Base} {c : Coef B} (a : c.O) : IsUnit a ∨ IsUnit (1 - a) := by
  have key : ∀ b : c.O, Valued.v (b : Ql B.p) = (1 : NNReal) → IsUnit b := by
    intro b hb
    have hb0 : (b : Ql B.p) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hb
      exact zero_ne_one hb
    refine IsUnit.of_mul_eq_one ⟨(b : Ql B.p)⁻¹, c.Ep.inv_mem b.2.1, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hb0))
    show Valued.v ((b : Ql B.p)⁻¹) ≤ (1 : NNReal)
    rw [map_inv₀, hb, inv_one]
  by_cases h : Valued.v (a : Ql B.p) = (1 : NNReal)
  · exact Or.inl (key a h)
  · refine Or.inr (key _ ?_)
    have hlt : Valued.v (a : Ql B.p) < (1 : NNReal) := lt_of_le_of_ne a.2.2 h
    show Valued.v ((1 : Ql B.p) - a) = (1 : NNReal)
    exact Valuation.map_one_sub_of_lt _ hlt

theorem resS_algebraMap {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (o : c.O) :
    levelAlgebraAugmentation D c n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = o := by
  show ((MonoidAlgebra.liftNCRingHom (RingHom.id c.O) (1 : (WeightGroup D ⧸ (⊤ : OpenSubgroup (WeightGroup D)).toSubgroup) →* c.O)
      fun _ _ => Commute.one_right _).comp (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightGroup D))).toRingHom).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _)
    (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = o
  simp [MonoidAlgebra.coe_algebraMap]

theorem isLocal {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} (ha : IsOpenLevelIdeal n 𝔞)
    [Nontrivial (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)] : IsLocalRing (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := by
  obtain ⟨-, j, hj⟩ := ha
  have hnil : ∀ x ∈ RingHom.ker (levelAlgebraAugmentation D c n), IsNilpotent (Ideal.Quotient.mk 𝔞 x) := fun x hx =>
    ⟨j, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hj (Ideal.pow_mem_pow hx j)⟩
  have hsurj : Function.Surjective (levelAlgebraAugmentation D c n) := fun o =>
    ⟨algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) o), resS_algebraMap o⟩
  have key : ∀ x, IsUnit (levelAlgebraAugmentation D c n x) → IsUnit (Ideal.Quotient.mk 𝔞 x) := by
    intro x hx
    obtain ⟨o, ho⟩ := hx.exists_right_inv
    obtain ⟨y, hy⟩ := hsurj o
    have hm : x * y - 1 ∈ RingHom.ker (levelAlgebraAugmentation D c n) := by
      rw [RingHom.mem_ker, map_sub, map_mul, hy, ho, map_one, sub_self]
    have := (hnil _ hm).isUnit_one_add
    rw [map_sub, map_one, add_sub_cancel, map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rcases unit_or_one_sub (levelAlgebraAugmentation D c n x) with h | h
  · exact Or.inl (key x h)
  · refine Or.inr ?_
    have h2 := key (1 - x) (by rwa [map_sub, map_one])
    rwa [map_sub, map_one] at h2

theorem toMat {A : Type} [CommRing A] (C : CochainComplex (ModuleCat A) ℕ) (r : ℕ → ℕ)
    (e : ∀ i, C.X i ≃ₗ[A] (Fin (r i) → A)) :
    ∃ (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) A) (dd : ∀ i, d (i + 1) * d i = 0),
      Nonempty (toCC r d dd ≅ C) := by
  let f : ∀ i, (Fin (r i) → A) →ₗ[A] (Fin (r (i + 1)) → A) := fun i =>
    (e (i + 1)).toLinearMap ∘ₗ (C.d i (i + 1)).hom ∘ₗ (e i).symm.toLinearMap
  have hdd : ∀ i, LinearMap.toMatrix' (f (i + 1)) * LinearMap.toMatrix' (f i) = 0 := fun i => by
    rw [← LinearMap.toMatrix'_comp]
    have h0 : f (i + 1) ∘ₗ f i = 0 := LinearMap.ext fun x => by
      have h := ConcreteCategory.congr_hom (C.d_comp_d i (i + 1) (i + 1 + 1)) ((e i).symm x)
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
      exact (congrArg (e (i + 1 + 1)) h).trans (map_zero _)
    rw [h0, map_zero]
  refine ⟨fun i => LinearMap.toMatrix' (f i), hdd, ⟨HomologicalComplex.Hom.isoOfComponents
    (fun i => (e i).symm.toModuleIso) ?_⟩⟩
  rintro i j (rfl : i + 1 = j)
  ext1
  simp only [toCC, CochainComplex.of_d, LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
  refine LinearMap.ext fun x => ?_
  show (C.d i (i + 1)).hom ((e i).symm x) = (e (i + 1)).symm ((LinearMap.toMatrix' (f i)) *ᵥ x)
  rw [LinearMap.toMatrix'_mulVec]
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem exists_equiv {A P : Type} [CommRing A] [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] (hA : Nontrivial A → IsLocalRing A) :
    ∃ r : ℕ, Nonempty (P ≃ₗ[A] (Fin r → A)) ∧ (Subsingleton P → r = 0) := by
  rcases subsingleton_or_nontrivial P with h | h
  · exact ⟨0, ⟨LinearEquiv.ofSubsingleton P (Fin 0 → A)⟩, fun _ => rfl⟩
  · have : Nontrivial A := Module.nontrivial A P
    have := hA this
    have : Module.Free A P := Module.free_of_flat_of_isLocalRing
    exact ⟨_, ⟨(Module.finBasis A P).equivFun⟩, fun h' => absurd h (not_nontrivial_iff_subsingleton.2 h')⟩

theorem main : OpsIn2 → OpenFin → FinCc → FinModelM := by
  intro hOps _ _ B D c W0 hN _ n 𝔞 ha
  refine ⟨1, fun cc hcc => ?_⟩
  obtain ⟨w, hw, htf⟩ := hN
  have hTF : HasTorsionFreeLocalFactor (LevelSubgroup D n cc) := hOps.2.1 B D n cc w hw htf
  obtain ⟨-, hO, hC⟩ := hOps.1 B D n cc hcc
  have hL5 : Lem5 (B := B) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hOps
    exact h B
  obtain ⟨X, top, htop, hret, ⟨he⟩⟩ := hL5 D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) hTF hO hC
  obtain ⟨hVfree, hVfin, -⟩ := descendedLatticeFreeSpanning_holds (B := B) D c W0
  have hloc : Nontrivial (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) → IsLocalRing (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := fun _ => isLocal ha
  have hX : ∀ i, ∃ r : ℕ, Nonempty (X.X i ≃ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] (Fin r → LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) ∧
      (Subsingleton (X.X i) → r = 0) := fun i => by
    obtain ⟨r, s, t, hts⟩ := hret i
    have : Module.Projective (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (X.X i) := Module.Projective.of_split s t hts
    have : Module.Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (X.X i) :=
      Module.Finite.of_surjective t fun x => ⟨s x, LinearMap.congr_fun hts x⟩
    exact exists_equiv hloc
  choose r e hr using hX
  obtain ⟨d, dd, ⟨iso⟩⟩ := toMat X r fun i => (e i).some
  exact ⟨r, d, dd, ⟨top, fun i hi => hr i (ModuleCat.subsingleton_of_isZero (htop i hi))⟩,
    ⟨(HomotopyEquiv.ofIso iso).trans he.symm⟩⟩

end ArtinGaloisProofs.FiniteModelFreeOverLocalRing

theorem ArtinGalois.Fam.finiteModelOfFiniteCochains_holds : ArtinGalois.Fam.FiniteModelOfFiniteCochains := by
  unfold ArtinGalois.Fam.FiniteModelOfFiniteCochains
  exact ArtinGaloisProofs.FiniteModelFreeOverLocalRing.main
