import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Galois
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.IntermediateField
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ResidueFieldClosed
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.GaloisLayer

noncomputable section

namespace PadicSections
namespace G

open B

attribute [-instance] IsLocalRing.ResidueField.algebraOfIsIntegral

theorem natCast_prime_ne_zero_residueField {k₁ : Type} [Field k₁] (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) [CharP k₁ p] (O : ValuationSubring k₁) :
    ((l : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := by
  intro h
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    have h1 : ((p : ℕ) : O) = 0 := Subtype.ext (by simp [CharP.cast_eq_zero k₁ p])
    rw [← map_natCast (IsLocalRing.residue O), h1, map_zero]
  have hcop : IsCoprime (l : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes hl hp).2 (Ne.symm hpl))
  obtain ⟨a, b, hab⟩ := hcop
  have h2 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField O) hab
  push_cast at h2
  rw [h, hp0, mul_zero, mul_zero, add_zero] at h2
  exact zero_ne_one h2

theorem reduction_genus_le_of_layer_le {k₁ L M : Type} [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L]
    [Field M] [Algebra L M] (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP k₁ p]
    (O : ValuationSubring k₁) (W : ValuationSubring M) (N N' N'' : IntermediateField L M)
    (h1 : N ≤ N') (h2 : N' ≤ N'') [FiniteDimensional L N''] [IsGalois L N'']
    (hG : IsPGroup l (N'' ≃ₐ[L] N'')) (g₁ g₂ : ℤ)
    (hg1 : grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) g₁)
    (hg2 : grdOneGood (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) g₂) : g₁ ≤ g₂ := by
  classical
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineBAlgCl_holds k₁ O inferInstance
  letI iN : Algebra N N'' := (IntermediateField.inclusion (h1.trans h2)).toAlgebra
  letI iN' : Algebra N' N'' := (IntermediateField.inclusion h2).toAlgebra
  haveI : IsScalarTower L N N'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional N N'' := FiniteDimensional.right L N N''
  haveI : IsGalois N N'' := IsGalois.tower_top_of_isGalois L N N''
  have hGN : IsPGroup l (N'' ≃ₐ[N] N'') :=
    hG.of_injective (AlgEquiv.restrictScalarsHom L (A := N'') (S := N)) (fun a b h => by
      ext x; exact congrArg Subtype.val (congrArg (fun f : N'' ≃ₐ[L] N'' => f x) h))
  let w'' := W.comap N''.val.toRingHom
  have hc1 : w''.comap (algebraMap N N'') = W.comap N.val.toRingHom := rfl
  have hc2 : w''.comap (algebraMap N' N'') = W.comap N'.val.toRingHom := rfl
  obtain ⟨ho1, hF1, hgen1⟩ := hg1
  obtain ⟨ho2, hF2, hgen2⟩ := hg2
  have ho'' : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N'') O w'' := fun c => ho1 c
  letI aκF : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap N.val.toRingHom)) :=
    (grdOneResHom (grdOneIota (k₁ := k₁) N) O _ ho1).toAlgebra
  letI aκE : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w'') :=
    (grdOneResHom (grdOneIota (k₁ := k₁) N'') O w'' ho'').toAlgebra
  letI aFE : Algebra (IsLocalRing.ResidueField (W.comap N.val.toRingHom)) (IsLocalRing.ResidueField w'') :=
    (grdResGalMap (K := N) w'').toAlgebra
  letI aκK : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap N'.val.toRingHom)) :=
    (grdOneResHom (grdOneIota (k₁ := k₁) N') O _ ho2).toAlgebra
  have hκE : ∀ c : O, algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w'')
      (IsLocalRing.residue O c) = IsLocalRing.residue w'' (grdOneLoc (grdOneIota (k₁ := k₁) N'') O w'' ho'' c) :=
    fun c => rfl
  have hκF : ∀ c : O, algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap N.val.toRingHom))
      (IsLocalRing.residue O c) = IsLocalRing.residue _ (grdOneLoc (grdOneIota (k₁ := k₁) N) O _ ho1 c) :=
    fun c => rfl
  have hFE : ∀ a : W.comap N.val.toRingHom, algebraMap (IsLocalRing.ResidueField (W.comap N.val.toRingHom))
      (IsLocalRing.ResidueField w'') (IsLocalRing.residue _ a) =
      IsLocalRing.residue w'' (grdResGalIncl (K := N) w'' a) := fun a => rfl
  haveI : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap N.val.toRingHom))
      (IsLocalRing.ResidueField w'') := IsScalarTower.of_algebraMap_eq (fun r => by
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    rw [hκE, hκF, hFE]; rfl)
  have hl0κ := natCast_prime_ne_zero_residueField p l hp hl hpl O
  have hl0E : ((l : ℕ) : IsLocalRing.ResidueField w'') ≠ 0 := by
    rw [← map_natCast (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w''))]
    exact (map_ne_zero _).2 hl0κ
  obtain ⟨hfd, hgal, hGE⟩ := GrdResGal_holds N N'' l hl hGN w'' hl0E
  haveI := hfd
  haveI := hgal
  let φ' := grdResGalMap (K := N') w''
  have hφ' : ∀ a : W.comap N'.val.toRingHom, φ' (IsLocalRing.residue _ a) =
      IsLocalRing.residue w'' (grdResGalIncl (K := N') w'' a) := fun a => rfl
  let Kint : IntermediateField (IsLocalRing.ResidueField (W.comap N.val.toRingHom))
      (IsLocalRing.ResidueField w'') :=
    φ'.fieldRange.toIntermediateField (fun r => by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨IsLocalRing.residue _ ⟨(IntermediateField.inclusion h1 a.1 : N'), by exact a.2⟩, rfl⟩)
  let f : IsLocalRing.ResidueField (W.comap N'.val.toRingHom) →+* Kint :=
    φ'.codRestrict Kint (fun x => ⟨x, rfl⟩)
  have hfb : Function.Bijective f := ⟨f.injective, fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, Subtype.ext hx⟩⟩
  have hgK : IsGenus (IsLocalRing.ResidueField O) Kint g₂ :=
    isGenus_of_ringEquiv (RingEquiv.refl _) (RingEquiv.ofBijective f hfb) (fun r => by
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      rfl) hgen2
  exact @genus_le_genus_intermediateField l hl _ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap N.val.toRingHom))
    (IsLocalRing.ResidueField w'') _ _ _ _ aκF aFE aκE _ hfd hgal hl0κ hGE hF1 g₁ hgen1 Kint rfl g₂ hgK

theorem reduction_genus_monotone : ReductionGenusMonotone := by
  intro _ p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W _ N N' hfin hle g₁ g₂ h1 h2
  obtain ⟨N'', hle2, hfd, hgal, hG⟩ := exists_galois_isPGroup_layer_ge k₁ L A l (Set.range S) N'
  exact reduction_genus_le_of_layer_le p l hp hl hpl O W N N' N'' hle hle2 hG g₁ g₂ h1 h2
