import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.CharacterGlobalLocal
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.LocalNoninvariance.CommutatorClosure
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.LocalNonInvariantCharacter
open WeilDeligneTheory

theorem phi_spec (x : Pt) : IsPhiL x (localArtinMap₂ x) := Classical.epsilon_spec (ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).exists

theorem localNorm_eq₃ (R : WeilDeligneTheory.T.Rec) (x y : Pt) (hle : x.IsLocalExtension y) (F : x.K →+* y.K) (hF : x.IsExt y F) (b : y.K) :
    x.nm y b = (letI := F.toAlgebra; Algebra.norm x.K b) := by
  have h : ∃ f, x.IsExt y f := ⟨F, hF⟩
  unfold Pt.nm
  rw [dif_pos h]
  have : h.choose = F := (R.ext x y hle).unique h.choose_spec hF
  rw [this]

theorem dvd_deg (R : WeilDeligneTheory.T.Rec) (x y : Pt) (hle : x.IsLocalExtension y) (hab : x.Ab y) {p : ℕ} [Fact p.Prime]
    (f : x.D →* Multiplicative (ZMod p)) (hf : ∀ g, f g = 1 ↔ (g : AbsGaloisRat) ∈ y.D) (g₀ : x.D) (hg₀ : f g₀ ≠ 1)
    (F : x.K →+* y.K) (hF : x.IsExt y F) : p ∣ (letI := F.toAlgebra; Module.finrank x.K y.K) := by
  letI := F.toAlgebra
  obtain ⟨hN, hS⟩ := (phi_spec x).2 y hab
  obtain ⟨a, g', ha, hg'⟩ := hS g₀
  have e1 : f (g'⁻¹ * g₀) = 1 := (hf _).2 (by simpa using hg')
  have e2 : f g' = f g₀ := by
    rw [map_mul, map_inv, inv_mul_eq_one] at e1; exact e1
  set d := Module.finrank x.K y.K
  have hφ : localArtinMap₂ x (a ^ d) = toAb (g' ^ d) := by
    rw [map_pow, ha]; rfl
  have hmem : a ^ d ∈ x.LocalNormGroup y := by
    refine ⟨Units.map F.toMonoidHom a, ?_⟩
    rw [localNorm_eq₃ R x y hle F hF]
    show ((a ^ d : x.Kˣ) : x.K) = Algebra.norm x.K (algebraMap x.K y.K (a : x.K))
    rw [Algebra.norm_algebraMap, Units.val_pow_eq_pow_val]
  have h3 : ((g' ^ d : x.D) : AbsGaloisRat) ∈ y.D := (hN _ _ hφ).2 hmem
  have h4 : f g' ^ d = 1 := by rw [← map_pow]; exact (hf _).2 h3
  have h5 : orderOf (f g') = p := by
    apply orderOf_eq_prime
    · have := pow_card_eq_one (G := Multiplicative (ZMod p)) (x := f g')
      simpa [ZMod.card] using this
    · rw [e2]; exact hg₀
  rw [← h5]; exact orderOf_dvd_of_pow_eq_one h4

theorem localNorm_rootOfUnity_eq_one (R : WeilDeligneTheory.T.Rec) (x y : Pt) (hle : x.IsLocalExtension y) (hab : x.Ab y) {p : ℕ} [Fact p.Prime]
    (f : x.D →* Multiplicative (ZMod p)) (hf : ∀ g, f g = 1 ↔ (g : AbsGaloisRat) ∈ y.D) (g₀ : x.D) (hg₀ : f g₀ ≠ 1)
    (ζ : y.K) (hζ : ζ ^ p = 1) : x.nm y ζ = 1 := by
  obtain ⟨F, hF, -⟩ := R.ext x y hle
  have hd := dvd_deg R x y hle hab f hf g₀ hg₀ F hF
  rw [localNorm_eq₃ R x y hle F hF]
  letI := F.toAlgebra
  set d := Module.finrank x.K y.K
  set c := Algebra.norm x.K ζ with hc
  have hcp : c ^ p = 1 := by rw [hc, ← map_pow, hζ, map_one]
  by_contra hne
  have ho : orderOf c = p := orderOf_eq_prime hcp hne
  have hprim : IsPrimitiveRoot c p := ho ▸ IsPrimitiveRoot.orderOf c
  have hprim' : IsPrimitiveRoot (algebraMap x.K y.K c) p := hprim.map_of_injective F.injective
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, hi⟩ := hprim'.eq_pow_of_pow_eq_one hζ
  apply hne
  obtain ⟨e, he⟩ := hd
  have he' : Module.finrank x.K y.K = p * e := he
  rw [hc, ← hi, ← map_pow, Algebra.norm_algebraMap, ← pow_mul, he', mul_comm i,
    mul_assoc, pow_mul, hcp, one_pow]

end ArtinGaloisProofs.LocalNonInvariantCharacter
