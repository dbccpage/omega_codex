import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.ExtensionOfDerivations
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.DerivationStatements
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.F8A_core
open ArtinGalois.FA

section Transfer
variable {B 𝒜 𝕂 : Type} [CommRing B] [CommRing 𝒜] [Algebra B 𝒜] [Field 𝕂]

lemma pow_alg (γB : B ≃+* B) (γ : 𝒜 ≃+* 𝒜) (hγ : ∀ x, γ (algebraMap B 𝒜 x) = algebraMap B 𝒜 (γB x)) :
    ∀ (g : ℕ) (x : B), (γ ^ g) (algebraMap B 𝒜 x) = algebraMap B 𝒜 ((γB ^ g) x) := by
  intro g
  induction g with
  | zero => intro x; rfl
  | succ g ih =>
    intro x
    rw [pow_succ, pow_succ]
    show (γ ^ g) (γ (algebraMap B 𝒜 x)) = algebraMap B 𝒜 ((γB ^ g) (γB x))
    rw [hγ, ih]

lemma pow_fix {X : Type} (γ : 𝒜 ≃+* 𝒜) (y : 𝒜 → X) (hy : ∀ x, y (γ x) = y x) :
    ∀ (g : ℕ) (x : 𝒜), y ((γ ^ g) x) = y x := by
  intro g
  induction g with
  | zero => intro x; rfl
  | succ g ih =>
    intro x
    rw [pow_succ]
    show y ((γ ^ g) (γ x)) = y x
    rw [ih, hy]

lemma pow_fixed (γ : 𝒜 ≃+* 𝒜) (a : 𝒜) (ha : γ a = a) : ∀ g : ℕ, (γ ^ g) a = a := by
  intro g
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [pow_succ]
    show (γ ^ g) (γ a) = a
    rw [ha, ih]

theorem der_transfer (y : 𝒜 →+* 𝕂) [Algebra.FormallyUnramified B (Localization.AtPrime (RingHom.ker y))]
    (γB : B ≃+* B) (γ : 𝒜 ≃+* 𝒜) (hγ : ∀ x, γ (algebraMap B 𝒜 x) = algebraMap B 𝒜 (γB x))
    (hy : ∀ x, y (γ x) = y x) (f : ℕ) (E : 𝒜 →+ 𝕂) (hE : ∀ a b, E (a * b) = y a * E b + y b * E a)
    (Dl : Derivation ℤ 𝕂 𝕂)
    (hD : ∀ b, Dl (y (algebraMap B 𝒜 b)) = ∑ g ∈ Finset.range f, E (algebraMap B 𝒜 ((γB ^ g) b)))
    (a : 𝒜) (ha : γ a = a) : Dl (y a) = f * E a := by
  let e₁ : 𝒜 →+ 𝕂 := (Dl : 𝕂 →ₗ[ℤ] 𝕂).toAddMonoidHom.comp y.toAddMonoidHom
  let e₂ : 𝒜 →+ 𝕂 := ∑ g ∈ Finset.range f, E.comp ((γ ^ g : 𝒜 ≃+* 𝒜) : 𝒜 →+* 𝒜).toAddMonoidHom
  have he₁ : ∀ x, e₁ x = Dl (y x) := fun x => rfl
  have he₂ : ∀ x, e₂ x = ∑ g ∈ Finset.range f, E ((γ ^ g) x) := fun x => by
    simp [e₂, AddMonoidHom.finset_sum_apply]
  have h1 : ∀ a b, e₁ (a * b) = y a * e₁ b + y b * e₁ a := by
    intro a b
    rw [he₁, he₁, he₁, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h2 : ∀ a b, e₂ (a * b) = y a * e₂ b + y b * e₂ a := by
    intro a b
    rw [he₂, he₂, he₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, hE, pow_fix γ y hy, pow_fix γ y hy]
  have hB : ∀ b, e₁ (algebraMap B 𝒜 b) = e₂ (algebraMap B 𝒜 b) := by
    intro b
    rw [he₁, he₂, hD]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [pow_alg γB γ hγ]
  have h := congrArg (fun e : 𝒜 →+ 𝕂 => e a) (der_unique (B := B) y e₁ e₂ h1 h2 hB)
  simp only [he₁, he₂, pow_fixed γ a ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

end Transfer

section Loc
variable {B : Type} [CommRing B] (I : Ideal B) [I.IsPrime] {𝕂 : Type} [Field 𝕂] [Algebra (B ⧸ I) 𝕂]
  [FaithfulSMul (B ⧸ I) 𝕂]

def ι : B →+* 𝕂 := (algebraMap (B ⧸ I) 𝕂).comp (Ideal.Quotient.mk I)

lemma ι_eq_zero_iff (x : B) : ι (𝕂 := 𝕂) I x = 0 ↔ x ∈ I := by
  rw [ι, RingHom.comp_apply, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

lemma ι_unit (s : I.primeCompl) : IsUnit (ι (𝕂 := 𝕂) I s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 ((ι_eq_zero_iff I _).mp h)

def πI : Localization.AtPrime I →+* 𝕂 := IsLocalization.lift (M := I.primeCompl) (ι_unit (𝕂 := 𝕂) I)

lemma πI_alg (x : B) : πI (𝕂 := 𝕂) I (algebraMap B _ x) = ι I x :=
  IsLocalization.lift_eq (M := I.primeCompl) _ _

def derivationDualNumberHom₂ (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) : B →+* DualNumberSynonym 𝕂 :=
  DualNumberSynonym.hom (ι I) ((algebraMap (B ⧸ I) 𝕂).toAddMonoidHom.comp d) (by
    intro a b
    show algebraMap (B ⧸ I) 𝕂 (d (a * b)) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I a) *
      algebraMap (B ⧸ I) 𝕂 (d b) + algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I b) * algebraMap (B ⧸ I) 𝕂 (d a)
    rw [hd a b, map_add, map_mul, map_mul])

def dLoc (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) : Localization.AtPrime I →+* DualNumberSynonym 𝕂 :=
  IsLocalization.lift (M := I.primeCompl) (g := derivationDualNumberHom₂ (𝕂 := 𝕂) I d hd) (fun s => DualNumberSynonym.isUnit_of_fst _ (by
    show ι I s ≠ 0
    exact (ι_unit I s).ne_zero))

lemma dLoc_alg (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) (x : B) :
    dLoc (𝕂 := 𝕂) I d hd (algebraMap B _ x) = derivationDualNumberHom₂ I d hd x :=
  IsLocalization.lift_eq (M := I.primeCompl) _ _

lemma dLoc_fst (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) (x : Localization.AtPrime I) :
    DualNumberSynonym.fst (dLoc (𝕂 := 𝕂) I d hd x) = πI I x := by
  have : DualNumberSynonym.fst.comp (dLoc (𝕂 := 𝕂) I d hd) = πI I := by
    refine IsLocalization.ringHom_ext I.primeCompl ?_
    ext b
    simp only [RingHom.comp_apply, dLoc_alg, πI_alg, derivationDualNumberHom₂, DualNumberSynonym.hom_apply, DualNumberSynonym.fst_mk]
  exact congrArg (fun F : Localization.AtPrime I →+* 𝕂 => F x) this

def dI (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) : Localization.AtPrime I →+ 𝕂 :=
  DualNumberSynonym.snd.comp (dLoc (𝕂 := 𝕂) I d hd).toAddMonoidHom

lemma isDer_piI_dI (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) : IsDer (πI (𝕂 := 𝕂) I) (dI I d hd) := by
  intro x y
  show DualNumberSynonym.snd (dLoc I d hd (x * y)) = _
  rw [map_mul, DualNumberSynonym.snd_mul, dLoc_fst, dLoc_fst]
  rfl

lemma extendedDerivation_algebraMap (d : B →+ B ⧸ I) (hd : IsDer (Ideal.Quotient.mk I) d) (x : B) :
    dI (𝕂 := 𝕂) I d hd (algebraMap B _ x) = algebraMap (B ⧸ I) 𝕂 (d x) := by
  show DualNumberSynonym.snd (dLoc I d hd (algebraMap B _ x)) = _
  rw [dLoc_alg]
  rfl

lemma ker_πI : RingHom.ker (πI (𝕂 := 𝕂) I) = I.map (algebraMap B (Localization.AtPrime I)) := by
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal I (Localization.AtPrime I)]
  refine le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)) ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I (Localization.AtPrime I), Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker, πI_alg, ι_eq_zero_iff]
  exact hx

variable (γB : B ≃+* B) (hγI : ∀ x, γB x - x ∈ I)
include hγI

lemma γB_mem_iff (x : B) : γB x ∈ I ↔ x ∈ I := by
  constructor
  · intro h; have := I.sub_mem h (hγI x); simpa using this
  · intro h; have := I.add_mem (hγI x) h; simpa using this

lemma map_primeCompl : I.primeCompl.map γB.toMonoidHom = I.primeCompl := by
  ext z
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => hx ((γB_mem_iff I γB hγI x).mp h)
  · intro hz
    refine ⟨γB.symm z, fun h => hz ?_, by simp⟩
    have := (γB_mem_iff I γB hγI (γB.symm z)).mpr h
    simpa using this

lemma ι_γB (x : B) : ι (𝕂 := 𝕂) I (γB x) = ι I x := by
  have : ι (𝕂 := 𝕂) I (γB x - x) = 0 := (ι_eq_zero_iff I _).mpr (hγI x)
  rw [map_sub, sub_eq_zero] at this
  exact this

def σI : Localization.AtPrime I ≃+* Localization.AtPrime I :=
  IsLocalization.ringEquivOfRingEquiv (M := I.primeCompl) (T := I.primeCompl) _ _ γB (map_primeCompl I γB hγI)

lemma σI_alg (x : B) : σI I γB hγI (algebraMap B _ x) = algebraMap B _ (γB x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

lemma πI_σI (x : Localization.AtPrime I) : πI (𝕂 := 𝕂) I (σI I γB hγI x) = πI I x := by
  have : (πI (𝕂 := 𝕂) I).comp (σI I γB hγI : Localization.AtPrime I →+* Localization.AtPrime I) = πI I := by
    refine IsLocalization.ringHom_ext I.primeCompl ?_
    ext b
    simp only [RingHom.comp_apply, RingHom.coe_coe, σI_alg, πI_alg, ι_γB I γB hγI]
  exact congrArg (fun F : Localization.AtPrime I →+* 𝕂 => F x) this

end Loc

end ArtinGaloisProofs.F8A_core
