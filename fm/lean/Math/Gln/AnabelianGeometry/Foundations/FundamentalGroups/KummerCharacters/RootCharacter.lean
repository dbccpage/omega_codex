import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Part07

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

section Kum

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem galois_apply_towerConstant (σ : HR.MarkedLineGaloisGroup l a) (z : HE.Cl K) : σ (HR.cM l a z) = HR.cM l a z :=
  σ.commutes _

theorem towerConstant_injective {z z' : HE.Cl K} (h : HR.cM l a z = HR.cM l a z') : z = z' := by
  unfold HR.cM at h
  exact (algebraMap (HE.Cl K) (RatFunc (HE.Cl K))).injective
    ((algebraMap (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a)).injective h)

theorem towerConstant_mul (z z' : HE.Cl K) : HR.cM l a (z * z') = HR.cM l a z * HR.cM l a z' := by
  unfold HR.cM; simp

theorem towerConstant_one : HR.cM l a (1 : HE.Cl K) = 1 := by
  unfold HR.cM; simp

theorem exists_rootOfUnity_apply_eq_towerConstant_mul (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (σ : HR.MarkedLineGaloisGroup l a) : ∃ ζ : HE.Cl K, ζ ^ (l ^ c) = 1 ∧ σ y = HR.cM l a ζ * y := by
  have h1 : (σ y / y) ^ (l ^ c) = 1 := by
    rw [div_pow, ← map_pow, hfix σ, div_self (pow_ne_zero _ hy0)]
  obtain ⟨ζ, hζ, hz⟩ := hC K l n a hl hl0 c _ h1
  refine ⟨ζ, hζ, ?_⟩
  rw [← hz, div_mul_cancel₀ _ hy0]

def kummerRootOfUnity (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (σ : HR.MarkedLineGaloisGroup l a) : HE.Cl K :=
  Classical.choose (exists_rootOfUnity_apply_eq_towerConstant_mul hC hl hl0 c y hy0 hfix σ)

theorem kummerRootOfUnity_spec (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (σ : HR.MarkedLineGaloisGroup l a) : (kummerRootOfUnity hC hl hl0 c y hy0 hfix σ) ^ (l ^ c) = 1 ∧
      σ y = HR.cM l a (kummerRootOfUnity hC hl hl0 c y hy0 hfix σ) * y :=
  Classical.choose_spec (exists_rootOfUnity_apply_eq_towerConstant_mul hC hl hl0 c y hy0 hfix σ)

theorem kummerRootOfUnity_eq (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (σ : HR.MarkedLineGaloisGroup l a) (ζ : HE.Cl K) (h : σ y = HR.cM l a ζ * y) :
    kummerRootOfUnity hC hl hl0 c y hy0 hfix σ = ζ := by
  have h2 := (kummerRootOfUnity_spec hC hl hl0 c y hy0 hfix σ).2
  rw [h] at h2
  exact (towerConstant_injective (mul_right_cancel₀ hy0 h2)).symm

theorem kummerRootOfUnity_ne (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (σ : HR.MarkedLineGaloisGroup l a) : kummerRootOfUnity hC hl hl0 c y hy0 hfix σ ≠ 0 := by
  intro h0
  have := (kummerRootOfUnity_spec hC hl hl0 c y hy0 hfix σ).1
  rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at this
  exact zero_ne_one this

end Kum

theorem isClosed_eq_of_constant_on_cosets {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f1 f2 : G → X) (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U)
    (hf1 : ∀ g, ∀ h ∈ U, f1 (g * h) = f1 g) (hf2 : ∀ g, ∀ h ∈ U, f2 (g * h) = f2 g) :
    IsClosed {g | f1 g = f2 g} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' U, ?_, (hU.preimage (continuous_const.mul continuous_id)), by simpa using h1⟩
  intro h hh
  have e : h = g * (g⁻¹ * h) := by group
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hg ⊢
  rw [e, hf1 g _ hh, hf2 g _ hh]
  exact hg

section Kum2

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem kummerRootOfUnity_mul (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (σ τ : HR.MarkedLineGaloisGroup l a) : kummerRootOfUnity hC hl hl0 c y hy0 hfix (σ * τ) =
      kummerRootOfUnity hC hl hl0 c y hy0 hfix σ * kummerRootOfUnity hC hl hl0 c y hy0 hfix τ := by
  apply kummerRootOfUnity_eq
  show σ (τ y) = _
  rw [(kummerRootOfUnity_spec hC hl hl0 c y hy0 hfix τ).2, map_mul, galois_apply_towerConstant,
    (kummerRootOfUnity_spec hC hl hl0 c y hy0 hfix σ).2, towerConstant_mul]
  ring

def kummerCharacterUnits (hC : KummerTowerRootsOfUnityConstant) (hl : l.Prime) (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c)) :
    HR.MarkedLineGaloisGroup l a →* (HE.Cl K)ˣ where
  toFun σ := Units.mk0 (kummerRootOfUnity hC hl hl0 c y hy0 hfix σ) (kummerRootOfUnity_ne hC hl hl0 c y hy0 hfix σ)
  map_one' := by
    ext
    simp only [Units.val_mk0, Units.val_one]
    apply kummerRootOfUnity_eq
    rw [towerConstant_one, one_mul]; rfl
  map_mul' σ τ := by
    ext
    simp only [Units.val_mk0, Units.val_mul]
    exact kummerRootOfUnity_mul hC hl hl0 c y hy0 hfix σ τ

theorem zpow_eq_pow_zmod_val_of_pow_eq_one {G : Type} [Group G] (N : ℕ) [NeZero N] (u : G) (hu : u ^ N = 1) (k : ℤ) :
    u ^ k = u ^ ((k : ZMod N).val) := by
  rw [← zpow_natCast, ZMod.val_intCast]
  conv_lhs => rw [← Int.emod_add_mul_ediv k N]
  rw [zpow_add, zpow_mul, zpow_natCast, hu, one_zpow, mul_one]

end Kum2

section Kum3

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}

theorem kummerCharacter_eq_pow_on_closure_zpowers (hC : KummerTowerRootsOfUnityConstant) (hO : KummerTowerStabilizerOpen) (hl : l.Prime)
    (hl0 : (l : HE.Cl K) ≠ 0) (c : ℕ)
    (y : HR.MarkedLineTower l a) (hy0 : y ≠ 0) (hfix : ∀ σ : HR.MarkedLineGaloisGroup l a, σ (y ^ (l ^ c)) = y ^ (l ^ c))
    (x : HR.MarkedLineGaloisGroup l a) (δ : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))) (hδ : Continuous δ)
    (hδx : δ x = Multiplicative.ofAdd 1) :
    ∀ g ∈ (Subgroup.zpowers x).topologicalClosure, kummerCharacterUnits hC hl hl0 c y hy0 hfix g =
      (kummerCharacterUnits hC hl hl0 c y hy0 hfix x) ^ (Multiplicative.toAdd (δ g)).val := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  set la := kummerCharacterUnits hC hl hl0 c y hy0 hfix with hla
  have hfixh : ∀ h : HR.MarkedLineGaloisGroup l a, h y = y → la h = 1 := by
    intro h hh
    ext
    show kummerRootOfUnity hC hl hl0 c y hy0 hfix h = 1
    apply kummerRootOfUnity_eq
    rw [towerConstant_one, one_mul]; exact hh
  have hU : IsOpen ({σ : HR.MarkedLineGaloisGroup l a | σ y = y} ∩ δ ⁻¹' {1}) :=
    (hO K l n a y).inter ((isOpen_discrete _).preimage hδ)
  have hcl : IsClosed {g | la g = la x ^ (Multiplicative.toAdd (δ g)).val} := by
    refine isClosed_eq_of_constant_on_cosets _ _ _ hU ⟨rfl, by simp⟩ ?_ ?_
    · intro g h hh
      rw [map_mul, hfixh h hh.1, mul_one]
    · intro g h hh
      have : δ h = 1 := hh.2
      rw [map_mul, this, mul_one]
  have hxN : la x ^ (l ^ c) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    exact (kummerRootOfUnity_spec hC hl hl0 c y hy0 hfix x).1
  intro g hg
  have hsub : ((Subgroup.zpowers x : Subgroup (HR.MarkedLineGaloisGroup l a)) : Set (HR.MarkedLineGaloisGroup l a)) ⊆
      {g | la g = la x ^ (Multiplicative.toAdd (δ g)).val} := by
    rintro g ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, map_zpow, hδx]
    rw [zpow_eq_pow_zmod_val_of_pow_eq_one (l ^ c) (la x) hxN k, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_one]
  have := closure_minimal hsub hcl
  exact this hg

end Kum3

end GenusZeroPrimeToP
end G
end PadicSections
