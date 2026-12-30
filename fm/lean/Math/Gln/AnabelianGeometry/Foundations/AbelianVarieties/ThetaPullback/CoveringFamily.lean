import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Defs
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.RationalRatio

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem thetaCharacter_add_left (T : ThetaVarietyData K Ω) (y y' : T.Λ) (X : T.M) :
    T.χv (y + y') X = T.χv y X * T.χv y' X := by
  simp [ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul]

theorem thetaCharacter_nsmul_left (T : ThetaVarietyData K Ω) (y : T.Λ) (m : ℕ) (X : T.M) :
    T.χv (m • y) X = T.χv y X ^ m := by
  simp [ThetaVarietyData.χv, map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]

theorem thetaCharacter_nsmul_right (T : ThetaVarietyData K Ω) (y : T.Λ) (m : ℕ) (X : T.M) :
    T.χv y (m • X) = T.χv y X ^ m := by
  simp [ThetaVarietyData.χv, map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]

theorem normalizedThetaTranslate_add_lattice (T : ThetaVarietyData K Ω)
    (ho1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X) (m : ℕ) {b y : T.M}
    (hb : b ∈ T.TorsionPreimageSubgroup m) (hy : y ∈ T.Λ) :
    ∃ e : Ω, e ≠ 0 ∧ ∀ X, NormalizedThetaTranslate T m (b + y) X = e * NormalizedThetaTranslate T m b X := by
  refine ⟨T.c ⟨y, hy⟩ * T.χv ⟨y, hy⟩ b, mul_ne_zero (Units.ne_zero _) (chiv_ne_zero T _ _),
    fun X => ?_⟩
  unfold NormalizedThetaTranslate
  have hmb : m • b ∈ T.Λ := hb
  have hmy : m • y ∈ T.Λ := T.Λ.nsmul_mem hy m
  have hmby : m • (b + y) ∈ T.Λ := by rw [smul_add]; exact T.Λ.add_mem hmb hmy
  have e1 : m • X + (b + y) = (m • X + b) + ((⟨y, hy⟩ : T.Λ) : T.M) := by
    simp only; abel
  have hs : (⟨m • (b + y), hmby⟩ : T.Λ) = ⟨m • b, hmb⟩ + m • (⟨y, hy⟩ : T.Λ) :=
    Subtype.ext (by simp [smul_add])
  have hx1 : T.χx (m • (b + y)) X = T.χv ⟨m • b, hmb⟩ X * T.χv ⟨y, hy⟩ X ^ m := by
    unfold ThetaVarietyData.χx; rw [dif_pos hmby, hs, thetaCharacter_add_left, thetaCharacter_nsmul_left]
  have hx2 : T.χx (m • b) X = T.χv ⟨m • b, hmb⟩ X := by
    unfold ThetaVarietyData.χx; rw [dif_pos hmb]
  rw [e1, ho1, hx1, hx2, chiv_add_eq_mul, thetaCharacter_nsmul_right]
  have h1 := chiv_ne_zero T ⟨m • b, hmb⟩ X
  have h2 := chiv_ne_zero T ⟨y, hy⟩ X
  field_simp

end W

section R

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem exists_isTorsionCoveringFamily (hDv : Dv) (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (hpm : ¬ p ∣ m) :
    Finite (T.TorsionQuotient m) ∧ ∃ c : T.TorsionQuotient m → T.M, IsTorsionCoveringFamily k T m c := by
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  obtain ⟨-, hfin, hflm⟩ := hDv p K k Ω hp hU h T hT m hpm
  refine ⟨hfin, ?_⟩
  have hrep : ∀ x : T.TorsionQuotient m, ∃ cx : T.M, cx ∈ T.TorsionPreimageSubgroup m ∧ T.IsFixedOverSubfield (k0 K k Ω) cx ∧
      ∀ A (hA : A ∈ T.TorsionPreimageSubgroup m), (QuotientAddGroup.mk (⟨A, hA⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x → A - cx ∈ T.Λ := by
    intro x
    obtain ⟨y, hy, hfx⟩ := hT.o6b (k0 K k Ω) hk0 (Quotient.out x : T.TorsionPreimageSubgroup m)
      (hflm _ (Quotient.out x).2)
    have hyT : y ∈ T.TorsionPreimageSubgroup m := T.Λ.nsmul_mem hy m
    refine ⟨(Quotient.out x : T.TorsionPreimageSubgroup m) + y, (T.TorsionPreimageSubgroup m).add_mem (Quotient.out x).2 hyT, hfx, ?_⟩
    intro A hA hAx
    have e : (QuotientAddGroup.mk (Quotient.out x) : T.TorsionQuotient m) = QuotientAddGroup.mk ⟨A, hA⟩ :=
      (Quotient.out_eq x).trans hAx.symm
    have e2 := (QuotientAddGroup.eq.1 e)
    rw [AddSubgroup.mem_addSubgroupOf] at e2
    have e3 : A - ((Quotient.out x : T.TorsionPreimageSubgroup m) + y : T.M) =
        ((-(Quotient.out x) + (⟨A, hA⟩ : T.TorsionPreimageSubgroup m) : T.TorsionPreimageSubgroup m) : T.M) - y := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
    rw [e3]
    exact T.Λ.sub_mem e2 hy
  choose c hcT hcF hcE using hrep
  exact ⟨c, fun x => ⟨hcT x, hcF x⟩, fun A hA => ⟨_, hcE _ A hA rfl⟩⟩

end R

end PadicSections.G.Mv
