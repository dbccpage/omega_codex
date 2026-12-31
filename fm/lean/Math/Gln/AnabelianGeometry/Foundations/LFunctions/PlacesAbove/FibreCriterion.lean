import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.DecompositionGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing

noncomputable section

namespace PadicSections
namespace G
namespace PlaceFibreFixedField

open GaloisActionOnPlaces₄

variable {K : Type} [Field K]

theorem act_one (u : ValuationSubring (HE.Cl K)) : HE.act (1 : HE.GK K) u = u := by
  ext z; simp only [HE.act, ValuationSubring.mem_comap]; exact Iff.rfl

theorem le_preimageSubgroupGalois (N : Subgroup (HE.GK K)) [N.Normal] (C : Subgroup (HE.GK K ⧸ N)) : N ≤ FunctionFieldLFunctionRoots.preimageSubgroupGalois N C := by
  intro n hn
  rw [Subgroup.mem_comap]
  have : (QuotientGroup.mk' N n) = 1 := (QuotientGroup.eq_one_iff n).2 hn
  rw [this]; exact C.one_mem

theorem preimageSubgroupGalois_open (N : Subgroup (HE.GK K)) [N.Normal] (hNo : IsOpen (N : Set (HE.GK K)))
    (C : Subgroup (HE.GK K ⧸ N)) : IsOpen (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C : Set (HE.GK K)) :=
  Subgroup.isOpen_mono (le_preimageSubgroupGalois N C) hNo

theorem apply_eq_self_of_mem_Kp (H : Subgroup (HE.GK K)) (h : HE.GK K) (hh : h ∈ H) : ∀ a ∈ OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, h a = a :=
  fun a ha => (IntermediateField.mem_fixedField_iff H a).1 (IntermediateField.mem_inf.1 ha).1 h hh

theorem fib_iff {p : ℕ} {ka : Type} [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hp : p.Prime) (hK : B.IsFunField ka K) (N : Subgroup (HE.GK K)) [N.Normal]
    (hNo : IsOpen (N : Set (HE.GK K))) [Finite (HE.GK K ⧸ N)] (C : Subgroup (HE.GK K ⧸ N))
    (u : ValuationSubring (HE.Cl K)) (hu : u ≠ ⊤) (hI : ∀ i, HE.InertAt i u → i ∈ N) (d : ℕ)
    (g : HE.GK K) (hd : HE.DegIs p u d) (hg : HE.Fr p g u d) (σ τ : HE.GK K) :
    (HE.act σ u).comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C)) (HE.Cl K)) =
        (HE.act τ u).comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (FunctionFieldLFunctionRoots.preimageSubgroupGalois N C)) (HE.Cl K)) ↔
      ∃ c ∈ C, ∃ n : ℕ, (QuotientGroup.mk τ : HE.GK K ⧸ N) = c * QuotientGroup.mk σ *
        (QuotientGroup.mk g) ^ n := by
  set H := FunctionFieldLFunctionRoots.preimageSubgroupGalois N C
  have hgu : ∀ a, g a ∈ u ↔ a ∈ u := hg.2.1
  constructor
  · intro hY
    obtain ⟨h, hfix, hact⟩ := valuationSubringsConjugate_holds K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.act σ u) (HE.act τ u) hY
    have hH : h ∈ H := mem_of_fixes_separableFixedField H (preimageSubgroupGalois_open N hNo C) h (fun a ha => hfix a ha)
    have hρ : HE.act (σ⁻¹ * h⁻¹ * τ) u = u := by
      rw [act_mul, act_mul, ← hact, ← act_mul h⁻¹ h, inv_mul_cancel, act_one, ← act_mul,
        inv_mul_cancel, act_one]
    obtain ⟨n, hn⟩ := DecompositionGroupQuotient.dec_mk hp hK N hNo u hu hI d g hd hg _ hρ
    refine ⟨QuotientGroup.mk h, hH, n, ?_⟩
    rw [← hn]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    group
  · rintro ⟨c, hc, n, hn⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
    have hH : h ∈ H := hc
    have hm : (h * σ * g ^ n)⁻¹ * τ ∈ N := by
      rw [← QuotientGroup.eq]
      rw [hn]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
    set m := (h * σ * g ^ n)⁻¹ * τ with hmdef
    have hτ : τ = (h * ((σ * g ^ n) * m * (σ * g ^ n)⁻¹)) * (σ * g ^ n) := by
      rw [hmdef]; group
    have hH' : h * ((σ * g ^ n) * m * (σ * g ^ n)⁻¹) ∈ H :=
      H.mul_mem hH (le_preimageSubgroupGalois N C ((inferInstance : N.Normal).conj_mem m hm _))
    rw [hτ, act_mul (h * _) (σ * g ^ n), act_mul σ (g ^ n), act_pow g u hgu,
      comap_act_fix _ _ (apply_eq_self_of_mem_Kp H _ hH')]

end PlaceFibreFixedField
end G
end PadicSections
