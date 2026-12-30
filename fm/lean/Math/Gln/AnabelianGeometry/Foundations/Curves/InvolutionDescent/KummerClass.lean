import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerDivisor
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerMultiples
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.PicardTransport

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace KummerDivisorOrder

theorem aux (hL : TowerLevelProperty) (hP0 : TowerPairFirstStep) :
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ M : Subgroup 𝒯.Pg, M = Sab 𝒯.d 𝒯.ρ' ∅ →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
  ∀ s : ℕ, orderOf χ = l ^ s → ∀ y : fx k 𝒯.ρ N, y ≠ 0 →
    (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g (y : 𝒯.T) = algebraMap k 𝒯.T (χ g) * y) →
    ∃ (f : fx k 𝒯.ρ M) (D : B.HDiv k (fx k 𝒯.ρ M)),
      (f : 𝒯.T) = (y : 𝒯.T) ^ (l ^ s) ∧ B.IsDivOf k (fx k 𝒯.ρ M) f (l ^ s • D) ∧
      ∀ m : ℕ, m • (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ M)) = 0 → l ^ s ∣ m := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT M hM N hN hNn χ hχN s hs y hy0 hyE
  subst hM
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hl : l.Prime := Fact.out
  have hLv0 : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' ∅) := ⟨∅, by rw [Finset.coe_empty]⟩
  obtain ⟨-, -, -, huniq', hboth⟩ := hL p l K k hlp hK 𝒯 hT _ hLv0
  obtain ⟨φ, hφi, hφK⟩ := hP0 p l K k hlp hK 𝒯 hT _ hLv0
  have hFf : B.IsFunField k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h := (hT.1.2 ∅).1
    rwa [Finset.coe_empty, PicardLevelTransport.sab_empty_rho_eq_sab_empty] at h
  obtain ⟨xb, hKub, -⟩ := (hboth χ ⟨N, hN, hχN⟩).2
  have hKub' := hKub
  obtain ⟨n₁, y₁, f₁, D₁, hyf₁, hf₁0, hd₁, hxb, heig₁⟩ := hKub'
  have hy₁0 : y₁ ≠ 0 := by
    rintro rfl
    apply hf₁0
    apply Subtype.ext
    rw [← hyf₁, zero_pow (pow_ne_zero _ hl.ne_zero), ZeroMemClass.coe_zero]
  have hyT : (y : 𝒯.T) ≠ 0 := fun h => hy0 (Subtype.ext (by rw [h, ZeroMemClass.coe_zero]))
  have hχs : ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), ((χ g : kˣ) : k) ^ (l ^ s) = 1 := by
    intro g
    have h1 : χ ^ (l ^ s) = 1 := by rw [← hs]; exact pow_orderOf_eq_one χ
    have h2 := congrArg (fun ψ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ => ((ψ g : kˣ) : k)) h1
    simpa using h2
  have hrF : (y : 𝒯.T) / y₁ ∈ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) := by
    refine IntermediateField.subset_adjoin k _ (fun g hg => ?_)
    have h1 := hyE ⟨g, hg⟩
    have h2 := heig₁ ⟨g, hg⟩
    simp only at h1 h2
    rw [map_div₀, h1, h2, Algebra.smul_def]
    exact mul_div_mul_left _ _ ((map_ne_zero _).2 (Units.ne_zero _))
  have hfF : (y : 𝒯.T) ^ (l ^ s) ∈ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) := by
    refine IntermediateField.subset_adjoin k _ (fun g hg => ?_)
    have h1 := hyE ⟨g, hg⟩
    simp only at h1
    rw [map_pow, h1, mul_pow, ← map_pow, hχs ⟨g, hg⟩, map_one, one_mul]
  let r : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) := ⟨_, hrF⟩
  let f : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) := ⟨_, hfF⟩
  have hr0 : r ≠ 0 := fun h => div_ne_zero hyT hy₁0 (by
    have h' := congrArg Subtype.val h; rw [ZeroMemClass.coe_zero] at h'; exact h')
  have hf0 : f ≠ 0 := fun h => pow_ne_zero _ hyT (by
    have h' := congrArg Subtype.val h; rw [ZeroMemClass.coe_zero] at h'; exact h')
  have hrel : f ^ (l ^ n₁) = r ^ (l ^ (s + n₁)) * f₁ ^ (l ^ s) := by
    apply Subtype.ext
    have e1 : ((f ^ (l ^ n₁) : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) : 𝒯.T) = ((y : 𝒯.T) ^ (l ^ s)) ^ (l ^ n₁) := map_pow (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)).val f _
    have e2 : ((r ^ (l ^ (s + n₁)) * f₁ ^ (l ^ s) : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) : 𝒯.T) =
        ((y : 𝒯.T) / y₁) ^ (l ^ (s + n₁)) * (f₁ : 𝒯.T) ^ (l ^ s) := by
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
    rw [e1, e2, ← hyf₁, div_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm (l ^ n₁) (l ^ s),
      div_mul_cancel₀ _ (pow_ne_zero _ hy₁0)]
  obtain ⟨Dr, hDr, hdf⟩ := BaseKummerDivisor.exists_principal_kummer_divisor hFf l s n₁ hl.ne_zero r f f₁ hr0 hf0 hrel D₁ hd₁
  refine ⟨f, Dr + D₁, rfl, hdf, fun m hm => ?_⟩
  have hcl : (QuotientAddGroup.mk (Dr + D₁) : B.Pic k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅))) = xb := by
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff Dr).2 hDr, zero_add, hxb]
  rw [hcl] at hm
  have apply_eq_root_pow_mul := KummerClassPrimary.isKummerClass_zsmul l 𝒯.ρ _ χ xb hKub (m : ℤ)
  rw [natCast_zsmul, hm] at apply_eq_root_pow_mul
  have htriv : ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → (χ ^ (m : ℤ)) g = 1 := by
    intro g hg
    rw [MonoidHom.zpow_apply, hχN g hg, one_zpow]
  obtain ⟨x'ψ, hx'ψ, -⟩ := (hboth (χ ^ (m : ℤ)) ⟨N, hN, htriv⟩).1
  have hx'D := KummerClassPrimary.isKummerClass_mem_primaryComponent l 𝒯.ρ' _ _ x'ψ hx'ψ
  have h0 : φ ⟨x'ψ, hx'D⟩ = 0 := (hφK ⟨x'ψ, hx'D⟩ 0).1 ⟨_, hx'ψ, apply_eq_root_pow_mul⟩
  have h0' : (⟨x'ψ, hx'D⟩ : AddCommGroup.primaryComponent _ l) = 0 := hφi (by rw [h0, map_zero])
  have hx'0 : x'ψ = 0 := congrArg Subtype.val h0'
  rw [hx'0] at hx'ψ
  have hKu1 : IsKummerClass₂ l 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) 1 (0 : B.Pic k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))) := by
    refine ⟨0, 1, 1, 0, by simp, one_ne_zero, fun V t ht => by simp, rfl, fun g => by simp⟩
  obtain ⟨χ0, -, hχ0⟩ := huniq' 0 (zero_mem _)
  have e3 : χ ^ (m : ℤ) = 1 := (hχ0 _ hx'ψ).trans (hχ0 _ hKu1).symm
  rw [zpow_natCast] at e3
  rw [← hs]
  exact orderOf_dvd_of_pow_eq_one e3

end KummerDivisorOrder

theorem eigenvectorKummerDivisor_of (hL : TowerLevelProperty) (hP0 : TowerPairFirstStep) : EigenvectorKummerDivisor := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN s hs y hy0 hyE
  exact KummerDivisorOrder.aux hL hP0 p l K k hlp hK 𝒯 hT _ (PicardLevelTransport.sab_empty_rho_eq_sab_empty 𝒯) N hN hNn χ hχN s hs y hy0 hyE

end PadicSections.G.Mv

