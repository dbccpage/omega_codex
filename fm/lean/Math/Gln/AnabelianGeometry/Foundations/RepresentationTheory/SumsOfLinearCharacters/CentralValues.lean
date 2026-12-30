import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.AbelianCase
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.CentralCyclicExtension

namespace PadicSections.G.FreeT1Step

open Finset Module PadicSections.G.FreeT1Aux

variable {P : Type} [Group P] [Fintype P]
variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]

theorem card_sub_pow {r k : ℕ} (hr : r.Prime) (hcard : Fintype.card P = r ^ k) (A : Subgroup P)
    [Fintype A] : ∃ j, Fintype.card A = r ^ j := by
  have hdvd : Fintype.card A ∣ r ^ k := by
    rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card A
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).1 hdvd
  exact ⟨j, hj⟩

theorem ab_on {r k n : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hn : n ^ 4 < r)
    (hcard : Fintype.card P = r ^ k) (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂))
    (th : P → ℂ)
    (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hyp : ∀ y, ∃ f : Fin n → ℕ, th y = ∑ i, ζ ^ f i)
    (A : Subgroup P) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ∃ la : Fin n → (A →* Multiplicative (ZMod r)), ∀ a : A, th a = ∑ i, ec ζ (la i a) := by
  classical
  letI : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (hA a a.2 b b.2) }
  obtain ⟨j, hj⟩ := card_sub_pow hr hcard A
  exact PadicSections.G.AbelianCase.ab_main hr hr2 hn hj (σ₁.comp A.subtype) (σ₂.comp A.subtype)
    (fun a => th a) (fun a => hth a) hζ (fun a => hyp a)

noncomputable def complexCharOfZModHom {r : ℕ} [NeZero r] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) {H : Type} [Group H]
    (ψ : H →* Multiplicative (ZMod r)) : H →* ℂ where
  toFun h := ec ζ (ψ h)
  map_one' := by rw [map_one, rootOfUnityChar_one]
  map_mul' a b := by rw [map_mul, rootOfUnityChar_mul hζ]

theorem dvd_of_rootOfUnityChar_pow_eq_one {r : ℕ} (hr : r.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (a : Multiplicative (ZMod r)) (ha : a ≠ 1) (f : ℕ) (hf : ec ζ a ^ f = 1) : r ∣ f := by
  have : NeZero r := ⟨hr.ne_zero⟩
  rw [ec, ← pow_mul, hζ.pow_eq_one_iff_dvd] at hf
  have hv : ¬ r ∣ (Multiplicative.toAdd a).val := by
    intro h
    have hlt := ZMod.val_lt (Multiplicative.toAdd a)
    have h0 : (Multiplicative.toAdd a).val = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
    rw [ZMod.val_eq_zero] at h0
    exact ha h0
  exact (hr.dvd_mul.1 hf).resolve_left hv

theorem finrank_diff {r : ℕ} [NeZero r] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂)) (th : P → ℂ)
    (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))
    (Z : Subgroup P) [Fintype Z] (ψ : Z →* Multiplicative (ZMod r)) :
    ((finrank ℂ (LinearMap.range (PadicSections.G.FreeT1Proj.proj σ₁ Z (complexCharOfZModHom hζ ψ))) : ℂ) -
      finrank ℂ (LinearMap.range (PadicSections.G.FreeT1Proj.proj σ₂ Z (complexCharOfZModHom hζ ψ)))) =
      (Fintype.card Z : ℂ)⁻¹ * ∑ z : Z, complexCharOfZModHom hζ ψ z⁻¹ * th z := by
  rw [← PadicSections.G.FreeT1Proj.trace_proj_eq_finrank, ← PadicSections.G.FreeT1Proj.trace_proj_eq_finrank]
  have h1 := PadicSections.G.FreeT1Proj.trace_mul_proj σ₁ Z (complexCharOfZModHom hζ ψ) 1
  have h2 := PadicSections.G.FreeT1Proj.trace_mul_proj σ₂ Z (complexCharOfZModHom hζ ψ) 1
  rw [map_one, one_mul] at h1 h2
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hth, one_mul, mul_sub]

theorem center_val {r k n : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hn : n ^ 4 < r)
    (hcard : Fintype.card P = r ^ k) (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂))
    (th : P → ℂ)
    (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hyp : ∀ y, ∃ f : Fin n → ℕ, th y = ∑ i, ζ ^ f i)
    (Z : Subgroup P) (hZc : Z ≤ Subgroup.center P) (hZd : Z ≤ commutator P) :
    ∀ z ∈ Z, th z = n := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  have descentField1 : ∀ h ∈ Z, ∀ g : P, g * h = h * g := fun h hh g => Subgroup.mem_center_iff.1 (hZc hh) g
  obtain ⟨μ, hμ⟩ := ab_on hr hr2 hn hcard σ₁ σ₂ th hth hζ hyp Z
    (fun a _ b hb => Subgroup.mem_center_iff.1 (hZc hb) a)
  have hall : ∀ i, μ i = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    set ψ := μ j with hψ
    set N := (univ.filter fun i => μ i = ψ).card with hNdef
    have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hNn : N ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    have hterm : ∀ i, ∑ z : Z, complexCharOfZModHom hζ ψ z⁻¹ * ec ζ (μ i z) =
        if μ i = ψ then (Fintype.card Z : ℂ) else 0 := by
      intro i
      have h := orth hζ (ψ⁻¹ * μ i)
      have hc : (ψ⁻¹ * μ i = 1) ↔ μ i = ψ := by rw [inv_mul_eq_one, eq_comm]
      rw [if_congr hc rfl rfl] at h
      rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [complexCharOfZModHom, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mul_apply, MonoidHom.inv_apply,
        map_inv, rootOfUnityChar_mul hζ]
      have hinv : ∀ a : Multiplicative (ZMod r), ec ζ a⁻¹ = (ec ζ a)⁻¹ := fun a =>
        eq_inv_of_mul_eq_one_left (by rw [← rootOfUnityChar_mul hζ, inv_mul_cancel, rootOfUnityChar_one])
      rw [hinv]
    have hkey : ∑ z : Z, complexCharOfZModHom hζ ψ z⁻¹ * th z = (Fintype.card Z : ℂ) * N := by
      simp_rw [hμ, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite,
        Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    have hdiff := finrank_diff hζ σ₁ σ₂ th hth Z ψ
    rw [hkey, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
      at hdiff
    have hdZ : ((finrank ℂ (LinearMap.range (PadicSections.G.FreeT1Proj.proj σ₁ Z (complexCharOfZModHom hζ ψ))) : ℤ) -
        finrank ℂ (LinearMap.range (PadicSections.G.FreeT1Proj.proj σ₂ Z (complexCharOfZModHom hζ ψ)))) = N := by
      exact_mod_cast hdiff
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, ψ z₀ ≠ 1 := by
      by_contra h; push Not at h; exact hj (MonoidHom.ext h)
    have d1 := dvd_of_rootOfUnityChar_pow_eq_one hr hζ _ hz₀ _
      (PadicSections.G.FreeT1Proj.det_pow σ₁ Z (complexCharOfZModHom hζ ψ) descentField1 hZd z₀)
    have d2 := dvd_of_rootOfUnityChar_pow_eq_one hr hζ _ hz₀ _
      (PadicSections.G.FreeT1Proj.det_pow σ₂ Z (complexCharOfZModHom hζ ψ) descentField1 hZd z₀)
    have hdvd : (r : ℤ) ∣ (N : ℤ) := by
      rw [← hdZ]
      exact dvd_sub (Int.natCast_dvd_natCast.2 d1) (Int.natCast_dvd_natCast.2 d2)
    have hrN : r ≤ N := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hdvd)
    have hnr : n < r := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) n) hn
    omega
  intro z hz
  have h := hμ ⟨z, hz⟩
  simp only [hall, MonoidHom.one_apply, rootOfUnityChar_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

theorem coset_inv {r k n : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hn : n ^ 4 < r)
    (hcard : Fintype.card P = r ^ k) (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂))
    (th : P → ℂ)
    (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hyp : ∀ y, ∃ f : Fin n → ℕ, th y = ∑ i, ζ ^ f i)
    (Z : Subgroup P) (hZc : Z ≤ Subgroup.center P) (hZd : Z ≤ commutator P) :
    ∀ y, ∀ z ∈ Z, th (y * z) = th y := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  intro y z hz
  obtain ⟨la, hla⟩ := ab_on hr hr2 hn hcard σ₁ σ₂ th hth hζ hyp (cyc Z hZc y) (cyc_comm Z hZc y)
  have hzA := mem_cyc_of_mem Z hZc y hz
  have hyA := self_mem_cyc Z hZc y
  have h1 : ∀ i, ec ζ (la i ⟨z, hzA⟩) = 1 := by
    apply sum_units _ (fun i => norm_ec_eq_one hr.pos hζ _)
    rw [← hla ⟨z, hzA⟩]
    exact center_val hr hr2 hn hcard σ₁ σ₂ th hth hζ hyp Z hZc hZd z hz
  have hyz := hla ⟨y * z, (cyc Z hZc y).mul_mem hyA hzA⟩
  have he : (⟨y * z, (cyc Z hZc y).mul_mem hyA hzA⟩ : cyc Z hZc y) = ⟨y, hyA⟩ * ⟨z, hzA⟩ := rfl
  rw [hyz, he]
  simp_rw [map_mul, rootOfUnityChar_mul hζ, h1, mul_one]
  exact (hla ⟨y, hyA⟩).symm

end PadicSections.G.FreeT1Step
