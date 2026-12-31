import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.HenselOneUnitPowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O]

namespace HenselAux

omit [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] in
theorem toLevelGroup_out {T : F.Lev} (x : ClassGroupModTorsion T) : toG T x.out = x := Function.surjInv_eq (toG_surjective T) x

omit [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] in
theorem character_eq_of_toLevelGroup_eq {T : F.Lev} {χ : F.G →* Oˣ} (level : ∀ h, toG T h = 1 → χ h = 1) {h h' : F.G}
    (e : toG T h = toG T h') : χ h = χ h' := by
  have h1 : χ (h⁻¹ * h') = 1 := level _ (by rw [map_mul, map_inv, e, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

def levelInvCharacter {T : F.Lev} (χ : F.G →* Oˣ) (level : ∀ h, toG T h = 1 → χ h = 1) : ClassGroupModTorsion T →* Oˣ where
  toFun x := χ⁻¹ x.out
  map_one' := by
    rw [MonoidHom.inv_apply, inv_eq_one]
    exact level _ (toLevelGroup_out 1)
  map_mul' x y := by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, ← mul_inv, ← map_mul]
    congr 1
    exact character_eq_of_toLevelGroup_eq level (by rw [toLevelGroup_out, map_mul, toLevelGroup_out, toLevelGroup_out])

omit [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] in
theorem levelInvCharacter_apply {T : F.Lev} (χ : F.G →* Oˣ) (level : ∀ h, toG T h = 1 → χ h = 1) (x : ClassGroupModTorsion T) :
    levelInvCharacter χ level x = χ⁻¹ x.out := rfl

end HenselAux

theorem der_one_sub_mem {T : F.Lev} (char : (p : O) = 0) {χ χ' : F.G →* Oˣ} (level : ∀ h, toG T h = 1 → χ h = 1)
    (level' : ∀ h, toG T h = 1 → χ' h = 1) (small : ∀ h, ¬ IsUnit ((χ h : O) - 1)) {N : ℕ}
    (close : ∀ h, (χ' h : O) - χ h ∈ maximalIdeal O ^ N) (μ : Iwasawa O (ClassGroupModTorsion T)) :
    der χ' μ 1 - der χ μ 1 ∈ maximalIdeal O ^ N := by
  haveI : CharP O p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 char
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  obtain ⟨r, -, c, -⟩ := exists_coords T
  have sm : ∀ h, (χ h : O) - 1 ∈ maximalIdeal O := fun h => HenselAux.mem_max_of_not_unit (small h)
  have sm' : ∀ h, (χ' h : O) - 1 ∈ maximalIdeal O := fun h => by
    have e : (χ' h : O) - 1 = ((χ' h : O) - χ h) + ((χ h : O) - 1) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 hN) (close h)) (sm h)
  have L := HenselAux.isLetter_unit c (HenselAux.levelInvCharacter χ level) (fun x => HenselAux.inv_sub_one_mem (sm _))
  have L' := HenselAux.isLetter_unit c (HenselAux.levelInvCharacter χ' level') (fun x => HenselAux.inv_sub_one_mem (sm' _))
  have key := ((CyclicPatchedModules.isLetter_const (((1 : ZMod p).val : ℕ) : O)).mul L').integ_congr_mod μ
    ((CyclicPatchedModules.isLetter_const (((1 : ZMod p).val : ℕ) : O)).mul L) (𝔟 := maximalIdeal O ^ N) (fun x => by
      simp only [Pi.mul_apply, HenselAux.levelInvCharacter_apply, MonoidHom.inv_apply]
      rw [← mul_sub, HenselAux.units_inv_sub]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_))
      rw [← neg_sub]
      exact (Ideal.neg_mem_iff _).2 (close _))
  exact key

theorem der_sub_mem {T : F.Lev} (char : (p : O) = 0) {χ χ' : F.G →* Oˣ} (level : ∀ h, toG T h = 1 → χ h = 1)
    (level' : ∀ h, toG T h = 1 → χ' h = 1) (small : ∀ h, ¬ IsUnit ((χ h : O) - 1)) {N : ℕ}
    (close : ∀ h, (χ' h : O) - χ h ∈ maximalIdeal O ^ N) (μ : Iwasawa O (ClassGroupModTorsion T)) (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) :
    der χ' μ (fun h => (η (toG T h)).toAdd) - der χ μ (fun h => (η (toG T h)).toAdd) ∈ maximalIdeal O ^ N := by
  haveI : CharP O p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 char
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  obtain ⟨r, -, c, -⟩ := exists_coords T
  have sm : ∀ h, (χ h : O) - 1 ∈ maximalIdeal O := fun h => HenselAux.mem_max_of_not_unit (small h)
  have sm' : ∀ h, (χ' h : O) - 1 ∈ maximalIdeal O := fun h => by
    have e : (χ' h : O) - 1 = ((χ' h : O) - χ h) + ((χ h : O) - 1) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 hN) (close h)) (sm h)
  have L := HenselAux.isLetter_unit c (HenselAux.levelInvCharacter χ level) (fun x => HenselAux.inv_sub_one_mem (sm _))
  have L' := HenselAux.isLetter_unit c (HenselAux.levelInvCharacter χ' level') (fun x => HenselAux.inv_sub_one_mem (sm' _))
  have Lη : CyclicPatchedModules.IsLetter fun x : ClassGroupModTorsion T => ((Multiplicative.toAdd (η (toG T x.out))).val : O) := by
    simpa only [HenselAux.toLevelGroup_out] using HenselAux.isLetter_eta c η (O := O)
  have key := (Lη.mul L').integ_congr_mod μ (Lη.mul L) (𝔟 := maximalIdeal O ^ N) (fun x => by
      simp only [Pi.mul_apply, HenselAux.levelInvCharacter_apply, MonoidHom.inv_apply]
      rw [← mul_sub, HenselAux.units_inv_sub]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_))
      rw [← neg_sub]
      exact (Ideal.neg_mem_iff _).2 (close _))
  exact key

theorem exists_zero_near {T : F.Lev} (char : (p : O) = 0) {χ : F.G →* Oˣ} (level : ∀ h, toG T h = 1 → χ h = 1)
    (small : ∀ h, ¬ IsUnit ((χ h : O) - 1)) {L : Iwasawa O (ClassGroupModTorsion T)} (zero : der χ L 1 = 0) {τ g : F.G} (hτ : χ τ = 1)
    {α : O} (hα : α ≠ χ g) (hα1 : ¬ IsUnit (α - 1)) (η₁ η₂ : ClassGroupModTorsion T →* Multiplicative (ZMod p))
    (h₁ : η₁ (toG T τ) = 1) (h₂ : η₂ (toG T τ) ≠ 1) (d : der χ L (fun h => (η₁ (toG T h)).toAdd) ≠ 0) (N : ℕ) :
    ∃ k ≥ N, ∃ χ' : F.G →* Oˣ, (∀ h, toG T h = 1 → χ' h = 1) ∧ (∀ h, (χ' h : O) - χ h ∈ maximalIdeal O ^ N) ∧
      der χ' L 1 = 0 ∧ χ' (τ * g ^ p ^ k) = α ^ p ^ k := by
  haveI : CharP O p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 char
  obtain ⟨r, -, c, -⟩ := exists_coords T
  have sm : ∀ h, (χ h : O) - 1 ∈ maximalIdeal O := fun h => HenselAux.mem_max_of_not_unit (small h)
  have hsm : ∀ x, ((HenselAux.levelInvCharacter χ level x : Oˣ) : O) - 1 ∈ maximalIdeal O :=
    fun x => HenselAux.inv_sub_one_mem (sm _)
  obtain ⟨w₁, hw₁⟩ := HenselAux.exists_lift c η₁
  obtain ⟨w₂, hw₂⟩ := HenselAux.exists_lift c η₂
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, hde⟩ : ∃ e, Ideal.span {der χ L (fun h => (η₁ (toG T h)).toAdd)} = maximalIdeal O ^ e := by
    obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (s := Ideal.span {der χ L (fun h => (η₁ (toG T h)).toAdd)}) (by rwa [Ne, Ideal.span_singleton_eq_bot]) hϖ
    exact ⟨e, by rw [he, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
  obtain ⟨k, hkdef⟩ : ∃ k, k = N + 2 * e + 1 := ⟨_, rfl⟩
  have hP : N + e + 1 + e ≤ p ^ k := le_trans (by omega) (HenselAux.le_pow p k)
  have hpk : ∀ (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (x : ClassGroupModTorsion T), η (x ^ p ^ k) = 1 := fun η x => by
    rw [hkdef, pow_succ, pow_mul, HenselAux.eta_pow]
  obtain ⟨t, htdef⟩ : ∃ t, t = toG T (τ * g ^ p ^ k) := ⟨_, rfl⟩
  have hηt : ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), η t = η (toG T τ) := fun η => by
    rw [htdef, map_mul, map_pow, map_mul, hpk, mul_one]
  have ha₁ : PadicInt.toZMod (HenselAux.lin c w₁ t) = 0 := by rw [hw₁, hηt, h₁, toAdd_one]
  have ha₂ : IsUnit (HenselAux.lin c w₂ t) := by
    by_contra hu
    apply h₂
    have h0 : PadicInt.toZMod (HenselAux.lin c w₂ t) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact (mem_maximalIdeal _).2 hu
    rw [hw₂, hηt] at h0
    exact Multiplicative.toAdd.injective (by rw [h0, toAdd_one])
  obtain ⟨θv, hθv⟩ : ∃ v : Fin r → ℤ_[p], v = ((ha₂.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • w₂ := ⟨_, rfl⟩
  obtain ⟨ξv, hξv⟩ : ∃ v : Fin r → ℤ_[p], v = w₁ - HenselAux.lin c w₁ t • θv := ⟨_, rfl⟩
  have hθt : HenselAux.lin c θv t = 1 := by rw [hθv, HenselAux.lin_smul]; exact ha₂.val_inv_mul
  have hξt : HenselAux.lin c ξv t = 0 := by
    rw [hξv, HenselAux.lin_sub, HenselAux.lin_smul, hθt, mul_one, sub_self]
  have hξbar : ∀ x, PadicInt.toZMod (HenselAux.lin c ξv x) = Multiplicative.toAdd (η₁ x) := fun x => by
    rw [hξv, HenselAux.lin_sub, HenselAux.lin_smul, map_sub, map_mul, ha₁, zero_mul, sub_zero, hw₁]
  obtain ⟨β, hβ⟩ : ∃ b : O, b = α * (((χ g)⁻¹ : Oˣ) : O) := ⟨_, rfl⟩
  have hg : (χ g : O) * (((χ g)⁻¹ : Oˣ) : O) = 1 := (χ g).mul_inv
  have hβ1 : β - 1 ∈ maximalIdeal O := by
    have e1 : β - 1 = ((α - 1) - ((χ g : O) - 1)) * (((χ g)⁻¹ : Oˣ) : O) := by
      rw [hβ]; linear_combination hg
    rw [e1]
    exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (HenselAux.mem_max_of_not_unit hα1) (sm g))
  obtain ⟨cc, hcc⟩ : ∃ x : O, x = β ^ p ^ k := ⟨_, rfl⟩
  have hccP : cc - 1 ∈ maximalIdeal O ^ p ^ k := by
    rw [hcc, show β ^ p ^ k - 1 = β ^ p ^ k - 1 ^ p ^ k by rw [one_pow], ← sub_pow_char_pow]
    exact Ideal.pow_mem_pow hβ1 _
  have hccj : cc - 1 ∈ maximalIdeal O ^ (N + e + 1) :=
    Ideal.pow_le_pow_right (le_trans (by omega) hP) hccP
  have hcc1 : cc - 1 ∈ maximalIdeal O := Ideal.pow_le_self (by omega) hccj
  have hdd : CyclicPatchedModules.integ L (HenselAux.dfun c (HenselAux.levelInvCharacter χ level) ξv) =
      der χ L (fun h => (η₁ (toG T h)).toAdd) := by
    unfold der
    congr 1
    funext x
    simp only [HenselAux.dfun, hξbar, HenselAux.toLevelGroup_out, HenselAux.levelInvCharacter_apply]
  have hz : CyclicPatchedModules.integ L (fun x => ((HenselAux.levelInvCharacter χ level x : Oˣ) : O)) = 0 := by
    rw [← zero]
    unfold der
    congr 1
    funext x
    simp [HenselAux.levelInvCharacter_apply]
  have h0 := HenselAux.h0_gen c L hsm ξv θv hccP hcc1
  rw [hz, sub_zero] at h0
  obtain ⟨u, hu, hFu⟩ := HenselAux.newton (fun u => CyclicPatchedModules.integ L (HenselAux.fu c (HenselAux.levelInvCharacter χ level) ξv θv cc u))
    (CyclicPatchedModules.integ L (HenselAux.dfun c (HenselAux.levelInvCharacter χ level) ξv)) (e := e) (j := N + e + 1) (M := N + e + 1)
    (by rw [hdd, hde]) (by omega) (Ideal.pow_le_pow_right hP h0)
    (HenselAux.hF_gen c L hsm ξv θv (by omega) hccj)
  have hu1 : 1 + u - 1 ∈ maximalIdeal O := by
    rw [add_sub_cancel_left]; exact Ideal.pow_le_self (by omega) hu
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ClassGroupModTorsion T →* Oˣ, ψ = HenselAux.exponentialCharacter₄ c hu1 ξv * HenselAux.exponentialCharacter₄ c hcc1 θv := ⟨_, rfl⟩
  refine ⟨k, by omega, χ * ψ.comp (toG T).toMonoidHom, ?_, ?_, ?_, ?_⟩
  · intro h hh
    show χ h * ψ (toG T h) = 1
    rw [hh, map_one, level h hh, mul_one]
  · intro h
    show ((χ h * ψ (toG T h) : Oˣ) : O) - χ h ∈ maximalIdeal O ^ N
    rw [Units.val_mul, hψ, MonoidHom.mul_apply, Units.val_mul, HenselAux.powerCharacter_val, HenselAux.powerCharacter_val]
    have d1 := HenselAux.epow_sub_one_dvd p hu1 (HenselAux.lin c ξv (toG T h))
    have d2 := HenselAux.epow_sub_one_dvd p hcc1 (HenselAux.lin c θv (toG T h))
    rw [show (χ h : O) * (HenselAux.epow p (1 + u) (HenselAux.lin c ξv (toG T h)) *
        HenselAux.epow p cc (HenselAux.lin c θv (toG T h))) - χ h =
        χ h * ((HenselAux.epow p (1 + u) (HenselAux.lin c ξv (toG T h)) - 1) *
          HenselAux.epow p cc (HenselAux.lin c θv (toG T h)) +
          (HenselAux.epow p cc (HenselAux.lin c θv (toG T h)) - 1)) by ring]
    refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (HenselAux.dvd_mem d1 ?_))
      (HenselAux.dvd_mem d2 (Ideal.pow_le_pow_right (le_trans (by omega) hP) hccP)))
    rw [add_sub_cancel_left]
    exact Ideal.pow_le_pow_right (by omega) hu
  · calc der _ L 1 = CyclicPatchedModules.integ L (HenselAux.fu c (HenselAux.levelInvCharacter χ level) ξv θv cc u) := by
          unfold der
          congr 1
          funext x
          have e1 : ((χ * ψ.comp (toG T).toMonoidHom)⁻¹ x.out : Oˣ) =
              (χ x.out)⁻¹ * ((HenselAux.exponentialCharacter₄ c hu1 ξv x)⁻¹ * (HenselAux.exponentialCharacter₄ c hcc1 θv x)⁻¹) := by
            rw [MonoidHom.inv_apply]
            show (χ x.out * ψ (toG T x.out))⁻¹ = _
            rw [HenselAux.toLevelGroup_out, hψ, MonoidHom.mul_apply, mul_inv, mul_inv]
          rw [e1]
          simp only [HenselAux.fu, HenselAux.levelInvCharacter_apply, MonoidHom.inv_apply, Units.val_mul,
            HenselAux.powerCharacter_inv_val, Pi.one_apply, ZMod.val_one, Nat.cast_one, one_mul, mul_assoc]
      _ = 0 := hFu
  · show ((χ (τ * g ^ p ^ k) * ψ (toG T (τ * g ^ p ^ k)) : Oˣ) : O) = α ^ p ^ k
    rw [← htdef, hψ, MonoidHom.mul_apply, Units.val_mul, Units.val_mul, HenselAux.powerCharacter_val, HenselAux.powerCharacter_val,
      hξt, hθt, HenselAux.epow_zero p hu1, HenselAux.epow_one p hcc1, map_mul χ τ, map_pow χ g, hτ, one_mul,
      Units.val_pow_eq_pow_val, one_mul, hcc, hβ, ← mul_pow]
    congr 1
    linear_combination α * hg

end ArtinAllFieldsProofs.CharacterZeros
