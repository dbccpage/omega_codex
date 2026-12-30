import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.PrimeDegreeStep
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenusTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem genus_le_genus_bot {κ F E : Type} [Field κ] [Field F] [Field E] [Algebra κ F] [Algebra F E]
    [Algebra κ E] [IsScalarTower κ F E] {g gK : ℤ} (hg : IsGenus κ F g)
    (hgK : IsGenus κ (⊥ : IntermediateField F E) gK) : g ≤ gK := by
  have hg' : IsGenus κ (⊥ : IntermediateField F E) g :=
    isGenus_of_ringEquiv (RingEquiv.refl κ) (IntermediateField.botEquiv F E).symm.toRingEquiv
      (fun c => Subtype.ext (by simp; exact (IsScalarTower.algebraMap_apply κ F E c).symm)) hg
  obtain ⟨D0, hD0⟩ := hg'.2
  have h1 := (hgK.1 D0).2
  linarith

theorem genus_le_genus_intermediateField (l : ℕ) (hl : l.Prime) : ∀ n : ℕ, ∀ (κ F E : Type) [Field κ] [IsAlgClosed κ]
    [Field F] [Field E] [Algebra κ F] [Algebra F E] [Algebra κ E] [IsScalarTower κ F E]
    [FiniteDimensional F E] [IsGalois F E], (l : κ) ≠ 0 → IsPGroup l (E ≃ₐ[F] E) →
    IsFunField κ F → ∀ g : ℤ, IsGenus κ F g → ∀ K : IntermediateField F E,
    Module.finrank F K = n → ∀ gK : ℤ, IsGenus κ K gK → g ≤ gK := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ F E _ _ _ _ _ _ _ _ _ _ hl0 hG hF g hg K hn gK hgK
  haveI : Fact l.Prime := ⟨hl⟩
  by_cases hK : K = ⊥
  · subst hK; exact genus_le_genus_bot hg hgK
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  have hGc : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  have hHc : Nat.card K.fixingSubgroup = Module.finrank K E := IsGalois.card_fixingSubgroup_eq_finrank K
  have htow : Module.finrank F K * Module.finrank K E = Module.finrank F E :=
    Module.finrank_mul_finrank F K E
  have hHd : Nat.card K.fixingSubgroup ∣ l ^ k := by rw [← hk]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow hl).1 hHd
  have hn1 : Module.finrank F K ≠ 1 := fun h => hK (IntermediateField.finrank_eq_one_iff.1 h)
  have hlj : 0 < l ^ j := pow_pos hl.pos j
  have hnj : Module.finrank F K * l ^ j = l ^ k := by rw [← hj, hHc, htow, ← hGc, hk]
  have hjk' : j < k := by
    by_contra hc
    have hjk2 : j = k := le_antisymm hjk (not_lt.1 hc)
    apply hn1
    rw [hjk2] at hnj
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos k) (by rw [one_mul]; exact hnj)
  obtain ⟨H', hH'c, hHH'⟩ := Sylow.exists_subgroup_card_pow_prime_le l (n := j) (m := k - 1)
    (by rw [hk]; exact pow_dvd_pow l (Nat.sub_le k 1)) K.fixingSubgroup hj (by omega)
  have hkk : l ^ k = l * l ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hidx : H'.index = l := by
    have h := H'.index_mul_card
    rw [hH'c, hk, hkk] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos _) h
  haveI : H'.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hidx, hk, Nat.pow_minFac (by omega), hl.minFac_eq])
  set K₁ := IntermediateField.fixedField H' with hK₁
  have hK1E : Module.finrank K₁ E = l ^ (k - 1) := by
    rw [hK₁, IntermediateField.finrank_fixedField_eq_card, hH'c]
  have hdeg1 : Module.finrank F K₁ = l := by
    have h := Module.finrank_mul_finrank F K₁ E
    rw [hK1E, ← hGc, hk, hkk] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos _) h
  have hle : K₁ ≤ K := by
    intro x hx
    rw [← IsGalois.fixedField_fixingSubgroup K]
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    exact fun f hf => hx f (hHH' hf)
  obtain ⟨hK1, hstep⟩ := genus_le_of_galois_prime_degree (κ := κ) (F := F) (E := K₁) l hl hl0 hdeg1 hF g hg
  obtain ⟨g₁, hg₁⟩ := (PadicSections.V.CBaseT_base κ K₁ hK1).1
  have hgg1 := hstep g₁ hg₁
  haveI : IsScalarTower κ K₁ E := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  let K' : IntermediateField K₁ E := IntermediateField.extendScalars hle
  have hrel : Module.finrank K₁ K' * Module.finrank K E = Module.finrank K₁ E := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le hle]
    exact IntermediateField.relfinrank_mul_finrank_top hle
  have hn' : Module.finrank K₁ K' * l ^ j = l ^ (k - 1) := by rw [← hj, hHc, hrel, hK1E]
  have hlt : Module.finrank K₁ K' < n := by
    have hpos : 0 < Module.finrank K₁ K' := Module.finrank_pos
    have h2 : Module.finrank K₁ K' * l = Module.finrank F K := by
      apply Nat.eq_of_mul_eq_mul_right hlj
      rw [hnj, mul_right_comm, hn', mul_comm, ← hkk]
    rw [← hn, ← h2]
    exact lt_mul_of_one_lt_right hpos hl.one_lt
  have hGK1 : IsPGroup l (E ≃ₐ[K₁] E) :=
    IsPGroup.of_card (n := k - 1) (by rw [IsGalois.card_aut_eq_finrank, hK1E])
  let eF : K ≃+* K' :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hgK' : IsGenus κ K' gK :=
    isGenus_of_ringEquiv (RingEquiv.refl κ) eF (fun c => Subtype.ext (by
      show ((algebraMap κ K c : K) : E) = ((algebraMap κ K' c : K') : E)
      rfl)) hgK
  have hIH := ih _ hlt κ K₁ E hl0 hGK1 hK1 g₁ hg₁ K' rfl gK hgK'
  linarith
