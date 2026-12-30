import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.AffinePermutations
open MulAction
noncomputable section
namespace GeneralLinearForms.Cuspidal
namespace BurnsideSubalgebraEqTop
variable {Γ X : Type} [Group Γ] [Finite X] [MulAction Γ X] [FaithfulSMul Γ X] {p : ℕ} [hp : Fact p.Prime]

theorem number (hX : Nat.card X = p) (c : Γ) (c1 : c ≠ 1) (cp : c ^ p = 1) : ∃ e : ZMod p ≃ X, ∀ (k : ℕ) x, c ^ k • e x = e (x + k) := by
  obtain ⟨x, hx⟩ : ∃ x : X, c • x ≠ x := by
    by_contra h
    push Not at h
    exact c1 (eq_of_smul_eq_smul (α := X) fun x => by rw [h, one_smul])
  have per : period c x = p := by
    refine ((Nat.dvd_prime hp.out).1 (pow_smul_eq_iff_period_dvd.1 (by rw [cp, one_smul]))).resolve_left fun h => hx ?_
    simpa [h] using pow_period_smul c x
  have add : ∀ a : ℕ, c ^ (a : ZMod p).val = c ^ a := fun a => by rw [ZMod.val_natCast, ← pow_eq_pow_mod _ cp]
  have st : ∀ (k : ℕ) (a : ZMod p), c ^ k • c ^ a.val • x = c ^ (a + k).val • x := fun k a => by
    rw [smul_smul, ← pow_add, ← add]; simp [add_comm]
  have inj : Function.Injective fun a : ZMod p => c ^ a.val • x := fun a b h => by
    have := congrArg (fun y => c ^ (-b).val • y) h
    simp only [st, ZMod.natCast_val, ZMod.cast_id', id, add_neg_cancel, ZMod.val_zero, pow_zero, one_smul] at this
    rw [pow_smul_eq_iff_period_dvd, per, ← ZMod.natCast_eq_zero_iff] at this
    simpa [add_neg_eq_zero] using this
  exact ⟨Equiv.ofBijective _ (inj.bijective_of_nat_card_le (by simp [hX])), st⟩

theorem first [IsPretransitive Γ X] (hX : Nat.card X = p) (x y x' y' : X) (h : x ≠ y) (h' : x' ≠ y') (no : ¬ ∃ σ : Γ, σ • x = x' ∧ σ • y = y') :
    ∃ C : Subgroup Γ, C.Normal ∧ Nat.card C = p := by
  classical
  have : Finite Γ := Finite.of_injective _ (toPerm_injective (α := Γ) (β := X))
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Γ) p (by
    rw [← hX, ← index_stabilizer_of_transitive Γ x]; exact Subgroup.index_dvd_card _)
  obtain ⟨e, he⟩ := number hX c (by rintro rfl; exact hp.out.ne_one (by simpa using hc.symm)) (hc ▸ pow_orderOf_eq_one c)
  let R : X → X → Prop := fun a b => ∃ σ : Γ, σ • x = a ∧ σ • y = b
  have inv : ∀ (σ : Γ) a b, R a b ↔ R (σ • a) (σ • b) := fun σ a b =>
    ⟨fun ⟨τ, u, v⟩ => ⟨σ * τ, by rw [mul_smul, u], by rw [mul_smul, v]⟩, fun ⟨τ, u, v⟩ => ⟨σ⁻¹ * τ, by simp [mul_smul, u], by simp [mul_smul, v]⟩⟩
  let U : Finset (ZMod p) := Finset.univ.filter fun u => R (e 0) (e u)
  have hU : ∀ a b, e.symm b - e.symm a ∈ U ↔ R a b := fun a b => by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inv (c ^ (e.symm a).val), he, he]; simp
  have aff : ∀ σ : Γ, ∃ a b, ∀ z, σ • e z = e (a * z + b) := fun σ => by
    obtain ⟨a, b, hab⟩ := affine U (fun h0 => by
        obtain ⟨τ, u, v⟩ := (hU x x).1 (by rwa [sub_self])
        exact h (smul_left_cancel τ (u.trans v.symm)))
      ⟨_, (hU x y).2 ⟨1, by simp, by simp⟩⟩ ⟨_, by simpa [sub_eq_zero] using h'.symm, fun a => no ((hU x' y').1 a)⟩
      ((e.trans (toPerm σ)).trans e.symm) fun a b => by
        have := (hU (e a) (e b)).trans ((inv σ _ _).trans (hU _ _).symm)
        simp only [Equiv.symm_apply_apply] at this
        exact this
    exact ⟨a, b, fun z => by rw [← hab]; simp⟩
  refine ⟨Subgroup.zpowers c, ⟨fun g hg σ => ?_⟩, by rw [Nat.card_zpowers, hc]⟩
  obtain ⟨k, rfl⟩ := hg
  obtain ⟨a, b, hab⟩ := aff σ
  have : σ * c * σ⁻¹ = c ^ a.val := by
    rw [mul_inv_eq_iff_eq_mul]
    refine eq_of_smul_eq_smul (α := X) fun z => ?_
    obtain ⟨z, rfl⟩ := e.surjective z
    have := he 1 z
    rw [pow_one] at this
    rw [mul_smul, mul_smul, this, hab, hab, he]
    congr 1; simp; ring
  show σ * c ^ k * σ⁻¹ ∈ _
  rw [← conj_zpow, this]
  exact Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers _ _) _

open Classical in
theorem second (hX : Nat.card X = p) (C : Subgroup Γ) (hN : C.Normal) (hC : Nat.card C = p) (σ : Γ) (h1 : σ ≠ 1) :
    Nat.card (fixedBy X σ) = if σ ∈ C then 0 else 1 := by
  have : Finite Γ := Finite.of_injective _ (toPerm_injective (α := Γ) (β := X))
  have pw : ∀ c ∈ C, c ^ p = 1 := fun c hc => by
    have := pow_card_eq_one' (x := (⟨c, hc⟩ : C))
    rw [hC] at this
    exact congrArg Subtype.val this
  split_ifs with h
  · obtain ⟨e, he⟩ := number hX σ h1 (pw σ h)
    refine Nat.card_eq_zero.2 (.inl ⟨fun ⟨z, hz⟩ => ?_⟩)
    obtain ⟨z, rfl⟩ := e.surjective z
    have := he 1 z
    rw [pow_one, mem_fixedBy.1 hz] at this
    simp at this
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (hC ▸ hp.out.one_lt)
  obtain ⟨c, hc⟩ := exists_ne (1 : C)
  obtain ⟨e, he⟩ := number hX (c : Γ) (by simpa using hc) (pw _ c.2)
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card hC hc (g' := ⟨_, hN.conj_mem _ c.2 σ⟩)
  have hk : (c : Γ) ^ k * σ = σ * c := by
    have : (c : Γ) ^ k = σ * c * σ⁻¹ := congrArg Subtype.val hk
    rw [this]; simp
  obtain ⟨b, hb⟩ := e.surjective (σ • e 0)
  have aff : ∀ z, σ • e z = e (k * z + b) := fun z => by
    obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective z
    induction j with
    | zero => simp [hb]
    | succ j ih =>
      rw [Nat.cast_add, ← he, pow_one, ← mul_smul, ← hk, mul_smul, ih, he]
      congr 1; simp; ring
  have k1 : (1 - k : ZMod p) ≠ 0 := fun k1 => h <| by
    have : σ = c ^ b.val := eq_of_smul_eq_smul (α := X) fun z => by
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [aff, he, ← sub_eq_zero.1 k1]; simp
    exact this ▸ C.pow_mem c.2 _
  have : fixedBy X σ = {e (b / (1 - k))} := by
    ext z
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [mem_fixedBy, aff, Set.mem_singleton_iff, e.apply_eq_iff_eq, e.apply_eq_iff_eq, eq_div_iff k1]
    constructor <;> intro a <;> linear_combination -a
  rw [this]; simp
end BurnsideSubalgebraEqTop

theorem s_burnside : St_burnside := fun Γ X _ _ _ _ _ hp => by
  have := Fact.mk hp
  refine ⟨or_iff_not_imp_left.2 fun h => ?_, BurnsideSubalgebraEqTop.second rfl⟩
  simp only [not_forall] at h
  obtain ⟨x, y, x', y', a, b, c⟩ := h
  exact BurnsideSubalgebraEqTop.first rfl x y x' y' a b c
end GeneralLinearForms.Cuspidal
