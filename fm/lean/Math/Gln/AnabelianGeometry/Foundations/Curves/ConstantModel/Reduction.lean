import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LiftFixesFunctions

noncomputable section

open Classical

namespace PadicSections.G.ConstantModelOfFixedField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ConstantModelTransport

theorem partB_of_fix (hF : PadicSections.G.ConstantModelReduction.Fix) : PadicSections.G.ConstantModelReduction.PartB := by
  intro p k Ω _ _ _ hp hU C hC C₁ i j hC₁ hT
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap k C.F).injective p
  have hσ : ∀ σ : Ω ≃ₐ[k] Ω, ∀ c ∈ k0 k k Ω, σ c = c := by
    rintro σ c ⟨d, rfl⟩
    exact σ.commutes d
  have hMp := hT.1
  have hjinj : Function.Injective j := j.toRingHom.injective
  have hq : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  have frob : ∀ a b : C₁.F, a ^ p ^ i = b ^ p ^ i → a = b := by
    intro a b h
    have : (a - b) ^ p ^ i = 0 := by rw [sub_pow_char_pow, h, sub_self]
    exact sub_eq_zero.1 ((pow_eq_zero_iff hq).1 this)
  have hroot : ∀ y : C₁.F, ∃ x : C.F, j x = y ^ p ^ i := fun y =>
    (AlgHom.mem_range j).1 ((hT.2 (y ^ p ^ i)).2 ⟨y, rfl⟩)
  choose ψ hψ using hroot
  let ψh : C₁.F →+* C.F :=
    { toFun := ψ
      map_one' := hjinj (by rw [hψ, one_pow, map_one])
      map_mul' := fun a b => hjinj (by rw [hψ, map_mul, hψ, hψ, mul_pow])
      map_zero' := hjinj (by rw [hψ, map_zero, zero_pow hq])
      map_add' := fun a b => hjinj (by rw [hψ, map_add, hψ, hψ, add_pow_char_pow]) }
  have hψinj : Function.Injective ψh := by
    intro a b hab
    apply frob
    rw [← hψ, ← hψ]
    exact congrArg j hab
  have hψsurj : Function.Surjective ψh := by
    intro x
    obtain ⟨y, hy⟩ := (hT.2 (j x)).1 ((AlgHom.mem_range j).2 ⟨x, rfl⟩)
    exact ⟨y, hjinj (by show j (ψ y) = j x; rw [hψ, hy])⟩
  let e : C₁.F ≃+* C.F := RingEquiv.ofBijective ψh ⟨hψinj, hψsurj⟩
  have he : ∀ y, e y = ψ y := fun _ => rfl
  have F1 : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), j f ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := fun f hf =>
    hF p k Ω hp hU C₁ hC₁ (j f) (fun σ => by rw [← hMp σ (hσ σ) f, lift_fix C hC σ f hf])
  have F2 : ∀ f : C.F, j f ∈ C₁.FunctionSubfieldOver (k0 k k Ω) → f ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun f hf =>
    hF p k Ω hp hU C hC f (fun σ => hjinj (by rw [hMp σ (hσ σ) f, lift_fix C₁ hC₁ σ _ hf]))
  have F3 : ∀ y : C₁.F, y ^ p ^ i ∈ C₁.FunctionSubfieldOver (k0 k k Ω) → y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := fun y hy =>
    hF p k Ω hp hU C₁ hC₁ y (fun σ => frob _ _ (by rw [← map_pow, lift_fix C₁ hC₁ σ _ hy]))
  have hFL : ∀ y : C₁.F, y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) ↔ e y ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    intro y
    rw [he]
    constructor
    · intro hy
      apply F2
      rw [hψ]
      exact pow_mem hy _
    · intro hy
      apply F3
      rw [← hψ]
      exact F1 _ hy
  have hjc : ∀ b : Ω, j (algebraMap Ω C.F b) = algebraMap Ω C₁.F b := fun b => j.commutes b
  have hk : ∀ y : C₁.F, y ∈ algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω) ↔
      e y ∈ algebraMap Ω C.F '' (k0 k k Ω : Set Ω) := by
    intro y
    rw [he]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a ^ p ^ i, pow_mem ha _, hjinj ?_⟩
      rw [hψ, hjc, map_pow]
    · rintro ⟨b, hb, hby⟩
      obtain ⟨c, rfl⟩ := hb
      have : IsAlgClosed k := hU.2.1.isAlgClosed
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hq)
      refine ⟨algebraMap k Ω d, ⟨d, rfl⟩, ?_⟩
      apply hψinj
      show ψ (algebraMap Ω C₁.F (algebraMap k Ω d)) = ψ y
      apply hjinj
      rw [hψ, ← hby, hjc, ← map_pow, ← map_pow, hd]
      rfl
  have hFL' : ∀ y : C.F, y ∈ C.FunctionSubfieldOver (k0 k k Ω) ↔ e.symm y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := by
    intro y
    rw [hFL, RingEquiv.apply_symm_apply]
  have hk' : ∀ y : C.F, y ∈ algebraMap Ω C.F '' (k0 k k Ω : Set Ω) ↔
      e.symm y ∈ algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω) := by
    intro y
    rw [hk, RingEquiv.apply_symm_apply]
  exact ⟨constantModel_of_equiv C C₁ e hFL hk, constantModel_of_equiv C₁ C e.symm hFL' hk'⟩

theorem cst_of_fix (hF : PadicSections.G.ConstantModelReduction.Fix) (hA : PadicSections.G.ConstantModelReduction.PartA) : Cst :=
  PadicSections.G.ConstantModelReduction.cst_of_parts hA (partB_of_fix hF)

end PadicSections.G.ConstantModelOfFixedField
