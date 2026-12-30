import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open Module

section count
variable {Ω V ι τ : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem card_le_of_gen [FiniteDimensional Ω V] [Fintype ι]
    (Zs Bs : Submodule Ω V) (T : τ → V →ₗ[Ω] V)
    (hZ : ∀ t, ∀ x ∈ Zs, T t x ∈ Zs) (hB : ∀ t, ∀ x ∈ Bs, T t x ∈ Bs)
    (hc : ∀ s t, ∀ x ∈ Zs, T s (T t x) - T t (T s x) ∈ Bs)
    (g : ι → τ → Ω) (hg : Function.Injective g) (x : ι → V) (hxZ : ∀ i, x i ∈ Zs) (hxB : ∀ i, x i ∉ Bs)
    (hx : ∀ i t, ∃ k : ℕ, ((T t - g i t • (1 : Module.End Ω V)) ^ k) (x i) ∈ Bs) :
    Fintype.card ι ≤ finrank Ω V := by
  classical
  set P : Submodule Ω Zs := Bs.comap Zs.subtype with hP
  let Tz : τ → Zs →ₗ[Ω] Zs := fun t => (T t).restrict (hZ t)
  have hTz : ∀ t (z : Zs), ((Tz t z : Zs) : V) = T t z := fun t z => rfl
  have hle : ∀ t, P ≤ P.comap (Tz t) := fun t z hz => by
    simp only [hP, Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
    exact hB t _ hz
  let Tb : τ → Module.End Ω (Zs ⧸ P) := fun t => P.mapQ P (Tz t) (hle t)
  have hTb : ∀ t (z : Zs), Tb t (P.mkQ z) = P.mkQ (Tz t z) := fun t z => rfl
  have hcomm : ∀ s t, Commute (Tb s) (Tb t) := by
    intro s t
    apply Submodule.linearMap_qext
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply, hTb]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    simp only [hP, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hTz]
    exact hc s t z z.2
  have hpow : ∀ t (c : Ω) (k : ℕ) (z : Zs), ((Tb t - c • (1 : Module.End Ω (Zs ⧸ P))) ^ k) (P.mkQ z) =
      P.mkQ (((Tz t - c • (1 : Module.End Ω Zs)) ^ k) z) := by
    intro t c k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rfl
  have hpowV : ∀ t (c : Ω) (k : ℕ) (z : Zs), ((((Tz t - c • (1 : Module.End Ω Zs)) ^ k) z : Zs) : V) =
      ((T t - c • (1 : Module.End Ω V)) ^ k) z := by
    intro t c k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub,
        Submodule.coe_smul, hTz]
  let h : ι → Zs ⧸ P := fun i => P.mkQ ⟨x i, hxZ i⟩
  have hne : ∀ i, h i ≠ 0 := by
    intro i h0
    apply hxB i
    have : (⟨x i, hxZ i⟩ : Zs) ∈ P := (Submodule.Quotient.mk_eq_zero P).1 h0
    simpa [hP] using this
  have hmem : ∀ i, h i ∈ ⨅ t, (Tb t).maxGenEigenspace (g i t) := by
    intro i
    rw [Module.End.mem_iInf_maxGenEigenspace_iff]
    intro t
    obtain ⟨k, hk⟩ := hx i t
    refine ⟨k, ?_⟩
    simp only [h]
    rw [hpow, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simp only [hP, Submodule.mem_comap, Submodule.coe_subtype]
    rw [hpowV]
    exact hk
  have hind : iSupIndep fun χ : τ → Ω => ⨅ t, (Tb t).maxGenEigenspace (χ t) :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo Tb
      fun s t φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm t s) φ
  have hli : LinearIndependent Ω h := (hind.comp hg).linearIndependent _ hmem hne
  calc Fintype.card ι ≤ finrank Ω (Zs ⧸ P) := hli.fintype_card_le_finrank
    _ ≤ finrank Ω Zs := Submodule.finrank_quotient_le P
    _ ≤ finrank Ω V := Submodule.finrank_le Zs

end count
end ArtinGaloisProofs.HidaGeneralisedEigenvectors
