import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.Centraliser
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
namespace ArtinGaloisProofs.a5_e1dlo
variable {n : ℕ}

section tr
variable {k : Type} [Field k]

theorem tr_ne (ψ₀ : AddChar k ℂ) (hψ : ψ₀ ≠ 1) (β D : Matrix (Fin n) (Fin n) k) (hD : D ∉ Cen β) :
    ∃ Y : Matrix (Fin n) (Fin n) k, ψ₀ (trace (β * (Y * D - D * Y))) ≠ 1 := by
  have hM : D * β - β * D ≠ 0 := fun h => hD (sub_eq_zero.1 h)
  obtain ⟨a, b, hab⟩ : ∃ a b, (D * β - β * D) a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (Matrix.ext h)
  obtain ⟨t, ht⟩ : ∃ t, ψ₀ t ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (DFunLike.ext _ _ fun t => by rw [h t, AddChar.one_apply])
  set M : Matrix (Fin n) (Fin n) k := D * β - β * D with hMdef
  refine ⟨Matrix.single b a (t / M a b), ?_⟩
  set Yc : Matrix (Fin n) (Fin n) k := Matrix.single b a (t / M a b)
  have t1 : trace (β * (Yc * D)) = trace (Yc * (D * β)) := by rw [trace_mul_comm, mul_assoc]
  have t2 : trace (β * (D * Yc)) = trace (Yc * (β * D)) := by rw [← mul_assoc, trace_mul_comm]
  have e1 : trace (β * (Yc * D - D * Yc)) = trace (Yc * M) := by
    rw [mul_sub, trace_sub, t1, t2, hMdef, mul_sub, trace_sub]
  rw [e1, trace_single_mul, smul_eq_mul, div_mul_cancel₀ _ hab]
  exact ht
end tr

section core
variable {O : Type} [CommRing O] {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Iso (r : O →+* k) (π : O) (R : GL (Fin n) O →* Module.End ℂ V) (ψ₀ : AddChar k ℂ)
    (β : Matrix (Fin n) (Fin n) k) (e : ℕ) : Submodule ℂ V where
  carrier := {v | ∀ (g : GL (Fin n) O) X, g.val = 1 + π ^ (e - 1) • X → R g v = ψ₀ (trace (β * X.map r)) • v}
  add_mem' := by
    intro a b ha hb g X hg
    rw [map_add, ha g X hg, hb g X hg, smul_add]
  zero_mem' := by intro g X _; simp
  smul_mem' := by
    intro c a ha g X hg
    rw [map_smul, ha g X hg, smul_comm]

variable (r : O →+* k) {π : O} (hr : r π = 0) (R : GL (Fin n) O →* Module.End ℂ V) (ψ₀ : AddChar k ℂ)
  (β : Matrix (Fin n) (Fin n) k) (e : ℕ)

include hr in
theorem iso_stable {h : GL (Fin n) O} (hh : h ∈ IntegralCongruenceSubgroup π 1) {v : V} (hv : v ∈ Iso r π R ψ₀ β e) :
    R h v ∈ Iso r π R ψ₀ β e := by
  intro g X hg
  have e1 : g * h = h * (h⁻¹ * g * h) := by group
  have h2 : R g (R h v) = R h (R (h⁻¹ * g * h) v) := by
    rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply]
  rw [h2, hv _ _ (conj_val π (e - 1) h g X hg), res_sandwich r hr le_rfl hh, map_smul]

include hr in
theorem iso_triv (he : 1 ≤ e) {v : V} (hv : v ∈ Iso r π R ψ₀ β e) {g : GL (Fin n) O} (hg : g ∈ IntegralCongruenceSubgroup π e) :
    R g v = v := by
  obtain ⟨Y, hY⟩ := hg
  have h1 : g.val = 1 + π ^ (e - 1) • (π ^ 1 • Y) := by
    rw [hY, smul_smul, ← pow_add, Nat.sub_add_cancel he]
  rw [hv g _ h1, res_smul r hr le_rfl, mul_zero, trace_zero, AddChar.map_zero_eq_one, one_smul]

include hr in
theorem iso_comm (he : 1 ≤ e) {j : ℕ} (hj : e ≤ j + j) {h₁ h₂ : GL (Fin n) O} (h1 : h₁ ∈ IntegralCongruenceSubgroup π j)
    (h2 : h₂ ∈ IntegralCongruenceSubgroup π j) {v : V} (hv : v ∈ Iso r π R ψ₀ β e) : R h₁ (R h₂ v) = R h₂ (R h₁ v) := by
  obtain ⟨U, hU⟩ := h2
  obtain ⟨Y, hY⟩ := h1
  have hc := comm_val π j j h₂ h₁ U Y hU hY
  have hcK : h₁⁻¹ * h₂⁻¹ * h₁ * h₂ ∈ IntegralCongruenceSubgroup π e := Kl_mono hj ⟨_, hc⟩
  have e1 : h₁ * h₂ = h₂ * h₁ * (h₁⁻¹ * h₂⁻¹ * h₁ * h₂) := by group
  rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply,
    iso_triv r hr R ψ₀ β e he hv hcK, map_mul, Module.End.mul_apply]
end core
end ArtinGaloisProofs.a5_e1dlo
