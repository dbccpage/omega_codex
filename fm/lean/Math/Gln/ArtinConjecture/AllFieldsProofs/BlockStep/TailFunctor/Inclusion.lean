import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

open CategoryTheory

variable (𝔒 : Type) [CommRing 𝔒]

section Gen
variable {𝔒}
variable {N : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N]

theorem smul_toDirectLimit (r : DiscRing₂ 𝔒) (a : ℕ) (x : C 𝔒 N a) : r • ofG 𝔒 N a x = ofG 𝔒 N a (r • x) :=
  (map_smul _ r x).symm

theorem C_ext {a : ℕ} {x y : C 𝔒 N a} (h : ∀ b, x.1 b = y.1 b) : x = y := Subtype.ext (funext h)

theorem τ_inj_zero [Module.Flat (DiscRing₂ 𝔒) N] {i j : ℕ} (hij : i ≤ j) {x : C 𝔒 N i}
    (hx : τ 𝔒 N i j hij x = 0) : x = 0 := by
  apply C_ext
  intro b
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  have h1 : (τ 𝔒 N i j hij x).1 b = 0 := by rw [hx]; rfl
  rw [τ_mk hij x b hm.symm] at h1
  have h2 : DiscRing₂.s 𝔒 ^ (j - i) • m ∈ J 𝔒 j b • (⊤ : Submodule (DiscRing₂ 𝔒) N) :=
    (Submodule.Quotient.mk_eq_zero _).1 h1
  have h3 := flat_colon (DiscRing₂.s 𝔒 ^ (j - i)) (K := J 𝔒 i b) (K' := J 𝔒 j b)
    (fun y hy => by
      have := s_pow_mul_mem (k := j - i) hy
      rwa [Nat.add_sub_cancel' hij] at this)
    (fun y hy => of_s_pow_mul_mem (k := j - i) (by rwa [Nat.add_sub_cancel' hij])) h2
  rw [← hm]
  exact (Submodule.Quotient.mk_eq_zero _).2 h3

theorem eq_zero_of_toDirectLimit_eq_zero_of_flat [Module.Flat (DiscRing₂ 𝔒) N] {a : ℕ} {x : C 𝔒 N a} (h : ofG 𝔒 N a x = 0) : x = 0 := by
  obtain ⟨j, hj, h'⟩ := exists_transition_eq_zero_of_toDirectLimit_eq_zero h
  exact τ_inj_zero hj h'

end Gen

theorem G_s_ι (N : ModuleCat.{0} (DiscRing₂ 𝔒)) (v : N) : DiscRing₂.s 𝔒 • ((ιG 𝔒).app N).hom v = 0 := by
  show DiscRing₂.s 𝔒 • ofG 𝔒 N 1 (classAtLevel 𝔒 1 N v) = (0 : TailModule 𝔒 N)
  rw [smul_toDirectLimit]
  convert map_zero (ofG 𝔒 N 1)
  apply C_ext
  intro b
  show (Submodule.Quotient.mk (DiscRing₂.s 𝔒 • v) : Q 𝔒 1 b N) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_smul_of_mem (s_mem b) v)

theorem G_ι_inj [IsDomain 𝔒] (N : ModuleCat.{0} (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] (v : N)
    (w : (TailFunctor 𝔒).obj N) (h : ((ιG 𝔒).app N).hom v = DiscRing₂.γ 𝔒 • w) :
    v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
  obtain ⟨a, ha, u, hu⟩ := exists_ge_toDirectLimit_eq (w : TailModule 𝔒 N) 1
  replace h : ofG 𝔒 N 1 (classAtLevel 𝔒 1 N v) = DiscRing₂.γ 𝔒 • ofG 𝔒 N a u := by rw [hu]; exact h
  rw [ ← toDirectLimit_transition ha (classAtLevel 𝔒 1 N v), smul_toDirectLimit, ← sub_eq_zero, ← map_sub] at h
  have h0 := eq_zero_of_toDirectLimit_eq_zero_of_flat h
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (u.1 1)
  have h1 : (τ 𝔒 N 1 a ha (classAtLevel 𝔒 1 N v) - DiscRing₂.γ 𝔒 • u).1 1 = 0 := by rw [h0]; rfl
  have e : (τ 𝔒 N 1 a ha (classAtLevel 𝔒 1 N v) - DiscRing₂.γ 𝔒 • u).1 1 =
      Submodule.Quotient.mk (DiscRing₂.s 𝔒 ^ (a - 1) • v - DiscRing₂.γ 𝔒 • m) := by
    show (τ 𝔒 N 1 a ha (classAtLevel 𝔒 1 N v)).1 1 - DiscRing₂.γ 𝔒 • u.1 1 = _
    rw [τ_mk ha _ 1 (m := v) rfl, ← hm, Submodule.Quotient.mk_sub]
    simp only [Submodule.Quotient.mk_smul]
  rw [e, Submodule.Quotient.mk_eq_zero] at h1
  have h2 : DiscRing₂.γ 𝔒 • m ∈ J 𝔒 a 1 • (⊤ : Submodule (DiscRing₂ 𝔒) N) :=
    mem_smul_of_mem (by simpa using γ_pow_mem (𝔒 := 𝔒) a 1) m
  have h3 : DiscRing₂.s 𝔒 ^ (a - 1) • v ∈ J 𝔒 a 1 • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
    simpa using add_mem h1 h2
  have e2 : 1 + (a - 1) = a := by omega
  have h4 := flat_colon (DiscRing₂.s 𝔒 ^ (a - 1)) (K := J 𝔒 1 1) (K' := J 𝔒 a 1)
    (fun y hy => by
      have := s_pow_mul_mem (k := a - 1) hy
      rwa [e2] at this)
    (fun y hy => of_s_pow_mul_mem (k := a - 1) (by rwa [e2])) h3
  rwa [I_eq]

theorem G_ι_surj [IsDomain 𝔒] (N : ModuleCat.{0} (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] (y : (TailFunctor 𝔒).obj N)
    (hy : DiscRing₂.s 𝔒 • y = 0) :
    ∃ v, ∃ w : (TailFunctor 𝔒).obj N, DiscRing₂.s 𝔒 • w = 0 ∧ y = ((ιG 𝔒).app N).hom v + DiscRing₂.γ 𝔒 • w := by
  obtain ⟨a, ha, u, hu⟩ := exists_ge_toDirectLimit_eq (y : TailModule 𝔒 N) 1
  replace hy : DiscRing₂.s 𝔒 • ofG 𝔒 N a u = 0 := by rw [hu]; exact hy
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hsu : DiscRing₂.s 𝔒 • u = 0 := eq_zero_of_toDirectLimit_eq_zero_of_flat (by rw [← smul_toDirectLimit]; exact hy)
  have hp : ∀ b, ∃ p : N, u.1 b = Submodule.Quotient.mk (DiscRing₂.s 𝔒 ^ k • p) := by
    intro b
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (u.1 b)
    have h1 : DiscRing₂.s 𝔒 • n ∈ J 𝔒 (k + 1) b • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
      have h0 : (DiscRing₂.s 𝔒 • u).1 b = 0 := by rw [hsu]; rfl
      have h0' : DiscRing₂.s 𝔒 • u.1 b = 0 := h0
      rw [← hn, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0'
      exact h0'
    have h2 : n ∈ J 𝔒 k b • (⊤ : Submodule (DiscRing₂ 𝔒) N) :=
      flat_colon (DiscRing₂.s 𝔒) (K := J 𝔒 k b) (K' := J 𝔒 (k + 1) b)
        (fun x hx => by simpa using s_pow_mul_mem (k := 1) hx)
        (fun x hx => of_s_pow_mul_mem (k := 1) (by simpa using hx)) h1
    obtain ⟨p, q, hpq⟩ := mem_J_smul_iff.1 h2
    refine ⟨p, ?_⟩
    rw [← hn, Submodule.Quotient.eq, ← hpq, add_sub_cancel_left]
    exact mem_smul_of_mem (γ_pow_mem _ _) q
  choose p hp using hp
  have hzc : ∀ b, πQ 𝔒 N 1 b (Submodule.Quotient.mk (p (b + 1))) = Submodule.Quotient.mk (p b) := by
    intro b
    rw [πQ_mk, Submodule.Quotient.eq]
    have e2 : 1 + k = k + 1 := by omega
    apply flat_colon (DiscRing₂.s 𝔒 ^ k) (K := J 𝔒 1 b) (K' := J 𝔒 (k + 1) b)
      (fun y hy => by
        have := s_pow_mul_mem (k := k) hy
        rwa [e2] at this)
      (fun y hy => of_s_pow_mul_mem (k := k) (by rwa [e2]))
    have := level_compat_succ u b
    rw [hp, hp, πQ_mk, Submodule.Quotient.eq] at this
    rwa [smul_sub]
  let z : C 𝔒 N 1 := ⟨fun b => Submodule.Quotient.mk (p b), hzc⟩
  have hz : τ 𝔒 N 1 (k + 1) ha z = u := C_ext fun b => by
    rw [τ_mk ha z b rfl, hp b, Nat.add_sub_cancel]
  have hq : ∀ b, ∃ q : N, (z - classAtLevel 𝔒 1 N (p 1)).1 (b + 1) = Submodule.Quotient.mk (DiscRing₂.γ 𝔒 • q) := by
    intro b
    have h1 : p (b + 1) - p 1 ∈ J 𝔒 1 1 • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
      have := C_mk_of_le z (b := 1) (b' := b + 1) (by omega) (m := p (b + 1)) rfl
      have h1' : (Submodule.Quotient.mk (p 1) : Q 𝔒 1 1 N) = Submodule.Quotient.mk (p (b + 1)) := this
      rw [Submodule.Quotient.eq] at h1'
      rw [← neg_mem_iff, neg_sub]
      exact h1'
    obtain ⟨p', q, hpq⟩ := mem_J_smul_iff.1 h1
    refine ⟨q, ?_⟩
    show (Submodule.Quotient.mk (p (b + 1)) : Q 𝔒 1 (b + 1) N) - Submodule.Quotient.mk (p 1) = _
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq, ← hpq]
    simp only [pow_one, add_sub_cancel_right]
    exact mem_smul_of_mem (s_mem _) p'
  choose q hq using hq
  have htc : ∀ b, πQ 𝔒 N 1 b (Submodule.Quotient.mk (q (b + 1))) = Submodule.Quotient.mk (q b) := by
    intro b
    rw [πQ_mk, Submodule.Quotient.eq]
    apply flat_colon (DiscRing₂.γ 𝔒) (K := J 𝔒 1 b) (K' := J 𝔒 1 (b + 1))
      (fun y hy => γ_mul_mem hy) (fun y hy => of_γ_mul_mem hy)
    have := level_compat_succ (z - classAtLevel 𝔒 1 N (p 1)) (b + 1)
    rw [hq, hq, πQ_mk, Submodule.Quotient.eq] at this
    rwa [smul_sub]
  let t : C 𝔒 N 1 := ⟨fun b => Submodule.Quotient.mk (q b), htc⟩
  have hzt : z - classAtLevel 𝔒 1 N (p 1) = DiscRing₂.γ 𝔒 • t := C_ext fun b => by
    rw [← level_compat_succ _ b, hq b, πQ_mk]
    rfl
  refine ⟨p 1, ofG 𝔒 N 1 t, ?_, ?_⟩
  · show DiscRing₂.s 𝔒 • ofG 𝔒 N 1 t = 0
    rw [smul_toDirectLimit]
    convert map_zero (ofG 𝔒 N 1)
    apply C_ext
    intro b
    show (Submodule.Quotient.mk (DiscRing₂.s 𝔒 • q b) : Q 𝔒 1 b N) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_smul_of_mem (s_mem b) _)
  · show (y : TailModule 𝔒 N) = ofG 𝔒 N 1 (classAtLevel 𝔒 1 N (p 1)) + DiscRing₂.γ 𝔒 • ofG 𝔒 N 1 t
    rw [← hu, ← hz, toDirectLimit_transition, smul_toDirectLimit, ← map_add, ← hzt, add_sub_cancel]

end ArtinAllFieldsProofs.AdicTailFunctor
