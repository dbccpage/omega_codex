import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelFinite
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Congruences
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

section SahPreliminaries
variable {R : Type} [CommRing R] {n : ℕ}

theorem smul_smul_le' (I₁ I₂ : Ideal R) : I₁ • (I₂ • (⊤ : Submodule R (Mat n R))) = (I₁ * I₂) • (⊤ : Submodule R (Mat n R)) :=
  (Submodule.smul_assoc I₁ I₂ _).symm

theorem top_smul_mul_left {I : Ideal R} {a b : Mat n R} (ha : a ∈ I • (⊤ : Submodule R (Mat n R))) :
    a * b ∈ I • (⊤ : Submodule R (Mat n R)) := by
  refine Submodule.smul_induction_on ha (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr trivial
  · rw [add_mul]; exact add_mem hx hy

theorem top_smul_mul_right {I : Ideal R} {a b : Mat n R} (hb : b ∈ I • (⊤ : Submodule R (Mat n R))) :
    a * b ∈ I • (⊤ : Submodule R (Mat n R)) := by
  refine Submodule.smul_induction_on hb (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr trivial
  · rw [mul_add]; exact add_mem hx hy

theorem top_smul_mul_mul {I J : Ideal R} {a b : Mat n R} (ha : a ∈ I • (⊤ : Submodule R (Mat n R)))
    (hb : b ∈ J • (⊤ : Submodule R (Mat n R))) : a * b ∈ (I * J) • (⊤ : Submodule R (Mat n R)) := by
  refine Submodule.smul_induction_on ha (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · refine Submodule.smul_induction_on hb (fun s hs k _ => ?_) (fun x y hx hy => ?_)
    · rw [smul_mul_smul_comm]; exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) trivial
    · rw [mul_add]; exact add_mem hx hy
  · rw [add_mul]; exact add_mem hx hy

theorem one_add_pow_prime {p : ℕ} (hp : p.Prime) {I : Ideal R} (hpI : (p : R) ∈ I) {j : ℕ} (hj : 1 ≤ j)
    {μ : Mat n R} (hμ : μ ∈ (I ^ j) • (⊤ : Submodule R (Mat n R))) :
    (1 + μ) ^ p - 1 ∈ (I ^ (j + 1)) • (⊤ : Submodule R (Mat n R)) := by
  have hpow : ∀ k, 1 ≤ k → μ ^ k ∈ (I ^ j) • (⊤ : Submodule R (Mat n R)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simpa using hμ
      · rw [pow_succ]; exact top_smul_mul_left (ih hk')
  have hIj : I * I ^ j = I ^ (j + 1) := by rw [pow_succ']
  rw [add_comm (1 : Mat n R) μ, (Commute.one_right μ).add_pow, Finset.sum_range_succ', pow_zero, one_pow, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [one_pow, mul_one]
  rcases Nat.lt_or_ge (m + 1) p with h | h
  · obtain ⟨k, hk⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) h
    rw [Nat.succ_eq_add_one] at hk
    rw [hk]
    have key : μ ^ (m + 1) * (((p * k : ℕ)) : Mat n R) = (p : R) • (μ ^ (m + 1) * (k : Mat n R)) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc, (Nat.cast_comm p (μ ^ (m + 1))).symm, mul_assoc]
    rw [key, ← hIj, ← smul_smul_le']
    exact Submodule.smul_mem_smul hpI (top_smul_mul_left (hpow _ (Nat.succ_pos m)))
  · have hm' : m + 1 = p := by omega
    rw [hm', Nat.choose_self, Nat.cast_one, mul_one]
    have h2 : μ ^ p = μ ^ 2 * μ ^ (p - 2) := by rw [← pow_add]; congr 1; have := hp.two_le; omega
    rw [h2]
    refine top_smul_mul_left ?_
    have := top_smul_mul_mul hμ hμ
    rw [sq]
    refine Submodule.smul_mono_left ?_ this
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)

end SahPreliminaries

section SahCocycles
variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}

theorem res1_sub_mem {y : Mat n R} (h : IsResiduallyTrivial y) : y - 1 ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R)) := by
  rw [Matrix.matrix_eq_sum_single (y - 1)]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  have : Matrix.single i k ((y - 1) i k) = (y - 1) i k • Matrix.single i k (1 : R) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal _).2 (h i k)) trivial

theorem pow_p_pow_sub {p : ℕ} (hp : p.Prime) (hpm : (p : R) ∈ IsLocalRing.maximalIdeal R) {u : Mat n R}
    (hu : u - 1 ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R))) (t : ℕ) :
    u ^ p ^ t - 1 ∈ (IsLocalRing.maximalIdeal R ^ (t + 1)) • (⊤ : Submodule R (Mat n R)) := by
  induction t with
  | zero => simpa using hu
  | succ t ih =>
    have e : u ^ p ^ (t + 1) = (1 + (u ^ p ^ t - 1)) ^ p := by rw [add_sub_cancel, pow_succ, pow_mul]
    rw [e]
    exact one_add_pow_prime hp hpm (by omega) ih

end SahCocycles

section SahReduction

theorem pmul_neg_one' {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] (t : IsTorsionKilledByPow p A) (a : A) :
    pmul (-1 : ℤ_[p]) a = -a := by
  simp only [pmul, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_neg, map_one]
  have hk : ∀ a : A, p ^ sInf {n | ∀ a : A, p ^ n • a = 0} • a = 0 := Nat.sInf_mem t
  set k := sInf {n | ∀ a : A, p ^ n • a = 0}
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hdvd : p ^ k ∣ (-1 : ZMod (p ^ k)).val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]; ring
  obtain ⟨q, hq⟩ := hdvd
  have h0 : ((-1 : ZMod (p ^ k)).val + 1) • a = 0 := by rw [hq, mul_comm, mul_nsmul, hk]
  rw [add_nsmul, one_nsmul] at h0
  exact eq_neg_of_add_eq_zero_left h0

variable {R : Type} [CommRing R] [IsNoetherianRing R] {n : ℕ}

theorem artinRees_matrix_submodule (N' : Submodule R (Mat n R)) (I : Ideal R) :
    ∃ N : ℕ, ∀ μ ∈ (I ^ N) • (⊤ : Submodule R (Mat n R)), μ ∈ N' → μ ∈ I • N' := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I N'
  refine ⟨k + 1, fun μ hμ hN => ?_⟩
  have h1 : μ ∈ I ^ (k + 1) • (⊤ : Submodule R (Mat n R)) ⊓ N' := ⟨hμ, hN⟩
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at h1
  exact Submodule.smul_mono le_rfl inf_le_right h1

end SahReduction

section SahVanishing
variable [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
include H

theorem Hyp.x_one : ∃ e₀ ∈ 𝔟 • 𝒜.toSubmodule, x 1 = 1 + e₀ := by
  obtain ⟨e', he', h1⟩ := H.hx.mul 1 (one_mem _) 1 (one_mem _)
  have hu : IsUnit (x 1).det := H.det_x (one_mem _)
  have e2 : (1 : Mat n R) = (1 + e') * x 1 := by
    have := congrArg (· * (x 1)⁻¹) h1
    simp only [mul_one] at this
    rw [Matrix.mul_nonsing_inv _ hu, mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one] at this
    exact this
  have hd : IsUnit (1 + e').det := det_unit (res1_one_add H.b_le he')
  have hA : 1 + e' ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul he')
  have hi : (1 + e')⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  refine ⟨-((1 + e')⁻¹ * e'), neg_mem (mul_mem_smul_right hi he'), ?_⟩
  have e3 : x 1 = (1 + e')⁻¹ := (Matrix.inv_eq_right_inv e2.symm).symm
  rw [e3]
  have hinv : (1 + e')⁻¹ * (1 + e') = 1 := Matrix.nonsing_inv_mul _ hd
  calc (1 + e')⁻¹ = (1 + e')⁻¹ * (1 + e') - (1 + e')⁻¹ * e' + 0 := by noncomm_ring
    _ = _ := by rw [hinv]; abel

theorem Hyp.x_pow {g : 𝔾 p} (hg : g ∈ D.k) (k : ℕ) : ∃ f ∈ 𝔟 • 𝒜.toSubmodule, x (g ^ k) = (1 + f) * x g ^ k := by
  induction k with
  | zero => obtain ⟨e₀, he₀, h⟩ := H.x_one; exact ⟨e₀, he₀, by simpa using h⟩
  | succ k ih =>
    obtain ⟨f, hf, hk⟩ := ih
    obtain ⟨d, hd, hm⟩ := H.hx.mul (g ^ k) (pow_mem hg k) g hg
    refine ⟨(1 + d) * (1 + f) - 1, ?_, ?_⟩
    · have : (1 + d) * (1 + f) - 1 = d + f + d * f := by noncomm_ring
      rw [this]
      exact add_mem (add_mem hd hf) (Submodule.smul_mono_left Ideal.mul_le_left (mul_mem_smul_smul hd hf))
    · rw [pow_succ, hm, hk, pow_succ]; noncomm_ring

end SahVanishing

section SahTheorem
variable [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
include H

theorem Hyp.near_mul {N : ℕ} {Y Y' : Mat n R}
    (h : Y - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)))
    (h' : Y' - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R))) :
    Y * Y' - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := by
  obtain ⟨α, hα, μ, hμ, hY⟩ := Submodule.mem_sup.1 h
  obtain ⟨α', hα', μ', hμ', hY'⟩ := Submodule.mem_sup.1 h'
  have eY : Y = 1 + α + μ := by rw [add_assoc, hY]; abel
  have eY' : Y' = 1 + α' + μ' := by rw [add_assoc, hY']; abel
  rw [eY, eY']
  have e : (1 + α + μ) * (1 + α' + μ') - 1 = (α + α' + α * α') + (μ + μ' + α * μ' + μ * α' + μ * μ') := by noncomm_ring
  rw [e]
  refine Submodule.add_mem_sup (add_mem (add_mem hα hα') (mul_mem_smul_left hα (mem_A_of_smul hα'))) ?_
  exact add_mem (add_mem (add_mem (add_mem hμ hμ') (top_smul_mul_right hμ')) (top_smul_mul_left hμ))
    (top_smul_mul_left hμ)

theorem Hyp.near_conj {N : ℕ} {X Y : Mat n R} (hX : Nrm 𝒜 X)
    (h : Y - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R))) :
    X * Y * X⁻¹ - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := by
  obtain ⟨α, hα, μ, hμ, hY⟩ := Submodule.mem_sup.1 h
  have eY : Y = 1 + (α + μ) := by rw [hY]; abel
  have hXi : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ hX.1
  have e : X * Y * X⁻¹ - 1 = X * α * X⁻¹ + X * μ * X⁻¹ := by
    rw [eY]
    calc X * (1 + (α + μ)) * X⁻¹ - 1 = X * (1 + (α + μ)) * X⁻¹ - X * X⁻¹ := by rw [hXi]
      _ = _ := by noncomm_ring
  rw [e]
  exact Submodule.add_mem_sup (conj_mem_smul hX hα) (top_smul_mul_left (top_smul_mul_right hμ))

theorem Hyp.near_inv_b {N : ℕ} {a : Mat n R} (ha : a ∈ 𝔟 • 𝒜.toSubmodule) :
    (1 + a)⁻¹ - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := by
  have hd : IsUnit (1 + a).det := det_unit (res1_one_add H.b_le ha)
  have hA : 1 + a ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul ha)
  have hi : (1 + a)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  have hinv : (1 + a)⁻¹ * (1 + a) = 1 := Matrix.nonsing_inv_mul _ hd
  have e : (1 + a)⁻¹ - 1 = -((1 + a)⁻¹ * a) := by
    calc (1 + a)⁻¹ - 1 = (1 + a)⁻¹ - (1 + a)⁻¹ * (1 + a) := by rw [hinv]
      _ = _ := by noncomm_ring
  rw [e]
  exact Submodule.mem_sup_left (neg_mem (mul_mem_smul_right hi ha))

theorem Hyp.near_b {N : ℕ} {a : Mat n R} (ha : a ∈ 𝔟 • 𝒜.toSubmodule) :
    (1 + a) - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := by
  rw [add_sub_cancel_left]; exact Submodule.mem_sup_left ha

end SahTheorem

theorem Hyp.sah_lemma_mem_coboundaries₂ [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {a : ℕ}
    {ρ' : Representation ℤ D.k.toSubgroup (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) {y : D.k.toSubgroup → (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
    (hy : y ∈ Z1 ρ' ⊤)
    (h0 : ∀ g : D.k.toSubgroup, (g : 𝔾 p) ∈ D.Γ → (∃ f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, x g = 1 + f) → y g = 0) :
    y ∈ B1 ρ' ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  have hodd : p ≠ 2 := D.K.odd
  obtain ⟨N₁, hN₁⟩ := artinRees_matrix_submodule (n := n) 𝒜.toSubmodule (IsLocalRing.maximalIdeal R)
  obtain ⟨N₂, hN₂⟩ := artinRees_matrix_submodule (n := n) (𝔟 • 𝒜.toSubmodule) (IsLocalRing.maximalIdeal R)
  set N := max N₁ N₂ with hNdef
  have AR1 : ∀ μ ∈ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)), μ ∈ 𝒜 →
      μ ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := fun μ hμ hA =>
    hN₁ μ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left _ _)) hμ) hA
  have AR2 : ∀ μ ∈ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)), μ ∈ 𝔟 • 𝒜.toSubmodule →
      μ ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := fun μ hμ hA => by
    have := hN₂ μ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right _ _)) hμ) hA
    rwa [smul_smul_le] at this
  obtain ⟨z₀, hz₀L, hz₀e⟩ := D.eps_onto (-1)
  have hL₀k : ∀ g ∈ D.L₀, g ∈ D.k := fun g hg => ⟨D.galois.le hg, D.L₀_le_E hg⟩
  have hz₀k := hL₀k z₀ hz₀L
  set z : 𝔾 p := z₀ ^ p ^ N with hzdef
  have hzL : z ∈ D.L₀ := pow_mem hz₀L _
  have hzk : z ∈ D.k := hL₀k z hzL
  have hze : eps p z = -1 := by
    rw [hzdef, map_pow, hz₀e]; exact Odd.neg_one_pow ((hp.odd_of_ne_two hodd).pow)
  obtain ⟨f, hf, hxz⟩ := H.x_pow hz₀k (p ^ N)
  set ν := x z₀ ^ p ^ N - 1 with hνdef
  have hν : ν ∈ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ N))
      (pow_p_pow_sub hp H.p_mem (res1_sub_mem (H.hx.res z₀ hz₀k)) N)
  have hxz' : x z = (1 + f) * (1 + ν) := by rw [hxz, hνdef]; congr 1; abel
  have hfm : f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mono_left H.b_le hf
  have hNf : Nrm 𝒜 (1 + f) := nrm_one_add le_rfl hfm
  have hdf : IsUnit (1 + f).det := hNf.1
  have hNz : Nrm 𝒜 (x z) := H.nrm_x hzk
  have hfi : (1 + f)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 (add_mem (one_mem 𝒜) (mem_A_of_smul hf)) hdf
  have hNfi : Nrm 𝒜 (1 + f)⁻¹ := nrm_of_mem hfi (by rw [Matrix.det_nonsing_inv]; exact hdf.ringInverse)
  have hν1 : 1 + ν = (1 + f)⁻¹ * x z := by
    rw [hxz', ← mul_assoc, Matrix.nonsing_inv_mul _ hdf, one_mul]
  have hNν : Nrm 𝒜 (1 + ν) := by rw [hν1]; exact hNfi.mul hNz
  have hρz : H.rep ⟨z, hzk⟩ = LinearMap.id := by
    change cj 𝒜 𝔟 _ (x z) = LinearMap.id
    rw [hxz', kernelConj_mul₂ hNf hNν, conjAction_one_add_eq_id le_rfl hfm, LinearMap.id_comp]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, conjAction_quotient_mk hNν, LinearMap.id_comp]
    refine (Submodule.Quotient.eq _).2 ?_
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
    refine AR2 _ ?_ (sub_mem (conj_mem_smul hNν m.2) m.2)
    have hinv : (1 + ν) * (1 + ν)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hNν.1
    have e : (1 + ν) * (m : Mat n R) * (1 + ν)⁻¹ - m = (ν * m - m * ν) * (1 + ν)⁻¹ := by
      calc (1 + ν) * (m : Mat n R) * (1 + ν)⁻¹ - m = (1 + ν) * (m : Mat n R) * (1 + ν)⁻¹ - m * ((1 + ν) * (1 + ν)⁻¹) := by
            rw [hinv, mul_one]
        _ = _ := by noncomm_ring
    rw [e]
    exact top_smul_mul_left (sub_mem (top_smul_mul_left hν) (top_smul_mul_right hν))
  have hS_m : ∀ {μ : Mat n R}, μ ∈ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) →
      (1 + μ) - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := fun h => by
    rw [add_sub_cancel_left]; exact Submodule.mem_sup_right h
  have nW : x z - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := by
    rw [hxz']; exact H.near_mul (H.near_b hf) (hS_m hν)
  have nWi : (x z)⁻¹ - 1 ∈ 𝔟 • 𝒜.toSubmodule ⊔ (IsLocalRing.maximalIdeal R ^ N) • (⊤ : Submodule R (Mat n R)) := by
    rw [hxz', Matrix.mul_inv_rev]
    refine H.near_mul ?_ (H.near_inv_b hf)
    have hinv : (1 + ν)⁻¹ * (1 + ν) = 1 := Matrix.nonsing_inv_mul _ hNν.1
    have e : (1 + ν)⁻¹ - 1 = -((1 + ν)⁻¹ * ν) := by
      calc (1 + ν)⁻¹ - 1 = (1 + ν)⁻¹ - (1 + ν)⁻¹ * (1 + ν) := by rw [hinv]
        _ = _ := by noncomm_ring
    rw [e]; exact Submodule.mem_sup_right (neg_mem (top_smul_mul_right hν))
  have hcomm : ∀ g : D.k.toSubgroup, z * g * z⁻¹ * (g : 𝔾 p)⁻¹ ∈ D.Γ ∧
      ∃ f' ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹) = 1 + f' := by
    intro g
    have hgk : (g : 𝔾 p) ∈ D.k := g.2
    have hgF : (g : 𝔾 p) ∈ D.F := hgk.1
    have hccL : z * g * z⁻¹ * (g : 𝔾 p)⁻¹ ∈ D.L₀ := by
      have h1 : (g : 𝔾 p) * z⁻¹ * (g : 𝔾 p)⁻¹ ∈ D.L₀ := D.galois.conj_mem g hgF z⁻¹ (inv_mem hzL)
      have : z * g * z⁻¹ * (g : 𝔾 p)⁻¹ = z * ((g : 𝔾 p) * z⁻¹ * (g : 𝔾 p)⁻¹) := by group
      rw [this]; exact mul_mem hzL h1
    have hcce : eps p (z * g * z⁻¹ * (g : 𝔾 p)⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      rw [mul_comm (eps p z) (eps p g)]; group
    have hccΓ : z * g * z⁻¹ * (g : 𝔾 p)⁻¹ ∈ D.Γ := ⟨hccL, mem_epsKer.2 hcce⟩
    have hcck := hL₀k _ hccL
    refine ⟨hccΓ, ?_⟩
    have hrel : z * g * z⁻¹ * (g : 𝔾 p)⁻¹ * ((g : 𝔾 p) * z) = z * g := by group
    obtain ⟨d₁, hd₁, h1⟩ := H.hx.mul _ hcck ((g : 𝔾 p) * z) (mul_mem hgk hzk)
    obtain ⟨d₂, hd₂, h2⟩ := H.hx.mul g hgk z hzk
    obtain ⟨d₃, hd₃, h3⟩ := H.hx.mul z hzk g hgk
    rw [hrel, h3, h2] at h1
    have hX := H.nrm_x hgk
    have hd1u : IsUnit (1 + d₁).det := det_unit (res1_one_add H.b_le hd₁)
    have hBu : IsUnit ((1 + d₂) * (x g * x z)).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact (det_unit (res1_one_add H.b_le hd₂)).mul (hX.1.mul hNz.1)
    have hsol : x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹) =
        (1 + d₁)⁻¹ * (1 + d₃) * x z * (x g * (x z)⁻¹ * (x g)⁻¹) * (1 + d₂)⁻¹ := by
      calc x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹)
          = (1 + d₁)⁻¹ * ((1 + d₁) * (x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹) * ((1 + d₂) * (x g * x z)))) *
              ((1 + d₂) * (x g * x z))⁻¹ := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hd1u, one_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hBu]
        _ = (1 + d₁)⁻¹ * ((1 + d₃) * (x z * x g)) * ((1 + d₂) * (x g * x z))⁻¹ := by rw [← h1]
        _ = _ := by rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; noncomm_ring
    have nall := H.near_mul (H.near_mul (H.near_mul (H.near_mul (H.near_inv_b (N := N) hd₁) (H.near_b hd₃)) nW)
      (H.near_conj hX nWi)) (H.near_inv_b hd₂)
    rw [← hsol] at nall
    have hA := H.hx.memΓ _ hccΓ
    obtain ⟨α, hα, μ, hμ, hsum⟩ := Submodule.mem_sup.1 nall
    have hμA : μ ∈ 𝒜 := by
      have : μ = (x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹) - 1) - α := by rw [← hsum]; abel
      rw [this]; exact sub_mem (sub_mem hA (one_mem _)) (mem_A_of_smul hα)
    refine ⟨x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹) - 1, ?_, by abel⟩
    rw [← hsum]
    exact add_mem (Submodule.smul_mono_left H.b_le hα) (AR1 μ hμ hμA)
  have hε1 : ∀ h : D.k.toSubgroup, H.rep h = LinearMap.id → eps p (h : 𝔾 p) = 1 →
      ∀ f'' : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a), ρ' h f'' = f'' := by
    intro h hr he f''
    ext m
    have := hB.equiv h m f''
    rw [hr, LinearMap.id_apply, he, Units.val_one, pmul_one hB.tors] at this
    simpa using this
  have hρ'z : ∀ f'' : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a), ρ' ⟨z, hzk⟩ f'' = -f'' := by
    intro f''
    ext m
    have := hB.equiv ⟨z, hzk⟩ m f''
    rw [hρz, LinearMap.id_apply, hze, Units.val_neg, Units.val_one, pmul_neg_one' hB.tors] at this
    simpa using this
  have htors : ∀ f'' : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a), p ^ a • f'' = 0 := by
    intro f''; ext m; simp
  have hev : Even (p ^ a + 1) := (Odd.pow (hp.odd_of_ne_two hodd)).add_one
  refine ⟨((p ^ a + 1) / 2) • (-(y ⟨z, hzk⟩)), fun g _ => ?_⟩
  obtain ⟨hccΓ, f', hf', hxcc⟩ := hcomm g
  set cc : D.k.toSubgroup := ⟨_, hL₀k _ hccΓ.1⟩ with hccdef
  have hy0 : y cc = 0 := h0 cc hccΓ ⟨f', hf', hxcc⟩
  have hρcc : H.rep cc = LinearMap.id := by
    change cj 𝒜 𝔟 _ (x (z * g * z⁻¹ * (g : 𝔾 p)⁻¹)) = LinearMap.id
    rw [hxcc]; exact conjAction_one_add_eq_id le_rfl hf'
  have hccε : eps p ((cc : D.k.toSubgroup) : 𝔾 p) = 1 := mem_epsKer.1 hccΓ.2
  have hgrp : (⟨z, hzk⟩ : D.k.toSubgroup) * g = cc * (g * ⟨z, hzk⟩) := Subtype.ext (show z * (g : 𝔾 p) = z * g * z⁻¹ * (g : 𝔾 p)⁻¹ * ((g : 𝔾 p) * z) by group)
  have e1 := hy.2 ⟨z, hzk⟩ g trivial trivial
  have e2 := hy.2 cc (g * ⟨z, hzk⟩) trivial trivial
  have e3 := hy.2 g ⟨z, hzk⟩ trivial trivial
  rw [hgrp, e2, e3, hy0, zero_add, hε1 cc hρcc hccε, hρ'z] at e1
  have key : 2 • y g = y ⟨z, hzk⟩ - ρ' g (y ⟨z, hzk⟩) := by
    rw [two_nsmul]; linear_combination (norm := abel) e1
  rw [map_nsmul, map_neg]
  have : ((p ^ a + 1) / 2) • -(ρ' g) (y ⟨z, hzk⟩) - ((p ^ a + 1) / 2) • -y ⟨z, hzk⟩ =
      ((p ^ a + 1) / 2) • (y ⟨z, hzk⟩ - ρ' g (y ⟨z, hzk⟩)) := by
    rw [← smul_sub]; congr 1; abel
  rw [this, ← key, smul_smul, mul_comm, Nat.two_mul_div_two_of_even hev, add_nsmul, htors, zero_add, one_nsmul]

end ArtinAllFieldsProofs.OrderLiftingStep
