import Mathlib
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Node
open IsLocalRing Matrix
variable {A : Type} [CommRing A]

abbrev M₂ (A : Type) := Matrix (Fin 2) (Fin 2) A

local macro "nc" : tactic => `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm,
  mul_one, one_mul, mul_zero, zero_mul, map_add, map_sub, map_smul, map_mul]; module))

theorem last_eq {a : M₂ A} (h : a.trace = 0) : a 1 1 = -a 0 0 := by rw [trace_fin_two] at h; linear_combination h

theorem sq_eq {a : M₂ A} (h : a.trace = 0) : a * a = (-a.det) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, det_fin_two, last_eq h] <;> ring

theorem anticomm {a : M₂ A} (h : a.trace = 0) (c : M₂ A) : a * c + c * a = c.trace • a + (a * c).trace • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two, last_eq h] <;> ring

theorem sq_cases [IsDomain A] {a : M₂ A} {k : A} (h : a * a = k ^ 2 • 1) : a.trace = 0 ∨ ∃ t, (t = k ∨ t = -k) ∧ a = t • 1 := by
  refine or_iff_not_imp_left.2 fun ht => ?_
  rw [trace_fin_two] at ht
  simp [← Matrix.ext_iff, Fin.forall_fin_two, mul_apply] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : a 0 1 = 0 := mul_left_cancel₀ ht (by linear_combination h2)
  have e2 : a 1 0 = 0 := mul_left_cancel₀ ht (by linear_combination h3)
  have e3 : a 1 1 = a 0 0 := mul_left_cancel₀ ht (by linear_combination h4 - h1)
  refine ⟨a 0 0, sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination h1 - a 1 0 * e1), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2, e3]

variable [IsLocalRing A]

def res : M₂ A →ₐ[A] M₂ (ResidueField A) := (Algebra.ofId A _).mapMatrix

theorem res_eq_zero {a : M₂ A} : res a = 0 ↔ ∀ i j, a i j ∈ maximalIdeal A :=
  Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => residue_eq_zero_iff _)

theorem res_smul {δ : A} (h : δ ∈ maximalIdeal A) (a : M₂ A) : res (δ • a) = 0 := res_eq_zero.2 fun _ _ => Ideal.mul_mem_right _ _ h

theorem mem_of_res_smul {δ : A} {a : M₂ A} (h : res (δ • a) = 0) (ha : res a ≠ 0) : δ ∈ maximalIdeal A :=
  fun hu : IsUnit δ => ha (by rwa [map_smul, hu.smul_eq_zero] at h)

theorem trace_res {a : M₂ A} : (res a).trace = 0 ↔ a.trace ∈ maximalIdeal A := by
  rw [← residue_eq_zero_iff, trace_fin_two, trace_fin_two]; rfl

theorem exists_traceless {a : M₂ A} (h : a.trace ∈ maximalIdeal A) : ∃ b : M₂ A, b.trace = 0 ∧ res b = res a :=
  ⟨a - a.trace • single 0 0 1, by simp, by rw [map_sub, res_smul h, sub_zero]⟩

theorem exists_isotropic (two : IsUnit (2 : A)) {b : M₂ A} (ht : b.trace = 0) (hb : res b ≠ 0) :
    ∃ n : M₂ A, ∀ δ : A, (b - δ • n) * (b - δ • n) = b * b - δ • 1 := by
  obtain ⟨n, h1, h2, h3⟩ : ∃ n : M₂ A, n.trace = 0 ∧ n.det = 0 ∧ (b * n).trace ∉ maximalIdeal A := by
    contrapose! hb
    have e1 : b 0 1 ∈ maximalIdeal A := by simpa [trace_fin_two, mul_apply] using hb !![0, 0; 1, 0]
    have e2 : b 1 0 ∈ maximalIdeal A := by simpa [trace_fin_two, mul_apply] using hb !![0, 1; 0, 0]
    have e3 : b 0 0 ∈ maximalIdeal A := by
      rw [← Ideal.unit_mul_mem_iff_mem _ two]
      convert add_mem (hb !![1, 1; -1, -1] (by simp) (by simp)) (sub_mem e1 e2) using 1
      simp [trace_fin_two, mul_apply, last_eq ht]; ring
    simp only [res_eq_zero, Fin.forall_fin_two, last_eq ht, neg_mem_iff, e1, e2, e3, and_self]
  obtain ⟨s, hs⟩ := (notMem_maximalIdeal.1 h3).exists_left_inv
  have e1 := anticomm ht n
  have e2 := sq_eq h1
  rw [h1] at e1
  rw [h2] at e2
  exact ⟨s • n, fun δ => by linear_combination (norm := nc) (δ * s) ^ 2 • e2 - (δ * s) • e1 - (δ * hs) • (1 : M₂ A)⟩

theorem lift_point (two : IsUnit (2 : A)) {a : M₂ A} {k : A} (ha : res a ≠ 0) (h : res a * res a = k ^ 2 • 1) :
    ∃ b, res b = res a ∧ b * b = k ^ 2 • 1 := by
  obtain ht | ⟨t, rfl | rfl, e⟩ := sq_cases (a := res a) (k := algebraMap A _ k) (by rwa [← map_pow, algebraMap_smul])
  · obtain ⟨b, hb, e⟩ := exists_traceless (trace_res.1 ht)
    obtain ⟨n, hn⟩ := exists_isotropic two hb (e ▸ ha)
    have : -b.det - k ^ 2 ∈ maximalIdeal A := mem_of_res_smul (a := 1) (by rw [sub_smul, ← sq_eq hb]; simp [e, h]) (by simp)
    exact ⟨b - (-b.det - k ^ 2) • n, by rw [map_sub, res_smul this, sub_zero, e], by rw [hn, sq_eq hb]; module⟩
  · exact ⟨k • 1, by rw [e, algebraMap_smul, map_smul, map_one], by nc⟩
  · exact ⟨(-k) • 1, by rw [e, ← map_neg, algebraMap_smul, map_smul, map_one], by nc⟩

theorem lift_tangent [IsDomain A] (two : IsUnit (2 : A)) {a c : M₂ A} {k ε : A} (hε : ε ∈ maximalIdeal A) (ha : res a ≠ 0)
    (h : a * a = k ^ 2 • 1) (hc : res (a * c + c * a) = 0) : ∃ b, res b = res c ∧ (a + ε • b) * (a + ε • b) = k ^ 2 • 1 := by
  obtain ht | ⟨t, -, rfl⟩ := sq_cases h
  · have key (c : M₂ A) (hc : res (a * c + c * a) = 0) : (a * c).trace ∈ maximalIdeal A := by
      have := trace_res.1 ((congrArg trace hc).trans (trace_zero _ _))
      rwa [trace_add, trace_mul_comm c, ← two_mul, Ideal.unit_mul_mem_iff_mem _ two] at this
    obtain ⟨b, hb, e⟩ := exists_traceless (a := c) (mem_of_res_smul
      (by rw [← hc, anticomm ht, map_add, res_smul (key c hc), add_zero]) ha)
    obtain ⟨n, hn⟩ := exists_isotropic two (b := a + ε • b) (by simp [ht, hb]) (by rwa [map_add, res_smul hε, add_zero])
    have := sub_mem (key b (by simpa [e] using hc)) (Ideal.mul_mem_right b.det _ hε)
    refine ⟨b - ((a * b).trace - ε * b.det) • n, by rw [map_sub, res_smul this, sub_zero, e], ?_⟩
    have e1 := anticomm ht b
    rw [hb] at e1
    rw [smul_sub, smul_smul, ← add_sub_assoc, hn]
    linear_combination (norm := nc) h + ε • e1 + ε ^ 2 • sq_eq hb
  · refine ⟨0, ?_, by rwa [smul_zero, add_zero]⟩
    have ht : IsUnit t := notMem_maximalIdeal.1 fun ht => ha (res_smul ht _)
    rw [map_zero, eq_comm, ← (two.mul ht).smul_eq_zero, ← map_smul, ← hc]
    congr 1; nc

section abstract
variable {N K : Type} [Ring N] [Algebra A N] [Ring K] [Algebra A K] (p : A) (ξ : M₂ A) (F : M₂ A →ₐ[A] N) (ρ : N →ₐ[A] K)
  (M T : Submodule A N)

structure Data : Prop where
  reg : IsSMulRegular N p
  kill : ∀ z : K, p • z = 0
  div : ∀ v ∈ M, ρ v = 0 → ∃ w ∈ M, v = p • w
  left : ∀ c {v}, v ∈ M → F c * v ∈ M
  right : ∀ c {v}, v ∈ M → v * F c ∈ M
  red : ∀ v ∈ M, ∃ c, res c = 0 ∧ ρ v = ρ (F c)
  lift : ∀ c, res c = 0 → ∃ w ∈ M, w ∈ T ∧ ρ (F ξ) * ρ w = ρ (F ξ) * ρ (F c)
  exact : ∀ c, ρ (F ξ) * ρ (F c) = 0 → res c = 0 ∧ ∃ d, ρ (F c) = ρ (F ξ) * ρ (F d)
  start : ∃ u ∈ M, u ∈ T ∧ ρ u = ρ (F ξ)

def Sol (a : M₂ A) (n : ℕ) : Prop := ∃ u ∈ M, u ∈ T ∧ ρ u = ρ (F ξ) ∧ ∃ v ∈ M, F ξ * u - u * F a = p ^ (n + 1) • v

variable {p ξ F ρ M T} (H : Data p ξ F ρ M T)
include H

theorem Data.step {j l : ℕ} {k : A} {a : M₂ A} (hξ : F ξ * F ξ = (p ^ (j + 1) * k) ^ 2 • 1) (ha : a * a = k ^ 2 • 1)
    (h : Sol p ξ F ρ M T (p ^ (j + 1) • a) (j + l)) : ∃ c, res (a * c + c * a + p ^ l • (c * c)) = 0 ∧
      ∀ b, res b = res c → Sol p ξ F ρ M T (p ^ (j + 1) • (a + p ^ l • b)) (j + l + 1) := by
  obtain ⟨u, hu, hT, hρ, v, hv, e⟩ := h
  have kill (n : ℕ) (z : K) : p ^ (n + 1) • z = 0 := by rw [pow_succ', mul_smul, H.kill]
  have ha' : F a * F a = k ^ 2 • 1 := by simpa using congrArg F ha
  have e1 : F ξ * v + p ^ (j + 1) • (v * F a) = 0 := H.reg.pow (j + l + 1) (by
    dsimp only
    linear_combination (norm := nc) hξ * u - (p ^ (j + 1)) ^ 2 • (u * ha') - F ξ * e - p ^ (j + 1) • (e * F a))
  have e2 (n d : ℕ) (hn : n + d = j + 1) (c w) (h : v = u * F c + p ^ n • w) :
      ρ (F ξ) * ρ w + p ^ d • ρ (u * F (a * c + c * a) + p ^ l • (v * F c)) = 0 := by
    have : F ξ * w + p ^ (j + 1) • (w * F a) + p ^ d • (u * F (a * c + c * a) + p ^ l • (v * F c)) = 0 := H.reg.pow n (by
      dsimp only
      rw [smul_add, smul_smul, ← pow_add, hn]
      linear_combination (norm := nc) e1 - F ξ * h - p ^ (j + 1) • (h * F a) - e * F c)
    have := congrArg ρ this
    rwa [map_add, map_add, map_smul, map_smul, kill, add_zero, map_mul, map_zero] at this
  have key (n : ℕ) (hn : n ≤ j + 1) : ∃ c, ∃ w ∈ M, v = u * F c + p ^ n • w := by
    induction n with
    | zero => exact ⟨0, v, hv, by simp⟩
    | succ n ih =>
      obtain ⟨c, w, hw, h⟩ := ih (by omega)
      obtain ⟨r, -, hr⟩ := H.red w hw
      have := e2 n (j - n + 1) (by omega) c w h
      rw [kill, add_zero, hr] at this
      obtain ⟨-, d, hd⟩ := H.exact r this
      obtain ⟨w', hw', h'⟩ := H.div _ (sub_mem hw (H.right d hu)) (by simp [hr, hd, hρ])
      exact ⟨c + p ^ n • d, w', hw', by linear_combination (norm := nc) h + p ^ n • h'⟩
  obtain ⟨c, w, hw, h⟩ := key _ le_rfl
  have hρv : ρ v = ρ (F ξ) * ρ (F c) := by simp [h, kill, hρ]
  refine ⟨c, ?_, fun b hb => ?_⟩
  · obtain ⟨r, hr0, hr⟩ := H.red w hw
    have := (H.exact (r + (a * c + c * a + p ^ l • (c * c))) (by simpa [hr, hρ, hρv, mul_add, mul_assoc] using e2 _ 0 rfl c w h)).1
    rwa [map_add, hr0, zero_add] at this
  obtain ⟨x, hx, hxT, ex⟩ := H.lift (c - b) (by simp [hb])
  obtain ⟨v', hv', e'⟩ := H.div _ (add_mem (sub_mem (sub_mem hv (H.right b hu)) (H.left ξ hx)) (H.right (p ^ (j + 1) • (a + p ^ l • b)) hx))
    (by simp [hρv, hρ, ex, kill, mul_sub])
  exact ⟨u - p ^ (j + l + 1) • x, sub_mem hu (M.smul_mem _ hx), sub_mem hT (T.smul_mem _ hxT), by simp [kill, hρ], v', hv',
    by linear_combination (norm := nc) e + p ^ (j + l + 1) • e'⟩

theorem Data.exists_sol [IsDomain A] (two : IsUnit (2 : A)) (hp : p ∈ maximalIdeal A) {h s : A} {e : ℕ} (hs : IsUnit s)
    (hh : h = p ^ (e + 1) * s) (hξ : F ξ * F ξ = h ^ 2 • 1) (n : ℕ) :
    ∃ a : M₂ A, (p • a) * (p • a) = h ^ 2 • 1 ∧ Sol p ξ F ρ M T (p • a) n := by
  suffices h : ∃ (j l e : ℕ) (a : M₂ A), j + l = n ∧ h = p ^ (j + 1) * (p ^ e * s) ∧ a * a = (p ^ e * s) ^ 2 • 1 ∧ (l = 0 ∨ res a ≠ 0) ∧
      Sol p ξ F ρ M T (p ^ (j + 1) • a) n by
    obtain ⟨j, l, e, a, -, hh, ha, -, h⟩ := h
    exact ⟨p ^ j • a, by rw [hh]; linear_combination (norm := nc) (p ^ (j + 1)) ^ 2 • ha, by rwa [smul_smul, ← pow_succ']⟩
  induction n with
  | zero =>
    obtain ⟨u, hu, hT, hρ⟩ := H.start
    refine ⟨0, 0, e, (p ^ e * s) • 1, rfl, by rw [hh]; ring, by nc, .inl rfl, u, hu, hT, hρ, ?_⟩
    rw [zero_add, pow_one]
    refine H.div _ (sub_mem (H.left _ hu) (H.right _ hu)) ?_
    rw [map_sub, map_mul, hρ, ← map_mul, hξ, hh]
    simp [pow_succ, mul_smul, H.kill]
  | succ n ih =>
    obtain ⟨j, l, e, a, rfl, hh, ha, hl, h⟩ := ih
    obtain ⟨c, hc, h⟩ := H.step (hh ▸ hξ) ha h
    cases l with
    | succ l =>
      have hε := Ideal.pow_mem_of_mem _ hp (l + 1) l.succ_pos
      have hl := hl.resolve_left l.succ_ne_zero
      rw [map_add, res_smul hε, add_zero] at hc
      obtain ⟨b, hb, hsq⟩ := lift_tangent two hε hl ha hc
      exact ⟨j, l + 2, e, _, rfl, hh, hsq, .inr (by rwa [map_add, res_smul hε, add_zero]), h b hb⟩
    | zero =>
      have h' (b) (hb : res b = res (a + c)) : Sol p ξ F ρ M T (p ^ (j + 1) • b) (j + 1) := by
        simpa using h (b - a) (by simp [hb])
      have ha' : res a * res a = (p ^ e * s) ^ 2 • 1 := by simpa using congrArg res ha
      have hsq : res (a + c) * res (a + c) = (p ^ e * s) ^ 2 • 1 := by linear_combination (norm := nc) ha' + hc
      by_cases h0 : res (a + c) = 0
      · rw [h0, zero_mul, eq_comm] at hsq
        cases e with
        | zero => rw [pow_zero, one_mul, (hs.pow 2).smul_eq_zero] at hsq; exact (one_ne_zero hsq).elim
        | succ e =>
          refine ⟨j + 1, 0, e, (p ^ e * s) • 1, rfl, by rw [hh]; ring, by nc, .inl rfl, ?_⟩
          rw [pow_succ, mul_smul]
          exact h' _ (by rw [h0, res_smul hp])
      · obtain ⟨b, hb, hsq⟩ := lift_point two h0 hsq
        exact ⟨j, 1, e, b, rfl, hh, hsq, .inr (hb ▸ h0), h' b hb⟩
end abstract

variable {D : Type} [CommRing D] [IsDomain D] [Algebra A D]
local notation "φ" => algebraMap A D

variable (D) in
structure IsNode (p h : A) (ξ : M₂ A) : Prop where
  two : IsUnit (2 : A)
  prime : Prime (φ p)
  pow : ∃ e s, IsUnit s ∧ h = p ^ (e + 1) * s
  tr : ξ.trace = 0
  mem : ∀ i j, ξ i j ∈ maximalIdeal A
  det : φ (-ξ.det) = φ (h ^ 2)
  gen : ∀ r ∈ maximalIdeal A, ∃ c : M₂ A, φ p ∣ φ (r - (ξ * c).trace)
  exact : ∀ c : M₂ A, (∀ i j, φ p ∣ φ ((ξ * c) i j)) → ∃ d : M₂ A, ∀ i j, φ p ∣ φ ((c - ξ * d) i j)

variable {p h : A} {ξ : M₂ A} (H : IsNode D p h ξ)
include H

theorem IsNode.mem_of_dvd {r : A} (hr : φ p ∣ φ r) : r ∈ maximalIdeal A :=
  fun hu : IsUnit r => H.prime.not_unit (isUnit_of_dvd_unit hr (hu.map _))

theorem IsNode.res_eq {c : M₂ A} (hc : ∀ i j, φ p ∣ φ ((ξ * c) i j)) : res c = 0 := by
  obtain ⟨d, hd⟩ := H.exact c hc
  simpa [res_eq_zero.2 H.mem] using res_eq_zero.2 fun i j => H.mem_of_dvd (hd i j)

theorem IsNode.dvd : φ p ∣ φ h := by
  obtain ⟨e, s, -, rfl⟩ := H.pow
  exact map_dvd _ ⟨p ^ e * s, by ring⟩

theorem IsNode.dvd_det : φ p ∣ φ (-ξ.det) := by rw [H.det, map_pow]; exact H.dvd.pow two_ne_zero

theorem IsNode.dvd_quad : φ p ∣ φ (ξ 0 0) ^ 2 + φ (ξ 0 1) * φ (ξ 1 0) := by
  convert H.dvd_det using 1; simp [det_fin_two, last_eq H.tr]; ring

theorem IsNode.not_dvd : ¬ φ p ∣ φ (ξ 0 0) := fun hx => by
  rcases H.prime.dvd_or_dvd ((dvd_add_right (hx.pow two_ne_zero)).1 H.dvd_quad) with hy | hy
  · simpa using res_eq_zero.1 (H.res_eq (c := !![0, 0; 1, 0]) (by simp [Fin.forall_fin_two, mul_apply, last_eq H.tr, hx, hy])) 1 0
  · simpa using res_eq_zero.1 (H.res_eq (c := !![1, 0; 0, 0]) (by simp [Fin.forall_fin_two, mul_apply, hx, hy])) 0 0

theorem IsNode.approx [IsDomain A] (M : Submodule A D) (sat : ∀ x, φ p * x ∈ M → x ∈ M)
    (red : ∀ x ∈ M, ∃ r ∈ maximalIdeal A, φ p ∣ x - φ r) (lift : ∀ r ∈ maximalIdeal A, ∃ x ∈ M, φ p ∣ x - φ r) (n : ℕ) :
    ∃ β ∈ M, ∃ γ ∈ M, φ p ∣ β - φ (ξ 0 1) ∧ φ p ∣ γ - φ (ξ 1 0) ∧
      ((∃ a b, φ p ^ (n + 1) ∣ (φ (ξ 0 1) + φ p * φ a) * γ - (φ (ξ 1 0) + φ p * φ b) * β) ∨
        ∃ t, (t = h ∨ t = -h) ∧ φ p ^ (n + 1) ∣ φ (ξ 0 1) * (φ (ξ 0 0) + φ t) * γ - φ (ξ 1 0) * (φ (ξ 0 0) - φ t) * β) := by
  obtain ⟨F, hF⟩ : ∃ F : M₂ A →ₐ[A] M₂ D, ∀ c i j, F c i j = φ (c i j) := ⟨(Algebra.ofId A D).mapMatrix, fun _ _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : M₂ D →ₐ[A] M₂ (D ⧸ Ideal.span {φ p}), ∀ u v, ρ u = ρ v ↔ ∀ i j, φ p ∣ u i j - v i j :=
    ⟨(Ideal.Quotient.mkₐ A _).mapMatrix, fun _ _ => Matrix.ext_iff.symm.trans
      (forall₂_congr fun _ _ => Ideal.Quotient.eq.trans Ideal.mem_span_singleton)⟩
  have hρ0 (u) : ρ u = 0 ↔ ∀ i j, φ p ∣ u i j := by rw [← map_zero ρ, hρ]; simp
  have hξ : F ξ * F ξ = h ^ 2 • 1 := by
    rw [← map_mul, sq_eq H.tr, map_smul, map_one, ← algebraMap_smul D, H.det, algebraMap_smul]
  have hξ0 : ρ (F ξ) * ρ (F ξ) = 0 := by
    rw [← map_mul, ← map_mul, sq_eq H.tr, hρ0]
    intro i j; rw [hF]; exact H.dvd_det.trans (map_dvd _ (dvd_mul_right _ _))
  have hl (c : M₂ A) (hc : res c = 0) (ht : φ p ∣ φ c.trace) : ∃ w : M₂ D, (∀ i j, w i j ∈ M) ∧ w.trace = 0 ∧ ρ w = ρ (F c) := by
    choose w hw e using fun i j => lift _ (res_eq_zero.1 hc i j)
    have : φ p ∣ -w 0 0 - φ (c 1 1) := by convert ((e 0 0).add ht).neg_right using 1; simp [trace_fin_two]; ring
    exact ⟨!![w 0 0, w 0 1; w 1 0, -w 0 0], by simp [Fin.forall_fin_two, hw], by simp, by simp [hρ, Fin.forall_fin_two, hF, e, this]⟩
  have data : Data p ξ F ρ M.matrix (LinearMap.ker (traceLinearMap (Fin 2) A D)) :=
    { reg := IsSMulRegular.matrix fun x y e => mul_left_cancel₀ H.prime.ne_zero (by simpa only [Algebra.smul_def] using e)
      kill z := by
        ext i j
        rw [Matrix.smul_apply, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_singleton_self, zero_mul]; rfl
      div v hv e := by
        choose w hw using (hρ0 v).1 e
        exact ⟨w, fun i j => sat _ (hw i j ▸ hv i j), Matrix.ext fun i j => (hw i j).trans (Algebra.smul_def _ _).symm⟩
      left c v hv i j := by rw [mul_apply]; exact M.sum_mem fun k _ => by rw [hF, ← Algebra.smul_def]; exact M.smul_mem _ (hv _ _)
      right c v hv i j := by
        rw [mul_apply]; exact M.sum_mem fun k _ => by rw [hF, mul_comm, ← Algebra.smul_def]; exact M.smul_mem _ (hv _ _)
      red v hv := by
        choose c hc e using fun i j => red _ (hv i j)
        exact ⟨of c, res_eq_zero.2 hc, (hρ _ _).2 fun i j => by rw [hF]; exact e i j⟩
      lift c hc := by
        obtain ⟨d, hd⟩ := H.gen c.trace (trace_res.1 (by simp [hc]))
        obtain ⟨w, h1, h2, e⟩ := hl (c - ξ * d) (by simp [hc, res_eq_zero.2 H.mem]) (by rwa [trace_sub])
        exact ⟨w, h1, h2, by simp [e, mul_sub, ← mul_assoc, hξ0]⟩
      exact c hc := by
        simp only [← map_mul, hρ0, hF] at hc
        exact ⟨H.res_eq hc, (H.exact c hc).imp fun d hd => by simpa only [← map_mul, hρ, hF, Matrix.sub_apply, map_sub] using hd⟩
      start := hl ξ (res_eq_zero.2 H.mem) (by simp [H.tr]) }
  obtain ⟨e, s, hs, hh⟩ := H.pow
  obtain ⟨a, ha, u, hu, hT, hr, v, -, E⟩ := data.exists_sol H.two (H.mem_of_dvd dvd_rfl) hs hh hξ n
  simp only [hρ, hF] at hr
  refine ⟨u 0 1, hu 0 1, u 1 0, hu 1 0, hr 0 1, hr 1 0, ?_⟩
  generalize hb : p • a = b at ha E
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, Matrix.sub_apply, Matrix.smul_apply, mul_apply, Fin.sum_univ_two, hF, last_eq H.tr,
    last_eq (a := u) hT, map_neg] at E
  simp only [Algebra.smul_def, map_pow] at E
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := E
  obtain ht | ⟨t, ht, rfl⟩ := sq_cases ha
  · rw [last_eq ht] at h4
    simp only [← hb, Matrix.smul_apply, smul_eq_mul, map_neg, map_mul] at h1 h4
    exact .inl ⟨a 0 1, a 1 0, v 0 0 - v 1 1, by linear_combination h1 - h4⟩
  · simp at h2 h3
    exact .inr ⟨t, ht, -(φ (ξ 1 0) * v 0 1 + φ (ξ 0 1) * v 1 0), by linear_combination -(φ (ξ 1 0) * h2 + φ (ξ 0 1) * h3)⟩

end ArtinAllFields.EisensteinContinuation₃.Node
