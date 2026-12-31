import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
open Polynomial
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.AutomorphismRamificationGroups
variable {B : Type*} [CommRing B]

def AutInRamificationGroup (q : Ideal B) (i : ℕ) (σ : RingAut B) : Prop := ∀ z, σ z - z ∈ q ^ (i + 1)

theorem ram_mul {q : Ideal B} {i : ℕ} {σ τ : RingAut B} (a : AutInRamificationGroup q i σ) (b : AutInRamificationGroup q i τ) : AutInRamificationGroup q i (σ * τ) := fun z => by
  have := add_mem (a (τ z)) (b z)
  simpa using this

theorem ram_le {q : Ideal B} {i j : ℕ} {σ : RingAut B} (h : i ≤ j) (a : AutInRamificationGroup q j σ) : AutInRamificationGroup q i σ := fun z =>
  Ideal.pow_le_pow_right (by omega) (a z)

theorem ram_one (q : Ideal B) (i : ℕ) : AutInRamificationGroup q i 1 := fun z => by simp

theorem ram_inv {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : AutInRamificationGroup q i σ) : AutInRamificationGroup q i σ⁻¹ := fun z => by
  have h := a (σ⁻¹ z)
  have e : σ (σ⁻¹ z) = z := by
    change (σ * σ⁻¹) z = z
    simp
  rw [e] at h
  have := neg_mem h
  simpa using this

theorem pow_stable {q : Ideal B} {σ : RingAut B} (h : ∀ y ∈ q, σ y ∈ q) (n : ℕ) {x : B} (hx : x ∈ q ^ n) : σ x ∈ q ^ n := by
  have h1 : q.map (σ : B →+* B) ≤ q := by
    rw [Ideal.map_le_iff_le_comap]
    exact h
  have h3 := Ideal.mem_map_of_mem (σ : B →+* B) hx
  rw [Ideal.map_pow] at h3
  exact Ideal.pow_right_mono h1 n h3

theorem ram_conj {q : Ideal B} {i : ℕ} {δ σ : RingAut B} (h : ∀ y ∈ q, δ y ∈ q) (a : AutInRamificationGroup q i σ) :
    AutInRamificationGroup q i (δ * σ * δ⁻¹) := fun z => by
  have e : δ (δ⁻¹ z) = z := by
    change (δ * δ⁻¹) z = z
    simp
  have h1 := pow_stable h _ (a (δ⁻¹ z))
  rw [map_sub, e] at h1
  exact h1

theorem ram_stable {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : AutInRamificationGroup q i σ) (n : ℕ) {x : B} (hx : x ∈ q ^ n) : σ x ∈ q ^ n :=
  pow_stable (fun y hy => by
    have h2 : σ y - y ∈ q := Ideal.pow_le_self (by omega) (a y)
    simpa using add_mem h2 hy) n hx

theorem ram_fin [IsDomain B] [IsNoetherianRing B] [Finite (RingAut B)] {q : Ideal B} (hq : q ≠ ⊤) :
    ∃ b, ∀ σ, AutInRamificationGroup q b σ → σ = 1 := by
  classical
  have h1 : ∀ σ : RingAut B, ∃ n, σ ≠ 1 → ¬ AutInRamificationGroup q n σ := by
    intro σ
    by_cases h : σ = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    obtain ⟨z, hz⟩ : ∃ z, σ z ≠ z := by
      by_contra hc
      push Not at hc
      exact h (RingEquiv.ext hc)
    have h2 : σ z - z ∉ (⨅ n, q ^ n) := by
      rw [Ideal.iInf_pow_eq_bot_of_isDomain q hq]
      simpa [sub_eq_zero] using hz
    rw [Ideal.mem_iInf] at h2
    push Not at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, fun _ a => hn (Ideal.pow_le_pow_right (by omega) (a z))⟩
  choose f hf using h1
  cases nonempty_fintype (RingAut B)
  refine ⟨Finset.univ.sup f, fun σ a => ?_⟩
  by_contra h
  exact hf σ h (ram_le (Finset.le_sup (Finset.mem_univ σ)) a)

theorem ram_filt {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : AutInRamificationGroup q i σ) (n : ℕ) :
    ∀ x ∈ q ^ (n + 1), σ x - x ∈ q ^ (n + 1 + i) := by
  induction n with
  | zero => intro x _; rw [show 0 + 1 + i = i + 1 by omega]; exact a x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun u v hu hv => ?_)
    · have e : σ (u * v) - u * v = (σ u - u) * v + σ u * (σ v - v) := by rw [map_mul]; ring
      rw [e]
      refine add_mem ?_ ?_
      · have := Ideal.mul_mem_mul (ih u hu) hv
        rwa [← pow_succ, show n + 1 + i + 1 = n + 1 + 1 + i by omega] at this
      · have := Ideal.mul_mem_mul (ram_stable a _ hu) (a v)
        rwa [← pow_add, show n + 1 + (i + 1) = n + 1 + 1 + i by omega] at this
    · have e : σ (u + v) - (u + v) = (σ u - u) + (σ v - v) := by rw [map_add]; ring
      rw [e]; exact add_mem hu hv

theorem ram_pow_aux {q : Ideal B} {i : ℕ} {σ : RingAut B} (hi : 1 ≤ i) (a : AutInRamificationGroup q i σ) (z : B) (k : ℕ) :
    (σ ^ k) z - z - k * (σ z - z) ∈ q ^ (i + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (σ ^ (k + 1)) z - z - ((k + 1 : ℕ) : B) * (σ z - z) =
        σ ((σ ^ k) z - z - k * (σ z - z)) + k * (σ (σ z - z) - (σ z - z)) := by
      have : (σ ^ (k + 1)) z = σ ((σ ^ k) z) := by rw [pow_succ']; rfl
      rw [this]
      simp only [map_sub, map_mul, map_natCast]
      push_cast; ring
    rw [e]
    refine add_mem (ram_stable a _ ih) (Ideal.mul_mem_left _ _ ?_)
    exact Ideal.pow_le_pow_right (by omega) (ram_filt a i _ (a z))

theorem ram_pow {q : Ideal B} {i p : ℕ} {σ : RingAut B} (hi : 1 ≤ i) (hp : (p : B) ∈ q) (a : AutInRamificationGroup q i σ) :
    AutInRamificationGroup q (i + 1) (σ ^ p) := fun z => by
  have h1 := ram_pow_aux hi a z p
  have h2 : (p : B) * (σ z - z) ∈ q ^ (i + 2) := by
    have := Ideal.mul_mem_mul hp (a z)
    rwa [← pow_succ', show i + 1 + 1 = i + 2 by omega] at this
  have := add_mem h1 h2
  simpa using this

theorem ram_pow_pow {q : Ideal B} {p : ℕ} {σ : RingAut B} (hp : (p : B) ∈ q) (a : AutInRamificationGroup q 1 σ) (c : ℕ) :
    AutInRamificationGroup q (1 + c) (σ ^ p ^ c) := by
  induction c with
  | zero => simpa using a
  | succ c ih =>
    have := ram_pow (by omega) hp ih
    rwa [← pow_mul, ← pow_succ, show 1 + c + 1 = 1 + (c + 1) by omega] at this

theorem pow_notMem [IsDedekindDomain B] {q : Ideal B} [hq : q.IsPrime] {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) (n : ℕ) :
    π ^ n ∉ q ^ (n + 1) := by
  have q0 : q ≠ ⊥ := fun h => h2 (by
    have : π = 0 := by simpa [h] using h1
    simp [this])
  have hp : Prime q := Ideal.prime_of_isPrime q0 hq
  have hm : emultiplicity q (Ideal.span {π}) = 1 := by
    have a1 : (1 : ℕ∞) ≤ emultiplicity q (Ideal.span {π}) := by
      have := (pow_dvd_iff_le_emultiplicity (a := q) (b := Ideal.span {π}) (k := 1)).1
        (by simpa [Ideal.dvd_span_singleton] using h1)
      simpa using this
    have a2 : ¬ ((2 : ℕ) : ℕ∞) ≤ emultiplicity q (Ideal.span {π}) := fun h =>
      h2 (Ideal.dvd_span_singleton.1 (pow_dvd_iff_le_emultiplicity.2 h))
    refine le_antisymm ?_ a1
    rw [not_le] at a2
    exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using a2)
  intro h
  have h3 : q ^ (n + 1) ∣ Ideal.span {π} ^ n := by
    rw [Ideal.span_singleton_pow]; exact Ideal.dvd_span_singleton.2 h
  have h4 := pow_dvd_iff_le_emultiplicity.1 h3
  rw [emultiplicity_pow hp, hm] at h4
  norm_cast at h4
  simp at h4

theorem res_surj {A : Type*} [CommRing A] [Algebra A B] (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ A B] [Algebra.IsInvariant A B Γ] (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]
    [Finite (B ⧸ Q)] (hi : ∀ (γ : Γ) z, γ • z - z ∈ Q) (b : B) : ∃ a : A, b - algebraMap A B a ∈ Q := by
  letI := Ideal.Quotient.field P
  letI := Ideal.Quotient.field Q
  have : Normal (A ⧸ P) (B ⧸ Q) := Ideal.Quotient.normal Γ P Q
  have : Finite (A ⧸ P) := Finite.of_injective _ (algebraMap (A ⧸ P) (B ⧸ Q)).injective
  have : IsGalois (A ⧸ P) (B ⧸ Q) := {}
  have hx : Ideal.Quotient.mk Q b ∈ (⊥ : IntermediateField (A ⧸ P) (B ⧸ Q)) := by
    refine (IsGalois.mem_bot_iff_fixed _).2 fun f => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective Γ P Q f
    rw [Ideal.Quotient.stabilizerHom_apply]
    exact Ideal.Quotient.eq.2 (hi g.1 b)
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  exact hy.symm

theorem ram_unif [IsDedekindDomain B] {q : Ideal B} [hq : q.IsMaximal] [Finite (B ⧸ q)] [Finite (RingAut B)] {σ : RingAut B}
    (hs : AutInRamificationGroup q 0 σ) {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) {i : ℕ} (h : σ π - π ∈ q ^ (i + 1)) : AutInRamificationGroup q i σ := by
  let Γ : Subgroup (RingAut B) := q.inertia (RingAut B)
  let A : Subring B := FixedPoints.subring B Γ
  have : Algebra.IsInvariant A B Γ := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B Γ
  have hP : (q.under A).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have q0 : q ≠ ⊥ := fun e => h2 (by
    have : π = 0 := by simpa [e] using h1
    simp [this])
  have hres := res_surj Γ (q.under A) q (fun γ z => γ.2 z)
  have key : ∀ (n : ℕ) (z : B), ∃ f : A[X], z - aeval π f ∈ q ^ n := by
    intro n
    induction n with
    | zero => intro z; exact ⟨0, by simp⟩
    | succ n ih =>
      intro z
      obtain ⟨f, hf⟩ := ih z
      obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ q0 (π ^ n) _ (Ideal.pow_mem_pow h1 n)
        (pow_notMem h1 h2 n) hf
      obtain ⟨a, ha⟩ := hres d
      refine ⟨f + C a * X ^ n, ?_⟩
      have e1 : z - aeval π (f + C a * X ^ n) = π ^ n * (d - algebraMap A B a) + e := by
        have : z - aeval π f = π ^ n * d + e := hde.symm
        simp only [map_add, map_mul, aeval_C, aeval_X, map_pow]
        linear_combination this
      rw [e1]
      refine add_mem ?_ he
      have := Ideal.mul_mem_mul (Ideal.pow_mem_pow h1 n) ha
      rwa [← pow_succ] at this
  have fix : ∀ a : A, σ (algebraMap A B a) = algebraMap A B a := fun a => a.2 ⟨σ, fun z => by
    simpa [pow_one] using hs z⟩
  have hpoly : ∀ f : A[X], σ (aeval π f) - aeval π f ∈ q ^ (i + 1) := by
    intro f
    have e1 : σ (aeval π f) = aeval (σ π) f := by
      rw [aeval_def, aeval_def]
      refine (hom_eval₂ f (algebraMap A B) (σ : B →+* B) π).trans ?_
      congr 1
      exact RingHom.ext fix
    rw [e1, aeval_def, aeval_def, ← eval_map, ← eval_map]
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (σ π) π (f.map (algebraMap A B))
    rw [hc]
    exact Ideal.mul_mem_right _ _ h
  intro z
  obtain ⟨f, hf⟩ := key (i + 1) z
  have e : σ z - z = σ (z - aeval π f) - (z - aeval π f) + (σ (aeval π f) - aeval π f) := by
    rw [map_sub]; ring
  rw [e]
  exact add_mem (sub_mem (ram_stable hs _ hf) hf) (hpoly f)

end WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.AutomorphismRamificationGroups
