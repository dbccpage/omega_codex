import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.BrianconSkoda

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary

variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R] {ℓ : ℕ} [IsLocalization.Away (ℓ : B) R]

variable (B ℓ) in
theorem exists_pow_mul_eq (g : R) : ∃ (k : ℕ) (σ : B), algebraMap B R σ = (ℓ : R) ^ k * g := by
  obtain ⟨k, σ, h⟩ := IsLocalization.Away.surj (ℓ : B) g
  exact ⟨k, σ, by rw [← h, map_natCast, mul_comm]⟩

variable (B) in
include B in
theorem pow_mul_mem_iff (I : Ideal R) (k : ℕ) {g : R} : (ℓ : R) ^ k * g ∈ I ↔ g ∈ I :=
  I.unit_mul_mem_iff_mem (.pow k (by simpa using IsLocalization.Away.algebraMap_isUnit (S := R) (ℓ : B)))

variable (B ℓ) in
def adicClosure (I : Ideal R) : Ideal R where
  carrier := {g | ∀ k : ℕ, ∃ σ : B, g - (ℓ : R) ^ k * algebraMap B R σ ∈ I}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' hf hg k := by
    obtain ⟨σ, hσ⟩ := hf k
    obtain ⟨τ, hτ⟩ := hg k
    exact ⟨σ + τ, by convert add_mem hσ hτ using 1; rw [map_add]; ring⟩
  smul_mem' r g hg k := by
    obtain ⟨a, ρ, hρ⟩ := exists_pow_mul_eq B ℓ r
    obtain ⟨σ, hσ⟩ := hg (k + a)
    exact ⟨ρ * σ, by convert I.mul_mem_left r hσ using 1; rw [map_mul, hρ, smul_eq_mul]; ring⟩

variable {I J 𝔪 : Ideal R}

theorem le_adicClosure : I ≤ adicClosure B ℓ I := fun _ hg _ => ⟨0, by simpa⟩

theorem adicClosure_le (h : I ≤ adicClosure B ℓ J) : adicClosure B ℓ I ≤ adicClosure B ℓ J := fun g hg k => by
  obtain ⟨σ, hσ⟩ := hg k
  obtain ⟨τ, hτ⟩ := h hσ k
  exact ⟨σ + τ, by convert hτ using 1; rw [map_add]; ring⟩

theorem mul_adicClosure_le : I * adicClosure B ℓ J ≤ adicClosure B ℓ (I * J) := by
  refine Ideal.mul_le.2 fun r hr g hg k => ?_
  obtain ⟨a, ρ, hρ⟩ := exists_pow_mul_eq B ℓ r
  obtain ⟨σ, hσ⟩ := hg (k + a)
  exact ⟨ρ * σ, by convert Ideal.mul_mem_mul hr hσ using 1; rw [map_mul, hρ]; ring⟩

theorem le_adicClosure_pow (h : 𝔪 ≤ adicClosure B ℓ (𝔪 ^ 2)) (n : ℕ) : 𝔪 ≤ adicClosure B ℓ (𝔪 ^ (n + 1)) := by
  induction n with
  | zero => simpa using le_adicClosure
  | succ n ih =>
    refine ih.trans (adicClosure_le ?_)
    rw [pow_succ, add_assoc, pow_add]
    exact (Ideal.mul_mono_right h).trans mul_adicClosure_le

theorem mul_sub_one_mem {s s' : R} (hs : s - 1 ∈ 𝔪) (hs' : s' - 1 ∈ 𝔪) : s * s' - 1 ∈ 𝔪 := by
  simpa using 𝔪.mul_sub_mul_mem hs hs'

def saturation (𝔪 I : Ideal R) : Ideal R where
  carrier := {g | ∃ s, s - 1 ∈ 𝔪 ∧ s * g ∈ I}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => ⟨s * s', mul_sub_one_mem hs hs', by
    convert add_mem (I.mul_mem_left s' h) (I.mul_mem_left s h') using 1; ring⟩
  smul_mem' := fun r _ ⟨s, hs, h⟩ => ⟨s, hs, by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left r h⟩

theorem pow_le_saturation (h : 𝔪 ≤ saturation 𝔪 I) (n : ℕ) : 𝔪 ^ n ≤ saturation 𝔪 (I ^ n) := by
  induction n with
  | zero => exact fun g _ => ⟨1, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine Ideal.mul_le.2 fun f hf g hg => ?_
    obtain ⟨s, hs, hf⟩ := ih hf
    obtain ⟨s', hs', hg⟩ := h hg
    exact ⟨s * s', mul_sub_one_mem hs hs', by rw [mul_mul_mul_comm]; exact Ideal.mul_mem_mul hf hg⟩

variable [HasAllRoots B] (hℓ : ℓ.Prime)
include hℓ

theorem exists_sub_mem_of_pow_mem {m e k : ℕ} (he : e ≠ 0) (f : Fin m → B)
    (hf : ∀ i, algebraMap B R (f i) ∈ I) {b : B}
    (hb : b ^ e ∈ Ideal.span (insert ((ℓ : B) ^ k) (Set.range f)) ^ ((m + 2) * e)) :
    ∃ σ : B, algebraMap B R b - (ℓ : R) ^ k * algebraMap B R σ ∈ I := by
  have h := briancon_skoda (O := B) (N := m + 2) (t := (ℓ : B) ^ k) (π := (ℓ : B) ^ k) (b := b) hℓ
    ⟨k, dvd_rfl⟩ ⟨1, by simp⟩ f (Polynomial.monic_X_pow_sub_C (b ^ e) he) (by simp) fun i => by
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs with hi
      exacts [by simp [hi], zero_mem _, hi ▸ hb, zero_mem _]
  have hle : Ideal.span (insert ((ℓ : B) ^ k) (Set.range f)) ^ 2 ≤
      Ideal.span {(ℓ : B) ^ k * (ℓ : B) ^ k} ⊔ I.comap (algebraMap B R) := by
    rw [sq, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨a, rfl | ⟨i, rfl⟩, a', ha', rfl⟩
    · rcases ha' with rfl | ⟨i, rfl⟩
      exacts [Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
        Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (hf i))]
    · exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (hf i))
  rw [Fintype.card_fin, Nat.add_sub_cancel_left] at h
  obtain ⟨σ, r, hr, e⟩ := Ideal.mem_span_singleton_sup.1 (hle h)
  refine ⟨σ, (pow_mul_mem_iff B (ℓ := ℓ) I k).1 ?_⟩
  rw [eq_sub_of_add_eq' e, Ideal.mem_comap] at hr
  convert hr using 1
  simp only [smul_eq_mul, map_sub, map_mul, map_pow, map_natCast]
  ring

theorem mem_adicClosure_of_pow_mem_pow {m e : ℕ} (he : e ≠ 0) {ξ : Fin m → R} (hξ : ∀ i, ξ i ∈ 𝔪)
    (h : 𝔪 ≤ saturation 𝔪 (.span (Set.range ξ))) {f : R} (hf : f ^ e ∈ 𝔪 ^ ((m + 2) * e)) :
    f ∈ adicClosure B ℓ 𝔪 := by
  choose a ξ' hξ' using fun i => exists_pow_mul_eq B ℓ (ξ i)
  have hle : Ideal.span (Set.range ξ) ≤ (Ideal.span (Set.range ξ')).map (algebraMap B R) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (pow_mul_mem_iff B (ℓ := ℓ) _ (a i)).1
      (hξ' i ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨s, hs, hsf⟩ := pow_le_saturation h _ hf
  obtain ⟨n, b, hb⟩ := exists_pow_mul_eq B ℓ (s * f)
  have hbe : algebraMap B R (b ^ e) ∈ (Ideal.span (Set.range ξ') ^ ((m + 2) * e)).map (algebraMap B R) := by
    rw [Ideal.map_pow, map_pow, hb, mul_pow, mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (mul_dvd_mul_right (dvd_pow_self s he) _)
      (Ideal.pow_right_mono hle _ hsf))
  obtain ⟨_, ⟨n', rfl⟩, hn'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers (ℓ : B)) R _ _).1 hbe
  have hcl : algebraMap B R ((ℓ : B) ^ n' * b) ∈ adicClosure B ℓ 𝔪 := fun k =>
    exists_sub_mem_of_pow_mem hℓ he ξ' (fun i => hξ' i ▸ 𝔪.mul_mem_left _ (hξ i))
      (Ideal.pow_right_mono (Ideal.span_mono (Set.subset_insert _ _)) _
        (Ideal.mem_of_dvd _ (by rw [mul_pow]; exact mul_dvd_mul_right (dvd_pow_self _ he) _) hn'))
  rw [map_mul, map_pow, map_natCast, hb, pow_mul_mem_iff B, pow_mul_mem_iff B] at hcl
  convert sub_mem hcl (le_adicClosure (𝔪.mul_mem_right f hs)) using 1
  ring

theorem mem_adicClosure_of_pow_mem {m e : ℕ} (he : e ≠ 0) {ξ : Fin m → R} (hξ : ∀ i, ξ i ∈ 𝔪)
    (h₁ : 𝔪 ≤ saturation 𝔪 (.span (Set.range ξ))) (h₂ : 𝔪 ≤ adicClosure B ℓ (𝔪 ^ 2)) {g : R}
    (hg : g ^ e ∈ 𝔪) : g ∈ adicClosure B ℓ 𝔪 := by
  obtain ⟨n, b, hb⟩ := exists_pow_mul_eq B ℓ g
  have hbe : algebraMap B R b ^ e ∈ 𝔪 := by rw [hb, mul_pow]; exact 𝔪.mul_mem_left _ hg
  rw [← pow_mul_mem_iff B (ℓ := ℓ) _ n, ← hb]
  refine adicClosure_le le_rfl fun k => ?_
  obtain ⟨σ, hσ⟩ := le_adicClosure_pow h₂ ((m + 2) * (3 * e)) hbe (k * (3 * e))
  obtain ⟨f, hf⟩ := HasAllRoots.exists_root (b ^ e - (ℓ : B) ^ (k * (3 * e)) * σ) (3 * e) (by omega)
  refine exists_sub_mem_of_pow_mem hℓ he (fun _ : Fin 1 => f) (fun _ => ?_) ?_
  · refine mem_adicClosure_of_pow_mem_pow hℓ (e := 3 * e) (by omega) hξ h₁ ?_
    rw [← map_pow, hf]
    simpa using Ideal.pow_le_pow_right (Nat.le_succ _) hσ
  · rw [← add_eq_of_eq_sub hf, pow_mul _ k]
    exact add_mem (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
