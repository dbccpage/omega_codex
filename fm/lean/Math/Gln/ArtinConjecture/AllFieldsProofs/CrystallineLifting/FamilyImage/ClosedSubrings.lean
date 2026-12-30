import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedGeneratedSubring
open IsLocalRing ArtinSoluble

theorem exists_shift {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] {v : B} (v0 : v ≠ 0) :
    ∃ c : ℕ, ∀ (n : ℕ) (a : B), v * a ∈ maximalIdeal B ^ (n + c) → a ∈ maximalIdeal B ^ n := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal B) (Ideal.span {v} : Submodule B B)
  refine ⟨c, fun n a h => ?_⟩
  have m : v * a ∈ maximalIdeal B ^ (n + c) • (⊤ : Submodule B B) ⊓ (Ideal.span {v} : Submodule B B) :=
    ⟨by simpa using h, Ideal.mem_span_singleton'.2 ⟨a, mul_comm a v⟩⟩
  rw [hc (n + c) le_add_self, Nat.add_sub_cancel] at m
  have m' := Submodule.smul_mono (le_refl (maximalIdeal B ^ n)) (inf_le_right (a := _) (b := (Ideal.span {v} : Submodule B B))) m
  rw [smul_eq_mul, Ideal.mem_mul_span_singleton] at m'
  obtain ⟨a', ha', e⟩ := m'
  rwa [mul_left_cancel₀ v0 (e.symm.trans (mul_comm a' v))]

variable {R σ : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [Finite σ]

theorem isCNL_mvPowerSeries₂ : CA.IsCNL (MvPowerSeries σ R) := {}

omit [IsAdicComplete (maximalIdeal R) R] [IsNoetherianRing R] in
theorem exists_poly (A : Subalgebra R (MvPowerSeries σ R)) (hA : ∀ i, MvPowerSeries.X i ∈ A) (P : MvPowerSeries σ R) (k : ℕ) :
    ∃ q ∈ A, P - q ∈ maximalIdeal (MvPowerSeries σ R) ^ k := by
  classical
  have := Fintype.ofFinite σ
  let m := maximalIdeal (MvPowerSeries σ R)
  have hC : ∀ r : R, MvPowerSeries.C r ∈ A := fun r => A.algebraMap_mem r
  have sp : ∀ x : MvPowerSeries σ R, x - MvPowerSeries.C (MvPowerSeries.constantCoeff x) ∈
      Ideal.span (Set.range fun i => (MvPowerSeries.X i : MvPowerSeries σ R)) := fun x => by
    have := (CA.mem_span_X_pow 1 Finset.univ (x - MvPowerSeries.C (MvPowerSeries.constantCoeff x))).2 fun d hd => by
      obtain rfl : d = 0 := by ext j; simpa using hd j (Finset.mem_univ j)
      simp
    simpa [pow_one, Set.image_univ] using this
  have Xm : ∀ i, MvPowerSeries.X i ∈ m := fun i => by
    simp [m, mem_maximalIdeal, MvPowerSeries.isUnit_iff_constantCoeff]
  have h0 : ∀ x : MvPowerSeries σ R, ∃ q ∈ A, x - q ∈ m := fun x =>
    ⟨_, hC (MvPowerSeries.constantCoeff x), Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Xm i) (sp x)⟩
  have h1 : ∀ r ∈ m, ∃ q ∈ A, q ∈ m ∧ r - q ∈ m ^ 2 := fun r hr => by
    have key : ∀ y ∈ Ideal.span (Set.range fun i => (MvPowerSeries.X i : MvPowerSeries σ R)), ∃ q ∈ A, q ∈ m ∧ y - q ∈ m ^ 2 := by
      intro y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
      choose t ht ht' using fun i => h0 (c i)
      refine ⟨∑ i, t i * MvPowerSeries.X i, sum_mem fun i _ => mul_mem (ht i) (hA i),
        sum_mem fun i _ => Ideal.mul_mem_left _ _ (Xm i), ?_⟩
      rw [← Finset.sum_sub_distrib, pow_two]
      exact sum_mem fun i _ => by rw [← sub_mul]; exact Ideal.mul_mem_mul (ht' i) (Xm i)
    obtain ⟨q, qA, qm, e⟩ := key _ (sp r)
    refine ⟨MvPowerSeries.C (MvPowerSeries.constantCoeff r) + q, add_mem (hC _) qA, add_mem ?_ qm, ?_⟩
    · have := sub_mem hr (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Xm i) (sp r) : _ ∈ m)
      simpa using this
    · rwa [← sub_sub]
  have hk : ∀ n, ∀ y ∈ m ^ n, ∃ q ∈ A, q ∈ m ^ n ∧ y - q ∈ m ^ (n + 1) := fun n => by
    induction n with
    | zero => exact fun y _ => (h0 y).imp fun q h => ⟨h.1, by simp, by simpa using h.2⟩
    | succ n ih =>
      intro y hy
      rw [pow_succ] at hy
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        obtain ⟨s, sA, sm, es⟩ := ih a ha
        obtain ⟨t, tA, tm, et⟩ := h1 b hb
        refine ⟨s * t, mul_mem sA tA, pow_succ m n ▸ Ideal.mul_mem_mul sm tm, ?_⟩
        rw [show a * b - s * t = (a - s) * b + s * (b - t) by ring]
        exact add_mem (pow_succ m (n + 1) ▸ Ideal.mul_mem_mul es hb) ((pow_add m n 2).ge (Ideal.mul_mem_mul sm et))
      | add a _ b _ ha hb =>
        obtain ⟨s, sA, sm, es⟩ := ha
        obtain ⟨t, tA, tm, et⟩ := hb
        exact ⟨s + t, add_mem sA tA, add_mem sm tm, by rw [add_sub_add_comm]; exact add_mem es et⟩
  induction k with
  | zero => exact ⟨0, zero_mem A, by simp⟩
  | succ k ih =>
    obtain ⟨q, qA, e⟩ := ih
    obtain ⟨t, tA, -, et⟩ := hk k _ e
    exact ⟨q + t, add_mem qA tA, by rwa [← sub_sub]⟩

variable {B : Type} [CommRing B] [CA.IsCNL B]

theorem mem_range (f : MvPowerSeries σ R →+* B) (hf : ∀ P ∈ maximalIdeal (MvPowerSeries σ R), f P ∈ maximalIdeal B) (b : B)
    (h : ∀ k, ∃ P, b - f P ∈ maximalIdeal B ^ k) : b ∈ f.range := by
  have := isCNL_mvPowerSeries₂ (R := R) (σ := σ)
  refine CA.chevalley_closed f (fun k => maximalIdeal B ^ k) (Antitone.directed_ge fun _ _ h => Ideal.pow_le_pow_right h) ?_
    (fun k => ⟨k, (Ideal.pow_right_mono (fun P m => Ideal.mem_comap.2 (hf P m)) k).trans (Ideal.le_comap_pow f k)⟩) b h
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'

end ArtinAllFieldsProofs.ClosedGeneratedSubring
