import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ProPGroupOfLevel
open IsLocalRing
open scoped commutatorElement TensorProduct

variable {A B C ι Γ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Ring B] [Algebra A B]
  [CommRing C] [Algebra A C] [Finite ι] [Group Γ] {p : ℕ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem exists_rad [Module.Finite A B] (hp : (p : A) ∈ maximalIdeal A) (x : Γ →* B) (π : ι → B →ₐ[A] C)
    (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) :
    ∃ L : Submodule A B, L * L ≤ L ∧ (∀ g, x g - 1 ∈ L) ∧ (p : B) ∈ L ∧
      ∀ n, ∃ m, L ^ (m + 1) ≤ maximalIdeal A ^ n • (⊤ : Submodule A B) := by
  classical
  cases nonempty_fintype ι
  let k := A ⧸ maximalIdeal A
  let _ : Field k := Ideal.Quotient.field _
  let Q := k ⊗[A] B
  have : IsArtinianRing Q := IsArtinianRing.of_finite k Q
  let f : B →ₐ[A] Q := Algebra.TensorProduct.includeRight
  have fm : ∀ a ∈ maximalIdeal A, ∀ b, f (a • b) = 0 := fun a ha b => by
    show (1 : k) ⊗ₜ[A] (a • b) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul, TensorProduct.zero_tmul]
  have fker : ∀ b, f b = 0 → b ∈ maximalIdeal A • (⊤ : Submodule A B) := fun b hb => by
    have h := congrArg (TensorProduct.quotTensorEquivQuotSMul B (maximalIdeal A)) hb
    rw [map_zero, show f b = Ideal.Quotient.mk (maximalIdeal A) 1 ⊗ₜ[A] b from rfl,
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero] at h
    exact h
  have fs : Function.Surjective f := fun q => by
    induction q using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | tmul c b =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨a • b, ?_⟩
      show (1 : k) ⊗ₜ[A] (a • b) = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
    | add u v hu hv =>
      obtain ⟨s, rfl⟩ := hu
      obtain ⟨t, rfl⟩ := hv
      exact ⟨s + t, map_add f s t⟩
  let J := Ring.jacobson Q
  obtain ⟨M, hM⟩ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  have memJ : ∀ q : Q, (∀ y, IsNilpotent (y * q)) → q ∈ J := fun q h => by
    show q ∈ Ring.jacobson Q
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨u, hu⟩ := (h y).isUnit_one_add
    refine ⟨↑u⁻¹, ?_⟩
    have : (↑u⁻¹ : Q) * (1 + y * q) = 1 := by rw [← hu, Units.inv_mul]
    rw [Submodule.mem_bot, mul_assoc]
    calc (↑u⁻¹ : Q) * (y * q) + ↑u⁻¹ - 1 = ↑u⁻¹ * (1 + y * q) - 1 := by rw [mul_add, mul_one]; abel
      _ = 0 := by rw [this, sub_self]
  have hcomm : ∀ u v : Q, u * v - v * u ∈ J := fun u v => memJ _ fun y => by
    obtain ⟨s, rfl⟩ := fs u
    obtain ⟨t, rfl⟩ := fs v
    obtain ⟨w, rfl⟩ := fs y
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul]
    refine (nil _ fun i => ?_).map f
    rw [map_mul, map_sub, map_mul, map_mul, mul_comm (π i t), sub_self, mul_zero]
  have hy : ∀ g, f (x g - 1) ∈ J := fun g => by
    choose a ha he using fun i => one i g
    set y := x g - 1
    have key : ∀ s : Finset ι, f (Polynomial.aeval y (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)))) = f y ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, map_mul, map_mul, ih, Finset.card_insert_of_notMem hi, pow_succ', map_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, map_sub, Algebra.algebraMap_eq_smul_one, fm _ (ha i), sub_zero]
    have hn : IsNilpotent (Polynomial.aeval y (∏ i : ι, (Polynomial.X - Polynomial.C (a i)))) := nil _ fun j => by
      have e : π j y = algebraMap A C (a j) := by simp [y, map_sub, he j]
      rw [← Polynomial.aeval_algHom_apply, e, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
        Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), map_zero]
    obtain ⟨e, he'⟩ : IsNilpotent (f y) := by
      have := hn.map f
      rw [key] at this
      obtain ⟨m, hm⟩ := this
      exact ⟨_, (pow_mul (f y) _ m).trans hm⟩
    refine memJ _ fun b => ?_
    have hc : Commute (Ideal.Quotient.mk J b) (Ideal.Quotient.mk J (f y)) := by
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul]
      exact Ideal.Quotient.eq.2 (hcomm _ _)
    have hJ : (b * f y) ^ e ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [map_pow, map_mul, hc.mul_pow, ← map_pow (Ideal.Quotient.mk J) (f y), he', map_zero, mul_zero])
    refine ⟨e * M, ?_⟩
    have := Ideal.pow_mem_pow hJ M
    rw [hM] at this
    rw [pow_mul]; exact (Submodule.mem_bot Q).1 this
  let L : Submodule A B := (Submodule.restrictScalars A J).comap f.toLinearMap
  have hL : ∀ b, b ∈ L ↔ f b ∈ J := fun b => Iff.rfl
  refine ⟨L, Submodule.mul_le.2 fun u hu v hv => ?_, fun g => hy g, ?_, fun n => ?_⟩
  · rw [hL, map_mul]; exact J.mul_mem_left _ hv
  · rw [hL, ← map_natCast (algebraMap A B) p, Algebra.algebraMap_eq_smul_one, fm _ hp]; exact J.zero_mem
  · have hpow : ∀ m : ℕ, ∀ b ∈ L ^ m, f b ∈ J ^ m := by
      intro m
      induction m with
      | zero => intro b _; rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
      | succ m ih =>
        intro b hb
        rw [pow_succ] at hb
        induction hb using Submodule.mul_induction_on' with
        | mem_mul_mem u hu v hv => rw [map_mul, Submodule.pow_succ]; exact Ideal.mul_mem_mul (ih u hu) ((hL v).1 hv)
        | add u _ v _ hu hv => rw [map_add]; exact Ideal.add_mem _ hu hv
    have hM' : L ^ M ≤ maximalIdeal A • (⊤ : Submodule A B) := fun b hb => fker b (by
      have := hpow M b hb
      rw [hM] at this
      exact (Submodule.mem_bot Q).1 this)
    have hIn : ∀ j : ℕ, (maximalIdeal A • (⊤ : Submodule A B)) ^ (j + 1) ≤ maximalIdeal A ^ (j + 1) • (⊤ : Submodule A B) := by
      intro j
      induction j with
      | zero => rw [zero_add, pow_one, pow_one]
      | succ j ih =>
        rw [pow_succ]
        refine (Submodule.mul_le.2 fun u hu v hv => ?_)
        have hu' := ih hu
        clear hu
        induction hu' using Submodule.smul_induction_on' with
        | smul c hc u _ =>
          induction hv using Submodule.smul_induction_on' with
          | smul d hd v _ =>
            rw [smul_mul_smul_comm, pow_succ _ (j + 1)]
            exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hc hd) trivial
          | add v _ w _ hv hw => rw [mul_add]; exact add_mem hv hw
        | add u _ w _ hu hw => rw [add_mul]; exact add_mem hu hw
    rcases Nat.eq_zero_or_pos M with rfl | hM0
    · refine ⟨0, fun b hb => ?_⟩
      have h1 : (1 : B) ∈ maximalIdeal A • (⊤ : Submodule A B) := hM' (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)
      have : maximalIdeal A • (⊤ : Submodule A B) = ⊤ := by
        refine eq_top_iff.2 fun w _ => ?_
        rw [← one_mul w]
        generalize (1 : B) = v at h1
        induction h1 using Submodule.smul_induction_on' with
        | smul c hc u _ => rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hc trivial
        | add u _ v _ hu hv => rw [add_mul]; exact add_mem hu hv
      have : ∀ j : ℕ, maximalIdeal A ^ j • (⊤ : Submodule A B) = ⊤ := fun j => by
        induction j with
        | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        | succ j ih => rw [pow_succ, ← smul_eq_mul, Submodule.smul_assoc, this, ih]
      rw [this]; trivial
    · refine ⟨M * (n + 1) - 1, ?_⟩
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity)), pow_mul]
      exact ((pow_le_pow_left' hM' _).trans (hIn n)).trans (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ))

theorem exists_chain [Module.Finite A B] (hp : (p : A) ∈ maximalIdeal A) (x : Γ →* B) (π : ι → B →ₐ[A] C)
    (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) :
    ∃ K : ℕ → Subgroup Γ, K 0 = ⊤ ∧ (∀ k g, x g = 1 → g ∈ K k) ∧ (∀ k, K (k + 1) ≤ K k) ∧
      (∀ k, ∀ g ∈ K k, ∀ h ∈ K k, ⁅g, h⁆ ∈ K (k + 1)) ∧ (∀ k, ∀ g ∈ K k, g ^ p ∈ K (k + 1)) ∧
      ∀ n, ∃ k, ∀ g ∈ K k, x g - 1 ∈ maximalIdeal A ^ n • (⊤ : Submodule A B) := by
  obtain ⟨L, hLL, hxL, hpL, hm⟩ := exists_rad hp x π nil one
  have hle : ∀ k : ℕ, L ^ (k + 2) ≤ L ^ (k + 1) := fun k => by
    rw [pow_succ' L (k + 1)]
    calc L * L ^ (k + 1) = L * L * L ^ k := by rw [pow_succ' L k, mul_assoc]
      _ ≤ L * L ^ k := mul_le_mul' hLL le_rfl
      _ = L ^ (k + 1) := (pow_succ' L k).symm
  have hxmul : ∀ (k : ℕ) g, ∀ b ∈ L ^ (k + 1), x g * b ∈ L ^ (k + 1) ∧ b * x g ∈ L ^ (k + 1) := fun k g b hb => by
    constructor
    · rw [show x g * b = b + (x g - 1) * b by rw [sub_mul, one_mul, add_sub_cancel]]
      exact add_mem hb (hle k (by rw [pow_succ' L (k + 1)]; exact Submodule.mul_mem_mul (hxL g) hb))
    · rw [show b * x g = b + b * (x g - 1) by rw [mul_sub, mul_one, add_sub_cancel]]
      exact add_mem hb (hle k (by rw [pow_succ L (k + 1)]; exact Submodule.mul_mem_mul hb (hxL g)))
  have hinv : ∀ g, x g⁻¹ * x g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let K : ℕ → Subgroup Γ := fun k =>
    { carrier := {g | x g - 1 ∈ L ^ (k + 1)}
      one_mem' := by
        show x 1 - 1 ∈ L ^ (k + 1)
        rw [map_one, sub_self]; exact zero_mem _
      mul_mem' := by
        intro g h hg hh
        show x (g * h) - 1 ∈ L ^ (k + 1)
        rw [map_mul, show x g * x h - 1 = x g * (x h - 1) + (x g - 1) by noncomm_ring]
        exact add_mem (hxmul k g _ hh).1 hg
      inv_mem' := by
        intro g hg
        show x g⁻¹ - 1 ∈ L ^ (k + 1)
        rw [show x g⁻¹ - 1 = -(x g⁻¹ * (x g - 1)) by rw [mul_sub, hinv, mul_one, neg_sub]]
        exact neg_mem (hxmul k g⁻¹ _ hg).1 }
  have hmul : ∀ (k : ℕ) (u v : B), u ∈ L ^ (k + 1) → v ∈ L ^ (k + 1) → u * v ∈ L ^ (k + 2) := by
    intro k u v hu hv
    have h2 : v ∈ L := by
      clear hu u
      induction k with
      | zero => rwa [zero_add, pow_one] at hv
      | succ k ih => exact ih (hle k hv)
    rw [pow_succ L (k + 1)]; exact Submodule.mul_mem_mul hu h2
  refine ⟨K, ?_, fun k g hg => ?_, fun k g hg => hle k hg, fun k g hg h hh => ?_, fun k g hg => ?_, fun n => ?_⟩
  · refine eq_top_iff.2 fun g _ => ?_
    show x g - 1 ∈ L ^ (0 + 1)
    rw [zero_add, pow_one]; exact hxL g
  · show x g - 1 ∈ L ^ (k + 1)
    rw [hg, sub_self]; exact zero_mem _
  · show x ⁅g, h⁆ - 1 ∈ L ^ (k + 1 + 1)
    have e1 : x (h * g) * x (h * g)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e2 : x ⁅g, h⁆ - 1 = ((x g - 1) * (x h - 1) - (x h - 1) * (x g - 1)) * x (h * g)⁻¹ := by
      rw [show (x g - 1) * (x h - 1) - (x h - 1) * (x g - 1) = x g * x h - x h * x g by noncomm_ring,
        sub_mul, ← map_mul x g h, ← map_mul x h g, e1, ← map_mul]
      congr 2
      simp only [commutatorElement_def]; group
    rw [e2]
    exact (hxmul (k + 1) _ _ (sub_mem (hmul k _ _ hg hh) (hmul k _ _ hh hg))).2
  · show x (g ^ p) - 1 ∈ L ^ (k + 1 + 1)
    have : ∀ m : ℕ, x (g ^ m) - 1 - m • (x g - 1) ∈ L ^ (k + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show x (g ^ (m + 1)) - 1 - (m + 1) • (x g - 1) =
          (x (g ^ m) - 1 - m • (x g - 1)) + (x (g ^ m) - 1) * (x g - 1) by
            rw [pow_succ, map_mul, succ_nsmul]; noncomm_ring]
        exact add_mem ih (hmul k _ _ ((K k).pow_mem hg m) hg)
    have h2 : p • (x g - 1) ∈ L ^ (k + 2) := by
      rw [nsmul_eq_mul, pow_succ' L (k + 1)]; exact Submodule.mul_mem_mul hpL hg
    exact sub_add_cancel (x (g ^ p) - 1) (p • (x g - 1)) ▸ add_mem (this p) h2
  · obtain ⟨m, hm⟩ := hm n
    exact ⟨m, fun g hg => hm hg⟩

end ArtinAllFieldsProofs.ProPGroupOfLevel
