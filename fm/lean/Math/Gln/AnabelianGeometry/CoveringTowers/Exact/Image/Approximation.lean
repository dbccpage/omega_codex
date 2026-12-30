import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Submodule

namespace Approximation

variable {R A Γ : Type} [CommRing R] [Ring A] [Algebra R A] [Group Γ] {I J : Ideal R} {P V : Submodule R A}
  {i k : ℕ} {x y : A}

theorem isFullyInvariant_sup (hP : P.IsFullyInvariant) (hV : V.IsFullyInvariant) : (P ⊔ V).IsFullyInvariant :=
  fun f => sup_le (fun _ h => mem_sup_left (hP f h)) fun _ h => mem_sup_right (hV f h)

theorem isFullyInvariant_smul (hP : P.IsFullyInvariant) : (I • P).IsFullyInvariant :=
  fun f => smul_le.2 fun a ha x hx => by simpa using smul_mem_smul ha (show f x ∈ P from hP f hx)

theorem isFullyInvariant_top : (⊤ : Submodule R A).IsFullyInvariant := fun _ _ _ => trivial

theorem mul_mem_left (hV : V.IsFullyInvariant) (x : A) (h : y ∈ V) : x * y ∈ V := hV (.mulLeft R x) h

def congruence (μ : Γ →* A) (hV : V.IsFullyInvariant) : Subgroup Γ where
  carrier := {γ | μ γ - 1 ∈ V}
  one_mem' := by simp
  mul_mem' {γ δ} h h' := by simpa [mul_sub] using V.add_mem (mul_mem_left hV (μ γ) h') h
  inv_mem' {γ} h := by simpa [mul_sub, ← map_mul] using V.neg_mem (mul_mem_left hV (μ γ⁻¹) h)

variable (I J P) in
def filtration (i : ℕ) : Submodule R A := I • ⊤ ⊔ J ^ i • P

theorem isFullyInvariant_filtration (hP : P.IsFullyInvariant) : (filtration I J P i).IsFullyInvariant :=
  isFullyInvariant_sup (isFullyInvariant_smul isFullyInvariant_top) (isFullyInvariant_smul hP)

theorem filtration_antitone : Antitone (filtration I J P) :=
  fun _ _ h => sup_le_sup_left (smul_mono_left (Ideal.pow_le_pow_right h)) _

theorem filtration_add : filtration I J P (i + k) = I • ⊤ ⊔ J ^ k • filtration I J P i := by
  have : J ^ k • I • (⊤ : Submodule R A) ≤ I • ⊤ := smul_le_right
  rw [filtration, filtration, Submodule.smul_sup, ← sup_assoc, sup_eq_left.2 this, add_comm, pow_add,
    Submodule.mul_smul]

theorem filtration_succ : filtration I J P (i + 1) = I • ⊤ ⊔ J • filtration I J P i := by
  rw [filtration_add, pow_one]

theorem mul_mem_filtration (hP : P.IsFullyInvariant) (hx : x ∈ filtration I J (⊤ : Submodule R A) k)
    (hy : y ∈ filtration I J P i) : x * y ∈ filtration I J P (i + k) := by
  rw [filtration_add]
  suffices H : filtration I J ⊤ k ≤ (I • ⊤ ⊔ J ^ k • filtration I J P i).comap (.mulRight R y) from H hx
  refine sup_le (smul_le.2 fun a ha z _ => ?_) (smul_le.2 fun a ha z _ => ?_) <;> rw [mem_comap, map_smul]
  · exact mem_sup_left (smul_mem_smul ha trivial)
  · exact mem_sup_right (smul_mem_smul ha (mul_mem_left (isFullyInvariant_filtration hP) z hy))

variable (I J) in
structure Hypotheses (μ : Γ →* A) (U : Submonoid A) (π : A →+ A) : Prop where
  le_jacobson : J ≤ Ideal.jacobson ⊥
  mem : ∀ γ, μ γ ∈ U
  map_mem : ∀ x ∈ I • (⊤ : Submodule R A), π x ∈ I • (⊤ : Submodule R A)
  le_span : J ≤ Ideal.span {a | a ∈ J ∧ ∀ y, π (a • π y) = a • π y}
  tangent : ∀ u ∈ U, u - 1 ∈ filtration I J (⊤ : Submodule R A) 1 → ∀ V : Submodule R A,
    V.IsFullyInvariant → (u - 1) * (u - 1) ∈ V → u - 1 - π (u - 1) ∈ V
  stable : ∀ (T : AddSubgroup A) (n : ℕ), (∀ γ, ∀ x ∈ T, μ γ * x * μ γ⁻¹ ∈ T) →
    (∀ x ∈ filtration I J (⊤ : Submodule R A) n, x ∈ T) →
    ∀ y, π y ∈ T → ∀ (φ : Module.End R A), ∀ a ∈ J, π (a • φ (π y)) ∈ T

variable (I J P) in
structure IsSmall : Prop where
  isFullyInvariant : P.IsFullyInvariant
  le : P ≤ filtration I J ⊤ 2
  exists_le : ∃ n : ℕ, J ^ n • ⊤ ≤ P

variable {μ : Γ →* A} {U : Submonoid A} {π : A →+ A} (h : Hypotheses I J μ U π) (hP : IsSmall I J P)

variable (I μ π) in
def IsAttained (W : Submodule R A) : Prop :=
  ∀ V : Submodule R A, V.IsFullyInvariant → I • ⊤ ≤ V → (∀ γ, μ γ - 1 ∈ W → π (μ γ - 1) ∈ V) → W ≤ V

section
include hP

theorem IsSmall.filtration_le : filtration I J P i ≤ filtration I J ⊤ 2 :=
  sup_le le_sup_left (smul_le_right.trans hP.le)

theorem IsSmall.exists_filtration_le (i : ℕ) : ∃ n, filtration I J ⊤ n ≤ filtration I J P i :=
  let ⟨n, hn⟩ := hP.exists_le
  ⟨i + n, sup_le_sup_left (by rw [pow_add, Submodule.mul_smul]; exact smul_mono le_rfl hn) _⟩

theorem IsSmall.mul_mem (hx : x ∈ filtration I J P i) (hy : y ∈ filtration I J P i) :
    x * y ∈ filtration I J P (i + 2) :=
  mul_mem_filtration hP.isFullyInvariant (hP.filtration_le hx) hy

def IsSmall.leadingTerms (μ : Γ →* A) (i : ℕ) : AddSubgroup A where
  carrier := {x | ∃ γ ∈ congruence μ (V := filtration I J P i) (isFullyInvariant_filtration hP.1),
    μ γ - 1 - x ∈ filtration I J P (i + 2)}
  zero_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := fun ⟨γ, hγ, hx⟩ ⟨δ, hδ, hy⟩ => ⟨γ * δ, Subgroup.mul_mem _ hγ hδ, by
    convert add_mem (add_mem hx hy) (hP.mul_mem hγ hδ) using 1
    rw [map_mul]
    noncomm_ring⟩
  neg_mem' := fun ⟨γ, hγ, hx⟩ => ⟨γ⁻¹, inv_mem hγ, by
    convert neg_mem (add_mem hx (hP.mul_mem (x := μ γ⁻¹ - 1) (Subgroup.inv_mem _ hγ) hγ)) using 1
    rw [sub_mul, mul_sub, ← map_mul, inv_mul_cancel, map_one]
    noncomm_ring⟩

include h

theorem sub_mem_filtration {u : A} (hu : u ∈ U) (hi : u - 1 ∈ filtration I J P i) :
    u - 1 - π (u - 1) ∈ filtration I J P (i + 2) :=
  h.tangent u hu (filtration_antitone one_le_two (hP.filtration_le hi)) _ (isFullyInvariant_filtration hP.1)
    (hP.mul_mem hi hi)

theorem IsAttained.mem_leadingTerms (hi : IsAttained I μ π (filtration I J P i))
    (hx : x ∈ filtration I J P (i + 1)) : π x ∈ hP.leadingTerms μ i := by
  have hT {x} (hx : x ∈ filtration I J P (i + 2)) : x ∈ hP.leadingTerms μ i := ⟨1, one_mem _, by simpa⟩
  have hI {x} (hx : x ∈ I • (⊤ : Submodule R A)) := hT (mem_sup_left (h.map_mem x hx))
  let V : Submodule R A :=
    { carrier := {x | ∀ φ : Module.End R A, ∀ a ∈ J, π (a • φ x) ∈ hP.leadingTerms μ i}
      zero_mem' _ _ _ := by simp
      add_mem' hx hy φ a ha := by simpa using add_mem (hx φ a ha) (hy φ a ha)
      smul_mem' c x hx φ := by simpa using hx (c • φ) }
  have hV : filtration I J P i ≤ V := by
    obtain ⟨n, hn⟩ := hP.exists_filtration_le (i + 2)
    refine hi V (fun f x hx φ => hx (φ * f))
      (fun x hx φ a _ => hI (isFullyInvariant_smul isFullyInvariant_top (a • φ) hx)) fun γ hγ =>
      h.stable _ n ?_ (fun x hx => hT (hn hx)) _ ⟨γ, hγ, sub_mem_filtration h hP (h.mem γ) hγ⟩
    rintro δ x ⟨γ, hγ, hx⟩
    refine ⟨δ * γ * δ⁻¹, show μ _ - 1 ∈ filtration I J P i from ?_, ?_⟩
    · simpa [mul_sub, sub_mul, ← map_mul] using isFullyInvariant_filtration hP.1 (.mulLeftRight R (μ δ, μ δ⁻¹)) hγ
    · simpa [mul_sub, sub_mul, ← map_mul] using isFullyInvariant_filtration hP.1 (.mulLeftRight R (μ δ, μ δ⁻¹)) hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 (filtration_succ.le hx)
  rw [map_add]
  exact add_mem (hI hy) (smul_induction_on hz (fun a ha x hx => hV hx 1 a ha) fun _ _ hx hy => by
    simpa using add_mem hx hy)

variable [IsNoetherianRing R] [Module.Finite R A]

theorem isAttained_of_succ_le (H : ∀ V : Submodule R A, V.IsFullyInvariant → filtration I J P (i + 1) ≤ V →
    (∀ γ, μ γ - 1 ∈ filtration I J P i → μ γ - 1 ∈ V) → filtration I J P i ≤ V) :
    IsAttained I μ π (filtration I J P i) := fun V hV hI hγ => by
  refine le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) h.le_jacobson ?_
  rw [← sup_eq_left.2 hI, sup_assoc, ← filtration_succ]
  exact H _ (isFullyInvariant_sup hV (isFullyInvariant_filtration hP.1)) le_sup_right fun γ hi =>
    mem_sup.2 ⟨_, hγ γ hi, _, filtration_antitone (Nat.le_succ _) (sub_mem_filtration h hP (h.mem γ) hi),
      add_sub_cancel _ _⟩

theorem IsAttained.succ (hi : IsAttained I μ π (filtration I J P i)) :
    IsAttained I μ π (filtration I J P (i + 1)) := isAttained_of_succ_le h hP fun V hV hle H => by
  have hI : I • ⊤ ≤ V := le_sup_left.trans hle
  refine filtration_succ.trans_le (sup_le hI (smul_le.2 fun a ha x hx => ?_))
  refine (Ideal.span_le (I := V.comap (.toSpanSingleton R A x))).2 ?_ (h.le_span ha)
  rintro a ⟨ha, hπ⟩
  refine hi (V.comap (LinearMap.lsmul R A a)) (fun f x hx => by simpa using hV f hx)
    (fun x hx => V.smul_mem a (hI hx)) (fun γ hγ => ?_) hx
  have h₁ : a • π (μ γ - 1) ∈ filtration I J P (i + 1) := filtration_succ.ge <| mem_sup_right <|
    smul_mem_smul ha <| (sub_mem_iff_right _ hγ).1 <|
      filtration_antitone (by omega) (sub_mem_filtration h hP (h.mem γ) hγ)
  obtain ⟨δ, -, hδ⟩ := hi.mem_leadingTerms h hP h₁
  rw [hπ] at hδ
  exact (V.sub_mem_iff_right (H δ ((sub_mem_iff_left _ h₁).1 (filtration_antitone (by omega) hδ)))).1 (hle hδ)

theorem IsAttained.exists_sub_mem (h₀ : IsAttained I μ π (filtration I J P 0)) {u : A} (hu : u ∈ U)
    (h₁ : u - 1 ∈ filtration I J P 1) (i : ℕ) : ∃ γ, u - μ γ ∈ filtration I J P (i + 1) := by
  induction i with
  | zero => exact ⟨1, by simpa⟩
  | succ i ih =>
    have hi : IsAttained I μ π (filtration I J P i) := Nat.rec h₀ (fun _ hi => hi.succ h hP) i
    obtain ⟨γ, hγ⟩ := ih
    replace hγ : μ γ⁻¹ * u - 1 ∈ filtration I J P (i + 1) := by
      simpa [mul_sub, ← map_mul] using mul_mem_left (isFullyInvariant_filtration hP.1) (μ γ⁻¹) hγ
    obtain ⟨δ, -, hδ⟩ := hi.mem_leadingTerms h hP hγ
    have := sub_mem (filtration_antitone (Nat.le_succ _) (sub_mem_filtration h hP (mul_mem (h.mem _) hu) hγ)) hδ
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
    exact ⟨γ * δ, by
      simpa [mul_sub, ← mul_assoc, ← map_mul] using mul_mem_left (isFullyInvariant_filtration hP.1) (μ γ) this⟩

end

include h in
theorem Hypotheses.exists_sub_mem [IsNoetherianRing R] [Module.Finite R A] [TopologicalSpace Γ] [CompactSpace Γ]
    (hc : ∀ (u : A) (V : Submodule R A), IsClosed {γ | u - μ γ ∈ V})
    (ho : ∀ V : Submodule R A, V.IsFullyInvariant → I • ⊤ ≤ V →
      (∀ γ, μ γ - 1 ∈ filtration I J (⊤ : Submodule R A) 2 → μ γ - 1 ∈ V) → ∃ n : ℕ, J ^ n • ⊤ ≤ V) :
    ∃ n : ℕ, ∀ u ∈ U, u - 1 ∈ J ^ n • (⊤ : Submodule R A) → ∃ γ, u - μ γ ∈ I • (⊤ : Submodule R A) := by
  let P := sInf {V : Submodule R A | V.IsFullyInvariant ∧ I • ⊤ ≤ V ∧
    ∀ γ, μ γ - 1 ∈ filtration I J (⊤ : Submodule R A) 2 → μ γ - 1 ∈ V}
  have h₁ : P.IsFullyInvariant := fun f x hx => mem_sInf.2 fun V hV => hV.1 f (mem_sInf.1 hx V hV)
  have h₂ : I • ⊤ ≤ P := le_sInf fun V hV => hV.2.1
  have h₃ (γ) (hγ : μ γ - 1 ∈ filtration I J (⊤ : Submodule R A) 2) : μ γ - 1 ∈ P :=
    mem_sInf.2 fun V hV => hV.2.2 γ hγ
  have hP : IsSmall I J P :=
    ⟨h₁, sInf_le ⟨isFullyInvariant_filtration isFullyInvariant_top, le_sup_left, fun _ => id⟩, ho P h₁ h₂ h₃⟩
  have h₀ : IsAttained I μ π (filtration I J P 0) := isAttained_of_succ_le h hP fun V hV hle => by
    rw [show filtration I J P 0 = P by simpa [filtration]]
    exact fun H => sInf_le ⟨hV, le_sup_left.trans hle, fun γ hγ => H γ (h₃ γ hγ)⟩
  obtain ⟨n, hn⟩ := hP.exists_filtration_le 1
  refine ⟨n, fun u hu hun => ?_⟩
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => {γ | u - μ γ ∈ filtration I J P (i + 1)}) (fun i _ hγ => filtration_antitone (Nat.le_succ _) hγ)
    (h₀.exists_sub_mem h hP hu (hn (mem_sup_right hun))) (hc _ _).isCompact fun _ => hc _ _
  refine ⟨γ, (Quotient.mk_eq_zero _).1 <|
    (J.iInf_pow_smul_eq_bot_of_le_jacobson h.le_jacobson).le <| (mem_iInf _).2 fun i => ?_⟩
  have : filtration I J P i ≤ comap (I • ⊤ : Submodule R A).mkQ (J ^ i • ⊤) :=
    sup_le (le_comap_mkQ _ _) ((smul_mono le_rfl le_top).trans (smul_top_le_comap_smul_top (J ^ i) _))
  exact this (filtration_antitone (Nat.le_succ _) (Set.mem_iInter.1 hγ i))

end Approximation

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
