import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.RootsOfUnityAction
set_option autoImplicit false
set_option maxHeartbeats 800000
open IntermediateField
noncomputable section
namespace ArtinGaloisProofs.ArtinOpenKernel
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LF}

theorem exists_gen {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (x : LF) : ∃ φ : x.Kb ≃ₐ[x.K] x.Kb,
    ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → φ ζ = ζ ^ x.q := by
  by_contra hno
  push Not at hno
  have hW : ∀ w : x.W, w = 1 := fun w => by
    have h : (w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ (⊥ : Subgroup _) := by
      refine (Subgroup.closure_le _).2 ?_ w.2
      rintro ⟨φ, d⟩ ⟨-, h⟩
      obtain ⟨ζ, m, hm, hz, hne⟩ := hno φ
      exact absurd (h ζ m hm hz) hne
    exact Subtype.ext (Subgroup.mem_bot.1 h)
  obtain ⟨w, hw⟩ := (ha x).1 (-1)
  rw [hW w, map_one] at hw
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have h2 : (1 : x.K) = -1 := by simpa using congrArg Units.val hw
  norm_num at h2

def mu (x : LF) : Set x.Kb := {ζ | ∃ m : ℕ, 0 < m ∧ ζ ^ x.q ^ m = ζ}

theorem pow_root {ζ : x.Kb} {m : ℕ} (h : ζ ^ x.q ^ m = ζ) (t : ℕ) : ζ ^ x.q ^ (m * t) = ζ := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem mu_level {z : x.Kb} (hz : z ∈ adjoin x.K (mu x)) : ∃ m : ℕ, 0 < m ∧
    ∀ σ τ : x.Kb ≃ₐ[x.K] x.Kb, (∀ ζ, ζ ^ x.q ^ m = ζ → σ ζ = τ ζ) → σ z = τ z := by
  induction hz using adjoin_induction with
  | mem z hz =>
    obtain ⟨m, hm, h⟩ := hz
    exact ⟨m, hm, fun σ τ hh => hh z h⟩
  | algebraMap c => exact ⟨1, one_pos, fun σ τ _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm, h⟩ := ha
    obtain ⟨l, hl, k⟩ := hb
    refine ⟨m * l, Nat.mul_pos hm hl, fun σ τ hh => ?_⟩
    rw [map_add, map_add, h σ τ fun ζ e => hh ζ (pow_root e l),
      k σ τ fun ζ e => hh ζ (by rw [mul_comm]; exact pow_root e m)]
  | inv a _ ha =>
    obtain ⟨m, hm, h⟩ := ha
    exact ⟨m, hm, fun σ τ hh => by rw [map_inv₀, map_inv₀, h σ τ hh]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm, h⟩ := ha
    obtain ⟨l, hl, k⟩ := hb
    refine ⟨m * l, Nat.mul_pos hm hl, fun σ τ hh => ?_⟩
    rw [map_mul, map_mul, h σ τ fun ζ e => hh ζ (pow_root e l),
      k σ τ fun ζ e => hh ζ (by rw [mul_comm]; exact pow_root e m)]

theorem fix_frob {φ : x.Kb ≃ₐ[x.K] x.Kb} (hφ : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → φ ζ = ζ ^ x.q)
    {z : x.Kb} (hz : z ∈ adjoin x.K (mu x)) (hf : φ z = z) (σ : x.Kb ≃ₐ[x.K] x.Kb) : σ z = z := by
  obtain ⟨m, hm, h⟩ := mu_level hz
  have hN : 0 < x.q ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' (two_le_q x))
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have : CharZero x.Kb := charZero_of_injective_algebraMap (algebraMap x.K x.Kb).injective
  have : NeZero ((x.q ^ m - 1 : ℕ) : x.Kb) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ m - 1)
  have hz₀ : ζ₀ ^ x.q ^ m = ζ₀ := by
    rw [← Nat.sub_add_cancel (Nat.one_le_pow m x.q (by have := two_le_q x; omega)), pow_succ, hζ₀.pow_eq_one, one_mul]
  obtain ⟨n, hn⟩ := cyc σ ζ₀ m hm hz₀
  have hp : ∀ n : ℕ, (φ ^ n) ζ₀ = ζ₀ ^ x.q ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hφ ζ₀ m hm hz₀, ← pow_mul, ← pow_succ']
  have hfix : ∀ n : ℕ, (φ ^ n) z = z := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hf]
  refine (h σ (φ ^ n) fun ζ hζ => ?_).trans (hfix n)
  by_cases h0 : ζ = 0
  · simp [h0]
  · have h1 : ζ ^ (x.q ^ m - 1) = 1 := mul_right_cancel₀ h0 (by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow m x.q (by have := two_le_q x; omega)), hζ])
    have : NeZero (x.q ^ m - 1) := ⟨hN.ne'⟩
    obtain ⟨l, -, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one h1
    rw [map_pow, map_pow, hn, hp]

def weilRestrictNormal (M : IntermediateField x.K x.Kb) [Normal x.K M] : x.W →* (M ≃ₐ[x.K] M) :=
  (AlgEquiv.restrictNormalHom M).comp ((MonoidHom.fst _ _).comp x.W.subtype)

theorem coe_weilRestrictNormal (M : IntermediateField x.K x.Kb) [Normal x.K M] (w : x.W) (z : M) :
    ((weilRestrictNormal M w z : M) : x.Kb) = w.1.1 z :=
  AlgEquiv.restrictNormal_commutes w.1.1 M z

theorem weilRestrictNormal_surjective {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (M : IntermediateField x.K x.Kb) [FiniteDimensional x.K M]
    [IsGalois x.K M] : Function.Surjective (weilRestrictNormal M) := by
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have : IsGalois x.K x.Kb := IsAlgClosure.isGalois x.K x.Kb
  obtain ⟨φ, hφ⟩ := exists_gen ha x
  have hg : ∀ g : x.Kb ≃ₐ[x.K] x.Kb, (∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → g ζ = ζ ^ x.q) →
      ((g, Multiplicative.ofAdd (1 : ℤ)) : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ x.W :=
    fun g h => Subgroup.subset_closure ⟨rfl, h⟩
  rw [← MonoidHom.range_eq_top, ← IntermediateField.fixingSubgroup_fixedField (weilRestrictNormal M).range,
    show IntermediateField.fixedField (weilRestrictNormal M).range = ⊥ from ?_, IntermediateField.fixingSubgroup_bot]
  refine eq_bot_iff.2 fun z hz => ?_
  rw [IntermediateField.mem_fixedField_iff] at hz
  have hw : ∀ w : x.W, w.1.1 (z : x.Kb) = z := fun w => by
    rw [← coe_weilRestrictNormal, hz _ ⟨w, rfl⟩]
  have hφz : φ (z : x.Kb) = z := hw ⟨_, hg φ hφ⟩
  have hC : (z : x.Kb) ∈ adjoin x.K (mu x) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin x.K (mu x)), IntermediateField.mem_fixedField_iff]
    intro i hi
    have h := hw ⟨_, hg (i * φ) fun ζ m hm hζ => by
      rw [AlgEquiv.mul_apply, hφ ζ m hm hζ, map_pow,
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hi ζ (subset_adjoin _ _ ⟨m, hm, hζ⟩)]⟩
    rwa [AlgEquiv.mul_apply, hφz] at h
  refine (IsGalois.mem_bot_iff_fixed z).2 fun g => Subtype.ext ?_
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective x.Kb g
  exact (AlgEquiv.restrictNormal_commutes σ M z).trans (fix_frob hφ hC hφz σ)

end ArtinGaloisProofs.ArtinOpenKernel
end
