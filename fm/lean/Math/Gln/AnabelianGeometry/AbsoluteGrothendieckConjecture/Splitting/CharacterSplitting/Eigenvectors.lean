import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
variable {K G H : Type} [Field K] [Group G] [AddCommGroup H] [Module K H]

theorem sh_parts {ι : Type} [Fintype ι] (c : G → H →ₗ[K] H) (χ : ι → G →* Kˣ) (hχ : Function.Injective χ)
    (S : Submodule K H) (hS : ∀ v, ∀ φ ∈ S, c v φ ∈ S) (φ : ι → H) (hφ : ∀ i v, c v (φ i) = (χ i v : K) • φ i)
    (hs : ∑ i, φ i ∈ S) (i : ι) : φ i ∈ S := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have hinj : Function.Injective fun i => (Units.coeHom K).comp (χ i) := fun a b e =>
    hχ (MonoidHom.ext fun v => Units.ext (DFunLike.congr_fun e v))
  have li := (linearIndependent_monoidHom G K).comp _ hinj
  refine Fintype.linearIndependent_iff.1 li (fun j => l (φ j)) (funext fun v => ?_) i
  have := (Submodule.mem_dualAnnihilator l).1 hl _ (hS v _ hs)
  simp only [map_sum, hφ, map_smul, smul_eq_mul] at this
  simpa [mul_comm] using this

theorem sh_chars [IsAlgClosed K] [CharZero K] {ι : Type} [Fintype ι] (M : Subgroup G) [M.Normal] [M.FiniteIndex]
    (hc : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ M) (χ : ι → G →* Kˣ) (hχ : Function.Injective χ)
    (h1 : ∀ i, ∀ m ∈ M, χ i m = 1) (hall : ∀ θ : G →* Kˣ, (∀ m ∈ M, θ m = 1) → ∃ i, χ i = θ) :
    Fintype.card ι = M.index ∧ ∀ v, v ∉ M → ∑ i, (((χ i v)⁻¹ : Kˣ) : K) = 0 := by
  classical
  letI : CommGroup (G ⧸ M) := { (inferInstance : Group (G ⧸ M)) with
    mul_comm := fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      simpa [mul_assoc] using hc b⁻¹ a⁻¹ }
  have : NeZero ((Monoid.exponent (G ⧸ M) : ℕ) : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let f : ι → (G ⧸ M →* Kˣ) := fun i => QuotientGroup.lift M (χ i) (h1 i)
  have hf : Function.Bijective f := by
    refine ⟨fun a b e => hχ (MonoidHom.ext fun v => DFunLike.congr_fun e (v : G ⧸ M)), fun θ => ?_⟩
    obtain ⟨i, hi⟩ := hall (θ.comp (QuotientGroup.mk' M)) fun m hm => by
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).2 hm, map_one]
    refine ⟨i, MonoidHom.ext fun q => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun hi a
  let e := Equiv.ofBijective f hf
  letI : Fintype (G ⧸ M →* Kˣ) := Fintype.ofEquiv ι e
  refine ⟨?_, fun v hv => ?_⟩
  · rw [← Nat.card_eq_fintype_card, Nat.card_congr e, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    rfl
  · have hq : ((v⁻¹ : G) : G ⧸ M) ≠ 1 := fun e => hv (inv_mem_iff.1 ((QuotientGroup.eq_one_iff _).1 e))
    obtain ⟨θ, hθ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ M) K hq
    let ev : (G ⧸ M →* Kˣ) →* K :=
      { toFun := fun t => (t ((v⁻¹ : G) : G ⧸ M) : K), map_one' := rfl, map_mul' := fun _ _ => rfl }
    have h0 := sum_hom_units_eq_zero ev fun e => hθ (Units.ext (DFunLike.congr_fun e θ))
    rw [← h0, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_inv]; rfl

theorem sh_span [CharZero K] {ι : Type} [Fintype ι] (M : Subgroup G) [M.Normal] [M.FiniteIndex]
    (c : G → H →ₗ[K] H) (hm : ∀ v w φ, c w (c v φ) = c (v * w) φ) (hM : ∀ m ∈ M, ∀ φ, c m φ = φ)
    (χ : ι → G →* Kˣ) (h1 : ∀ i, ∀ m ∈ M, χ i m = 1) (hn : Fintype.card ι = M.index)
    (h0 : ∀ v, v ∉ M → ∑ i, (((χ i v)⁻¹ : Kˣ) : K) = 0) (φ : H) :
    ∃ x : ι → H, (∀ i v, c v (x i) = (χ i v : K) • x i) ∧ ∑ i, x i = φ := by
  classical
  letI : Fintype (G ⧸ M) := Fintype.ofFinite _
  have hN : ((M.index : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  let t : ι → G → H := fun i v => (((χ i v)⁻¹ : Kˣ) : K) • c v φ
  have ht : ∀ (i : ι) (a b : G), (a : G ⧸ M) = b → t i a = t i b := fun i a b e => by
    have hab := QuotientGroup.eq.1 e
    have eb : b = a * (a⁻¹ * b) := by group
    simp only [t]
    rw [eb, ← hm, hM _ hab, map_mul, h1 i _ hab, mul_one]
  refine ⟨fun i => ((M.index : ℕ) : K)⁻¹ • ∑ q : G ⧸ M, t i q.out, fun i w => ?_, ?_⟩
  · rw [map_smul, smul_comm (χ i w : K)]
    congr 1
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (w : G ⧸ M)) _ _ fun q => ?_
    rw [ht i ((Equiv.mulRight (w : G ⧸ M)) q).out (q.out * w) (by simp)]
    simp only [t, map_smul, hm, smul_smul, map_mul, mul_inv_rev, Units.val_mul]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single (1 : G ⧸ M)]
    · rw [Finset.sum_congr rfl fun i _ => ht i _ 1 (by simp)]
      simp only [t, map_one, inv_one, Units.val_one, one_smul, hM 1 M.one_mem, Finset.sum_const, Finset.card_univ, hn]
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hN, one_smul]
    · intro q _ hq
      simp only [t]
      rw [← Finset.sum_smul, h0 _ fun e => hq ((QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq_one_iff _).2 e)), zero_smul]
    · simp

end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
