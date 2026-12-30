import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.Lattices.LatticeTypes.ReductionOfSubspaces
section
open NumberField Matrix
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}

theorem v_nat (n : ℕ) : Valued.v (n : DefiniteUnitaryGroup.Ew E v) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact Valuation.map_add_le _ ih (by simp)

theorem v_int (n : ℤ) : Valued.v (n : DefiniteUnitaryGroup.Ew E v) ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using v_nat (v := v) m
  · rw [Int.cast_neg, Valuation.map_neg]; simpa using v_nat (v := v) m

theorem v_unit {l n : ℕ} (hp : l.Prime) (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E v) = WithZero.exp (-1 : ℤ)) (hn : ¬ l ∣ n) :
    Valued.v (n : DefiniteUnitaryGroup.Ew E v) = 1 := by
  have hc : IsCoprime (n : ℤ) (l : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))
  obtain ⟨a, b, hab⟩ := hc
  refine le_antisymm (v_nat n) (not_lt.1 fun h => ?_)
  have hl1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h1 : Valued.v ((a : DefiniteUnitaryGroup.Ew E v) * n + b * l) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int a)) h
    · rw [map_mul, hl]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int b)) hl1
  have h2 : ((a : DefiniteUnitaryGroup.Ew E v) * n + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → DefiniteUnitaryGroup.Ew E v) hab
  rw [h2, map_one] at h1; exact lt_irrefl _ h1

theorem integralLocalVector_zero : IsIntegralVector₄ (0 : VLf v) := fun i => by simp

theorem integralVector_of_nsmul₂ {l n : ℕ} (hp : l.Prime) (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E v) = WithZero.exp (-1 : ℤ))
    (hn : ¬ l ∣ n) {a : VLf v} (h : IsIntegralVector₄ (n • a)) : IsIntegralVector₄ a := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, v_unit hp hl hn, one_mul] at this

theorem integralVector_mulVec₃ {M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)} (hM : ∀ i j, Valued.v (M i j) ≤ 1) {a : VLf v}
    (ha : IsIntegralVector₄ a) : IsIntegralVector₄ (M *ᵥ a) := fun i => by
  show Valued.v (∑ j, M i j * a j) ≤ 1
  exact Valuation.map_sum_le Valued.v fun j _ => by rw [map_mul]; exact mul_le_one' (hM i j) (ha j)

theorem integralVector_mulVec_iff₂ {M N : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)} (hM : ∀ i j, Valued.v (M i j) ≤ 1)
    (hN : ∀ i j, Valued.v (N i j) ≤ 1) (hNM : N * M = 1) {a : VLf v} : IsIntegralVector₄ (M *ᵥ a) ↔ IsIntegralVector₄ a :=
  ⟨fun h => by have := integralVector_mulVec₃ hN h; rwa [mulVec_mulVec, hNM, one_mulVec] at this, integralVector_mulVec₃ hM⟩

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I} (lw : LocalDataAtPlace₂ D L w v)

theorem mem1 (a : VLf v) : lw.ι₁ a ∈ D.Λ ↔ IsIntegralVector₄ a := by
  have h := lw.mem a 0 0 (Submodule.zero_mem _)
  rw [map_zero, add_zero, add_zero] at h
  rw [h]; exact ⟨fun h => h.1, fun h => ⟨h, integralLocalVector_zero, Submodule.zero_mem _⟩⟩

theorem valuation_entry_le_one_of_stabilizes_lattice₂ (γ : D.G) (M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)) (hγ : ∀ y, γ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h1 : ∀ a, γ • lw.ι₁ a = lw.ι₁ (M *ᵥ a)) : ∀ i j, Valued.v (M i j) ≤ 1 := fun i j => by
  have hc : IsIntegralVector₄ (Pi.single j 1 : VLf v) := fun r => by
    by_cases h : r = j
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp
  have := (mem1 lw _).1 (by rw [← h1]; exact (hγ _).2 ((mem1 lw _).2 hc)) i
  rw [mulVec_single_one] at this; exact this
end LevelSubgroupIntegrality
end ModularityOverCMFields
end
end
section
open NumberField Matrix
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I} (lw : LocalDataAtPlace₂ D L w v)

theorem integralLocalVector_sub {x y : VLf v} (hx : IsIntegralVector₄ x) (hy : IsIntegralVector₄ y) : IsIntegralVector₄ (x - y) :=
  fun i => Valuation.map_sub_le _ (hx i) (hy i)

theorem integralLocalVector_smul {c : DefiniteUnitaryGroup.Ew E v} {x : VLf v} (hc : Valued.v c ≤ 1) (hx : IsIntegralVector₄ x) : IsIntegralVector₄ (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hc (hx i)

theorem lvl_gen (γ : D.G) (M M' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)) (c N : ℕ)
    (h1 : ∀ a, γ • lw.ι₁ a = lw.ι₁ (M *ᵥ a)) (h2 : ∀ a, γ • lw.ι₂ a = lw.ι₂ (M' *ᵥ a))
    (h0 : ∀ z ∈ lw.Vo, γ • z = z) (hM : ∀ i j, Valued.v ((c : DefiniteUnitaryGroup.Ew E v) * M i j) ≤ 1)
    (hM' : ∀ i j, Valued.v ((c : DefiniteUnitaryGroup.Ew E v) * M' i j) ≤ 1) (hN : ¬ L.l ∣ N) {y : D.V} (hy : N • y ∈ D.Λ) :
    c • (γ • y) - c • y ∈ D.Λ := by
  obtain ⟨α, β, z, hz, rfl⟩ := lw.dec y
  have hl := lw.deg.2
  have hy' : lw.ι₁ (N • α) + lw.ι₂ (N • β) + N • z ∈ D.Λ := by
    simpa only [map_nsmul, smul_add] using hy
  obtain ⟨hα, hβ, -⟩ := (lw.mem _ _ _ (lw.Vo.toAddSubmonoid.nsmul_mem hz N)).1 hy'
  have hα' := integralVector_of_nsmul₂ L.prime hl hN hα
  have hβ' := integralVector_of_nsmul₂ L.prime hl hN hβ
  have key : ∀ (P : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)), (∀ i j, Valued.v ((c : DefiniteUnitaryGroup.Ew E v) * P i j) ≤ 1) →
      ∀ x : VLf v, IsIntegralVector₄ x → IsIntegralVector₄ (c • (P *ᵥ x) - c • x) := fun P hP x hx => by
    rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E v), ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E v), ← smul_mulVec]
    exact integralLocalVector_sub (integralVector_mulVec₃ (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hP i j) hx)
      (integralLocalVector_smul (v_nat c) hx)
  have e : c • (γ • (lw.ι₁ α + lw.ι₂ β + z)) - c • (lw.ι₁ α + lw.ι₂ β + z) =
      lw.ι₁ (c • (M *ᵥ α) - c • α) + lw.ι₂ (c • (M' *ᵥ β) - c • β) + 0 := by
    rw [smul_add γ, smul_add γ, h1, h2, h0 z hz]; simp only [map_sub, map_nsmul, smul_add]; abel
  rw [e]
  exact (lw.mem _ _ 0 (Submodule.zero_mem _)).2 ⟨key M hM α hα', key M' hM' β hβ', Submodule.zero_mem _⟩

theorem nsmul_inv' (n : ℕ) (hn : n ≠ 0) (y : D.V) : n • ((n : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

theorem inc_mem_level_iff (i : Lev D) (hn : ¬ L.l ∣ i.n) (hm : ¬ L.l ∣ i.m) (a : LocalGL4 v) : lw.inc a ∈ i.K ↔ a ∈ KLf v := by
  rw [UnitarySimilitudeShimura.CC.mem_integralGL_iff]
  constructor
  · intro h
    have h' : lw.inc a⁻¹ ∈ i.K := by rw [map_inv]; exact i.K.inv_mem h
    exact ⟨valuation_entry_le_one_of_stabilizes_lattice₂ lw _ _ h.1 (lw.inc₁ a), valuation_entry_le_one_of_stabilizes_lattice₂ lw _ _ h'.1 (lw.inc₁ a⁻¹)⟩
  · rintro ⟨h1, h2⟩
    have g1 : ∀ i j, Valued.v (((1 : ℕ) : DefiniteUnitaryGroup.Ew E v) * a.val i j) ≤ 1 := fun i j => by
      rw [Nat.cast_one, one_mul]; exact h1 i j
    have g2 : ∀ i j, Valued.v (((1 : ℕ) : DefiniteUnitaryGroup.Ew E v) * ((a⁻¹).val)ᵀ i j) ≤ 1 := fun i j => by
      rw [Nat.cast_one, one_mul]; exact h2 j i
    refine ⟨fun y => ?_, fun j => ?_, fun r => ?_⟩
    · obtain ⟨α, β, z, hz, rfl⟩ := lw.dec y
      rw [smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ a z hz, lw.mem _ _ _ hz, lw.mem _ _ _ hz,
        integralVector_mulVec_iff₂ h1 h2 (Units.inv_mul a),
        integralVector_mulVec_iff₂ (M := ((a⁻¹).val)ᵀ) (N := a.valᵀ) (fun i j => h2 j i) (fun i j => h1 j i)
          (by rw [← transpose_mul, Units.inv_mul, transpose_one])]
    · have := lvl_gen lw (lw.inc a) _ _ 1 i.n (lw.inc₁ a) (lw.inc₂ a) (lw.inc₀ a) g1 g2 hn
        (y := (i.n : ℚ)⁻¹ • D.e j) (by rw [nsmul_inv' _ (by have := i.hn; omega)]; exact D.e_mem j)
      simpa only [one_smul] using this
    · have := lvl_gen lw (lw.inc a) _ _ 1 i.m (lw.inc₁ a) (lw.inc₂ a) (lw.inc₀ a) g1 g2 hm (i.hx r)
      simpa only [one_smul] using this

theorem exists_local_component_commute (i : Lev D) (a : D.G) (ha : a ∈ i.K) :
    ∃ b ∈ KLf v, ∀ δ, Commute (a * (lw.inc b)⁻¹) (lw.inc δ) := by
  have ha' : a⁻¹ ∈ i.K := i.K.inv_mem ha
  refine ⟨lw.cw a, UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨valuation_entry_le_one_of_stabilizes_lattice₂ lw a _ ha.1 (lw.cw₁ a), by
    rw [← map_inv]; exact valuation_entry_le_one_of_stabilizes_lattice₂ lw a⁻¹ _ ha'.1 (lw.cw₁ a⁻¹)⟩, fun δ => ?_⟩
  obtain ⟨ν, hν⟩ := lw.cw₂ a
  have x1 : ∀ c, (a * (lw.inc (lw.cw a))⁻¹) • lw.ι₁ c = lw.ι₁ c := fun c => by
    rw [mul_smul, ← map_inv, lw.inc₁, lw.cw₁, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have x2 : ∀ c, (a * (lw.inc (lw.cw a))⁻¹) • lw.ι₂ c = lw.ι₂ (ν • c) := fun c => by
    rw [mul_smul, ← map_inv, lw.inc₂, inv_inv, hν]
    try simp only [smul_mulVec]
    rw [mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one, one_mulVec]
  have x0 : ∀ z ∈ lw.Vo, (a * (lw.inc (lw.cw a))⁻¹) • z = a • z := fun z hz => by
    rw [mul_smul, ← map_inv, lw.inc₀ _ z hz]
  have e : ∀ y : D.V, ((a * (lw.inc (lw.cw a))⁻¹) * lw.inc δ) • y = (lw.inc δ * (a * (lw.inc (lw.cw a))⁻¹)) • y := by
    intro y
    obtain ⟨α, β, z, hz, rfl⟩ := lw.dec y
    have l1 : ((a * (lw.inc (lw.cw a))⁻¹) * lw.inc δ) • (lw.ι₁ α + lw.ι₂ β + z) =
        lw.ι₁ (δ.val *ᵥ α) + lw.ι₂ (ν • ((δ⁻¹.val)ᵀ *ᵥ β)) + a • z := by
      rw [mul_smul, smul_add (lw.inc δ), smul_add (lw.inc δ), lw.inc₁, lw.inc₂, lw.inc₀ δ z hz,
        smul_add, smul_add, x1, x2, x0 z hz]
    have r1 : (lw.inc δ * (a * (lw.inc (lw.cw a))⁻¹)) • (lw.ι₁ α + lw.ι₂ β + z) =
        lw.ι₁ (δ.val *ᵥ α) + lw.ι₂ (ν • ((δ⁻¹.val)ᵀ *ᵥ β)) + a • z := by
      rw [mul_smul, smul_add (a * (lw.inc (lw.cw a))⁻¹), smul_add (a * (lw.inc (lw.cw a))⁻¹), x1, x2, x0 z hz,
        smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ δ _ (lw.cw₀ a z hz), mulVec_smul]
    rw [l1, r1]
  have := D.G_faith ((a * (lw.inc (lw.cw a))⁻¹ * lw.inc δ) * (lw.inc δ * (a * (lw.inc (lw.cw a))⁻¹))⁻¹)
    fun y => by rw [mul_smul, e, smul_inv_smul, sub_self]; exact Submodule.zero_mem _
  exact mul_inv_eq_one.1 this
end LevelSubgroupIntegrality
end ModularityOverCMFields
end
end
