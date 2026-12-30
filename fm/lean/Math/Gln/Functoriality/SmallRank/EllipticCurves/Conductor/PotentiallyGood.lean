import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.PotentiallyGood
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.RootsOfUnityModPrime

theorem root_one {P : Ideal Zb} {ω : Zb} {m : ℕ} (hω : ω ^ m = 1) (h : ω - 1 ∈ P) (hm : (m : Zb) ∉ P) :
    ω = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range m, ω ^ i = 0 := by
    have e := mul_geom_sum ω m
    rw [hω, sub_self] at e
    exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hne)
  apply hm
  have h1 : Ideal.Quotient.mk P ω = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have := congrArg (Ideal.Quotient.mk P) hs
  simpa [map_sum, map_pow, h1] using this

theorem root_eq {P : Ideal Zb} {α β : Zb} {m : ℕ} (hα : α ^ m = 1) (hβ : β ^ m = 1) (h : α - β ∈ P)
    (hm : (m : Zb) ∉ P) : α = β := by
  have m0 : m ≠ 0 := fun e => hm (by rw [e, Nat.cast_zero]; exact P.zero_mem)
  have u : β * β ^ (m - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 m0), hβ]
  have w := root_one (P := P) (ω := α * β ^ (m - 1)) (m := m)
    (by rw [mul_pow, hα, one_mul, ← pow_mul, mul_comm, pow_mul, hβ, one_pow])
    (by
      have : α * β ^ (m - 1) - 1 = (α - β) * β ^ (m - 1) := by rw [sub_mul, u]
      rw [this]; exact P.mul_mem_right _ h) hm
  calc α = α * (β * β ^ (m - 1)) := by rw [u, mul_one]
    _ = (α * β ^ (m - 1)) * β := by ring
    _ = β := by rw [w, one_mul]

theorem q_mem (x : Pt) : ((x.q : ℕ) : Zb) ∈ x.P := by
  have e := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.2
  have h : ((Ideal.absNorm x.v.asIdeal : ℕ) : NumberField.RingOfIntegers x.k) ∈ x.v.asIdeal := Ideal.absNorm_mem _
  rw [← e, ← x.ov] at h
  simpa using h

theorem pow_qc {t : Qb} {q : ℕ} (h : t ^ (q + 1) = 1) (c : ℕ) : t ^ (q ^ c) = if Even c then t else t⁻¹ := by
  have t0 : t ≠ 0 := fun e => by rw [e, zero_pow (Nat.succ_ne_zero q)] at h; exact zero_ne_one h
  have tq : t ^ q = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h])
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, pow_mul, ih]
    by_cases hc : Even c
    · rw [if_pos hc, if_neg (Nat.not_even_iff_odd.2 hc.add_one), tq]
    · rw [if_neg hc, if_pos (Nat.not_even_iff_odd.1 hc).add_one, inv_pow, tq, inv_inv]


theorem fix_adj {g : G} {ζ : Qb} (h : g ζ = ζ) : g ∈ Gal (IntermediateField.adjoin ℚ {ζ}) := by
  have hs : g ∈ MulAction.stabilizer G ζ := h
  have hz : Subgroup.zpowers g ≤ MulAction.stabilizer G ζ := (Subgroup.zpowers_le).2 hs
  have hle : IntermediateField.adjoin ℚ {ζ} ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 fun ⟨f, hf⟩ => hz hf)
  exact mem_Gal.2 fun y hy => (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) g (Subgroup.mem_zpowers g)

theorem quad_pt (x : Pt) : ∃ y : Pt, x.IsLocalExtension y ∧ y.q = x.q ^ 2 ∧ y.W ≤ x.W ∧
    (∀ g ∈ x.W, g ∈ y.W ↔ Even (deg x.k x.P g)) ∧ ∀ g ∈ y.W, deg x.k x.P g = 2 * deg y.k y.P g := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  set q := x.q with hq
  have q1 : 1 < q := (W.phi x).2.2.1
  haveI : NeZero ((q + 1 : ℕ) : Qb) := ⟨by exact_mod_cast Nat.succ_ne_zero q⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (q + 1)
  have hζm : ζ ^ (q + 1) = 1 := hζ.pow_eq_one
  have hζ2 : ζ⁻¹ ≠ ζ := fun e => by
    have : ζ ^ 2 = 1 := by
      have z0 : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero q)
      rw [pow_two]; nth_rw 1 [← e]; exact inv_mul_cancel₀ z0
    exact hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) this
  have hint : IsIntegral ℤ ζ := ⟨Polynomial.X ^ (q + 1) - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero q),
    by simp [hζm]⟩
  let ζZ : Zb := ⟨ζ, hint⟩
  have hζZ : ζZ ^ (q + 1) = 1 := FaithfulSMul.algebraMap_injective Zb Qb (by rw [map_pow, map_one]; exact hζm)
  have hm : ((q + 1 : ℕ) : Zb) ∉ x.P := fun h => x.max.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have := x.P.sub_mem h (q_mem x); push_cast at this; simpa [hq] using this))
  have act : ∀ g ∈ x.W, (g ζ = ζ ↔ Even (deg x.k x.P g)) := by
    intro g hg
    obtain ⟨n, hn⟩ := (W.mem x g).1 hg
    rw [W.uniq x g n hn]
    obtain ⟨-, a, b, rfl, hab⟩ := hn
    have e1 : (g • ζZ) ^ (q ^ b) = ζZ ^ (q ^ a) := by
      refine root_eq (m := q + 1) ?_ ?_ (hab ζZ) hm
      · rw [← pow_mul, mul_comm, pow_mul, ← smul_pow', hζZ, smul_one, one_pow]
      · rw [← pow_mul, mul_comm, pow_mul, hζZ, one_pow]
    have e2 : (g ζ) ^ (q ^ b) = ζ ^ (q ^ a) := congrArg Subtype.val e1
    have gm : (g ζ) ^ (q + 1) = 1 := by rw [← map_pow, hζm, map_one]
    rw [pow_qc gm, pow_qc hζm] at e2
    rw [Int.even_sub, Int.even_coe_nat, Int.even_coe_nat]
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · rw [if_pos ha, if_pos hb] at e2; exact iff_of_true e2 (iff_of_true ha hb)
    · rw [if_pos ha, if_neg (Nat.not_even_iff_odd.2 hb)] at e2
      exact iff_of_false (fun e => hζ2 (by rw [e] at e2; exact e2))
        (fun h => (Nat.not_even_iff_odd.2 hb) (h.1 ha))
    · rw [if_neg (Nat.not_even_iff_odd.2 ha), if_pos hb] at e2
      exact iff_of_false (fun e => hζ2 (e2.symm.trans e)) (fun h => (Nat.not_even_iff_odd.2 ha) (h.2 hb))
    · rw [if_neg (Nat.not_even_iff_odd.2 ha), if_neg (Nat.not_even_iff_odd.2 hb)] at e2
      exact iff_of_true (inv_inj.1 e2) (iff_of_false (Nat.not_even_iff_odd.2 ha) (Nat.not_even_iff_odd.2 hb))
  set k' : Fld := x.k ⊔ IntermediateField.adjoin ℚ {ζ} with hk'
  haveI := x.fd
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (IsIntegral.tower_top (A := ℚ) hint)
  have fd' : FiniteDimensional ℚ k' := IntermediateField.finiteDimensional_sup _ _
  have gal : ∀ g ∈ x.W, g ∈ Gal k' ↔ Even (deg x.k x.P g) := fun g hg => by
    rw [← act g hg]
    have gk : g ∈ Gal x.k := ((W.mem x g).1 hg).choose_spec.1
    change g ∈ (x.k ⊔ IntermediateField.adjoin ℚ {ζ}).fixingSubgroup ↔ _
    rw [IntermediateField.fixingSubgroup_sup]
    refine ⟨fun h => mem_Gal.1 (Subgroup.mem_inf.1 h).2 ζ (IntermediateField.subset_adjoin _ _ rfl),
      fun h => Subgroup.mem_inf.2 ⟨gk, fix_adj h⟩⟩
  let y : Pt := ptP k' fd' x.P x.max
  have le : x.IsLocalExtension y := ⟨le_sup_left, rfl⟩
  obtain ⟨hW, f, f0, hqf, hd, -⟩ := W.sub x y le
  have memy : ∀ g ∈ x.W, g ∈ y.W ↔ Even (deg x.k x.P g) := fun g hg => by
    rw [hW, Subgroup.mem_inf, ← gal g hg]; exact and_iff_right hg
  have yx : y.W ≤ x.W := hW ▸ inf_le_left
  have f2 : f = 2 := by
    obtain ⟨p1, p2, -⟩ := W.phi y
    have e1 := hd _ p1
    rw [p2] at e1
    have ev := (memy _ (yx p1)).1 p1
    rw [e1] at ev
    obtain ⟨q1', q2', -⟩ := W.phi x
    have s2 : Phi x.k x.P * Phi x.k x.P ∈ y.W := by
      refine (memy _ (mul_mem q1' q1')).2 ?_
      rw [W.mul x _ q1' _ q1', q2']; decide
    have e2 := hd _ s2
    rw [W.mul x _ q1' _ q1', q2'] at e2
    have dv : (f : ℤ) ∣ 2 := ⟨-deg y.k y.P (Phi x.k x.P * Phi x.k x.P), by linarith⟩
    have ef : Even (f : ℤ) := by simpa using ev
    have : f ∣ 2 := by exact_mod_cast dv
    have fe : Even f := by exact_mod_cast ef
    have := Nat.le_of_dvd two_pos this
    obtain ⟨r, hr⟩ := fe
    omega
  subst f2
  exact ⟨y, le, hqf, yx, memy, hd⟩
end TotallyRealModularity.RootsOfUnityModPrime
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeierstrassCurve
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.InertiaTwelfthRoot
open TotallyRealModularity.RootsOfUnityModPrime

theorem v_one {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {z : Zb} (h : z ∉ P) :
    O.valuation (z : Qb) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (hO z).1) (not_lt.1 fun l => h ((hO z).2.2 l))

theorem le_one_of_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ 1) :
    a ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  exact absurd h (not_le.2 (one_lt_pow₀ hc hn))

theorem good12 {k : Fld} [NumberField k] (W : WeierstrassCurve k) (hΔ : W.Δ ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal)
    (hj : IsJIntegralAt (W.map (algebraMap k Qb)) P) (h2 : (2 : Zb) ∉ P) (h3 : (3 : Zb) ∉ P) {δ : Qb}
    (hδ : δ ^ 12 = (W.map (algebraMap k Qb)).Δ) :
    ∃ a, EllipticTateModule.GoodAt (k ⊔ IntermediateField.adjoin ℚ {δ}) (W.map (algebraMap k Qb)) P a := by
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : k) := invertibleOfNonzero three_ne_zero
  set ι := algebraMap k Qb
  set C0 := (W.toShortNF).map ι
  set V := (W.toShortNF • W).map ι with hV
  have e0 : C0 • W.map ι = V := map_variableChange _ _ _
  have sn := W.toShortNF_spec
  have a1 : V.a₁ = 0 := by rw [hV, map_a₁, sn.a₁, map_zero]
  have a2 : V.a₂ = 0 := by rw [hV, map_a₂, sn.a₂, map_zero]
  have a3 : V.a₃ = 0 := by rw [hV, map_a₃, sn.a₃, map_zero]
  have ΔV : V.Δ ≠ 0 := by
    rw [hV, map_Δ, variableChange_Δ]
    exact (map_ne_zero ι).2 (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ)
  have δ0 : δ ≠ 0 := fun e => by
    rw [e, zero_pow (by norm_num), map_Δ] at hδ
    exact hΔ ((map_eq_zero ι).1 hδ.symm)
  have u0 : W.toShortNF.u = 1 := by
    rw [toShortNF, VariableChange.mul_def]; simp [toCharNeTwoNF]
  have hδV : δ ^ 12 = V.Δ := by
    rw [hδ, hV, map_Δ, map_Δ, variableChange_Δ, u0]; simp
  have jV : V.c₄ ^ 3 / V.Δ ∈ O := by
    have := hj O hO
    rw [← e0, PadicAlgClValuationRing.variableChange_c4_cube_div_discriminant]; exact this
  have c4 : V.c₄ = -48 * V.a₄ := by
    simp only [c₄, b₂, b₄, a1, a2, a3]; ring
  have c6 : V.c₆ = -864 * V.a₆ := by
    simp only [c₆, b₂, b₄, b₆, a1, a2, a3]; ring
  have rel := V.c_relation
  have v2 : O.valuation (2 : Qb) = 1 := by
    have := v_one hO h2; rwa [show ((2 : Zb) : Qb) = (2 : Qb) from map_ofNat (algebraMap Zb Qb) 2] at this
  have v3 : O.valuation (3 : Qb) = 1 := by
    have := v_one hO h3; rwa [show ((3 : Zb) : Qb) = (3 : Qb) from map_ofNat (algebraMap Zb Qb) 3] at this
  have v48 : O.valuation (48 : Qb) = 1 := by
    rw [show (48 : Qb) = 2 ^ 4 * 3 by norm_num, map_mul, map_pow, v2, v3]; simp
  have hvaluation864 : O.valuation (864 : Qb) = 1 := by
    rw [show (864 : Qb) = 2 ^ 5 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, v3]; simp
  have hvaluation1728 : O.valuation (1728 : Qb) ≤ 1 := by
    rw [show (1728 : Qb) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, v3]; simp
  have jv : O.valuation (V.c₄ ^ 3 / V.Δ) ≤ 1 := (O.valuation_le_one_iff _).2 jV
  set C1 : VariableChange Qb := ⟨Units.mk0 δ δ0, 0, 0, 0⟩
  have A4 : (C1 • V).a₄ = V.a₄ / δ ^ 4 := by
    rw [variableChange_a₄, a1, a2, a3]; simp [C1, div_eq_mul_inv, mul_comm]
  have A6 : (C1 • V).a₆ = V.a₆ / δ ^ 6 := by
    rw [variableChange_a₆, a1, a2, a3]; simp [C1, div_eq_mul_inv, mul_comm]
  have i4 : O.valuation ((C1 • V).a₄) ≤ 1 := by
    refine le_one_of_pow (n := 3) (by norm_num) ?_
    have : ((C1 • V).a₄) ^ 3 = -(V.c₄ ^ 3 / V.Δ) / 48 ^ 3 := by
      rw [A4, ← hδV, c4]; field_simp; try ring
    rw [← map_pow, this, map_div₀, Valuation.map_neg, map_pow, v48, one_pow, div_one]; exact jv
  have i6 : O.valuation ((C1 • V).a₆) ≤ 1 := by
    refine le_one_of_pow (n := 2) (by norm_num) ?_
    have : ((C1 • V).a₆) ^ 2 = (V.c₄ ^ 3 / V.Δ - 1728) / 864 ^ 2 := by
      rw [A6, ← hδV]
      have e : V.c₆ ^ 2 = V.c₄ ^ 3 - 1728 * δ ^ 12 := by rw [hδV]; linear_combination rel
      rw [c6] at e
      field_simp
      linear_combination e
    rw [← map_pow, this, map_div₀, map_pow, hvaluation864, one_pow, div_one]
    exact (Valuation.map_sub _ _ _).trans (max_le jv hvaluation1728)
  have IC : EllipticTateModule.IsIntegralUnitDiscriminant O.valuation ((C1 * C0) • W.map ι) := by
    rw [mul_smul, e0]
    refine ⟨?_, ?_, ?_, i4, i6, ?_⟩
    · rw [variableChange_a₁, a1]; simp [C1]
    · rw [variableChange_a₂, a1, a2]; simp [C1]
    · rw [variableChange_a₃, a1, a3]; simp [C1]
    · rw [variableChange_Δ, ← hδV]; simp [C1, δ0]
  refine EllipticTateModule.GoodReductionValuationRing.exists_goodAt_of_integral_variableChange hO ?_ IC
  have mk : ∀ a : k, ι a ∈ (k ⊔ IntermediateField.adjoin ℚ {δ}) := fun a =>
    (le_sup_left : k ≤ k ⊔ IntermediateField.adjoin ℚ {δ}) a.2
  have mδ : δ ∈ (k ⊔ IntermediateField.adjoin ℚ {δ}) :=
    (le_sup_right : IntermediateField.adjoin ℚ {δ} ≤ _) (IntermediateField.subset_adjoin _ _ rfl)
  simp only [VariableChange.mul_def, C1, C0, VariableChange.map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Units.val_mul, Units.val_mk0, Units.coe_map]
    exact IntermediateField.mul_mem _ mδ (mk _)
  · simpa using mk _
  · simpa using mk _
  · simpa using mk _

theorem inertia_fixes_twelfth_roots_of_unity {P : Ideal Zb} [hP : P.IsPrime] (h2 : (2 : Zb) ∉ P) (h3 : (3 : Zb) ∉ P) {σ : G} (hσ : σ ∈ Ine P)
    {ω : Qb} (hω : ω ^ 12 = 1) : σ ω = ω := by
  have hint : IsIntegral ℤ ω := ⟨Polynomial.X ^ 12 - 1, Polynomial.monic_X_pow_sub_C 1 (by norm_num), by simp [hω]⟩
  let ωZ : Zb := ⟨ω, hint⟩
  have hωZ : ωZ ^ 12 = 1 := FaithfulSMul.algebraMap_injective Zb Qb (by rw [map_pow, map_one]; exact hω)
  have h12 : ((12 : ℕ) : Zb) ∉ P := fun h => by
    have e : ((12 : ℕ) : Zb) = 2 * (2 * 3) := by norm_num
    rw [e] at h
    rcases hP.mem_or_mem h with h | h
    · exact h2 h
    · rcases hP.mem_or_mem h with h | h
      · exact h2 h
      · exact h3 h
  have e := root_eq (α := σ • ωZ) (β := ωZ) (m := 12) (by rw [← smul_pow', hωZ, smul_one]) hωZ (hσ ωZ) h12
  exact congrArg Subtype.val e

theorem mem_N {k : Fld} {δ : Qb} {g : G} (hk : g ∈ Gal k) (hδ : g δ = δ) :
    g ∈ Gal (k ⊔ IntermediateField.adjoin ℚ {δ}) := by
  change g ∈ (k ⊔ IntermediateField.adjoin ℚ {δ}).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  exact Subgroup.mem_inf.2 ⟨hk, fix_adj hδ⟩

theorem inertia_pow_twelve_and_commutator_fix_root {k : Fld} {P : Ideal Zb} [P.IsPrime] (h2 : (2 : Zb) ∉ P) (h3 : (3 : Zb) ∉ P) {δ : Qb} (δ0 : δ ≠ 0)
    (hδk : δ ^ 12 ∈ k) :
    (∀ σ ∈ Ine P ⊓ Gal k, σ ^ 12 ∈ Gal (k ⊔ IntermediateField.adjoin ℚ {δ})) ∧
    ∀ σ ∈ Ine P ⊓ Gal k, ∀ τ ∈ Ine P ⊓ Gal k, σ⁻¹ * τ⁻¹ * σ * τ ∈ Gal (k ⊔ IntermediateField.adjoin ℚ {δ}) := by
  have eps : ∀ σ ∈ Ine P ⊓ Gal k, ∃ ε : Qb, ε ^ 12 = 1 ∧ σ δ = ε * δ := fun σ hσ => by
    refine ⟨σ δ / δ, ?_, by field_simp⟩
    rw [div_pow, ← map_pow, mem_Gal.1 (Subgroup.mem_inf.1 hσ).2 _ hδk, div_self (pow_ne_zero _ δ0)]
  have fx : ∀ σ ∈ Ine P ⊓ Gal k, ∀ ω : Qb, ω ^ 12 = 1 → σ ω = ω := fun σ hσ ω hω =>
    inertia_fixes_twelfth_roots_of_unity h2 h3 (Subgroup.mem_inf.1 hσ).1 hω
  refine ⟨fun σ hσ => mem_N (pow_mem (Subgroup.mem_inf.1 hσ).2 _) ?_, fun σ hσ τ hτ => ?_⟩
  · obtain ⟨ε, e12, eσ⟩ := eps σ hσ
    have pw : ∀ n : ℕ, (σ ^ n) δ = ε ^ n * δ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, fx σ hσ ε e12, eσ, pow_succ]; ring
    rw [pw, e12, one_mul]
  · have gk : σ⁻¹ * τ⁻¹ * σ * τ ∈ Gal k := by
      have s := (Subgroup.mem_inf.1 hσ).2
      have t := (Subgroup.mem_inf.1 hτ).2
      exact mul_mem (mul_mem (mul_mem (inv_mem s) (inv_mem t)) s) t
    refine mem_N gk ?_
    obtain ⟨ε, e12, eσ⟩ := eps σ hσ
    obtain ⟨η, f12, eτ⟩ := eps τ hτ
    have c : (σ * τ) δ = (τ * σ) δ := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, eτ, eσ, map_mul, map_mul, eσ, eτ, fx σ hσ η f12,
        fx τ hτ ε e12]; ring
    have e : σ⁻¹ * τ⁻¹ * σ * τ = (τ * σ)⁻¹ * (σ * τ) := by group
    rw [e, AlgEquiv.mul_apply, c, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
end TotallyRealModularity.InertiaTwelfthRoot
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.LocalReciprocityTwist
open TotallyRealModularity.RootsOfUnityModPrime TotallyRealModularity.InertiaTwelfthRoot

theorem reciprocity_twist_det (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)}
    (h : ρ.Good) (z : ℂ) : AutomorphicRepresentationsGL.rec' x ι (ρ.tw z) = AutomorphicRepresentationsGL.Lc.twP z (AutomorphicRepresentationsGL.rec' x ι ρ) := by
  rw [AutomorphicRepresentationsGL.Lc.tw_eq, (AutomorphicRepresentationsGL.Lc.isRec (LocalCoefficients.ht S) x).tw ι ρ _ h (E.continuous_normQuasicharacter z), ← AutomorphicRepresentationsGL.Lc.tenP_normCharacter_eq_twist, parameterOfQuasicharacter, ← one_mul (E.om x z),
    E.character_mul_normQuasicharacter LocalCoefficients.wlf.rc, AutomorphicRepresentationsGL.Lc.chQ_one_eq_triv, mul_comm]

theorem chP_apply_inertia {x : Pt} (φ : Par x) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) :
    chP x φ g = (φ.map fun e : IrrF x × ℝ => e.1.1.1 g * ((e.1.2 : ℂ) + 1)).sum := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have e1 : chP x φ g = (φ.map fun e : IrrF x × ℝ => e.1.1.1 g * seg x e.1.2 e.2 g).sum := by
    have := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : G => ℂ) g)
      (φ.map fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 a.2)
    rw [Multiset.map_map] at this
    exact this
  rw [e1]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  congr 1
  simp only [seg, Finset.sum_apply, nrm_I W x _ hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

theorem chP_twist_inertia {x : Pt} (φ : Par x) {z : ℂ} (hz : z.im = 0) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) :
    chP x (AutomorphicRepresentationsGL.Lc.twP z φ) g = chP x φ g := by
  rw [chP_apply_inertia _ hg, chP_apply_inertia _ hg, AutomorphicRepresentationsGL.Lc.twP]
  erw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  simp [AutomorphicRepresentationsGL.Lc.tw1, hz, AutomorphicRepresentationsGL.Lc.twistIrr_zero]

theorem tr_wd {x : Pt} {l : ℕ} [Fact l.Prime] (hl : (l : Zb) ∉ x.P) (ι : Ql l ≃+* ℂ) {r : G → Mat 2 (Ql l)}
    (hom : IsHom x.D r) (r1 : r 1 = 1) (cont : ContinuousOn r x.D) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) (rg : r g = 1) :
    chP x (wdPar x ι r) g = 2 := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have PF : T.ParFacts := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  have GR : T.GrothendieckMonodromyTheorem := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.1
  obtain ⟨⟨V0, hV0⟩, -⟩ := GR l 2 x r hl hom r1 cont
  have hV : IsAttachedWeilDeligne x.k x.P r (wd x.k x.P r) := Classical.epsilon_spec (p := IsAttachedWeilDeligne x.k x.P r) ⟨V0, hV0⟩
  set V := wd x.k x.P r
  obtain ⟨F, t, -, -, hw⟩ := hV
  have gW : g ∈ x.W := (W.le x).1 hg
  have e := hw 0 g hg ⟨g, gW⟩ (by simp)
  set X := t g • V.N with hX
  have nX : IsNilpotent X := V.nil.smul _
  have t0 : X.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent nX).eq_zero
  have t1 : (X * X).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent
    ((Commute.refl X).isNilpotent_mul_left nX)).eq_zero
  have sq : X * X = 0 := TotallyRealModularity.ConstantTraceCosets.sq_zero_of_tr t0 t1
  have ex : IsNilpotent.exp X = 1 + X := by
    rw [IsNilpotent.exp_eq_sum (k := 2) (by rw [pow_two, sq])]
    simp [Finset.sum_range_succ]
  rw [rg, ex] at e
  have hρ : V.ρ ⟨g, gW⟩ = 1 - X := by
    calc V.ρ ⟨g, gW⟩ = V.ρ ⟨g, gW⟩ * ((1 + X) * (1 - X)) := by
          rw [show (1 + X) * (1 - X) = 1 - X * X by noncomm_ring, sq, sub_zero, mul_one]
      _ = 1 - X := by rw [← mul_assoc, ← e, one_mul]
  have tr2 : (V.ρ ⟨g, gW⟩).trace = 2 := by
    rw [hρ, Matrix.trace_sub, t0, sub_zero, Matrix.trace_one]; simp
  rw [wdPar, PF.chP, ch, subgroupExtendByZero_of_mem₂ _ gW]
  show ((V.ρ ⟨g, gW⟩).map ι.toRingHom).trace = 2
  have hm : ((V.ρ ⟨g, gW⟩).map ι.toRingHom).trace = ι.toRingHom (V.ρ ⟨g, gW⟩).trace := by
    simp [Matrix.trace_fin_two]
  rw [hm, tr2]
  exact map_ofNat ι 2

theorem gen_one {l : ℕ} [Fact l.Prime] {ρ : Rep 2 ℤ_[l]} {g : G} (h : ρ g = 1) : (gen (EllipticTateModule.du ρ) g).val = 1 := by
  ext i j
  simp only [gen, EllipticTateModule.du, h, inv_one, Units.val_one, Matrix.transpose_one]
  rw [Matrix.one_apply]
  split_ifs <;> simp [Matrix.one_apply, *]

theorem par_two (h : TotallyRealModularity.TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (tx : EllipticTateModule.T.TateModuleExistence) (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) {k : Fld} [NumberField k]
    [NumberField.IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic] (π : AutomorphicRepresentationsGL.Cusp k (Fin 2)) (hw : QuaternionJacquetLanglands.IsWeightTwo π)
    (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) (v : Pl k) (hj : IsJIntegralAt₂ W v)
    (h6 : (6 : NumberField.RingOfIntegers k) ∉ v.asIdeal) :
    ∃ N : Fld, (∀ σ ∈ LocalInertiaGroup k (ptV k v).P, σ ^ 12 ∈ Gal N) ∧
      (∀ σ ∈ LocalInertiaGroup k (ptV k v).P, ∀ τ ∈ LocalInertiaGroup k (ptV k v).P, σ⁻¹ * τ⁻¹ * σ * τ ∈ Gal N) ∧
      ∀ g ∈ LocalInertiaGroup k (ptV k v).P, g ∈ Gal N → chP (ptV k v) (AutomorphicRepresentationsGL.Cusp.par (ptV k v) π) g = 2 := by
  set x := ptV k v with hx
  have hP : x.P.IsMaximal := x.max
  haveI : x.P.IsPrime := hP.isPrime
  have hov : x.P.under (NumberField.RingOfIntegers k) = v.asIdeal := x.ov
  have h23 : ∀ n : ℕ, n ∣ 6 → ((n : ℕ) : Zb) ∉ x.P := fun n hn hm => h6 (by
    obtain ⟨c, hc⟩ := hn
    have : ((n : ℕ) : NumberField.RingOfIntegers k) ∈ v.asIdeal := by
      rw [← hov]; exact Ideal.mem_comap.2 (by simpa using hm)
    have := v.asIdeal.mul_mem_right (c : NumberField.RingOfIntegers k) this
    rw [← Nat.cast_mul, ← hc] at this
    simpa using this)
  have h2 : (2 : Zb) ∉ x.P := by simpa using h23 2 (by norm_num)
  have h3 : (3 : Zb) ∉ x.P := by simpa using h23 3 (by norm_num)
  set ι := algebraMap k Qb
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((W.map ι).Δ) (by norm_num : 0 < 12)
  have δ0 : δ ≠ 0 := fun e => by
    rw [e, zero_pow (by norm_num), WeierstrassCurve.map_Δ] at hδ
    exact hΔ ((map_eq_zero ι).1 hδ.symm)
  have hδk : δ ^ 12 ∈ k := by rw [hδ, WeierstrassCurve.map_Δ]; exact (W.Δ).2
  set N : Fld := k ⊔ IntermediateField.adjoin ℚ {δ}
  obtain ⟨i12, icomm⟩ := inertia_pow_twelve_and_commutator_fix_root h2 h3 δ0 hδk
  refine ⟨N, fun σ hσ => i12 σ hσ, fun σ hσ τ hτ => icomm σ hσ τ hτ, fun g hg gN => ?_⟩
  obtain ⟨a, ga⟩ := good12 W hΔ hP (TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hov) h2 h3 hδ
  have Bk := TotallyRealModularity.ConstantTraceCosets.goodAt_compare_good br W hΔ hP v hov
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  have fdN : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_sup _ _
  have kN : k ≤ N := le_sup_left
  have O := Bk.1
  have ON : EllipticTateModule.IsEllipticCurveOver N (W.map ι) := ⟨fdN, kN O.a₁, kN O.a₂, kN O.a₃, kN O.a₄, kN O.a₆, O.ne⟩
  obtain ⟨l, lp, hl⟩ := TotallyRealModularity.ConstantTraceCosets.ex_l _ hP
  haveI : Fact l.Prime := ⟨lp⟩
  obtain ⟨e, ρ, hT⟩ := ((tx k _ O).2.2.2.2 l).1
  obtain ⟨hom, rep, -⟩ := ((tx k _ O).2.2.2.2 l).2 e ρ hT
  have hTN : EllipticTateModule.Tate N (W.map ι) e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti kN hg)⟩
  have un := (tg l N _ e ρ x.P a ON hTN hP ga hl).1
  obtain ⟨ιl⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have L := h k W π hw hM l e ρ ιl hT v hl
  have good : (π.loc v).Good := (LocalCoefficients.locF_holds k 2 π v).1.1
  rw [reciprocity_twist_det S good] at L
  have hz : ((1 - ((2 : ℕ) : ℂ)) / 2).im = 0 := by simp
  rw [AutomorphicRepresentationsGL.Cusp.par, ← chP_twist_inertia _ hz hg]
  show chP (ptV k v) (AutomorphicRepresentationsGL.Lc.twP ((1 - ((2 : ℕ) : ℂ)) / 2) (AutomorphicRepresentationsGL.rec' (ptV k v) (Fin 2) (π.loc v))) g = 2
  rw [← L]
  have Dk : x.D ≤ Gal k := inf_le_right
  refine tr_wd hl ιl (fun a ha b hb => ?_) ?_ (rep.2.mono Dk) hg (gen_one (un g ⟨hg.1, gN⟩))
  · simp only [gen]
    rw [rep.1 a (Dk ha) b (Dk hb), map_mul, Units.val_mul]
  · have e1 := rep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e1
    have e2 : EllipticTateModule.du ρ 1 = 1 := by
      have := congrArg (· * (EllipticTateModule.du ρ 1)⁻¹) e1
      simpa using this.symm
    show (gen (EllipticTateModule.du ρ) 1).val = 1
    simp [gen, e2]
end TotallyRealModularity.LocalReciprocityTwist
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.TameConductorBound

theorem le_one_of_pow_le {r K : ℝ} (h : ∀ n : ℕ, r ^ n ≤ K) : r ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop K).exists
  exact absurd (h n) (not_le.2 hn)

theorem mulVec_pow {M : Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ℂ} {c : ℂ} (h : M.mulVec v = c • v) (n : ℕ) :
    (M ^ n).mulVec v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem eig_le {M : Matrix (Fin 2) (Fin 2) ℂ} {C : ℝ} (hM : ∀ n : ℕ, ∀ i j, ‖(M ^ n) i j‖ ≤ C) {v : Fin 2 → ℂ}
    (v0 : v ≠ 0) {c : ℂ} (h : M.mulVec v = c • v) : ‖c‖ ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc; exact v0 (funext hc)
  have hvi : 0 < ‖v i‖ := norm_pos_iff.2 hi
  refine le_one_of_pow_le (K := (C * ‖v 0‖ + C * ‖v 1‖) / ‖v i‖) fun n => ?_
  rw [le_div_iff₀ hvi]
  have e := congrFun (mulVec_pow h n) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e
  calc ‖c‖ ^ n * ‖v i‖ = ‖(M ^ n) i 0 * v 0 + (M ^ n) i 1 * v 1‖ := by rw [e, norm_mul, norm_pow]
    _ ≤ ‖(M ^ n) i 0‖ * ‖v 0‖ + ‖(M ^ n) i 1‖ * ‖v 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ C * ‖v 0‖ + C * ‖v 1‖ := by gcongr <;> exact hM n i _

theorem det_le {M : Matrix (Fin 2) (Fin 2) ℂ} {C : ℝ} (hM : ∀ n : ℕ, ∀ i j, ‖(M ^ n) i j‖ ≤ C) : ‖M.det‖ ≤ 1 := by
  refine le_one_of_pow_le (K := 2 * C ^ 2) fun n => ?_
  rw [← norm_pow, ← Matrix.det_pow, Matrix.det_fin_two]
  have c0 : 0 ≤ C := (norm_nonneg _).trans (hM 0 0 0)
  calc ‖(M ^ n) 0 0 * (M ^ n) 1 1 - (M ^ n) 0 1 * (M ^ n) 1 0‖
      ≤ ‖(M ^ n) 0 0‖ * ‖(M ^ n) 1 1‖ + ‖(M ^ n) 0 1‖ * ‖(M ^ n) 1 0‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ C * C + C * C := by gcongr <;> exact hM n _ _
    _ = 2 * C ^ 2 := by ring

theorem cayley2 (A : Matrix (Fin 2) (Fin 2) ℂ) : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem one_of_bdd {A B : Matrix (Fin 2) (Fin 2) ℂ} (hAB : A * B = 1) {C : ℝ}
    (hA : ∀ n : ℕ, ∀ i j, ‖(A ^ n) i j‖ ≤ C) (hB : ∀ n : ℕ, ∀ i j, ‖(B ^ n) i j‖ ≤ C) (ht : A.trace = 2) :
    A = 1 := by
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have v0 : v ≠ 0 := hv.2
  have Av : A.mulVec v = c • v := by rw [← Matrix.mulVecLin_apply]; exact hv.apply_eq_smul
  have c0 : c ≠ 0 := fun e => v0 (by
    have := congrArg B.mulVec Av
    rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, e, zero_smul, Matrix.mulVec_zero] at this)
  have Bv : B.mulVec v = c⁻¹ • v := by
    have := congrArg B.mulVec Av
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    calc B.mulVec v = c⁻¹ • (c • B.mulVec v) := by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
      _ = c⁻¹ • v := by rw [← this]
  have n1 : ‖c‖ = 1 := le_antisymm (eig_le hA v0 Av) (by
    have := eig_le hB v0 Bv
    rw [norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 c0)).1 this)
  have dA : ‖A.det‖ = 1 := by
    have e : ‖A.det‖ * ‖B.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, hAB, Matrix.det_one, norm_one]
    have h1 := det_le hA
    have h2 := det_le hB
    nlinarith [norm_nonneg A.det, norm_nonneg B.det]
  have quad : A.det = c * (2 - c) := by
    have h1 : (A * A).mulVec v = (c ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, Av, Matrix.mulVec_smul, Av, smul_smul, pow_two]
    have h2 : (A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v = (2 * c - A.det) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Av, Matrix.one_mulVec, ht, smul_smul, sub_smul]
    rw [cayley2, h2] at h1
    have h3 : (2 * c - A.det - c ^ 2) • v = 0 := by rw [sub_smul, h1, sub_self]
    have := (smul_eq_zero.1 h3).resolve_right v0
    linear_combination -this
  have c1 : c = 1 := by
    have n2 : ‖2 - c‖ = 1 := by rw [← dA, quad, norm_mul, n1, one_mul]
    have s1 : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, n1, one_pow]
    have s2 : Complex.normSq (2 - c) = 1 := by rw [Complex.normSq_eq_norm_sq, n2, one_pow]
    rw [Complex.normSq_apply] at s1 s2
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat] at s2
    have hre : c.re = 1 := by nlinarith
    have him : c.im = 0 := by nlinarith
    exact Complex.ext (by simpa using hre) (by simpa using him)
  have d1 : A.det = 1 := by rw [quad, c1]; norm_num
  set N := A - 1 with hN
  have NN : N * N = 0 := by
    have := cayley2 A
    rw [ht, d1] at this
    rw [hN, sub_mul, mul_sub, mul_sub, this]
    simp only [one_mul, mul_one, one_smul]
    rw [two_smul]; abel
  have pw : ∀ n : ℕ, A ^ n = 1 + (n : ℂ) • N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hA1 : A = 1 + N := by rw [hN]; abel
      rw [pow_succ, ih, hA1]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, NN, smul_zero, add_zero, Nat.cast_succ,
        add_smul, one_smul]
      abel
  have e0 : ∀ i j, N i j = 0 := by
    intro i j
    by_contra hne
    have hp : 0 < ‖N i j‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) / ‖N i j‖)
    have h1 := hA n i j
    rw [pw n, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
    have h3 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    have h2 : ‖(n : ℂ) * N i j‖ ≤ C + 1 := by
      calc ‖(n : ℂ) * N i j‖ = ‖((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (n : ℂ) * N i j) -
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (n : ℂ) * N i j‖ + ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ :=
            norm_sub_le _ _
        _ ≤ C + 1 := add_le_add h1 h3
    rw [norm_mul, Complex.norm_natCast] at h2
    rw [div_lt_iff₀ hp] at hn
    linarith
  have : N = 0 := by ext i j; exact e0 i j
  rw [hN, sub_eq_zero] at this
  exact this

theorem nat_le {x : Pt} (n : ℕ) : Valued.v (n : x.K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih => push_cast; exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

theorem pow_exp {x : Pt} {z : x.K} (hz : Valued.v z ≤ 1) (n : ℕ) :
    ∃ R : x.K, Valued.v R ≤ 1 ∧ (1 + z) ^ n = 1 + n * z + z ^ 2 * R := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR, e⟩ := ih
    refine ⟨n + R + z * R, ?_, by rw [pow_succ, e]; push_cast; ring⟩
    have hn : Valued.v (n : x.K) ≤ 1 := nat_le n
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le hn hR)) ?_)
    rw [map_mul]; exact mul_le_one' hz hR

theorem trivial_filtration_step_down {x : Pt} {χ : x.Kˣ →* ℂˣ} {n : ℕ} (hn : ∀ a : x.Kˣ, Valued.v (a : x.K) = 1 → χ a ^ n = 1)
    (t : Valued.v (n : x.K) = 1) {m : ℕ} (hm : 1 ≤ m) (h : ClassFieldsTheory.H.Tr χ ((m : ℤ) + 1)) : ClassFieldsTheory.H.Tr χ (m : ℤ) := by
  intro u hu hv
  have t0 : (n : x.K) ≠ 0 := fun e => by rw [e, map_zero] at t; exact zero_ne_one t
  obtain ⟨z, hzd⟩ : ∃ z : x.K, (u : x.K) = 1 + n * z := ⟨((u : x.K) - 1) / n, by field_simp; ring⟩
  have hz : Valued.v z ≤ WithZero.exp (-(m : ℤ)) := by
    have : Valued.v ((u : x.K) - 1) = Valued.v z := by
      rw [hzd, add_sub_cancel_left, map_mul, t, one_mul]
    rwa [this] at hv
  have lt1 : (WithZero.exp (-(m : ℤ)) : WithZero (Multiplicative ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)
  obtain ⟨w, wz, w1⟩ := ClassFieldsTheory.H.ex_unit (hz.trans_lt lt1)
  obtain ⟨R, hR, eR⟩ := pow_exp (hz.trans lt1.le) n
  have w0 : (w : x.K) ≠ 0 := w.ne_zero
  have e1 : χ u = χ (u * (w ^ n)⁻¹) * χ w ^ n := by
    rw [map_mul, map_inv, map_pow, inv_mul_cancel_right]
  rw [e1, hn w w1, mul_one]
  refine h _ ?_ ?_
  · simp [hu, w1]
  · have e2 : ((u * (w ^ n)⁻¹ : x.Kˣ) : x.K) - 1 = -(z ^ 2 * R) / (w : x.K) ^ n := by
      have ne : (1 + (n : x.K) * z + z ^ 2 * R) ≠ 0 := by rw [← eR, ← wz]; exact pow_ne_zero _ w0
      push_cast
      rw [wz, eR, hzd]
      field_simp
      ring
    rw [e2, map_div₀, Valuation.map_neg, map_pow, w1, one_pow, div_one, map_mul, map_pow]
    calc Valued.v z ^ 2 * Valued.v R ≤ Valued.v z ^ 2 * 1 := mul_le_mul' le_rfl hR
      _ = Valued.v z * Valued.v z := by rw [mul_one, pow_two]
      _ ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (-(m : ℤ)) := mul_le_mul' hz hz
      _ = WithZero.exp (-(m : ℤ) + -(m : ℤ)) := (WithZero.exp_add _ _).symm
      _ ≤ WithZero.exp (-((m : ℤ) + 1)) := WithZero.exp_le_exp.2 (by omega)

theorem cond_le_one {x : Pt} {χ : x.Kˣ →* ℂˣ} (hχ : Continuous χ) {n : ℕ}
    (hn : ∀ a : x.Kˣ, Valued.v (a : x.K) = 1 → χ a ^ n = 1) (t : Valued.v (n : x.K) = 1) : WeilDeligneTheory.cond x χ ≤ 1 := by
  have key : ∀ j : ℕ, ClassFieldsTheory.H.Tr χ ((1 + j : ℕ) : ℤ) → ClassFieldsTheory.H.Tr χ ((1 : ℕ) : ℤ) := by
    intro j
    induction j with
    | zero => simpa using id
    | succ j ih => exact fun h => ih (trivial_filtration_step_down hn t (by omega) (by simpa [add_assoc] using h))
  exact ClassFieldsTheory.H.cond_le (key (WeilDeligneTheory.cond x χ) ((ClassFieldsTheory.H.tr_cond hχ).mono (by omega)))
end TotallyRealModularity.TameConductorBound
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.TameEpsilonFactor
open TotallyRealModularity.TameConductorBound

theorem q_ne (x : Pt) : (x.q : ℂ) ≠ 0 := by
  have := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.1
  exact_mod_cast (by omega : x.q ≠ 0)

theorem pow_apply_fin_one₃ (M : Matrix (Fin 1) (Fin 1) ℂ) (m : ℕ) : (M ^ m) 0 0 = M 0 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem norm_le_one_of_bounded {x : Pt} {ρ : x.W →* Mat 1 ℂ} (hb : Bdd ρ) (w : x.W) : ‖(ρ w) 0 0‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hb
  refine le_one_of_pow_le (K := C) fun m => ?_
  rw [← norm_pow, ← pow_apply_fin_one₃, ← map_pow]
  exact hC _ _ _

theorem eq_one_of_trace_eq_two₂ {x : Pt} {ρ : x.W →* Mat 2 ℂ} (hb : Bdd ρ) {w : x.W} (h : (ρ w).trace = 2) : ρ w = 1 := by
  obtain ⟨C, hC⟩ := hb
  refine one_of_bdd (B := ρ w⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) (C := C)
    (fun m i j => by rw [← map_pow]; exact hC _ _ _) (fun m i j => by rw [← map_pow]; exact hC _ _ _) h

theorem two_one {α β : ℂ} (ha : ‖α‖ ≤ 1) (hb : ‖β‖ ≤ 1) (h : α + β = 2) : α = 1 := by
  have r1 : α.re ≤ 1 := (Complex.re_le_norm α).trans ha
  have r2 : β.re ≤ 1 := (Complex.re_le_norm β).trans hb
  have hs : α.re + β.re = 2 := by have := congrArg Complex.re h; simpa using this
  have re1 : α.re = 1 := by linarith
  have n2 : Complex.normSq α ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
  rw [Complex.normSq_apply, re1] at n2
  have : α.im = 0 := by nlinarith
  exact Complex.ext (by simpa using re1) (by simpa using this)

theorem irr_dim {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ (n : ℕ) (ρ : x.W →* Mat n ℂ), Smooth ρ ∧ Irred ρ ∧ Bdd ρ ∧
    a.1 = ch ρ ∧ a.1 1 = n ∧ 0 < n := by
  obtain ⟨n, ρ, sm, ir, bd, e⟩ := a.2
  refine ⟨n, ρ, sm, ir, bd, e, ?_, ir.1⟩
  rw [e, ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
  change Matrix.trace (ρ 1) = n
  rw [map_one, Matrix.trace_one]; simp

theorem dim_e {x : Pt} (e : IrrF x × ℝ) (h0 : e.1.2 = 0) : ∃ n : ℕ, (locOf x).dim e.1 = n ∧ e.1.1.1 1 = n ∧ 0 < n := by
  obtain ⟨n, -, -, -, -, -, h1, hn⟩ := irr_dim e.1.1
  refine ⟨n, ?_, h1, hn⟩
  show ⌊(e.1.1.1 1).re⌋₊ * (e.1.2 + 1) = n
  rw [h1, h0]; simp

theorem card_le_sum {α : Type*} (s : Multiset α) (f : α → ℕ) (h : ∀ a ∈ s, 1 ≤ f a) :
    Multiset.card s ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have := h a (Multiset.mem_cons_self a s)
    omega

theorem shape {x : Pt} {φ : Par x} (h0 : ∀ e ∈ φ, e.1.2 = 0) (h2 : SymmetricPowerDeduction.Loc.parameterDim φ = 2) :
    (∃ e : IrrF x × ℝ, φ = {e} ∧ e.1.1.1 1 = 2) ∨
      ∃ e₁ e₂ : IrrF x × ℝ, φ = {e₁, e₂} ∧ e₁.1.1.1 1 = 1 ∧ e₂.1.1.1 1 = 1 := by
  have pos : ∀ e ∈ φ, 1 ≤ (locOf x).dim e.1 := fun e he => by
    obtain ⟨n, h, -, hn⟩ := dim_e e (h0 e he); omega
  have le : Multiset.card φ ≤ 2 := h2 ▸ card_le_sum φ (fun e : IrrF x × ℝ => (locOf x).dim e.1) pos
  have hs : (φ.map fun e : IrrF x × ℝ => (locOf x).dim e.1).sum = 2 := h2
  interval_cases hc : Multiset.card φ
  · rw [Multiset.card_eq_zero.1 hc] at hs; simp at hs
  · obtain ⟨e, rfl⟩ := Multiset.card_eq_one.1 hc
    obtain ⟨n, h, h1, -⟩ := dim_e e (h0 e (Multiset.mem_singleton_self e))
    simp only [Multiset.map_singleton, Multiset.sum_singleton, h] at hs
    exact Or.inl ⟨e, rfl, by rw [h1, hs]; norm_num⟩
  · obtain ⟨e₁, e₂, rfl⟩ := Multiset.card_eq_two.1 hc
    obtain ⟨n₁, d₁, h₁, p₁⟩ := dim_e e₁ (h0 e₁ (by simp))
    obtain ⟨n₂, d₂, h₂, p₂⟩ := dim_e e₂ (h0 e₂ (by simp))
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, d₁, d₂] at hs
    have a1 : n₁ = 1 := by omega
    have a2 : n₂ = 1 := by omega
    exact Or.inr ⟨e₁, e₂, rfl, by rw [h₁, a1]; norm_num, by rw [h₂, a2]; norm_num⟩

theorem cpow_q (x : Pt) (s : ℂ) (m : ℤ) : (((x.q : ℝ) ^ m : ℝ) : ℂ) ^ s = (x.q : ℂ) ^ (m * s) := by
  rw [← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
    Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]

theorem epsilon_tame_character {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) (ha1 : a.1 1 = 1) (hr : ¬ IsUnramifiedIrreducible a)
    (h12 : ∀ g ∈ LocalInertiaGroup x.k x.P, a.1 g ^ 12 = 1) (t : Valued.v ((12 : ℕ) : x.K) = 1) {ψ : AddChar x.K Circle}
    (g : GoodPsi x ψ) : ∃ c : ℂ, ∀ s, deligneEpsilon x ψ (sd x ψ) (a.1 * nrm x.k x.P s) =
      c * (x.q : ℂ) ^ (-(((1 + nPsi x ψ : ℤ) : ℂ) * s)) := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  obtain ⟨n, ρ, sm, -, -, e⟩ := a.2
  have n1 : n = 1 := by
    have h1 := ha1
    rw [e, ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)] at h1
    change Matrix.trace (ρ 1) = 1 at h1
    rw [map_one, Matrix.trace_one] at h1
    simpa using h1
  subst n1
  obtain ⟨μ, hμ, eμ⟩ := (R.ch1 x a.1).1 ⟨ρ, sm, e⟩
  have k : ∀ w : x.W, a.1 w = μ (weilReciprocityMap x w) := fun w => by
    rw [eμ, chQ, subgroupExtendByZero_of_mem₂ _ w.2]
  have c0 : WeilDeligneTheory.cond x μ ≠ 0 := fun c => hr fun g hg => by
    have hw := (W.le x).1 hg
    have := k ⟨g, hw⟩
    rw [this, (ClassFieldsTheory.H.cond_zero hμ).1 c _ (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (by
      rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, (W.ker x g hw).1.2 hg]; rfl))]
    simp
  have p12 : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → μ u ^ 12 = 1 := fun u hu => by
    obtain ⟨w, rfl⟩ := R.surj x u
    rw [R.val] at hu
    have d0 : deg x.k x.P w = 0 := by
      have := WithZero.exp_injective (hu.trans WithZero.exp_zero.symm); exact this
    have hI : (w : G) ∈ LocalInertiaGroup x.k x.P := (W.ker x w w.2).1.1 d0
    have := h12 w hI
    rw [k w] at this
    ext; simpa using this
  have c1 : WeilDeligneTheory.cond x μ = 1 := le_antisymm (cond_le_one hμ p12 t) (by omega)
  have I := E.isEps ClassFieldsTheory.deligne41
  have sdh := (LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x ψ g).1
  refine ⟨tate x μ ψ (sd x ψ), fun s => ?_⟩
  rw [eμ, ← E.character_mul_normQuasicharacter R, I.one x ψ _ _ g sdh (hμ.mul (E.continuous_normQuasicharacter s)), E.tate_mul_normQuasicharacter, cpow_q, c1]
  congr 2
  push_cast; ring
end TotallyRealModularity.TameEpsilonFactor
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PotentiallyGoodEpsilonExponent
open TotallyRealModularity.RootsOfUnityModPrime TotallyRealModularity.InertiaTwelfthRoot TotallyRealModularity.LocalReciprocityTwist TotallyRealModularity.TameConductorBound TotallyRealModularity.TameEpsilonFactor

def EpsilonIrreducibleRankTwo : Prop := ∀ (x : Pt) (ρ : x.W →* Mat 2 ℂ) (S : Set G), Smooth ρ → Irred ρ → Bdd ρ →
  ((12 : ℕ) : Zb) ∉ x.P → (∀ g : x.W, (g : G) ∈ S → ρ g = 1) → (∀ σ ∈ LocalInertiaGroup x.k x.P, σ ^ 12 ∈ S) →
  (∀ σ ∈ LocalInertiaGroup x.k x.P, ∀ τ ∈ LocalInertiaGroup x.k x.P, σ⁻¹ * τ⁻¹ * σ * τ ∈ S) →
  ∃ c : ℂ, ∀ s, deligneEpsilon x (psi x) (sd x (psi x)) (ch ρ * nrm x.k x.P s) =
    c * (x.q : ℂ) ^ (-(((2 + 2 * nPsi x (psi x) : ℤ) : ℂ) * s))

theorem nat_v {k : Fld} [NumberField k] {v : Pl k} {n : ℕ} (h : (n : NumberField.RingOfIntegers k) ∉ v.asIdeal) :
    Valued.v ((n : ℕ) : (ptV k v).K) = 1 := by
  have e : ((n : ℕ) : v.adicCompletion k) = algebraMap k (v.adicCompletion k)
      (algebraMap (NumberField.RingOfIntegers k) k n) := by simp
  show Valued.v ((n : ℕ) : v.adicCompletion k) = 1
  rw [e, WeilDeligneTheory.F.val_alg, v.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2 h

theorem epsI_zero_eq_eps0 {x : Pt} (ψ : AddChar x.K Circle) (a : BoundedIrreducibleWeilCharacter x.k x.P) (s : ℂ) :
    indecomposableEpsilon x ψ (a, 0) s = deligneEpsilon x ψ (sd x ψ) (a.1 * nrm x.k x.P s) := by
  simp [indecomposableEpsilon, seg]

theorem trace_pow_rank_one {x : Pt} {ρ : x.W →* Mat 1 ℂ} (w : x.W) (m : ℕ) : (ρ (w ^ m)).trace = (ρ w).trace ^ m := by
  rw [map_pow, Matrix.trace_fin_one, Matrix.trace_fin_one, pow_apply_fin_one₃]

theorem q_pow (x : Pt) (c : ℂ) (m : ℂ) (r s : ℂ) : c * (x.q : ℂ) ^ (-(m * (s + r))) =
    (c * (x.q : ℂ) ^ (-(m * r))) * (x.q : ℂ) ^ (-(m * s)) := by
  rw [mul_assoc, ← Complex.cpow_add _ _ (q_ne x)]; congr 2; ring

theorem one_dim {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) (h1 : a.1 1 = 1) :
    (∀ g ∈ x.W, ‖a.1 g‖ ≤ 1) ∧ ∀ g ∈ x.W, ∀ m : ℕ, a.1 (g ^ m) = a.1 g ^ m := by
  obtain ⟨n, ρ, -, -, bd, ea, an, -⟩ := irr_dim a
  have n1 : n = 1 := by
    have : (n : ℂ) = 1 := an.symm.trans h1
    exact_mod_cast this
  subst n1
  refine ⟨fun g hg => ?_, fun g hg m => ?_⟩
  · rw [ea, ch, subgroupExtendByZero_of_mem₂ _ hg, Matrix.trace_fin_one]; exact norm_le_one_of_bounded bd _
  · rw [ea, ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (pow_mem hg m)]
    exact trace_pow_rank_one (ρ := ρ) ⟨g, hg⟩ m

theorem exp_of (h : TotallyRealModularity.TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (tx : EllipticTateModule.T.TateModuleExistence) (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) (I2 : EpsilonIrreducibleRankTwo) : TotallyRealModularity.EpsilonExponentPotGood := by
  intro k _ _ W _ π hm v hj ha h6
  obtain ⟨hw, -, hM⟩ := hm
  set x := ptV k v with hx
  have hP := x.max
  have hv : x.P.under (NumberField.RingOfIntegers k) = v.asIdeal := x.ov
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have Bk := TotallyRealModularity.ConstantTraceCosets.goodAt_compare_good br W hW0 hP v hv
  have hJ := TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hv
  have ng : ¬ Good W v := ha.not_hasGoodReduction
  obtain ⟨N, fN, gN, hN⟩ := TotallyRealModularity.potentiallyGoodReduction_holds k _ _ Bk.1 hP hJ
  obtain ⟨φ0, hφ0⟩ := exists_frob k x.P
  have a1 : ∀ y : Zb, φ0 • y - y ^ (GaloisComparison.qq k x.P ^ 1) ∈ x.P := fun y => by rw [pow_one]; exact hφ0.2 y
  obtain ⟨-, -, -, z0, d2, -⟩ := TotallyRealModularity.ConstantTraceCosets.generalLinearAtP₂ mf C sm br tx tg pu fa W π hw hM v N fN gN hN hφ0.1 a1 one_pos
  have hcore := TotallyRealModularity.ConstantTraceCosets.core mf C sm pu fa TotallyRealModularity.potentiallyGoodReduction_holds TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds tx tg br W π hw hM v hj ng
  obtain ⟨N', i12, icomm, two⟩ := par_two h S tx tg br W π hw hM v hj h6
  have h12 : ((12 : ℕ) : NumberField.RingOfIntegers k) ∉ v.asIdeal := fun hm => h6 (by
    have e : ((12 : ℕ) : NumberField.RingOfIntegers k) = 2 * (2 * 3) := by norm_num
    rw [e] at hm
    have e6 : (6 : NumberField.RingOfIntegers k) = 2 * 3 := by norm_num
    rw [e6]
    rcases v.isPrime.mem_or_mem hm with h2 | h2
    · exact v.asIdeal.mul_mem_right _ h2
    · rcases v.isPrime.mem_or_mem h2 with h3 | h3
      · exact v.asIdeal.mul_mem_right _ h3
      · exact v.asIdeal.mul_mem_left _ h3)
  have t : Valued.v ((12 : ℕ) : x.K) = 1 := nat_v h12
  have h12P : ((12 : ℕ) : Zb) ∉ x.P := fun hm => h12 (by
    rw [← hv]; exact Ideal.mem_comap.2 (by rw [map_natCast]; exact hm))
  have comm : ∀ σ ∈ LocalInertiaGroup x.k x.P, ∀ τ ∈ LocalInertiaGroup x.k x.P, σ⁻¹ * τ⁻¹ * σ * τ ∈ LocalInertiaGroup x.k x.P := fun σ hσ τ hτ =>
    mul_mem (mul_mem (mul_mem (inv_mem hσ) (inv_mem hτ)) hσ) hτ
  show ∃ c : ℂ, ∀ s, epsPsi x (psi x) (AutomorphicRepresentationsGL.Cusp.par x π) s =
    c * (x.q : ℂ) ^ (-((((2 + 2 * (nP v : ℝ)) : ℝ) : ℂ) * s))
  have mcast : ((((2 + 2 * (nP v : ℝ)) : ℝ) : ℂ)) = (((2 + 2 * nPsi x (psi x) : ℤ) : ℂ)) := by
    push_cast; rfl
  rw [mcast]
  rcases shape z0 d2 with ⟨e, hφ, he2⟩ | ⟨e₁, e₂, hφ, h₁, h₂⟩
  · obtain ⟨⟨a, j⟩, r⟩ := e
    have j0 : j = 0 := z0 _ (by rw [hφ]; exact Multiset.mem_singleton_self _)
    subst j0
    obtain ⟨n, ρ, sm', ir, bd, ea, an, -⟩ := irr_dim a
    have n2 : n = 2 := by
      have : (n : ℂ) = 2 := an.symm.trans he2
      exact_mod_cast this
    subst n2
    let S : Set G := {g | g ∈ LocalInertiaGroup x.k x.P ∧ g ∈ Gal N'}
    have hS : ∀ g : x.W, (g : G) ∈ S → ρ g = 1 := fun g hg => eq_one_of_trace_eq_two₂ bd (by
      have := two g hg.1 hg.2
      rw [chP_apply_inertia _ hg.1, hφ] at this
      simp only [Multiset.map_singleton, Multiset.sum_singleton, Nat.cast_zero, zero_add, mul_one] at this
      rw [ea, ch, subgroupExtendByZero_of_mem₂ _ g.2] at this
      exact this)
    obtain ⟨c, hc2⟩ := I2 x ρ S sm' ir bd h12P hS (fun σ hσ => ⟨pow_mem hσ 12, i12 σ hσ⟩)
      (fun σ hσ τ hτ => ⟨comm σ hσ τ hτ, icomm σ hσ τ hτ⟩)
    refine ⟨c * (x.q : ℂ) ^ (-((((2 + 2 * nPsi x (psi x) : ℤ) : ℂ)) * r)), fun s => ?_⟩
    rw [hφ]
    show (Multiset.map _ _).prod = _
    rw [Multiset.map_singleton, Multiset.prod_singleton]
    show indecomposableEpsilon x (psi x) (a, 0) (s + r) = _
    rw [epsI_zero_eq_eps0, ea, hc2, q_pow]
  · obtain ⟨⟨a₁, j₁⟩, r₁⟩ := e₁
    obtain ⟨⟨a₂, j₂⟩, r₂⟩ := e₂
    have j1 : j₁ = 0 := z0 ((a₁, j₁), r₁) (by rw [hφ]; simp)
    have j2 : j₂ = 0 := z0 ((a₂, j₂), r₂) (by rw [hφ]; simp)
    subst j1 j2
    have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
    obtain ⟨ab₁, mu₁⟩ := one_dim a₁ h₁
    obtain ⟨ab₂, mu₂⟩ := one_dim a₂ h₂
    have val : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N' → a₁.1 g = 1 ∧ a₂.1 g = 1 := fun g gI gN => by
      have := two g gI gN
      rw [chP_apply_inertia _ gI, hφ] at this
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, Nat.cast_zero, zero_add, mul_one] at this
      have gW := (W.le x).1 gI
      exact ⟨two_one (ab₁ g gW) (ab₂ g gW) this, two_one (ab₂ g gW) (ab₁ g gW) (by rw [add_comm]; exact this)⟩
    have p12 : ∀ σ ∈ LocalInertiaGroup x.k x.P, a₁.1 σ ^ 12 = 1 ∧ a₂.1 σ ^ 12 = 1 := fun σ hσ => by
      have v := val _ (pow_mem hσ 12) (i12 σ hσ)
      have σW := (W.le x).1 hσ
      rw [mu₁ σ σW, mu₂ σ σW] at v
      exact v
    have g := (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2
    obtain ⟨c₁, hc₁⟩ := epsilon_tame_character a₁ h₁ (hcore ((a₁, 0), r₁) (by rw [hφ]; simp)) (fun σ hσ => (p12 σ hσ).1) t g
    obtain ⟨c₂, hc₂⟩ := epsilon_tame_character a₂ h₂ (hcore ((a₂, 0), r₂) (by rw [hφ]; simp)) (fun σ hσ => (p12 σ hσ).2) t g
    refine ⟨c₁ * (x.q : ℂ) ^ (-((((1 + nPsi x (psi x) : ℤ) : ℂ)) * r₁)) *
      (c₂ * (x.q : ℂ) ^ (-((((1 + nPsi x (psi x) : ℤ) : ℂ)) * r₂))), fun s => ?_⟩
    rw [hφ]
    show (Multiset.map _ _).prod = _
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    show indecomposableEpsilon x (psi x) (a₁, 0) (s + r₁) * indecomposableEpsilon x (psi x) (a₂, 0) (s + r₂) = _
    rw [epsI_zero_eq_eps0, epsI_zero_eq_eps0, hc₁, hc₂, q_pow, q_pow x c₂]
    rw [show (((2 + 2 * nPsi x (psi x) : ℤ) : ℂ)) = ((1 + nPsi x (psi x) : ℤ) : ℂ) + ((1 + nPsi x (psi x) : ℤ) : ℂ)
      by push_cast; ring, add_mul, neg_add, Complex.cpow_add _ _ (q_ne x)]
    ring
end TotallyRealModularity.PotentiallyGoodEpsilonExponent
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.WeilGroupDegreeSpan

variable {x : Pt}

def weilDegreeHom₄ (x : Pt) : x.W →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (deg x.k x.P w)
  map_one' := by
    have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
    have : deg x.k x.P (1 : G) = 0 := (W.ker x 1 (one_mem _)).1.2 (one_mem _)
    simp [this]
  map_mul' a b := by
    have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
    simp [W.mul x a a.2 b b.2]

theorem deg_zpow (w : x.W) (m : ℤ) : deg x.k x.P ((w ^ m : x.W) : G) = m * deg x.k x.P w := by
  have := map_zpow (weilDegreeHom₄ x) w m
  simp only [weilDegreeHom₄, MonoidHom.coe_mk, OneHom.coe_mk] at this
  have := congrArg Multiplicative.toAdd this
  simpa [mul_comm] using this

theorem deg_mul (a b : x.W) : deg x.k x.P ((a * b : x.W) : G) = deg x.k x.P a + deg x.k x.P b :=
  LocalCoefficients.Loc.WeilGroupRankOne.weil.mul x a a.2 b b.2

theorem deg_inv (a : x.W) : deg x.k x.P ((a⁻¹ : x.W) : G) = -deg x.k x.P a := by
  have := deg_zpow a (-1); simpa using this

def weilFrobenius₂ (x : Pt) : x.W := ⟨Phi x.k x.P, (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).1⟩

theorem deg_Fr : deg x.k x.P (weilFrobenius₂ x : G) = -1 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.1

theorem mem_inertia_iff_deg_eq_zero {w : x.W} : (w : G) ∈ LocalInertiaGroup x.k x.P ↔ deg x.k x.P w = 0 :=
  ((LocalCoefficients.Loc.WeilGroupRankOne.weil.ker x w w.2).1).symm

theorem gen_W (w : x.W) : ∃ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P ∧ w = σ * weilFrobenius₂ x ^ (-deg x.k x.P w) := by
  refine ⟨w * weilFrobenius₂ x ^ (deg x.k x.P w), mem_inertia_iff_deg_eq_zero.2 ?_, ?_⟩
  · rw [deg_mul, deg_zpow, deg_Fr]; ring
  · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

theorem conj_mem_inertia₆ {σ : x.W} (h : (σ : G) ∈ LocalInertiaGroup x.k x.P) (w : x.W) : ((w⁻¹ * σ * w : x.W) : G) ∈ LocalInertiaGroup x.k x.P := by
  rw [mem_inertia_iff_deg_eq_zero, deg_mul, deg_mul, deg_inv, mem_inertia_iff_deg_eq_zero.1 h]; ring

def lineStabilizer (ρ : x.W →* Mat 2 ℂ) (L : Submodule ℂ (Fin 2 → ℂ)) : Submonoid x.W where
  carrier := {w | ∀ u ∈ L, ρ w *ᵥ u ∈ L}
  mul_mem' {a b} ha hb u hu := by rw [map_mul, ← Matrix.mulVec_mulVec]; exact ha _ (hb u hu)
  one_mem' u hu := by rw [map_one, Matrix.one_mulVec]; exact hu

theorem mem_stab {ρ : x.W →* Mat 2 ℂ} {v : Fin 2 → ℂ} {w : x.W} (h : ρ w *ᵥ v ∈ Submodule.span ℂ {v}) :
    w ∈ lineStabilizer ρ (Submodule.span ℂ {v}) := fun u hu => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
  rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a h

theorem zpow_stab {M : Submonoid x.W} {g : x.W} (h1 : g ∈ M) (h2 : g⁻¹ ∈ M) (m : ℤ) : g ^ m ∈ M := by
  induction m using Int.induction_on with
  | zero => simpa using M.one_mem
  | succ n ih => rw [zpow_add_one]; exact M.mul_mem ih h1
  | pred n ih => rw [zpow_sub_one]; exact M.mul_mem ih h2

theorem stab_false {ρ : x.W →* Mat 2 ℂ} (ir : Irred ρ) {v : Fin 2 → ℂ} (v0 : v ≠ 0)
    (hI : ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ *ᵥ v ∈ Submodule.span ℂ {v})
    (h1 : ρ (weilFrobenius₂ x) *ᵥ v ∈ Submodule.span ℂ {v}) (h2 : ρ (weilFrobenius₂ x)⁻¹ *ᵥ v ∈ Submodule.span ℂ {v}) : False := by
  set L := Submodule.span ℂ {v}
  have all : ∀ w : x.W, w ∈ lineStabilizer ρ L := fun w => by
    obtain ⟨σ, hσ, e⟩ := gen_W w
    rw [e]
    exact (lineStabilizer ρ L).mul_mem (mem_stab (hI σ hσ)) (zpow_stab (mem_stab h1) (mem_stab h2) _)
  rcases ir.2 L (fun g u hu => all g u hu) with h | h
  · exact v0 ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_span_singleton_self v))
  · have : Module.finrank ℂ L = 1 := finrank_span_singleton v0
    rw [h, finrank_top] at this
    simp at this

theorem exists_eigenvector_two_by_two (M : Mat 2 ℂ) : ∃ (c : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ M *ᵥ v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  exact ⟨c, v, hv.2, by rw [← Matrix.mulVecLin_apply]; exact hv.apply_eq_smul⟩

theorem inv_v {M N : Mat 2 ℂ} (h : N * M = 1) {c : ℂ} {v : Fin 2 → ℂ} (v0 : v ≠ 0) (hv : M *ᵥ v = c • v) :
    c ≠ 0 ∧ N *ᵥ v = c⁻¹ • v := by
  have e : v = c • (N *ᵥ v) := by
    calc v = (N * M) *ᵥ v := by rw [h, Matrix.one_mulVec]
      _ = c • (N *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have c0 : c ≠ 0 := fun h0 => v0 (by rw [e, h0, zero_smul])
  refine ⟨c0, ?_⟩
  calc N *ᵥ v = c⁻¹ • (c • (N *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
    _ = c⁻¹ • v := by rw [← e]

theorem span_of {v u : Fin 2 → ℂ} {c : ℂ} (h : u = c • v) : u ∈ Submodule.span ℂ {v} :=
  Submodule.mem_span_singleton.2 ⟨c, h.symm⟩

theorem mat_eq_of_mulVec {M : Mat 2 ℂ} (h : ∀ u : Fin 2 → ℂ, M *ᵥ u = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

end TotallyRealModularity.WeilGroupDegreeSpan
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.FrobeniusConjugationClifford
open TotallyRealModularity.WeilGroupDegreeSpan

variable {x : Pt}

theorem inv_frob_mul (ρ : x.W →* Mat 2 ℂ) : ρ (weilFrobenius₂ x)⁻¹ * ρ (weilFrobenius₂ x) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem frob_mul_inv (ρ : x.W →* Mat 2 ℂ) : ρ (weilFrobenius₂ x) * ρ (weilFrobenius₂ x)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem nonscalar {ρ : x.W →* Mat 2 ℂ} (ir : Irred ρ) :
    ∃ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P ∧ ∀ c : ℂ, ρ σ ≠ c • 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, v, v0, hv⟩ := exists_eigenvector_two_by_two (ρ (weilFrobenius₂ x))
  obtain ⟨-, hvi⟩ := inv_v (inv_frob_mul ρ) v0 hv
  refine stab_false ir v0 (fun σ hσ => ?_) (span_of hv) (span_of hvi)
  obtain ⟨d, hd⟩ := hc σ hσ
  exact span_of (c := d) (by rw [hd, Matrix.smul_mulVec, Matrix.one_mulVec])

theorem common {ρ : x.W →* Mat 2 ℂ}
    (hc : ∀ σ τ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → (τ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ * ρ τ = ρ τ * ρ σ) {σ₀ : x.W}
    (h0 : (σ₀ : G) ∈ LocalInertiaGroup x.k x.P) (hns : ∀ c : ℂ, ρ σ₀ ≠ c • 1) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ *ᵥ v ∈ Submodule.span ℂ {v} := by
  obtain ⟨α, v, v0, hv⟩ := exists_eigenvector_two_by_two (ρ σ₀)
  set B := ρ σ₀ - α • (1 : Mat 2 ℂ)
  set K := LinearMap.ker B.mulVecLin
  have kv : ∀ u, u ∈ K ↔ B *ᵥ u = 0 := fun u => by simp [K]
  have hvK : v ∈ K := (kv v).2 (by rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self])
  have Ktop : K ≠ ⊤ := fun h => hns α (by
    have : B = 0 := mat_eq_of_mulVec fun u => (kv u).1 (h ▸ Submodule.mem_top)
    exact sub_eq_zero.1 this)
  have le : Submodule.span ℂ {v} ≤ K := (Submodule.span_singleton_le_iff_mem _ _).2 hvK
  have eq : Submodule.span ℂ {v} = K := by
    refine Submodule.eq_of_le_of_finrank_eq le ?_
    have h1 := Submodule.finrank_lt Ktop
    have h2 := Submodule.finrank_mono le
    rw [finrank_span_singleton v0] at h2 ⊢
    rw [Module.finrank_fin_fun] at h1
    omega
  refine ⟨v, v0, fun σ hσ => ?_⟩
  rw [eq, kv]
  have cm : B * ρ σ = ρ σ * B := by
    simp only [B, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc σ₀ σ h0 hσ]
  rw [Matrix.mulVec_mulVec, cm, ← Matrix.mulVec_mulVec, (kv v).1 hvK, Matrix.mulVec_zero]

theorem tr_basis (M : Mat 2 ℂ) (b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ)) :
    M.trace = b.repr (M *ᵥ b 0) 0 + b.repr (M *ᵥ b 1) 1 := by
  have h1 : M.trace = LinearMap.trace ℂ _ (Matrix.toLin' M) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [h1, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]

theorem mul_frobenius_eq_frobenius_mul_conj (ρ : x.W →* Mat 2 ℂ) (w : x.W) : ρ w * ρ (weilFrobenius₂ x) = ρ (weilFrobenius₂ x) * ρ ((weilFrobenius₂ x)⁻¹ * w * weilFrobenius₂ x) := by
  rw [← map_mul, ← map_mul]; congr 1; group

theorem deg_conj (w : x.W) : deg x.k x.P (((weilFrobenius₂ x)⁻¹ * w * weilFrobenius₂ x : x.W) : G) = deg x.k x.P w := by
  rw [TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, deg_inv]; ring

theorem clifford {ρ : x.W →* Mat 2 ℂ} (ir : Irred ρ) (h12 : ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ ^ 12 = 1)
    (hc : ∀ σ τ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → (τ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ * ρ τ = ρ τ * ρ σ) :
    ∃ χ : x.W → ℂ, (∀ a b : x.W, Even (deg x.k x.P a) → Even (deg x.k x.P b) → χ (a * b) = χ a * χ b) ∧
      (∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → χ σ ^ 12 = 1) ∧ (∃ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P ∧ χ σ ≠ 1) ∧
      (∀ w : x.W, Even (deg x.k x.P w) → ρ w = 1 → χ w = 1) ∧
      ∀ w : x.W, (ρ w).trace = if Even (deg x.k x.P w) then χ w + χ ((weilFrobenius₂ x)⁻¹ * w * weilFrobenius₂ x) else 0 := by
  obtain ⟨σ₀, h0, hns⟩ := nonscalar ir
  obtain ⟨v, v0, hv⟩ := common hc h0 hns
  set C := ρ (weilFrobenius₂ x) with hC
  set v₂ := C *ᵥ v with hv₂
  let co : Mat 2 ℂ → ℂ := fun M =>
    if h : M *ᵥ v ∈ Submodule.span ℂ {v} then (Submodule.mem_span_singleton.1 h).choose else 0
  have co_spec : ∀ M : Mat 2 ℂ, M *ᵥ v ∈ Submodule.span ℂ {v} → M *ᵥ v = co M • v := fun M h => by
    simp only [co, dif_pos h]; exact (Submodule.mem_span_singleton.1 h).choose_spec.symm
  have hind : v₂ ∉ Submodule.span ℂ {v} := fun h => by
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 h
    obtain ⟨-, hi⟩ := inv_v (inv_frob_mul ρ) v0 hc'.symm
    exact stab_false ir v0 hv (span_of hc'.symm) (span_of hi)
  have hli : LinearIndependent ℂ ![v, v₂] := LinearIndependent.pair_iff.2 fun s t hst => by
    by_cases ht : t = 0
    · subst ht; rw [zero_smul, add_zero] at hst; exact ⟨(smul_eq_zero.1 hst).resolve_right v0, rfl⟩
    · exact absurd (span_of (c := -(s / t)) (by
        have e : t • v₂ = -(s • v) := eq_neg_of_add_eq_zero_right hst
        calc v₂ = t⁻¹ • (t • v₂) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = -(s / t) • v := by rw [e, smul_neg, smul_smul, neg_smul, div_eq_inv_mul])) hind
  have pair : ∀ a c : ℂ, a • v + c • v₂ = 0 → a = 0 ∧ c = 0 := LinearIndependent.pair_iff.1 hli
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  have b0 : b 0 = v := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have b1 : b 1 = v₂ := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have span2 : ∀ u : Fin 2 → ℂ, ∃ a c : ℂ, u = a • v + c • v₂ := fun u =>
    ⟨b.repr u 0, b.repr u 1, by rw [← b0, ← b1]; conv_lhs => rw [← b.sum_repr u]; rw [Fin.sum_univ_two]⟩
  have onv₂ : ∀ w : x.W, ρ ((weilFrobenius₂ x)⁻¹ * w * weilFrobenius₂ x) *ᵥ v ∈ Submodule.span ℂ {v} →
      ρ w *ᵥ v₂ = co (ρ ((weilFrobenius₂ x)⁻¹ * w * weilFrobenius₂ x)) • v₂ := fun w h => by
    rw [hv₂, Matrix.mulVec_mulVec, mul_frobenius_eq_frobenius_mul_conj, ← Matrix.mulVec_mulVec, co_spec _ h, Matrix.mulVec_smul]
  have cI : ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → ((weilFrobenius₂ x)⁻¹ * σ * weilFrobenius₂ x : x.W) ∈ {w : x.W | (w : G) ∈ LocalInertiaGroup x.k x.P} :=
    fun σ hσ => conj_mem_inertia₆ hσ _
  obtain ⟨σ₁, h1, hne⟩ : ∃ σ₁ : x.W, (σ₁ : G) ∈ LocalInertiaGroup x.k x.P ∧ co (ρ σ₁) ≠ co (ρ ((weilFrobenius₂ x)⁻¹ * σ₁ * weilFrobenius₂ x)) := by
    by_contra hcon
    push Not at hcon
    refine hns (co (ρ σ₀)) (sub_eq_zero.1 (mat_eq_of_mulVec fun u => ?_))
    obtain ⟨a, c, rfl⟩ := span2 u
    rw [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, co_spec _ (hv σ₀ h0),
      onv₂ σ₀ (hv _ (cI σ₀ h0)), ← hcon σ₀ h0, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [smul_add, smul_smul, mul_comm, sub_self]
  set α := co (ρ σ₁)
  set β := co (ρ ((weilFrobenius₂ x)⁻¹ * σ₁ * weilFrobenius₂ x))
  have s1v : ρ σ₁ *ᵥ v = α • v := co_spec _ (hv σ₁ h1)
  have s1v₂ : ρ σ₁ *ᵥ v₂ = β • v₂ := onv₂ σ₁ (hv _ (cI σ₁ h1))
  set u := C *ᵥ v₂ with hu0
  set γ := co (ρ ((weilFrobenius₂ x)⁻¹ * ((weilFrobenius₂ x)⁻¹ * σ₁ * weilFrobenius₂ x) * weilFrobenius₂ x))
  have hu : ρ σ₁ *ᵥ u = γ • u := by
    rw [hu0, Matrix.mulVec_mulVec, mul_frobenius_eq_frobenius_mul_conj, ← Matrix.mulVec_mulVec, onv₂ _ (hv _ (cI _ (cI σ₁ h1))),
      Matrix.mulVec_smul]
  obtain ⟨a, c, hac⟩ := span2 u
  have key : (a * α - γ * a) • v + (c * β - γ * c) • v₂ = 0 := by
    have e1 := hu
    rw [hac, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, s1v, s1v₂] at e1
    calc (a * α - γ * a) • v + (c * β - γ * c) • v₂ = (a • α • v + c • β • v₂) - γ • (a • v + c • v₂) := by
          simp only [sub_smul, mul_smul, smul_add]; abel
      _ = 0 := by rw [e1, sub_self]
  obtain ⟨ha, hc0⟩ := pair _ _ key
  have c0 : c = 0 := by
    by_contra cne
    have bg : β = γ := by
      have : c * (β - γ) = 0 := by rw [mul_sub]; linear_combination hc0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left cne)
    have a0 : a = 0 := by
      have : a * (α - β) = 0 := by rw [bg, mul_sub]; linear_combination ha
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    rw [a0, zero_smul, zero_add] at hac
    apply hind
    refine span_of (c := c) ?_
    have z : C *ᵥ (v₂ - c • v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← hv₂, ← hu0, hac, sub_self]
    have := congrArg (ρ (weilFrobenius₂ x)⁻¹ *ᵥ ·) z
    simp only [Matrix.mulVec_mulVec, hC, inv_frob_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact sub_eq_zero.1 this
  rw [c0, zero_smul, add_zero] at hac
  have hF2 : ρ (weilFrobenius₂ x ^ 2) *ᵥ v = a • v := by
    rw [pow_two, map_mul, ← Matrix.mulVec_mulVec, ← hC, ← hv₂, ← hu0, hac]
  obtain ⟨-, hinv⟩ := inv_v (N := ρ (weilFrobenius₂ x ^ 2)⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one]) v0 hF2
  have ev : ∀ w : x.W, Even (deg x.k x.P w) → ρ w *ᵥ v ∈ Submodule.span ℂ {v} := fun w hw => by
    obtain ⟨σ, hσ, e⟩ := gen_W w
    obtain ⟨n, hn⟩ := hw
    have e2 : weilFrobenius₂ x ^ (-deg x.k x.P w) = (weilFrobenius₂ x ^ 2) ^ (-n) := by
      rw [hn, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    have hm : w ∈ lineStabilizer ρ (Submodule.span ℂ {v}) := by
      rw [e, e2]
      exact (lineStabilizer ρ _).mul_mem (mem_stab (hv σ hσ)) (zpow_stab (mem_stab (span_of hF2)) (mem_stab (span_of hinv)) _)
    exact hm v (Submodule.mem_span_singleton_self v)
  have hχ : ∀ w : x.W, Even (deg x.k x.P w) → ρ w *ᵥ v = co (ρ w) • v := fun w hw => co_spec _ (ev w hw)
  have ev0 : ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → Even (deg x.k x.P σ) := fun σ hσ => by rw [mem_inertia_iff_deg_eq_zero.1 hσ]; exact ⟨0, rfl⟩
  have sv : ∀ {c d : ℂ}, c • v = d • v → c = d := fun {c d} h => by
    have : (c - d) • v = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right v0)
  refine ⟨fun w => co (ρ w), fun a' b' ha' hb' => ?_, fun σ hσ => ?_, ?_, fun w hw h1' => ?_, fun w => ?_⟩
  · have hab : Even (deg x.k x.P ((a' * b' : x.W) : G)) := by rw [TotallyRealModularity.WeilGroupDegreeSpan.deg_mul]; exact ha'.add hb'
    refine sv ?_
    rw [← hχ _ hab, map_mul, ← Matrix.mulVec_mulVec, hχ _ hb', Matrix.mulVec_smul, hχ _ ha', smul_smul, mul_comm]
  · show co (ρ σ) ^ 12 = 1
    have e := TotallyRealModularity.TameConductorBound.mulVec_pow (hχ σ (ev0 σ hσ)) 12
    rw [h12 σ hσ, Matrix.one_mulVec] at e
    exact sv (by rw [one_smul]; exact e.symm)
  · by_contra hcon
    push Not at hcon
    exact hne ((hcon σ₁ h1).trans (hcon _ (cI σ₁ h1)).symm)
  · show co (ρ w) = 1
    have e := hχ w hw
    have e' : ρ w *ᵥ v = v := by rw [h1', Matrix.one_mulVec]
    rw [e'] at e
    exact sv (by rw [one_smul]; exact e.symm)
  · rw [tr_basis (ρ w) b, b0, b1]
    split_ifs with hw
    · have hc' : Even (deg x.k x.P (((weilFrobenius₂ x)⁻¹ * w * weilFrobenius₂ x : x.W) : G)) := by rw [deg_conj]; exact hw
      rw [hχ w hw, onv₂ w (ev _ hc'), ← b0, ← b1, map_smul, map_smul, b.repr_self, b.repr_self]
      simp
    · have o1 : Even (deg x.k x.P (((weilFrobenius₂ x)⁻¹ * (w * (weilFrobenius₂ x)⁻¹) * weilFrobenius₂ x : x.W) : G)) := by
        rw [deg_conj, TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, deg_inv, deg_Fr]; simpa [Int.even_add_one] using hw
      have o2 : Even (deg x.k x.P ((w * weilFrobenius₂ x : x.W) : G)) := by
        rw [TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, deg_Fr, ← sub_eq_add_neg]; exact Int.even_sub_one.2 hw
      have r1 : ρ w *ᵥ v = co (ρ ((weilFrobenius₂ x)⁻¹ * (w * (weilFrobenius₂ x)⁻¹) * weilFrobenius₂ x)) • v₂ := by
        rw [show ρ w = ρ (w * (weilFrobenius₂ x)⁻¹) * C by rw [hC, ← map_mul, inv_mul_cancel_right], ← Matrix.mulVec_mulVec,
          ← hv₂, onv₂ _ (ev _ o1)]
      have r2 : ρ w *ᵥ v₂ = co (ρ (w * weilFrobenius₂ x)) • v := by
        rw [hv₂, Matrix.mulVec_mulVec, hC, ← map_mul, hχ _ o2]
      rw [r1, r2, ← b0, ← b1, map_smul, map_smul, b.repr_self, b.repr_self]
      simp
end TotallyRealModularity.FrobeniusConjugationClifford
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.UnramifiedQuadraticInduction
open TotallyRealModularity.WeilGroupDegreeSpan

theorem ind_eq {x y : Pt} (hy : ∀ g ∈ x.W, g ∈ y.W ↔ Even (deg x.k x.P g)) (F : G → ℂ)
    (hc : ∀ h ∈ y.W, ∀ g, F (h⁻¹ * g * h) = F g) :
    ∀ g ∈ x.W, induceCharacter x.W y.W F g = F g + F ((weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x) := by
  intro g hg
  rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg]
  set H := y.W.subgroupOf x.W
  let mk : x.W → x.W ⧸ H := QuotientGroup.mk
  have memH : ∀ a : x.W, a ∈ H ↔ Even (deg x.k x.P a) := fun a => by
    rw [Subgroup.mem_subgroupOf]; exact hy a a.2
  have oddF : ¬ Even (deg x.k x.P (weilFrobenius₂ x : G)) := by rw [deg_Fr]; decide
  have hne : mk 1 ≠ mk (weilFrobenius₂ x) := fun e => oddF (by
    have := (memH _).1 (QuotientGroup.eq.1 e); simpa using this)
  have hall : ∀ c : x.W ⧸ H, c = mk 1 ∨ c = mk (weilFrobenius₂ x) := fun c => by
    induction c using QuotientGroup.induction_on with
    | H a =>
      by_cases ha : Even (deg x.k x.P a)
      · left; exact QuotientGroup.eq.2 ((memH _).2 (by rw [mul_one, TotallyRealModularity.WeilGroupDegreeSpan.deg_inv]; exact ha.neg))
      · right
        refine QuotientGroup.eq.2 ((memH _).2 ?_)
        rw [TotallyRealModularity.WeilGroupDegreeSpan.deg_mul, TotallyRealModularity.WeilGroupDegreeSpan.deg_inv, deg_Fr, show -deg x.k x.P (a : G) + -1 = -(deg x.k x.P a + 1) by ring]
        exact (Int.even_add_one.2 ha).neg
  set f : x.W ⧸ H → ℂ := fun c => F (((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W)) : G)
  have hs : Function.support f ⊆ ↑({mk 1, mk (weilFrobenius₂ x)} : Finset (x.W ⧸ H)) := fun c _ => by
    rcases hall c with h | h <;> simp [h]
  rw [finsum_eq_sum_of_support_subset f hs, Finset.sum_pair hne]
  have ev : ∀ a : x.W, ∃ h : x.W, (h : G) ∈ y.W ∧ (mk a).out = a * h := fun a => by
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul H a
    exact ⟨h, Subgroup.mem_subgroupOf.1 h.2, eh⟩
  obtain ⟨h1, hh1, e1⟩ := ev 1
  obtain ⟨h2, hh2, e2⟩ := ev (weilFrobenius₂ x)
  congr 1
  · show F (((mk 1).out⁻¹ * ⟨g, hg⟩ * (mk 1).out : x.W) : G) = F g
    rw [e1, one_mul]
    exact hc _ hh1 g
  · show F (((mk (weilFrobenius₂ x)).out⁻¹ * ⟨g, hg⟩ * (mk (weilFrobenius₂ x)).out : x.W) : G) = F ((weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x)
    rw [e2]
    have : ((((weilFrobenius₂ x * h2)⁻¹ * ⟨g, hg⟩ * (weilFrobenius₂ x * h2)) : x.W) : G) = (h2 : G)⁻¹ * ((weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x) * h2 := by
      push_cast; group
    rw [this]
    exact hc _ hh2 _

theorem cpow_sq (q : ℕ) (z : ℂ) : ((q ^ 2 : ℕ) : ℂ) ^ z = (q : ℂ) ^ (2 * z) := by
  rw [Complex.cpow_mul]
  · push_cast; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  · have : (Complex.log (q : ℂ)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_im]
    rw [Complex.mul_im, this]; simp [Real.pi_pos]
  · have : (Complex.log (q : ℂ)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_im]
    rw [Complex.mul_im, this]; simp [Real.pi_pos.le]

theorem epsilon_quasiCharacter_eq_tate (x : Pt) {μ : x.Kˣ →* ℂˣ} (hμ : Continuous μ) {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) (s : ℂ) :
    deligneEpsilon x ψ (sd x ψ) (chQ x μ * nrm x.k x.P s) =
      tate x μ ψ (sd x ψ) * (x.q : ℂ) ^ (-(((WeilDeligneTheory.cond x μ + nPsi x ψ : ℤ) : ℂ) * s)) := by
  have I := E.isEps ClassFieldsTheory.deligne41
  rw [← E.character_mul_normQuasicharacter LocalCoefficients.Loc.WeilGroupRankOne.rc, I.one x ψ _ _ g (LocalCoefficients.Loc.WeilGroupRankOne.psi.sd x ψ g).1 (hμ.mul (E.continuous_normQuasicharacter s)), E.tate_mul_normQuasicharacter,
    TotallyRealModularity.TameEpsilonFactor.cpow_q]
  congr 2; push_cast; ring

theorem valuation_natCast_eq_one₂ (y : Pt) {n : ℕ} (h : ((n : ℕ) : Zb) ∉ y.P) : Valued.v ((n : ℕ) : y.K) = 1 := by
  have hv : ((n : ℕ) : NumberField.RingOfIntegers y.k) ∉ y.v.asIdeal := fun hm => h (by
    rw [← y.ov] at hm; have := Ideal.mem_comap.1 hm; rwa [map_natCast] at this)
  have e : ((n : ℕ) : y.v.adicCompletion y.k) = algebraMap y.k (y.v.adicCompletion y.k)
      (algebraMap (NumberField.RingOfIntegers y.k) y.k n) := by simp
  show Valued.v ((n : ℕ) : y.v.adicCompletion y.k) = 1
  rw [e, WeilDeligneTheory.F.val_alg, y.v.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2 hv

theorem nrm_eq {x y : Pt} (hq : y.q = x.q ^ 2) (hd : ∀ g ∈ y.W, deg x.k x.P g = 2 * deg y.k y.P g) (s : ℂ) {g : G}
    (hg : g ∈ y.W) : nrm y.k y.P s g = nrm x.k x.P s g := by
  show (y.q : ℂ) ^ _ = (x.q : ℂ) ^ _
  rw [hq, cpow_sq, hd g hg]; push_cast; ring_nf

theorem nrm_conj (x : Pt) (s : ℂ) {g : G} (hg : g ∈ x.W) : nrm x.k x.P s ((weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x) = nrm x.k x.P s g := by
  have := TotallyRealModularity.FrobeniusConjugationClifford.deg_conj (x := x) ⟨g, hg⟩
  simp only [nrm]
  push_cast at this
  rw [this]

def unramifiedQuadraticRep (x : Pt) : x.W →* Mat 1 ℂ where
  toFun w := Matrix.of fun _ _ => (-1 : ℂ) ^ deg x.k x.P w
  map_one' := by
    ext i j; fin_cases i; fin_cases j
    simp [(LocalCoefficients.Loc.WeilGroupRankOne.weil.ker x 1 (one_mem _)).1.2 (one_mem _)]
  map_mul' a b := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Subgroup.coe_mul]
    rw [LocalCoefficients.Loc.WeilGroupRankOne.weil.mul x _ a.2 _ b.2, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

theorem epsilon_unramified_character (x : Pt) {θ : G → ℂ} (hθ : IsCh x.k x.P 1 θ) (hu : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = 1) :
    ∃ c : ℂ, ∀ s, deligneEpsilon x (psi x) (sd x (psi x)) (θ * nrm x.k x.P s) = c * (x.q : ℂ) ^ (-((nPsi x (psi x) : ℂ) * s)) := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  obtain ⟨μ, hμ, eμ⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 x θ).1 hθ
  have c0 : WeilDeligneTheory.cond x μ = 0 := (ClassFieldsTheory.H.cond_zero hμ).2 fun u hu' => by
    obtain ⟨w, rfl⟩ := LocalCoefficients.Loc.WeilGroupRankOne.rc.surj x u
    have d0 : deg x.k x.P w = 0 := by
      have := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu'; rw [LocalCoefficients.Loc.od_recL_eq_neg_deg] at this; omega
    have hI : (w : G) ∈ LocalInertiaGroup x.k x.P := (W.ker x w w.2).1.1 d0
    have := hu _ hI
    rw [eμ, chQ, subgroupExtendByZero_of_mem₂ _ w.2] at this
    exact Units.ext this
  refine ⟨tate x μ (psi x) (sd x (psi x)), fun s => ?_⟩
  rw [eμ, epsilon_quasiCharacter_eq_tate x hμ (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2, c0]
  congr 2; push_cast; ring

theorem isCh_mul_norm {x : Pt} {θ : G → ℂ} (h : IsCh x.k x.P 1 θ) (s : ℂ) : IsCh x.k x.P 1 (θ * nrm x.k x.P s) := by
  obtain ⟨μ, hμ, rfl⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 x θ).1 h
  rw [← E.character_mul_normQuasicharacter LocalCoefficients.Loc.WeilGroupRankOne.rc]
  exact (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 x _).2 ⟨_, hμ.mul (E.continuous_normQuasicharacter s), rfl⟩

theorem isCh_trivial₂ (x : Pt) : IsCh x.k x.P 1 (triv x.W) := (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 x _).2 ⟨1, continuous_const, rfl⟩

theorem isCh_unramifiedQuadratic (x : Pt) : IsCh x.k x.P 1 (ch (unramifiedQuadraticRep x)) := ⟨unramifiedQuadraticRep x, ⟨x.k, x.fd, fun g hg _ => by
  ext i j; fin_cases i; fin_cases j
  simp [unramifiedQuadraticRep, (LocalCoefficients.Loc.WeilGroupRankOne.weil.ker x g g.2).1.2 hg]⟩, rfl⟩

theorem norm_conj_weil (x : Pt) (s : ℂ) {h g : G} (hh : h ∈ x.W) (hg : g ∈ x.W) :
    nrm x.k x.P s (h⁻¹ * g * h) = nrm x.k x.P s g := by
  have e : deg x.k x.P (h⁻¹ * g * h) = deg x.k x.P g := by
    have h1 := TotallyRealModularity.WeilGroupDegreeSpan.deg_mul (x := x) (⟨h, hh⟩⁻¹ * ⟨g, hg⟩) ⟨h, hh⟩
    have h2 := TotallyRealModularity.WeilGroupDegreeSpan.deg_mul (x := x) (⟨h, hh⟩⁻¹) ⟨g, hg⟩
    have h3 := TotallyRealModularity.WeilGroupDegreeSpan.deg_inv (x := x) ⟨h, hh⟩
    push_cast at h1 h2 h3
    rw [h1, h2, h3]; ring
  simp only [nrm]; rw [e]
end TotallyRealModularity.UnramifiedQuadraticInduction
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PotGoodIrreducibleCase
open TotallyRealModularity.WeilGroupDegreeSpan TotallyRealModularity.UnramifiedQuadraticInduction

theorem epsilonIrreducibleRankTwo_holds : TotallyRealModularity.PotentiallyGoodEpsilonExponent.EpsilonIrreducibleRankTwo := by
  intro x ρ S sm ir bd h12P hS hpow hcomm
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  have Ps := LocalCoefficients.Loc.WeilGroupRankOne.psi
  have I := E.isEps ClassFieldsTheory.deligne41
  have IIW : ∀ {g}, g ∈ LocalInertiaGroup x.k x.P → g ∈ x.W := fun h => (W.le x).1 h
  have h12' : ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ ^ 12 = 1 := fun σ hσ => by
    rw [← map_pow]; exact hS _ (by rw [Subgroup.coe_pow]; exact hpow σ hσ)
  have hc' : ∀ σ τ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → (τ : G) ∈ LocalInertiaGroup x.k x.P → ρ σ * ρ τ = ρ τ * ρ σ :=
    fun σ τ hσ hτ => by
    have e : ρ (σ⁻¹ * τ⁻¹ * σ * τ) = 1 := hS _ (by push_cast; exact hcomm σ hσ τ hτ)
    calc ρ σ * ρ τ = ρ (τ * σ * (σ⁻¹ * τ⁻¹ * σ * τ)) := by rw [← map_mul]; congr 1; group
      _ = ρ τ * ρ σ := by rw [map_mul, e, mul_one, map_mul]
  obtain ⟨χ, hmul, hχ12, ⟨σr, hσr, hχr⟩, hsm, htr⟩ := TotallyRealModularity.FrobeniusConjugationClifford.clifford ir h12' hc'
  obtain ⟨y, hle, hq, hyx, hyW, hdeg⟩ := TotallyRealModularity.RootsOfUnityModPrime.quad_pt x
  have evy : ∀ w : y.W, Even (deg x.k x.P (w : G)) := fun w => (hyW w (hyx w.2)).1 w.2
  let ι : y.W → x.W := fun w => ⟨w, hyx w.2⟩
  have χ1 : χ 1 = 1 := hsm 1 (by
    show Even (deg x.k x.P (1 : G)); rw [(W.ker x 1 (one_mem _)).1.2 (one_mem _)]; exact ⟨0, rfl⟩) (map_one ρ)
  let ρy : y.W →* Mat 1 ℂ :=
    { toFun := fun w => Matrix.of fun _ _ => χ (ι w)
      map_one' := by
        ext i j; fin_cases i; fin_cases j
        show χ ⟨1, _⟩ = (1 : Mat 1 ℂ) 0 0
        rw [Matrix.one_apply_eq]; exact χ1
      map_mul' := fun a b => by
        ext i j; fin_cases i; fin_cases j
        show χ ⟨(a * b : y.W), _⟩ = _
        rw [Matrix.mul_apply, Fin.sum_univ_one]
        exact hmul (ι a) (ι b) (evy a) (evy b) }
  have IIyx : ∀ {g}, g ∈ LocalInertiaGroup y.k y.P → g ∈ LocalInertiaGroup x.k x.P := fun hg => ⟨by rw [hle.2]; exact hg.1, Gal_anti hle.1 hg.2⟩
  have IIxy : ∀ {g}, g ∈ LocalInertiaGroup x.k x.P → g ∈ y.W := fun hg => (hyW _ (IIW hg)).2 (by
    rw [(W.ker x _ (IIW hg)).1.2 hg]; exact ⟨0, rfl⟩)
  have IIxy' : ∀ {g}, g ∈ LocalInertiaGroup x.k x.P → g ∈ LocalInertiaGroup y.k y.P := fun hg => ⟨by rw [← hle.2]; exact hg.1, ((W.le y).2 (IIxy hg)).2⟩
  have smy : Smooth ρy := by
    obtain ⟨N, fN, hN⟩ := sm
    refine ⟨N, fN, fun g hgI hgN => ?_⟩
    ext i j; fin_cases i; fin_cases j
    show χ (ι g) = (1 : Mat 1 ℂ) 0 0
    rw [Matrix.one_apply_eq]
    exact hsm _ (evy g) (hN (ι g) (IIyx hgI) hgN)
  set θy := ch ρy with hθy
  have θy_in : ∀ {g} (h : g ∈ y.W), θy g = χ ⟨g, hyx h⟩ := fun h => by
    rw [hθy, ch, subgroupExtendByZero_of_mem₂ _ h, Matrix.trace_fin_one]; rfl
  have θy_out : ∀ {g}, g ∉ y.W → θy g = 0 := fun h => by rw [hθy, ch, subgroupExtendByZero₃, dif_neg h]
  obtain ⟨μ, hμ, eμ⟩ := (R.ch1 y θy).1 ⟨ρy, smy, rfl⟩
  have μrec : ∀ w : y.W, (μ (weilReciprocityMap y w) : ℂ) = θy w := fun w => by rw [eμ, chQ, subgroupExtendByZero_of_mem₂ _ w.2]
  have c0 : WeilDeligneTheory.cond y μ ≠ 0 := fun c => hχr (by
    have hw := IIxy hσr
    have d0 : deg y.k y.P (σr : G) = 0 := (W.ker y _ hw).1.2 (IIxy' hσr)
    have u1 := (ClassFieldsTheory.H.cond_zero hμ).1 c (weilReciprocityMap y ⟨σr, hw⟩) (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (by rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, d0]; rfl))
    have := μrec ⟨σr, hw⟩
    rw [u1, Units.val_one, θy_in hw] at this
    exact this.symm)
  have p12 : ∀ u : y.Kˣ, Valued.v (u : y.K) = 1 → μ u ^ 12 = 1 := fun u hu => by
    obtain ⟨w, rfl⟩ := R.surj y u
    rw [R.val] at hu
    have d0 : deg y.k y.P w = 0 := WithZero.exp_injective (hu.trans WithZero.exp_zero.symm)
    have hI := IIyx ((W.ker y w w.2).1.1 d0)
    have e := hχ12 (ι w) hI
    ext
    rw [Units.val_pow_eq_pow_val, μrec, θy_in w.2]
    simpa using e
  have c1 : WeilDeligneTheory.cond y μ = 1 :=
    le_antisymm (TotallyRealModularity.TameConductorBound.cond_le_one hμ p12 (valuation_natCast_eq_one₂ y (by rw [← hle.2]; exact h12P))) (by omega)
  set ψ' := psi y with hψ'
  have g' : GoodPsi y ψ' := (Ps.std y).2
  have gx : GoodPsi x (psi x) := (Ps.std x).2
  have hθ : ∀ s, IsCh y.k y.P 1 (θy * nrm y.k y.P s) := fun s => isCh_mul_norm ⟨ρy, smy, rfl⟩ s
  have h1y : ∀ s, IsCh y.k y.P 1 (triv y.W * nrm y.k y.P s) := fun s => isCh_mul_norm (isCh_trivial₂ y) s
  have trivy_in : ∀ {g}, g ∈ y.W → triv y.W g = 1 := fun h => by rw [triv, subgroupExtendByZero_of_mem₂ _ h]
  have trivy_out : ∀ {g}, g ∉ y.W → triv y.W g = 0 := fun h => by rw [triv, subgroupExtendByZero₃, dif_neg h]
  have conj_in : ∀ {h g : G}, h ∈ y.W → (h⁻¹ * g * h ∈ y.W ↔ g ∈ y.W) := fun {h g} hh =>
    ⟨fun hc => by simpa [mul_assoc] using mul_mem (mul_mem hh hc) (inv_mem hh),
     fun hg => mul_mem (mul_mem (inv_mem hh) hg) hh⟩
  have clsθ : ∀ s, ∀ h ∈ y.W, ∀ g, (θy * nrm y.k y.P s) (h⁻¹ * g * h) = (θy * nrm y.k y.P s) g := by
    intro s h hh g
    simp only [Pi.mul_apply]
    by_cases hg : g ∈ y.W
    · have hc := (conj_in hh).2 hg
      rw [θy_in hc, θy_in hg, norm_conj_weil y s hh hg]
      congr 1
      have hi : h⁻¹ ∈ y.W := inv_mem hh
      have hig : h⁻¹ * g ∈ y.W := mul_mem hi hg
      have m1 := hmul (ι ⟨h⁻¹ * g, hig⟩) (ι ⟨h, hh⟩) (evy ⟨h⁻¹ * g, hig⟩) (evy ⟨h, hh⟩)
      have m2 := hmul (ι ⟨h⁻¹, hi⟩) (ι ⟨g, hg⟩) (evy ⟨h⁻¹, hi⟩) (evy ⟨g, hg⟩)
      have m3 := hmul (ι ⟨h⁻¹, hi⟩) (ι ⟨h, hh⟩) (evy ⟨h⁻¹, hi⟩) (evy ⟨h, hh⟩)
      have e1 : (⟨h⁻¹ * g * h, hyx hc⟩ : x.W) = ι ⟨h⁻¹ * g, hig⟩ * ι ⟨h, hh⟩ := rfl
      have e2 : ι ⟨h⁻¹ * g, hig⟩ = ι ⟨h⁻¹, hi⟩ * ι ⟨g, hg⟩ := rfl
      have e3 : ι ⟨h⁻¹, hi⟩ * ι ⟨h, hh⟩ = 1 := Subtype.ext (inv_mul_cancel h)
      rw [e3, χ1] at m3
      rw [e1, m1, e2, m2]
      calc χ (ι ⟨h⁻¹, hi⟩) * χ (ι ⟨g, hg⟩) * χ (ι ⟨h, hh⟩)
          = χ (ι ⟨h⁻¹, hi⟩) * χ (ι ⟨h, hh⟩) * χ (ι ⟨g, hg⟩) := by ring
        _ = χ ⟨g, hyx hg⟩ := by rw [← m3, one_mul]
    · rw [θy_out ((conj_in hh).not.2 hg), θy_out hg, zero_mul, zero_mul]
  have cls1 : ∀ s, ∀ h ∈ y.W, ∀ g, (triv y.W * nrm y.k y.P s) (h⁻¹ * g * h) = (triv y.W * nrm y.k y.P s) g := by
    intro s h hh g
    simp only [Pi.mul_apply]
    by_cases hg : g ∈ y.W
    · rw [trivy_in ((conj_in hh).2 hg), trivy_in hg, norm_conj_weil y s hh hg]
    · rw [trivy_out ((conj_in hh).not.2 hg), trivy_out hg, zero_mul, zero_mul]
  have cW : ∀ {g}, g ∈ x.W → (weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x ∈ x.W := fun hg =>
    mul_mem (mul_mem (inv_mem (weilFrobenius₂ x).2) hg) (weilFrobenius₂ x).2
  have cdeg : ∀ {g} (hg : g ∈ x.W), deg x.k x.P ((weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x) = deg x.k x.P g := fun hg => by
    have := TotallyRealModularity.FrobeniusConjugationClifford.deg_conj (x := x) ⟨_, hg⟩; push_cast at this; exact this
  have indθ : ∀ s, induceCharacter x.W y.W (θy * nrm y.k y.P s) = ch ρ * nrm x.k x.P s := by
    intro s; funext g
    by_cases hg : g ∈ x.W
    · rw [ind_eq hyW _ (clsθ s) g hg]
      simp only [Pi.mul_apply]
      rw [ch, subgroupExtendByZero_of_mem₂ _ hg]
      show _ = (ρ ⟨g, hg⟩).trace * _
      rw [htr ⟨g, hg⟩]
      split_ifs with he
      · have gy := (hyW g hg).2 he
        have cy : (weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x ∈ y.W := (hyW _ (cW hg)).2 (by rw [cdeg hg]; exact he)
        rw [θy_in gy, θy_in cy, nrm_eq hq hdeg s gy, nrm_eq hq hdeg s cy, nrm_conj x s hg]
        have e : (⟨(weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x, hyx cy⟩ : x.W) = (weilFrobenius₂ x)⁻¹ * ⟨g, hg⟩ * weilFrobenius₂ x := rfl
        rw [e]; ring
      · have gy : g ∉ y.W := fun h => he ((hyW g hg).1 h)
        have cy : (weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x ∉ y.W := fun h => he (by rw [← cdeg hg]; exact (hyW _ (cW hg)).1 h)
        rw [θy_out gy, θy_out cy]; ring
    · simp only [Pi.mul_apply]
      rw [induceCharacter, subgroupExtendByZero₃, dif_neg hg, ch, subgroupExtendByZero₃, dif_neg hg, zero_mul]
  have ind1 : ∀ s, induceCharacter x.W y.W (triv y.W * nrm y.k y.P s) = (triv x.W + ch (unramifiedQuadraticRep x)) * nrm x.k x.P s := by
    intro s; funext g
    by_cases hg : g ∈ x.W
    · rw [ind_eq hyW _ (cls1 s) g hg]
      simp only [Pi.mul_apply, Pi.add_apply]
      have tx : triv x.W g = 1 := by rw [triv, subgroupExtendByZero_of_mem₂ _ hg]
      have ex : ch (unramifiedQuadraticRep x) g = (-1 : ℂ) ^ deg x.k x.P g := by rw [ch, subgroupExtendByZero_of_mem₂ _ hg, Matrix.trace_fin_one]; rfl
      rw [tx, ex]
      by_cases he : Even (deg x.k x.P g)
      · have gy := (hyW g hg).2 he
        have cy : (weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x ∈ y.W := (hyW _ (cW hg)).2 (by rw [cdeg hg]; exact he)
        rw [trivy_in gy, trivy_in cy, nrm_eq hq hdeg s gy, nrm_eq hq hdeg s cy, nrm_conj x s hg, he.neg_one_zpow]
        ring
      · have gy : g ∉ y.W := fun h => he ((hyW g hg).1 h)
        have cy : (weilFrobenius₂ x : G)⁻¹ * g * weilFrobenius₂ x ∉ y.W := fun h => he (by rw [← cdeg hg]; exact (hyW _ (cW hg)).1 h)
        rw [trivy_out gy, trivy_out cy, (Int.not_even_iff_odd.1 he).neg_one_zpow]
        ring
    · simp only [Pi.mul_apply, Pi.add_apply]
      have tx : triv x.W g = 0 := by rw [triv, subgroupExtendByZero₃, dif_neg hg]
      have ex : ch (unramifiedQuadraticRep x) g = 0 := by rw [ch, subgroupExtendByZero₃, dif_neg hg]
      have ix : induceCharacter x.W y.W (triv y.W * nrm y.k y.P s) g = 0 := by rw [induceCharacter, subgroupExtendByZero₃, dif_neg hg]
      rw [ix, tx, ex]; ring
  obtain ⟨cT, hT⟩ := epsilon_unramified_character x (isCh_trivial₂ x) (fun g hg => by rw [triv, subgroupExtendByZero_of_mem₂ _ (IIW hg)])
  obtain ⟨cE, hE⟩ := epsilon_unramified_character x (isCh_unramifiedQuadratic x) (fun g hg => by
    rw [ch, subgroupExtendByZero_of_mem₂ _ (IIW hg), Matrix.trace_fin_one]
    show (-1 : ℂ) ^ deg x.k x.P g = 1
    rw [(W.ker x g (IIW hg)).1.2 hg, zpow_zero])
  have Q0 : (x.q : ℂ) ≠ 0 := TotallyRealModularity.TameEpsilonFactor.q_ne x
  have sdx := (Ps.sd x _ gx).1
  have sdy := (Ps.sd y _ g').1
  have eInd1 : ∀ s, deligneEpsilon x (psi x) (sd x (psi x)) (induceCharacter x.W y.W (triv y.W * nrm y.k y.P s)) =
      cT * cE * (x.q : ℂ) ^ (-((2 * nPsi x (psi x) : ℂ) * s)) := fun s => by
    rw [ind1, add_mul, I.add x (psi x) _ 1 1 _ _ gx sdx (isCh_mul_norm (isCh_trivial₂ x) s) (isCh_mul_norm (isCh_unramifiedQuadratic x) s), hT, hE]
    rw [show -((2 * nPsi x (psi x) : ℂ) * s) = -((nPsi x (psi x) : ℂ) * s) + -((nPsi x (psi x) : ℂ) * s) by ring,
      Complex.cpow_add _ _ Q0]
    ring
  have cond1 : WeilDeligneTheory.cond y (1 : y.Kˣ →* ℂˣ) = 0 := (ClassFieldsTheory.H.cond_zero continuous_const).2 fun _ _ => rfl
  have eyμ : ∀ s, deligneEpsilon y ψ' (sd y ψ') (θy * nrm y.k y.P s) =
      tate y μ ψ' (sd y ψ') * (x.q : ℂ) ^ (2 * -((((1 + nPsi y ψ' : ℤ)) : ℂ) * s)) := fun s => by
    rw [eμ, epsilon_quasiCharacter_eq_tate y hμ g' s, c1, hq, cpow_sq]; push_cast; ring_nf
  have ey1 : ∀ s, deligneEpsilon y ψ' (sd y ψ') (triv y.W * nrm y.k y.P s) =
      tate y 1 ψ' (sd y ψ') * (x.q : ℂ) ^ (2 * -((((nPsi y ψ' : ℤ)) : ℂ) * s)) := fun s => by
    rw [show triv y.W = chQ y 1 from rfl, epsilon_quasiCharacter_eq_tate y continuous_const g' s, cond1, hq, cpow_sq]; push_cast; ring_nf
  refine ⟨cT * cE * tate y μ ψ' (sd y ψ') / tate y 1 ψ' (sd y ψ'), fun s => ?_⟩
  have h := I.ind x y (psi x) ψ' (sd x (psi x)) (sd y ψ') 1 (θy * nrm y.k y.P s) (triv y.W * nrm y.k y.P s) hle gx
    (Ps.tr x y hle) sdx sdy (hθ s) (h1y s)
  have ne := I.ne y ψ' (sd y ψ') 1 _ g' sdy (h1y s)
  rw [indθ s] at h
  rw [ey1] at ne h
  rw [eInd1, eyμ] at h
  have t1 : tate y 1 ψ' (sd y ψ') ≠ 0 := left_ne_zero_of_mul ne
  have q1 : (x.q : ℂ) ^ (2 * -((((nPsi y ψ' : ℤ)) : ℂ) * s)) ≠ 0 := right_ne_zero_of_mul ne
  have key : (x.q : ℂ) ^ (-((2 * nPsi x (psi x) : ℂ) * s)) * (x.q : ℂ) ^ (2 * -((((1 + nPsi y ψ' : ℤ)) : ℂ) * s)) =
      (x.q : ℂ) ^ (-(((2 + 2 * nPsi x (psi x) : ℤ) : ℂ) * s)) * (x.q : ℂ) ^ (2 * -((((nPsi y ψ' : ℤ)) : ℂ) * s)) := by
    rw [← Complex.cpow_add _ _ Q0, ← Complex.cpow_add _ _ Q0]; congr 1; push_cast; ring
  apply mul_right_cancel₀ (mul_ne_zero t1 q1)
  rw [h]
  set Qa := (x.q : ℂ) ^ (-((2 * nPsi x (psi x) : ℂ) * s))
  set Qb := (x.q : ℂ) ^ (2 * -((((1 + nPsi y ψ' : ℤ)) : ℂ) * s))
  set Qc := (x.q : ℂ) ^ (-(((2 + 2 * nPsi x (psi x) : ℤ) : ℂ) * s))
  set Qd := (x.q : ℂ) ^ (2 * -((((nPsi y ψ' : ℤ)) : ℂ) * s))
  set tμ := tate y μ ψ' (sd y ψ')
  set t1' := tate y 1 ψ' (sd y ψ')
  calc cT * cE * Qa * (tμ * Qb) = cT * cE * tμ * (Qa * Qb) := by ring
    _ = cT * cE * tμ * (Qc * Qd) := by rw [key]
    _ = cT * cE * tμ / t1' * Qc * (t1' * Qd) := by field_simp
end TotallyRealModularity.PotGoodIrreducibleCase
end
end
section
noncomputable section
namespace TotallyRealModularity

theorem epsilonExponentPotGood_of (h : TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) : EpsilonExponentPotGood :=
  PotentiallyGoodEpsilonExponent.exp_of h S mf C sm pu fa PadicAlgClValuationRing.tateModuleExistence_holds₂ tg br PotGoodIrreducibleCase.epsilonIrreducibleRankTwo_holds

end TotallyRealModularity
end
end
