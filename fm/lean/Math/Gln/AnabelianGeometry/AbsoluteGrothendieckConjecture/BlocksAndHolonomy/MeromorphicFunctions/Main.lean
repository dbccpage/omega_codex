import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.MeromorphicFunctions.Field
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.Rg
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

variable {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}
variable [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC}

def meromorphicConstant (hl : Lin io β r) : CC →+* meromorphicField hl :=
  ((ik : PS 1 CC →+* LeafSeriesFractionField 1 CC).comp C).codRestrict (meromorphicField hl) fun c => ik_mem_meromorphicField hl (C_mem_holomorphicSubring hl c)

def meromorphicLaurentExpansion (hl : Lin io β r) (a : meromorphicField hl) : LaurentSeries CC := (exists_laurentEmbedding_eq_of_meromorphic hl a).choose

theorem laurentEmbedding_laurentExpansion (hl : Lin io β r) (a : meromorphicField hl) : laurentEmbedding (meromorphicLaurentExpansion hl a) = (a : LeafSeriesFractionField 1 CC) := (exists_laurentEmbedding_eq_of_meromorphic hl a).choose_spec

def meromorphicLaurentCoeff (hl : Lin io β r) : meromorphicField hl →+ (ℤ → CC) :=
  AddMonoidHom.mk' (fun a => (meromorphicLaurentExpansion hl a).coeff) fun a b => by
    have : meromorphicLaurentExpansion hl (a + b) = meromorphicLaurentExpansion hl a + meromorphicLaurentExpansion hl b :=
      laurentEmbedding.injective (by rw [map_add, laurentEmbedding_laurentExpansion, laurentEmbedding_laurentExpansion, laurentEmbedding_laurentExpansion]; rfl)
    simp only [this]; rfl

open Classical in
def meromorphicTwistOrRefl (hl : Lin io β r) (γ : CC ≃+* CC) (u : CC) : meromorphicField hl ≃+* meromorphicField hl :=
  if A : Adm (β 1) γ u then meromorphicFieldTwist hl A else RingEquiv.refl _

theorem coe_meromorphicAut_eq_twistMap (hl : Lin io β r) {γ : CC ≃+* CC} {u : CC} (A : Adm (β 1) γ u) (a : meromorphicField hl) :
    (meromorphicTwistOrRefl hl γ u a : LeafSeriesFractionField 1 CC) = twistMap₂ γ A.2.1 a := by
  rw [meromorphicTwistOrRefl, dif_pos A]; rfl

theorem exists_eq_meromorphicConstant_of_EK_eq_zero (hl : Lin io β r) {b : ℕ} (hb : 1 ≤ b) (a : meromorphicField hl)
    (e : EulerDerivationFractionField ![1, -(b : ℤ)] (a : LeafSeriesFractionField 1 CC) = 0) : ∃ c, a = meromorphicConstant hl c := by
  by_cases a0 : (a : LeafSeriesFractionField 1 CC) = 0
  · exact ⟨0, by rw [map_zero]; exact Subtype.ext a0⟩
  rw [← laurentEmbedding_laurentExpansion] at a0 e
  obtain ⟨α, n, N, -, hn, e2⟩ := laurent_solution_eq_exp_mul_monomial hb _ a0 0 0 (by rw [e]; simp)
  have h1 : (n : ℤ) = N := mul_left_cancel₀ (by omega : -(b : ℤ) ≠ 0) (by rw [hn]; ring)
  have h2 : (![0, 0 / (b : CC)] : Fin 2 → CC) = 0 := by funext i; fin_cases i <;> simp
  rw [Int.natCast_inj.1 h1, h2, expSeries_zero₂, one_mul, map_mul, laurentEmbedding_laurentExpansion] at e2
  exact ⟨α, Subtype.ext (mul_right_cancel₀ (toFraction_ne_zero (pow_ne_zero _ (mvPowerSeries_X_ne_zero₂ 1))) e2)⟩

theorem exists_norm_exponent_le_of_euler_eq (hl : Lin io β r) {b : ℕ} (hb : 1 ≤ b) {x : LeafSeriesFractionField 1 CC} (hx : x ∈ meromorphicField hl) (x0 : x ≠ 0) (c : CC)
    (j : ℤ) (e : EulerDerivationFractionField ![1, -(b : ℤ)] x = (ik (C c) * ik (X 1) + (j : LeafSeriesFractionField 1 CC)) * x) :
    ∃ a, ‖c + (b : CC) * β 1 a‖ * r 1 ≤ 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, laurentEmbedding z = x := exists_laurentEmbedding_eq_of_meromorphic hl ⟨x, hx⟩
  obtain ⟨α, n, N, a0, -, e2⟩ := laurent_solution_eq_exp_mul_monomial hb z x0 c j e
  obtain ⟨f, hf, g, hg, g0, e1⟩ := hx
  have b0 : (b : CC) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e3 : ex ![0, c / b] * (X 1 ^ N * f) = C α * X 1 ^ n * g := toFraction_injective₂ (by
    rw [← mul_assoc, map_mul, map_mul _ _ g, ← e1, ← e2]; ring)
  obtain ⟨a, ha⟩ := exists_near_lattice_of_ex_meromorphic hl ((mem_holomorphicSubring hl).1 (mul_mem (pow_mem (X_one_mem_holomorphicSubring hl) N) hf)).1
    ((mem_holomorphicSubring hl).1 (mul_mem (mul_mem (C_mem_holomorphicSubring hl α) (pow_mem (X_one_mem_holomorphicSubring hl) n)) hg)).1
    (mul_ne_zero (mul_ne_zero (fun h0 => a0 (by simpa using congrArg constantCoeff h0))
      (pow_ne_zero _ (mvPowerSeries_X_ne_zero₂ 1))) g0) _ e3
  refine ⟨a, ?_⟩
  have e4 : c + (b : CC) * β 1 a = b * (c / b + β 1 a) := by field_simp
  rw [e4, norm_mul, mul_assoc, mul_comm _ (r 1)]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one CC b) (mul_nonneg (radius_nonneg_of_lin hl 1) (norm_nonneg _))
    (ha.trans expConvergenceRadius_le_one₄)

def meromorphicFunctionFieldData (hl : Lin io β r) {b : ℕ} (hb : 1 ≤ b) : Rg β r b where
  k := meromorphicField hl
  iC := (meromorphicConstant hl).charZero_iff (meromorphicConstant hl).injective |>.1 inferInstance
  E a := ⟨EulerDerivationFractionField ![1, -(b : ℤ)] a, euler_mem_meromorphicField hl _ a.2⟩
  der := ⟨fun a a' => Subtype.ext (fractionEuler_add _ _ _), fun a a' => Subtype.ext (fractionEuler_mul _ _ _)⟩
  E_eq _ := rfl
  mem x := by
    constructor
    · rintro ⟨⟨_, f, hf, g, hg, g0, e⟩, rfl⟩
      rw [mem_holomorphicSubring] at hf hg
      exact ⟨f, hf.1, g, hg.1, hf.2, hg.2, g0, e⟩
    · rintro ⟨f, hf, g, hg, hf2, hg2, g0, e⟩
      exact ⟨⟨x, f, (mem_holomorphicSubring hl).2 ⟨hf, hf2⟩, g, (mem_holomorphicSubring hl).2 ⟨hg, hg2⟩, g0, e⟩, rfl⟩
  cst := meromorphicConstant hl
  cst_eq _ := rfl
  s1 := ⟨ik (X 1), ik_mem_meromorphicField hl (X_one_mem_holomorphicSubring hl)⟩
  s1_eq := rfl
  const a := ⟨fun e => exists_eq_meromorphicConstant_of_EK_eq_zero hl hb a (congrArg Subtype.val e), by
    rintro ⟨c, rfl⟩; exact Subtype.ext (fractionEuler_C _ c)⟩
  τ := meromorphicTwistOrRefl hl
  τ_eq γ u A a f e := by
    show (meromorphicTwistOrRefl hl γ u a : LeafSeriesFractionField 1 CC) = _
    rw [coe_meromorphicAut_eq_twistMap hl A, ← twistMap_ik γ A.2.1, ← e]; rfl
  τ_comm γ u A a := Subtype.ext <| by
    show (meromorphicTwistOrRefl hl γ u _ : LeafSeriesFractionField 1 CC) = EulerDerivationFractionField _ (meromorphicTwistOrRefl hl γ u a : LeafSeriesFractionField 1 CC)
    rw [coe_meromorphicAut_eq_twistMap hl A, coe_meromorphicAut_eq_twistMap hl A]
    exact fractionEuler_comm_of_extends_twist _ _ _ _ (twistMap_ik γ A.2.1) _
  τ_mul γ u γ' u' A A' := RingEquiv.ext fun a => Subtype.ext <| by
    rw [RingEquiv.trans_apply, coe_meromorphicAut_eq_twistMap hl (adm_trans_mul A A'), coe_meromorphicAut_eq_twistMap hl A, coe_meromorphicAut_eq_twistMap hl A']
    exact twistMap_comp _ _ _ _ _ _ (fun _ => rfl) rfl _
  co := meromorphicLaurentCoeff hl
  co_inj a a' e := Subtype.ext <| by
    have : meromorphicLaurentExpansion hl a = meromorphicLaurentExpansion hl a' := HahnSeries.ext e
    rw [← laurentEmbedding_laurentExpansion, ← laurentEmbedding_laurentExpansion, this]
  co_cst c a i := by
    have : meromorphicLaurentExpansion hl (meromorphicConstant hl c * a) = HahnSeries.C c * meromorphicLaurentExpansion hl a :=
      laurentEmbedding.injective (by rw [map_mul, laurentEmbedding_laurentExpansion, laurentEmbedding_laurentExpansion, laurentEmbedding_C]; rfl)
    show (meromorphicLaurentExpansion hl _).coeff i = c * (meromorphicLaurentExpansion hl a).coeff i
    rw [this, HahnSeries.C_mul_eq_smul]; simp
  co_τ γ A a i := by
    have : meromorphicLaurentExpansion hl (meromorphicTwistOrRefl hl γ 1 a) = laurentCoeffMap (γ : CC →+* CC) (meromorphicLaurentExpansion hl a) :=
      laurentEmbedding.injective (by rw [laurentEmbedding_map _ _ (twistMap_ik γ A.2.1), laurentEmbedding_laurentExpansion, laurentEmbedding_laurentExpansion, coe_meromorphicAut_eq_twistMap hl A])
    show (meromorphicLaurentExpansion hl _).coeff i = γ ((meromorphicLaurentExpansion hl a).coeff i)
    rw [this]; rfl
  expo f c j f0 e := exists_norm_exponent_le_of_euler_eq hl hb f.2 (fun h0 => f0 (Subtype.ext h0)) c j (congrArg Subtype.val e)

omit [IsUltrametricDist CC] [CharZero CC] in
theorem residueFieldExists_of_prime (p : ℕ) [Fact p.Prime] : ResidueFieldExists p := fun _ _ _ _ _ io _ _ _ _ hl hb =>
  haveI := charZero_leafField io
  ⟨meromorphicFunctionFieldData hl hb⟩

end
end AbsoluteGrothendieck.HolonomyTower.Rg
