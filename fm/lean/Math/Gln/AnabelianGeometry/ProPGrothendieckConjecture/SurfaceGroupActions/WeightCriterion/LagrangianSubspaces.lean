import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section lblg
variable {C : Type} [Field C] {h : ℕ}

def twistedPowerSum (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) : Module.End C (Ix h → C) :=
  ∑ k ∈ Finset.range n, (w⁻¹ ^ k) • γ ^ k

def eigenProjection (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) : Module.End C (Ix h → C) :=
  (n : C)⁻¹ • twistedPowerSum γ n w

theorem sum_range_pow_succ_smul_pow_succ_eq (γ : Module.End C (Ix h → C)) (n : ℕ) (c : C) (hγ : γ ^ n = 1) (hc : c ^ n = 1) :
    ∑ k ∈ Finset.range n, c ^ (k + 1) • γ ^ (k + 1) = ∑ k ∈ Finset.range n, c ^ k • γ ^ k := by
  have e1 : ∑ k ∈ Finset.range (n + 1), c ^ k • γ ^ k = ∑ k ∈ Finset.range n, c ^ (k + 1) • γ ^ (k + 1) + 1 := by
    rw [Finset.sum_range_succ']; simp
  have e2 : ∑ k ∈ Finset.range (n + 1), c ^ k • γ ^ k = ∑ k ∈ Finset.range n, c ^ k • γ ^ k + 1 := by
    rw [Finset.sum_range_succ, hγ, hc, one_smul]
  rw [e1] at e2
  exact add_right_cancel e2

theorem ne_zero_of_pow_eq_one_of_ne_zero [CharZero C] (n : ℕ) (w : C) (hn : n ≠ 0) (hw : w ^ n = 1) : w ≠ 0 := by
  rintro rfl; simp [zero_pow hn] at hw

theorem mul_twistedPowerSum_eq_smul [CharZero C] (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) (hn : n ≠ 0) (hγ : γ ^ n = 1) (hw : w ^ n = 1) :
    γ * twistedPowerSum γ n w = w • twistedPowerSum γ n w := by
  have w0 := ne_zero_of_pow_eq_one_of_ne_zero n w hn hw
  have hc : w⁻¹ ^ n = 1 := by rw [inv_pow, hw, inv_one]
  unfold twistedPowerSum
  conv_rhs => rw [← sum_range_pow_succ_smul_pow_succ_eq γ n w⁻¹ hγ hc]
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : w * w⁻¹ ^ (k + 1) = w⁻¹ ^ k := by
    rw [pow_succ, mul_comm w (w⁻¹ ^ k * w⁻¹), mul_assoc, inv_mul_cancel₀ w0, mul_one]
  rw [mul_smul_comm, ← pow_succ', smul_smul, e]

theorem eigenProjection_mem_eigenspace [CharZero C] (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) (hn : n ≠ 0) (hγ : γ ^ n = 1) (hw : w ^ n = 1)
    (v : Ix h → C) : eigenProjection γ n w v ∈ γ.eigenspace w := by
  have e : γ * eigenProjection γ n w = w • eigenProjection γ n w := by
    unfold eigenProjection; rw [mul_smul_comm, mul_twistedPowerSum_eq_smul γ n w hn hγ hw, smul_comm]
  rw [Module.End.mem_eigenspace_iff]
  show (γ * eigenProjection γ n w) v = _
  rw [e, LinearMap.smul_apply]

theorem pow_apply_of_mem_eigenspace (γ : Module.End C (Ix h → C)) (w : C) (v : Ix h → C) (hv : v ∈ γ.eigenspace w) (k : ℕ) :
    (γ ^ k) v = w ^ k • v := by
  rw [Module.End.mem_eigenspace_iff] at hv
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]

theorem eigenProjection_eq_self_of_mem_eigenspace [CharZero C] (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) (hn : n ≠ 0) (v : Ix h → C)
    (hv : v ∈ γ.eigenspace w) (w0 : w ≠ 0) : eigenProjection γ n w v = v := by
  unfold eigenProjection twistedPowerSum
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  have e : ∀ k ∈ Finset.range n, ((w⁻¹ ^ k) • γ ^ k) v = v := fun k _ => by
    rw [LinearMap.smul_apply, pow_apply_of_mem_eigenspace γ w v hv k, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k w0), one_smul]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul C, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

theorem eigenProjection_mem_of_map_le (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) (S : Submodule C (Ix h → C)) (hS : S.map γ ≤ S)
    (x : Ix h → C) (hx : x ∈ S) : eigenProjection γ n w x ∈ S := by
  have hp : ∀ k : ℕ, (γ ^ k) x ∈ S := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hS (Submodule.mem_map_of_mem ih)
  unfold eigenProjection twistedPowerSum
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  exact S.smul_mem _ (S.sum_mem fun k _ => by rw [LinearMap.smul_apply]; exact S.smul_mem _ (hp k))

theorem finrank_eigenspace_le_add_finrank_inf [CharZero C] (γ : Module.End C (Ix h → C)) (n : ℕ) (w : C) (U W : Submodule C (Ix h → C)) (hn : n ≠ 0)
    (hγ : γ ^ n = 1) (hw : w ^ n = 1) (hUW : U ⊔ W = ⊤) (hU : U.map γ ≤ U) (hW : W.map γ ≤ W) :
    Module.finrank C (γ.eigenspace w) ≤ Module.finrank C (U ⊓ γ.eigenspace w : Submodule C _) +
      Module.finrank C (W ⊓ γ.eigenspace w : Submodule C _) := by
  have w0 := ne_zero_of_pow_eq_one_of_ne_zero n w hn hw
  have le : γ.eigenspace w ≤ (U ⊓ γ.eigenspace w) ⊔ (W ⊓ γ.eigenspace w) := by
    intro v hv
    have hv' : v ∈ U ⊔ W := hUW ▸ Submodule.mem_top
    obtain ⟨u, hu, x, hx, rfl⟩ := Submodule.mem_sup.mp hv'
    rw [← eigenProjection_eq_self_of_mem_eigenspace γ n w hn _ hv w0, map_add]
    exact Submodule.add_mem_sup ⟨eigenProjection_mem_of_map_le γ n w U hU u hu, eigenProjection_mem_eigenspace γ n w hn hγ hw u⟩
      ⟨eigenProjection_mem_of_map_le γ n w W hW x hx, eigenProjection_mem_eigenspace γ n w hn hγ hw x⟩
  have h1 := Submodule.finrank_mono le
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ γ.eigenspace w) (W ⊓ γ.eigenspace w)
  omega

theorem sy_add_left₂ (a a' b : Ix h → C) : sy (a + a') b = sy a b + sy a' b := by
  simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sy_smul_left₂ (c : C) (a b : Ix h → C) : sy (c • a) b = c • sy a b := by
  simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sy_add_right₂ (a b b' : Ix h → C) : sy a (b + b') = sy a b + sy a b' := by
  simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sy_smul_right₃ (c : C) (a b : Ix h → C) : sy a (c • b) = c • sy a b := by
  simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

def symplecticToDual : (Ix h → C) →ₗ[C] Module.Dual C (Ix h → C) :=
  LinearMap.mk₂ C sy sy_add_left₂ sy_smul_left₂ sy_add_right₂ sy_smul_right₃

theorem symplecticToDual_apply (a b : Ix h → C) : symplecticToDual a b = sy a b := rfl

theorem symplectic_pow_apply_pow_apply (γ : Module.End C (Ix h → C)) (hsy : ∀ a b, sy (γ a) (γ b) = sy a b) (k : ℕ) (a b : Ix h → C) :
    sy ((γ ^ k) a) ((γ ^ k) b) = sy a b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hsy, ih]

theorem sy_eigenProjection_inv_eq [CharZero C] (γ : Module.End C (Ix h → C)) (n : ℕ) (z : C) (hn : n ≠ 0)
    (hsy : ∀ a b, sy (γ a) (γ b) = sy a b) (a : Ix h → C) (ha : a ∈ γ.eigenspace z) (b : Ix h → C) :
    sy a (eigenProjection γ n z⁻¹ b) = sy a b := by
  have key : ∀ k : ℕ, z ^ k * sy a ((γ ^ k) b) = sy a b := by
    intro k
    have e := symplectic_pow_apply_pow_apply γ hsy k a b
    rw [pow_apply_of_mem_eigenspace γ z a ha k, sy_smul_left₂, smul_eq_mul] at e
    exact e
  rw [← symplecticToDual_apply]
  unfold eigenProjection twistedPowerSum
  rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  have e2 : ∀ k ∈ Finset.range n, symplecticToDual a (((z⁻¹)⁻¹ ^ k • γ ^ k) b) = sy a b := fun k _ => by
    rw [LinearMap.smul_apply, map_smul, symplecticToDual_apply, inv_inv, smul_eq_mul, key]
  rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul C, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

theorem eq_zero_of_forall_sy_eq_zero₂ (a : Ix h → C) (ha : ∀ b, sy a b = 0) : a = 0 := by
  funext i
  rcases i with i | i
  · have e := ha (Pi.single (Sum.inr i) 1)
    simpa [sy, Pi.single_apply] using e
  · have e := ha (Pi.single (Sum.inl i) 1)
    simpa [sy, Pi.single_apply] using e

theorem symplecticToDual_injective : Function.Injective (symplecticToDual : (Ix h → C) →ₗ[C] Module.Dual C (Ix h → C)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply eq_zero_of_forall_sy_eq_zero₂
  intro b
  rw [← symplecticToDual_apply, ha, LinearMap.zero_apply]

end lblg

theorem nodalCurveReduction_holds : EigenspacesIsotropicComplement := by
  intro C _ _ h γ n z U W hn hγ hz hsy hUW hU hW hWi
  have z0 := ne_zero_of_pow_eq_one_of_ne_zero n z hn hz
  have hz' : z⁻¹ ^ n = 1 := by rw [inv_pow, hz, inv_one]
  have h1 := finrank_eigenspace_le_add_finrank_inf γ n z U W hn hγ hz hUW hU hW
  have h2 := finrank_eigenspace_le_add_finrank_inf γ n z⁻¹ U W hn hγ hz' hUW hU hW
  have h3 := LinearMap.finrank_range_add_finrank_ker (eigenProjection γ n z⁻¹)
  have h4 : Module.finrank C (LinearMap.range (eigenProjection γ n z⁻¹)) ≤ Module.finrank C (γ.eigenspace z⁻¹) :=
    Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact eigenProjection_mem_eigenspace γ n z⁻¹ hn hγ hz' v)
  have h5 : LinearMap.ker (eigenProjection γ n z⁻¹) ⊓ (W ⊓ γ.eigenspace z⁻¹) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyK, -, hyE⟩
    rw [Submodule.mem_bot, ← eigenProjection_eq_self_of_mem_eigenspace γ n z⁻¹ hn y hyE (inv_ne_zero z0)]
    exact LinearMap.mem_ker.mp hyK
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (eigenProjection γ n z⁻¹)) (W ⊓ γ.eigenspace z⁻¹)
  rw [h5, finrank_bot] at h6
  have h7 : Module.finrank C (LinearMap.ker (eigenProjection γ n z⁻¹) ⊔ (W ⊓ γ.eigenspace z⁻¹) : Submodule C _) +
      Module.finrank C (LinearMap.ker (eigenProjection γ n z⁻¹) ⊔ (W ⊓ γ.eigenspace z⁻¹)).dualAnnihilator =
      Module.finrank C (Ix h → C) :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have h8 : (W ⊓ γ.eigenspace z).map symplecticToDual ≤
      (LinearMap.ker (eigenProjection γ n z⁻¹) ⊔ (W ⊓ γ.eigenspace z⁻¹)).dualAnnihilator := by
    rintro _ ⟨a, ⟨haW, haE⟩, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro m hm
    obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.mp hm
    rw [map_add, symplecticToDual_apply, symplecticToDual_apply, hWi a haW y hy.1, ← sy_eigenProjection_inv_eq γ n z hn hsy a haE k,
      LinearMap.mem_ker.mp hk]
    simp [sy]
  have h9 : Module.finrank C ((W ⊓ γ.eigenspace z).map symplecticToDual) = Module.finrank C (W ⊓ γ.eigenspace z : Submodule C _) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ symplecticToDual_injective (W ⊓ γ.eigenspace z))).symm
  have h10 := Submodule.finrank_mono h8
  omega

theorem exists_invariant_isotropic_sup_eq_top_rat : ∃ (γ : Module.End ℚ (Ix 1 → ℚ)) (U W : Submodule ℚ (Ix 1 → ℚ)),
    (1 : ℕ) ≠ 0 ∧ γ ^ 1 = 1 ∧ (1 : ℚ) ^ 1 = 1 ∧ (∀ a b, sy (γ a) (γ b) = sy a b) ∧ U ⊔ W = ⊤ ∧
      U.map γ ≤ U ∧ W.map γ ≤ W ∧ (∀ a ∈ W, ∀ b ∈ W, sy a b = 0) :=
  ⟨1, ⊤, ⊥, one_ne_zero, pow_one 1, pow_one 1, fun a b => rfl, sup_bot_eq ⊤, le_top, by simp,
    fun a ha b _ => by rw [(Submodule.mem_bot ℚ).mp ha]; simp [sy]⟩

end ProPGrothendieck.SurfaceActionWeightCriterion
