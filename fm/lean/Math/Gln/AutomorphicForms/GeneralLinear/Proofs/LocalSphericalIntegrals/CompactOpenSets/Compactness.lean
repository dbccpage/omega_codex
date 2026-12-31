import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.CompactOpenSets.WeylElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
variable (hq : 1 < q v) {θ r r' : ℤ} {g g' : SpinorGL (kv v) n}

theorem S_eq (c : ℝ) (hc : 0 ≤ c) : {z : kv v | ‖z‖ ^ 2 ≤ c} = Metric.closedBall 0 (√c) := by
  ext z; rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hc]; rfl

theorem entryBoundSet_eq_pi (θ r : ℤ) : {A : SpinorMatrix (kv v) n | bd θ r A} = Set.pi Set.univ fun a => Set.pi Set.univ fun b =>
    {z : kv v | ‖z‖ ^ 2 ≤ q v ^ (θ * ((((ix n).symm b).card : ℤ) - ((ix n).symm a).card) - r)} := by
  ext A; constructor
  · intro h a _ b _
    have := h ((ix n).symm a) ((ix n).symm b)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · intro h I J
    have := h (ix n I) trivial (ix n J) trivial
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

include hq
theorem isOpen_entryBoundSet (θ r : ℤ) : IsOpen {A : SpinorMatrix (kv v) n | bd θ r A} := by
  rw [entryBoundSet_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun a _ => isOpen_set_pi Set.finite_univ fun b _ => by
    rw [S_eq _ (qp hq _).le]; exact IsUltrametricDist.isOpen_closedBall _ (Real.sqrt_ne_zero'.2 (qp hq _))
theorem isCompact_entryBoundSet [ProperSpace (kv v)] (θ r : ℤ) : IsCompact {A : SpinorMatrix (kv v) n | bd θ r A} := by
  rw [entryBoundSet_eq_pi]
  exact isCompact_univ_pi fun a => isCompact_univ_pi fun b => by
    rw [S_eq _ (qp hq _).le]; exact isCompact_closedBall _ _
theorem isOpen_compactOpenSet (θ r : ℤ) : IsOpen {g : SpinorGL (kv v) n | Kv θ r g} :=
  ((isOpen_entryBoundSet hq θ r).preimage Units.continuous_val).inter
    ((isOpen_entryBoundSet hq θ (-r)).preimage (Units.continuous_val.comp continuous_inv))
theorem isCompact_setOf_Kv [ProperSpace (kv v)] (θ r : ℤ) : IsCompact {g : SpinorGL (kv v) n | Kv θ r g} := by
  have h2 : IsCompact (MulOpposite.unop ⁻¹' {A : SpinorMatrix (kv v) n | bd θ (-r) A}) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.2 (isCompact_entryBoundSet hq θ (-r))
  have hK := (Units.isClosedEmbedding_embedProduct (α := SpinorMatrix (kv v) n)).isCompact_preimage ((isCompact_entryBoundSet hq θ r).prod h2)
  exact hK

theorem ex_t (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (hu : ∀ c : (kv v)ˣ, Unif v c → od c.val = 1) (θ : ℤ) :
    ∃ t : (kv v)ˣ, od t.val = θ := by
  obtain ⟨ϖ, hϖ⟩ := UniformiserCompatibilityProof.unif_exists v
  refine ⟨ϖ ^ θ, ?_⟩
  have h1 := hod (ϖ ^ θ)
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, hod ϖ, hu ϖ hϖ, ← _root_.zpow_mul] at h1
  have a := qle hq h1.le
  have b := qle hq h1.ge
  rw [Units.val_zpow_eq_zpow_val]
  omega

section par
variable {d : Bool} (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (hC : AdelicGLComponentProperties k n) (hM : LeviEmbeddingProperties (kv v) n) (hW : WeylElementProperties (kv v) n)
  (hN : UnipotentElementProperties (kv v) n d) (hP : ParabolicSubgroupProperties (kv v) n d)

omit hq in
include hP in
theorem par_z (a : ParabolicCoordinates d n (kv v)) (h : Kv θ r (pp a)) : ‖a.2.1.val‖ ^ 2 ≤ q v ^ (-r) := by
  have e := congrFun (hP.row a 1) (oo n)
  rw [mul_one, Pi.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  have := h.1 ∅ ∅
  rw [e] at this
  simpa using this

include hN hP in
theorem par_h (a : ParabolicCoordinates d n (kv v)) (h : Kv θ r (pp a)) (i j : Fin n) : ‖a.2.2.val i j‖ ≤ 1 := by
  have nb0 : nb (0 : RadicalRoot d n → kv v) = 1 := by unfold nb; rw [hN.mul.1]; group
  have e := ((hP.ent a 0 (pp a)⁻¹ (by rw [nb0, mul_one])).2 i j)
  have b := bd_mul hq (bd_mul hq h.2 (bd_f hq i)) (by rw [inv_inv]; exact h.1 : bd θ r (((pp a)⁻¹)⁻¹).val) ∅ {j}
  rw [e] at b
  rw [show θ * ((({j} : Finset (Fin n)).card : ℤ) - ((∅ : Finset (Fin n)).card : ℤ)) - (-r + θ + r) = 0 by simp, zpow_zero] at b
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 b

include hod hC hM hW hN hP in
theorem components_of_Kv_pp (t : (kv v)ˣ) (ht : od t.val = θ) (a : ParabolicCoordinates d n (kv v)) (r : ℤ) (h : Kv θ r (pp a)) :
    r = 2 * od a.2.1.val ∧ a.2.2 ∈ KO v n ∧ Kv θ 0 (SpinorDefinitions.nn a.1) ∧ (0 ≤ θ → ∀ α, ‖a.1 α‖ ≤ 1) := by
  have h' := compactOpenSet_inv h
  rw [hP.inv a] at h'
  have hr : r = 2 * od a.2.1.val := by
    have z1 := par_z hP a h
    have z2 := par_z hP _ h'
    rw [nsq hq hod] at z1
    rw [norm_inv_sq_eq_zpow_two_mul_ord hq hod] at z2
    have := qle hq z1
    have := qle hq z2
    omega
  have hh : a.2.2 ∈ KO v n := (hC.ko v _).2 fun i j => ⟨par_h hq hN hP a h i j, par_h hq hN hP _ h' i j⟩
  have hx : Kv θ 0 (SpinorDefinitions.nn a.1) := by
    have e : SpinorDefinitions.nn a.1 = pp a * (lv a.2.2)⁻¹ * (blockScalarDiagonal (2 ^ n) a.2.1)⁻¹ := by unfold pp; group
    have := compactOpenSet_mul hq (compactOpenSet_mul hq h (compactOpenSet_inv (Kv_zero_lv_of_mem_KO hq hC hM _ hh))) (compactOpenSet_inv (Kv_two_mul_od_dia hq hod hM (θ := θ) a.2.1))
    rw [← e, ← hr] at this
    simpa using this
  refine ⟨hr, hh, hx, fun h0 α => ?_⟩
  have hw := Kv_mul_card_lv_dg_mul_wI hq hod hM hW t Finset.univ ht
  set D : SpinorGL (kv v) n := SpinorDefinitions.lv (dg fun i => if i ∈ (Finset.univ : Finset (Fin n)) then t else 1) with hD
  have hm := compactOpenSet_mul hq (compactOpenSet_mul hq hw hx) (compactOpenSet_inv hw)
  have e : D * nb a.1 = D * ww _ n * SpinorDefinitions.nn a.1 * (D * ww _ n)⁻¹ * D := by unfold nb; group
  have e2 := congrArg (fun g : SpinorGL (kv v) n => g.val (oo n) (ix n {α.1.1, α.1.2})) e
  rw [Units.val_mul, Units.val_mul _ D, hD, hM.dg, Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Finset.prod_empty, one_mul, (hN.nb a.1).2.2 α] at e2
  have b := hm.1 ∅ {α.1.1, α.1.2}
  have c := norm_prod_ite_sq t _ (nsq hq hod t) ({α.1.1, α.1.2} : Finset (Fin n)) Finset.univ
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [e2, norm_mul, mul_pow, c, ← zpow_zero (q v)]
  refine (mul_le_mul_of_nonneg_right b (qp hq _).le).trans ?_
  rw [← residueCard_zpow_add hq]
  refine qmono hq ?_
  rw [Finset.inter_univ, ht, Finset.card_empty]
  have : 0 ≤ θ * (({α.1.1, α.1.2} : Finset (Fin n)).card : ℤ) := mul_nonneg h0 (Nat.cast_nonneg _)
  push_cast
  linarith
end par

end GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
