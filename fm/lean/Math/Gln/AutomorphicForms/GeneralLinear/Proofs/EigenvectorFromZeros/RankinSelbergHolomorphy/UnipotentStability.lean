import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightInvariantFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃ GeneralLinearForms.Proofs₂.EulerProductAllPlaces GeneralLinearForms.Proofs₂.EulerProductOnePlace

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

def DD (Sg : Finset (Pl k)) (n : ℕ) : Set (G k n) := {h | ∀ w ∉ Sg, NK w h}
def U1 (u : Pl k) (M' : (Ad k)ˣ) : Set (G k (J + 1)) := {h | ∃ y, Uni y ∧ K1 u M' (y * gv u h)}

theorem measurableSet_domainAwayFromPlaces [AdeleTopologyProperties k] (h1 : St_eu1) (Sg : Finset (Pl k)) : MeasurableSet (DD Sg n) := by
  have : DD Sg n = ⋂ w : {w // w ∉ Sg}, {g : G k n | NK w.1 g} := by ext; simp [DD]
  rw [this]
  refine (isClosed_iInter fun w => ?_).measurableSet
  obtain ⟨ϖ, hϖ⟩ := unif_ex w.1
  exact (isClopen_unipotentCompact h1 w.1 ϖ hϖ).1

theorem k1_open (K : AdelicBasicFacts) (u : Pl k) (M' : (Ad k)ˣ) : IsOpen {x : GL (Fin (J + 1)) (u.adicCompletion k) | K1 u M' x} := by
  have hb := K.bas k
  have hm : pv u M'.val ≠ 0 := fun e => by
    have := congrArg (pv u) M'.val_inv
    rw [map_mul, e, zero_mul, map_one] at this
    exact zero_ne_one this
  have h1 : IsOpen {x : u.adicCompletion k | ‖x‖ ≤ 1} := by
    have : {x : u.adicCompletion k | ‖x‖ ≤ 1} = (u.adicCompletionIntegers k : Set (u.adicCompletion k)) := by
      ext x; exact (hb.nrm u x).1
    rw [this]; exact Valued.isOpen_valuationSubring _
  have h2 : IsOpen {x : u.adicCompletion k | ‖x‖ ≤ ‖pv u M'.val‖} := by
    have : {x : u.adicCompletion k | ‖x‖ ≤ ‖pv u M'.val‖} = (fun x => x * (pv u M'.val)⁻¹) ⁻¹' {x | ‖x‖ ≤ 1} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, norm_mul, norm_inv]
      rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.2 hm)]
    rw [this]; exact h1.preimage (continuous_id.mul continuous_const)
  have : {x : GL (Fin (J + 1)) (u.adicCompletion k) | K1 u M' x} = (KO u (J + 1) : Set _) ∩
      ⋂ b, (fun y : GL (Fin (J + 1)) (u.adicCompletion k) => (y.val - 1) (Fin.last J) b) ⁻¹' {x | ‖x‖ ≤ ‖pv u M'.val‖} := by
    ext y; simp only [K1, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  refine (isOpen_integralGL_adicCompletion₂ hb (K.cmp k (J + 1)) u).inter (isOpen_iInter_of_finite fun b => h2.preimage ?_)
  exact ((Units.continuous_val (M := Matrix (Fin (J + 1)) (Fin (J + 1)) (u.adicCompletion k))).sub continuous_const).matrix_elem _ b

theorem u1_open (K : AdelicBasicFacts) (u : Pl k) (M' : (Ad k)ˣ) : IsOpen (U1 (J := J) u M') := by
  rw [isOpen_iff_forall_mem_open]
  rintro g ⟨y, hy, hk⟩
  refine ⟨(fun z : G k (J + 1) => y * gv u z) ⁻¹' {x | K1 u M' x}, fun z hz => ⟨y, hy, hz⟩,
    (k1_open K u M').preimage (continuous_const.mul ((K.cmp k (J + 1)).cont.2.2 u)), hk⟩

theorem d_left (K : AdelicBasicFacts) (Sg : Finset (Pl k)) (ν h : G k n) (hν : IsUnipotentTrivialColumns₂ 0 ν) : ν * h ∈ DD Sg n ↔ h ∈ DD Sg n :=
  forall_congr' fun w => imp_congr_right fun _ => unipotentCompact_mul_left_iff K.mat w ν h hν

theorem u1_left (K : AdelicBasicFacts) (u : Pl k) (M' : (Ad k)ˣ) (ν h : G k (J + 1)) (hν : IsUnipotentTrivialColumns₂ 0 ν) : ν * h ∈ U1 u M' ↔ h ∈ U1 u M' := by
  have A := K.mat (u.adicCompletion k) (J + 1)
  have hy' : IsUnipotentTrivialColumns₂ 0 (gv u ν) := (((K.mat (Ad k) (J + 1)).map _ (pv u)).2.2.2 ν).2.2.2 0 hν
  constructor
  · rintro ⟨y, hu, h⟩
    refine ⟨y * gv u ν, ((A.z0 _).2.1).2 ((A.zs 0).2.1 _ _ (((A.z0 _).2.1).1 hu) hy'), ?_⟩
    rwa [map_mul, ← mul_assoc] at h
  · rintro ⟨y, hu, h⟩
    refine ⟨y * (gv u ν)⁻¹, ((A.z0 _).2.1).2 ((A.zs 0).2.1 _ _ (((A.z0 _).2.1).1 hu) ((A.zs 0).2.2 _ hy')), ?_⟩
    rw [map_mul]; simpa [mul_assoc] using h

theorem unipotentRadical_zero_rational_of_mirabolic_zero (K : AdelicBasicFacts) (γ : GL (Fin n) k) (hγ : IsUnipotentFromRow 0 γ) : IsUnipotentTrivialColumns₂ 0 (rat γ : G k n) := by
  have A := K.mat k n
  exact (((K.mat k n).map _ (algebraMap k (Ad k))).2.2.2 γ).2.2.2 0 (((A.z0 γ).2.1).1 (((A.z0 γ).1).2 hγ))

theorem k1_uni (u : Pl k) (M' : (Ad k)ˣ) (ν z : GL (Fin (J + 1)) (u.adicCompletion k)) (hν : Uni ν) (hk : ν ∈ KO u (J + 1))
    (hz : K1 u M' z) : K1 u M' (ν * z) := by
  refine ⟨mul_mem hk hz.1, fun b => ?_⟩
  have : ((ν * z).val - 1) (Fin.last J) b = (z.val - 1) (Fin.last J) b := by
    simp only [Matrix.sub_apply, Units.val_mul, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single (Fin.last J)]
    · rw [hν _ _ le_rfl, if_pos rfl, one_mul]
    · intro c _ hc
      rw [hν _ _ (Fin.le_last c), if_neg (Ne.symm hc), zero_mul]
    · simp
  rw [this]; exact hz.2 b

theorem d_right (K : AdelicBasicFacts) (Sg : Finset (Pl k)) (u : Pl k) (κ : GL (Fin n) (u.adicCompletion k)) (hκ : κ ∈ KO u n) (h : G k n)
    (hh : h ∈ DD Sg n) : h * finitePlaceEmbedding u κ ∈ DD Sg n := by
  have A := K.cmp k n
  intro w hw
  obtain ⟨y, hy, hk⟩ := hh w hw
  refine ⟨y, hy, ?_⟩
  by_cases e : w = u
  · subst e
    rw [map_mul, (A.jF w κ).2.1, ← mul_assoc]; exact mul_mem hk hκ
  · rw [map_mul, (A.jF u κ).2.2 w e, mul_one]; exact hk

theorem mem_iff (K : AdelicBasicFacts) (Sg : Finset (Pl k)) (u : Pl k) (hu : u ∉ Sg) (M' : (Ad k)ˣ) (h : G k (J + 1)) (hh : h ∈ DD Sg (J + 1)) :
    ∃ κ₀ ∈ KO u (J + 1), ∀ κ ∈ KO u (J + 1), (h * finitePlaceEmbedding u κ ∈ DD (insert u Sg) (J + 1) ∩ U1 u M' ↔ K1 u M' (κ₀ * κ)) := by
  have A := K.cmp k (J + 1)
  have B := K.mat (u.adicCompletion k) (J + 1)
  obtain ⟨y, hy, hk⟩ := hh u hu
  refine ⟨_, hk, fun κ hκ => ⟨?_, fun h1 => ⟨?_, y, hy, ?_⟩⟩⟩
  · rintro ⟨-, y', hy', h1⟩
    rw [map_mul, (A.jF u κ).2.1] at h1
    have e : y * gv u h * κ = (y * y'⁻¹) * (y' * (gv u h * κ)) := by group
    rw [e]
    have hU : Uni (y * y'⁻¹) := uni_mul B hy (uni_inv B hy')
    refine k1_uni u M' _ _ hU ?_ h1
    have e2 : y * y'⁻¹ = (y * gv u h * κ) * (y' * (gv u h * κ))⁻¹ := by group
    rw [e2]; exact mul_mem (mul_mem hk hκ) (inv_mem h1.1)
  · intro w hw
    exact d_right K Sg u κ hκ h hh w (fun e => hw (Finset.mem_insert_of_mem e))
  · rw [map_mul, (A.jF u κ).2.1, ← mul_assoc]; exact h1

end GeneralLinearForms.Proofs₂.RightInvariantFunctions
