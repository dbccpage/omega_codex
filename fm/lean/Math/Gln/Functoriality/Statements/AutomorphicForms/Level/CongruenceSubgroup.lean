import Gln.Functoriality.Statements.AutomorphicForms.Level.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
namespace ConductorIsoInvariance
variable {x : LF} {n : ℕ}

theorem mvCancel (X : GL (Fin n) ℂ) {a b : Fin n → ℂ} (h : X.val *ᵥ a = X.val *ᵥ b) : a = b := by
  have e : (X⁻¹).val * X.val = 1 := Units.inv_mul X
  calc a = ((X⁻¹).val * X.val) *ᵥ a := by rw [e, one_mulVec]
    _ = ((X⁻¹).val * X.val) *ᵥ b := by rw [← mulVec_mulVec, h, mulVec_mulVec]
    _ = b := by rw [e, one_mulVec]

theorem mvSurj (X : GL (Fin n) ℂ) (b : Fin n → ℂ) : ∃ a, X.val *ᵥ a = b :=
  ⟨(X⁻¹).val *ᵥ b, by
    have e : X.val * (X⁻¹).val = 1 := Units.mul_inv X
    rw [mulVec_mulVec, e, one_mulVec]⟩

def eqv (X : GL (Fin n) ℂ) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective X.val.mulVecLin ⟨fun _ _ h => mvCancel X h, fun b => mvSurj X b⟩

theorem finEq (X : GL (Fin n) ℂ) {S T : Submodule ℂ (Fin n → ℂ)} (h : ∀ a, X.val *ᵥ a ∈ T ↔ a ∈ S) :
    Module.finrank ℂ S = Module.finrank ℂ T := by
  have e : S.map ((eqv X : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = T := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (h a).2 ha
    · intro hb
      obtain ⟨a, rfl⟩ := mvSurj X b
      exact ⟨a, (h a).1 hb, rfl⟩
  rw [← e]
  exact (LinearEquiv.finrank_map_eq (eqv X) S).symm

theorem conj (X : GL (Fin n) ℂ) {A B : Mat n} (h : A * X.val = X.val * B) : B * (X⁻¹).val = (X⁻¹).val * A := by
  have e : (X⁻¹).val * X.val = 1 := Units.inv_mul X
  have e' : X.val * (X⁻¹).val = 1 := Units.mul_inv X
  calc B * (X⁻¹).val = ((X⁻¹).val * X.val) * B * (X⁻¹).val := by rw [e, one_mul]
    _ = (X⁻¹).val * (X.val * B) * (X⁻¹).val := by rw [Matrix.mul_assoc (X⁻¹).val]
    _ = (X⁻¹).val * (A * X.val) * (X⁻¹).val := by rw [h]
    _ = (X⁻¹).val * A * (X.val * (X⁻¹).val) := by simp only [Matrix.mul_assoc]
    _ = (X⁻¹).val * A := by rw [e', Matrix.mul_one]

theorem mvComm (X : GL (Fin n) ℂ) {A B : Mat n} (h : A * X.val = X.val * B) (a : Fin n → ℂ) :
    A *ᵥ (X.val *ᵥ a) = X.val *ᵥ (B *ᵥ a) := by
  rw [mulVec_mulVec, mulVec_mulVec, h]

theorem fixIff (X : GL (Fin n) ℂ) {A B : Mat n} (h : A * X.val = X.val * B) (a : Fin n → ℂ) :
    X.val *ᵥ a ∈ LinearMap.ker (A - 1).mulVecLin ↔ a ∈ LinearMap.ker (B - 1).mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  rw [mvComm X h]
  exact ⟨fun e => mvCancel X e, fun e => by rw [e]⟩

theorem thr {V U : WD x n} (X : GL (Fin n) ℂ) (h : ∀ w, U.ρ w * X.val = X.val * V.ρ w)
    {L : IntermediateField x.K x.Kb} (hL : Through V L) : Through U L := by
  refine ⟨hL.1, hL.2.1, fun w hw hz => ?_⟩
  have e' : X.val * (X⁻¹).val = 1 := Units.mul_inv X
  have e := h w
  rw [hL.2.2 w hw hz, Matrix.mul_one] at e
  calc U.ρ w = U.ρ w * (X.val * (X⁻¹).val) := by rw [e', Matrix.mul_one]
    _ = 1 := by rw [← Matrix.mul_assoc, e, e']

theorem artinCond_eq_of_conj {V U : WD x n} (X : GL (Fin n) ℂ) (hN : U.N * X.val = X.val * V.N)
    (h : ∀ w, U.ρ w * X.val = X.val * V.ρ w) (L : IntermediateField x.K x.Kb) : artinCond V L = artinCond U L := by
  have h1 : ∀ i, Module.finrank ℂ (ramFix V L i) = Module.finrank ℂ (ramFix U L i) := fun i =>
    finEq X fun a => by
      simp only [ramFix, Submodule.mem_iInf]
      exact forall_congr' fun w => forall_congr' fun _ => fixIff X (h w) a
  have h2 : ∀ a, X.val *ᵥ a ∈ U.inv ↔ a ∈ V.inv := fun a => by
    simp only [WD.inv, Submodule.mem_iInf]
    exact forall_congr' fun w => forall_congr' fun _ => fixIff X (h w) a
  have h3 : ∀ a, X.val *ᵥ a ∈ U.inertiaInvariantsKerMonodromy ↔ a ∈ V.inertiaInvariantsKerMonodromy := fun a => by
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, h2, LinearMap.mem_ker, mulVecLin_apply]
    refine and_congr_right fun _ => ?_
    rw [mvComm X hN]
    refine ⟨fun e => mvCancel X (by rw [e, mulVec_zero]), fun e => by rw [e, mulVec_zero]⟩
  simp only [artinCond, h1, finEq X h2, finEq X h3]

theorem isoSymm {V U : WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hr⟩ := h
  exact ⟨X⁻¹, conj X hN, fun w => conj X (hr w)⟩

theorem rowMul (A B : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) :
    (A * B) a b - (1 : Matrix (Fin n) (Fin n) x.K) a b =
      ∑ c, (A a c - (1 : Matrix (Fin n) (Fin n) x.K) a c) * B c b + (B a b - (1 : Matrix (Fin n) (Fin n) x.K) a b) := by
  have e : ∑ c, (1 : Matrix (Fin n) (Fin n) x.K) a c * B c b = B a b := by
    rw [← Matrix.mul_apply, Matrix.one_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, e, Matrix.mul_apply]
  ring

theorem sumBd {r : ℝ} (hr : 0 ≤ r) (A B : Matrix (Fin n) (Fin n) x.K) (a b : Fin n)
    (hA : ∀ c, ‖A a c - (1 : Matrix (Fin n) (Fin n) x.K) a c‖ ≤ r) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖∑ c, (A a c - (1 : Matrix (Fin n) (Fin n) x.K) a c) * B c b‖ ≤ r := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun c _ => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hB c b) (norm_nonneg _)).trans ((mul_one _).le.trans (hA c))

theorem maxCompact_eq_integralGL : RamanujanSelberg.KO x.v n = SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := (RamanujanSelberg.hkL x.F n x.v).1

theorem rPos (l : ℕ) : 0 < (x.q : ℝ) ^ (-(l : ℤ)) := by
  have h : x.q ≠ 0 := by
    simp only [LF.q, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _

theorem memOne {l : ℕ} {k : x.G n} : k ∈ MirabolicCongruenceSubgroup x n l ↔ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) ∧
    ∀ a b : Fin n, a.val + 1 = n → ‖k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ (x.q : ℝ) ^ (-(l : ℤ)) := by
  simp only [MirabolicCongruenceSubgroup, Set.mem_ofPred_eq, maxCompact_eq_integralGL]

def oneGrp (x : LF) (n l : ℕ) : Subgroup (x.G n) where
  carrier := MirabolicCongruenceSubgroup x n l
  one_mem' := memOne.2 ⟨one_mem _, fun a b _ => by simp⟩
  mul_mem' := fun {g h} hg hh => by
    obtain ⟨g1, g2⟩ := memOne.1 hg
    obtain ⟨h1, h2⟩ := memOne.1 hh
    refine memOne.2 ⟨mul_mem g1 h1, fun a b ha => ?_⟩
    rw [Units.val_mul, rowMul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (sumBd (rPos l).le _ _ a b (fun c => g2 a c ha) (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1) (h2 a b ha))
  inv_mem' := fun {g} hg => by
    obtain ⟨g1, g2⟩ := memOne.1 hg
    have i1 := inv_mem g1
    refine memOne.2 ⟨i1, fun a b ha => ?_⟩
    have e := rowMul g.val (g⁻¹).val a b
    have e1 : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    rw [e1, sub_self] at e
    have e2 : (g⁻¹).val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b =
        -∑ c, (g.val a c - (1 : Matrix (Fin n) (Fin n) x.K) a c) * (g⁻¹).val c b :=
      eq_neg_of_add_eq_zero_right e.symm
    rw [e2, norm_neg]
    exact sumBd (rPos l).le _ _ a b (fun c => g2 a c ha) (SymplecticTransfer.mem_integralGLSubgroup.1 i1).1

theorem oneOpen (l : ℕ) : IsOpen (MirabolicCongruenceSubgroup x n l) := by
  have e : MirabolicCongruenceSubgroup x n l = (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) ∩ ⋂ a : Fin n, ⋂ b : Fin n,
      {k : x.G n | a.val + 1 = n → ‖k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))} := by
    ext k
    simp only [memOne, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine (SymplecticTransfer.integralGLSubgroup_open).inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
  by_cases h : a.val + 1 = n
  · have e' : {k : x.G n | a.val + 1 = n → ‖k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))} =
        (fun k : x.G n => k.val a b) ⁻¹' Metric.closedBall ((1 : Matrix (Fin n) (Fin n) x.K) a b) ((x.q : ℝ) ^ (-(l : ℤ))) := by
      ext k
      simp [h, dist_eq_norm]
    rw [e']
    exact (IsUltrametricDist.isClopen_closedBall _ (rPos l).ne').isOpen.preimage
      (Units.continuous_val.matrix_elem a b)
  · have e' : {k : x.G n | a.val + 1 = n → ‖k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ (x.q : ℝ) ^ (-(l : ℤ))} = Set.univ := by
      ext k
      simp [h]
    rw [e']
    exact isOpen_univ

theorem oneZero : oneGrp x n 0 = SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by
  ext k
  refine ⟨fun h => (memOne.1 h).1, fun h => memOne.2 ⟨h, fun a b _ => ?_⟩⟩
  have h1 : ‖k.val a b‖ ≤ 1 := (SymplecticTransfer.mem_integralGLSubgroup.1 h).1 a b
  have h2 : ‖(1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ 1 := by
    by_cases e : a = b
    · rw [e, one_apply_eq, norm_one]
    · rw [one_apply_ne e, norm_zero]
      exact zero_le_one
  have h3 : ‖k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
  simpa using h3

end ConductorIsoInvariance

theorem isoCond : IsoCond := by
  intro x n V U f h hc
  obtain ⟨⟨L, hL⟩, hf⟩ := hc
  obtain ⟨X, hN, hr⟩ := id h
  obtain ⟨Y, _, hs⟩ := ConductorIsoInvariance.isoSymm h
  refine ⟨⟨L, ConductorIsoInvariance.thr X hr hL⟩, fun L' hL' => ?_⟩
  rw [← ConductorIsoInvariance.artinCond_eq_of_conj X hN hr L']
  exact hf L' (ConductorIsoInvariance.thr Y hs hL')

theorem kSub : MirabolicCongruenceSubgroupIsOpen := fun x n l => ⟨ConductorIsoInvariance.oneGrp x n l, rfl, ConductorIsoInvariance.oneOpen l,
  fun _ h => (ConductorIsoInvariance.memOne.1 h).1, fun e => by subst e; exact ConductorIsoInvariance.oneZero⟩

end WeilDeligneDictionary
