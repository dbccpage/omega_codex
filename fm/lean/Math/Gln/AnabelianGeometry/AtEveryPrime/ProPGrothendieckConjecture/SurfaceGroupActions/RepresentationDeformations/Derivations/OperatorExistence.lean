import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorExistence
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions
open Filter Matrix
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p} {w : ℂ_[p]} {ν : Fam p X.E}

lemma op_ex_atEveryPrime (h : IsNaturalTensorDerivation X.χ w ν) : ∃ T : X.F →ₗ[ℂ_[p]] X.F, IsInducedOperatorAtEveryPrime ν T := by
  let G : Submodule ℂ_[p] (X.F × X.F) :=
    { carrier := {x | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : _) (φ : _) (c : ι → _), TransformsByAtEveryPrime ρ φ ∧ x = (cbAtEveryPrime φ c, cbAtEveryPrime φ (ν ι ρ *ᵥ c))}
      add_mem' := by
        rintro _ _ ⟨ι, _, _, ρ, φ, c, a, rfl⟩ ⟨κ, _, _, ρ', φ', c', b, rfl⟩
        refine ⟨ι ⊕ κ, _, _, _, _, Sum.elim c c', transformsBy_matrixRepSum_atEveryPrime a b, ?_⟩
        rw [tensorDerivation_matrixRepSum h a.1 b.1]
        ext <;> simp [cbAtEveryPrime, fromBlocks_mulVec]
      zero_mem' := ⟨Empty, inferInstance, inferInstance, 1, 0, 0, ⟨continuous_const, (·.elim)⟩, by ext <;> simp [cbAtEveryPrime]⟩
      smul_mem' := by
        rintro r _ ⟨ι, _, _, ρ, φ, c, a, rfl⟩
        refine ⟨ι, _, _, ρ, φ, r • c, a, ?_⟩
        rw [mulVec_smul]
        exact Prod.ext ((ntLAtEveryPrime φ).map_smul _ _).symm ((ntLAtEveryPrime φ).map_smul _ _).symm }
  obtain ⟨g, hg⟩ := (LinearMap.fst _ _ _ ∘ₗ G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 (by
    rintro ⟨_, ι, _, _, ρ, φ, c, a, rfl⟩ h0
    refine Subtype.ext (Prod.ext h0 (tensorDerivation_mulVec_mem h a.1 (ntLAtEveryPrime φ).ker.toAddSubmonoid (fun l c hc => funext fun q => (combination_linearMap_comp_atEveryPrime l c q).trans ?_)
      (fun e c hc => funext fun q => (combination_mulVec_of_transformsBy_atEveryPrime a e c q).trans (congrFun hc _)) c h0))
    rw [show cbAtEveryPrime φ c = 0 from hc]; simp))
  exact ⟨LinearMap.snd _ _ _ ∘ₗ G.subtype ∘ₗ g, fun ι _ _ ρ φ a c => congr(($hg ⟨_, ι, _, _, ρ, φ, c, a, rfl⟩).1.2)⟩
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]}

omit [DecidableEq ι] in
lemma sum_mul_smul_mul_eq_combination_mul_atEveryPrime (x y : ι → ℂ_[p]) (a b : X.Q) : ∑ t : ι × ι, (φ t.1 a * φ t.2 b) • (x t.1 * y t.2) = cbAtEveryPrime φ x a * cbAtEveryPrime φ y b := by
  simp only [cbAtEveryPrime, Finset.sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]
variable (h : IsNaturalTensorDerivation X.χ w ν) (a : TransformsByAtEveryPrime ρ φ)
include h a

lemma degreeBelow_combination_tensorDerivation_mulVec_atEveryPrime {O : Subgroup X.Q} {c : ℕ} (hO : IsOpen (O : Set X.Q)) (x : ι → ℂ_[p]) (hx : IsKilledByAugmentationPowerAtEveryPrime O c (cbAtEveryPrime φ x)) : IsKilledByAugmentationPowerAtEveryPrime O c (cbAtEveryPrime φ (ν ι ρ *ᵥ x)) := by
  refine tensorDerivation_mulVec_mem_of_eventually h a.1 ((evPAtEveryPrime O c).comap (ntLAtEveryPrime φ)).toAddSubmonoid (fun l x hx => ⟨continuous_combination_of_transformsBy_atEveryPrime a _, fun L u v => funext fun y => ?_⟩)
    ((eventually_rel_action_inv_atEveryPrime (R := fun q r => q ∈ O → r ∈ O) fun q => ?_).mono fun e he x hx => ⟨continuous_combination_of_transformsBy_atEveryPrime a _, fun L u v => funext fun y => ?_⟩) x hx
  · have := iteratedDifference_map_comp_mulEquiv (.refl _) l.toAddMonoidHom (cbAtEveryPrime φ x) L y
    rw [show IteratedDifference₂ _ (cbAtEveryPrime φ x) = 0 from hx.2 _ (by simpa using u) (by simpa using v)] at this
    simp [← combination_linearMap_comp_atEveryPrime] at this
    exact this
  · have : ∀ᶠ x : X.Q × X.Q in nhds (q, q), x.1⁻¹ * x.2 ∈ O := (show Continuous fun x : X.Q × X.Q => x.1⁻¹ * x.2 by fun_prop).continuousAt.eventually (hO.mem_nhds (by simp))
    exact this.mono fun x hx h1 => by simpa using O.mul_mem h1 hx
  · have := iteratedDifference_map_comp_mulEquiv (X.κ e⁻¹) (.id _) (cbAtEveryPrime φ x) L y
    rw [show IteratedDifference₂ _ (cbAtEveryPrime φ x) = 0 from hx.2 _ (by simpa using u) (by simpa using fun q hq => he q (v q hq))] at this
    simp only [AddMonoidHom.id_apply, ← combination_mulVec_of_transformsBy_atEveryPrime a] at this
    exact this

lemma op_lc_atEveryPrime (x : ι → ℂ_[p]) (hx : IsLocallyConstant (cbAtEveryPrime φ x)) : cbAtEveryPrime φ (ν ι ρ *ᵥ x) = 0 := by
  have := tensorDerivation_mulVec_pair_mem h a.1 (ρ' := (1 : X.E →* Matrix ι ι ℚ_[p])) continuous_const
    ⟨⟨{z | (∀ q r, cbAtEveryPrime φ x q = cbAtEveryPrime φ x r → ntLAtEveryPrime φ z.1 q = ntLAtEveryPrime φ z.1 r) ∧ ntLAtEveryPrime φ z.1 = ntLAtEveryPrime φ z.2},
      fun u v => ⟨fun q r e => by simp [u.1 q r e, v.1 q r e], by simp [u.2, v.2]⟩⟩, by simp⟩
    (fun l c d u => ⟨fun q r e => (combination_linearMap_comp_atEveryPrime l c q).trans ((congrArg l (u.1 q r e)).trans (combination_linearMap_comp_atEveryPrime l c r).symm),
      funext fun q => (combination_linearMap_comp_atEveryPrime l c q).trans ((congrArg l (congrFun u.2 q)).trans (combination_linearMap_comp_atEveryPrime l d q).symm)⟩)
    ((eventually_rel_action_inv_atEveryPrime (R := fun q r => cbAtEveryPrime φ x r = cbAtEveryPrime φ x q) fun q => ?_).mono fun e he c d u => ?_) x x ⟨fun _ _ e => e, rfl⟩
  · rw [tensorDerivation_eq_zero_of_eventually_one h (ρ := (1 : X.E →* Matrix ι ι ℚ_[p])) continuous_const (.of_forall fun _ => rfl)] at this
    exact this.2.trans (by simp)
  · exact ((hx.comp_continuous continuous_snd).eventually_eq (q, q)).mp (((hx.comp_continuous continuous_fst).eventually_eq (q, q)).mono fun z u v => v.trans u.symm)
  · have : ntLAtEveryPrime φ (bc (ρ e) *ᵥ c) = ntLAtEveryPrime φ c := funext fun q => (combination_mulVec_of_transformsBy_atEveryPrime a e c q).trans (u.1 _ _ (he q))
    refine ⟨this ▸ u.1, ?_⟩
    simpa [this, bc_one₂] using u.2

lemma op_co_atEveryPrime {κ : Type} [Fintype κ] (z : ι → ℂ_[p]) (u v : κ → ι → ℂ_[p]) (hz : ∀ x y, cbAtEveryPrime φ z (x * y) = ∑ k, cbAtEveryPrime φ (u k) x * cbAtEveryPrime φ (v k) y) (x y : X.Q) :
    cbAtEveryPrime φ (ν ι ρ *ᵥ z) (x * y) = ∑ k, (cbAtEveryPrime φ (ν ι ρ *ᵥ u k) x * cbAtEveryPrime φ (v k) y + cbAtEveryPrime φ (u k) x * cbAtEveryPrime φ (ν ι ρ *ᵥ v k) y) := by
  have := tensorDerivation_mulVec_pair_mem h a.1 (continuous_matrixRepTensor a.1 a.1) ⟨⟨{s | ∀ x y, ntLAtEveryPrime φ s.1 (x * y) = ∑ t : ι × ι, (φ t.1 x * φ t.2 y) • s.2 t},
      fun u v x y => by simp [u x y, v x y, Finset.sum_add_distrib]⟩, by simp⟩
    (fun l c d u x y => (combination_linearMap_comp_atEveryPrime l c _).trans ((congrArg l (u x y)).trans (by simp)))
    (.of_forall fun e c d u x y => (combination_mulVec_of_transformsBy_atEveryPrime a e c _).trans (by
      rw [map_mul]
      refine (u _ _).trans ?_
      simp only [bc_mulVec_apply, (a.2 _).2, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.smul_sum, Finset.sum_smul, smul_smul]
      refine Fintype.sum_equiv (.prodComm _ _) _ _ fun s => ?_
      simp [matrixRepTensor, mul_mul_mul_comm, mul_comm])) z (∑ k, fun t => u k t.1 * v k t.2) (fun x y => (hz x y).trans (by
      simp only [← sum_mul_smul_mul_eq_combination_mul_atEveryPrime, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_comm)) x y
  refine this.trans ?_
  simp only [kronecker_tensorDerivation_matrixRepTensor h a.1 a.1, mulVec_sum, Finset.sum_apply, kroneckerSum_mulVec_mul, ← sum_mul_smul_mul_eq_combination_mul_atEveryPrime, Finset.smul_sum, smul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_comm
omit h a

theorem op_of_an_of_rp_atEveryPrime : LogarithmConvergenceBoundsAtEveryPrime → FamiliesDerivationsFromGeneratorsAtEveryPrime → InducedOperatorExistsAtEveryPrime := fun an rp p _ X w ν h => by
  obtain ⟨T, hT⟩ := op_ex_atEveryPrime h
  refine ⟨T, hT, fun O c f g hO hf hg => ?_, fun σ n _ _ _ r fa fi => ?_⟩
  · obtain ⟨d, ρ, φ, a, -, b, -⟩ := ((an p X).2 O c hO).2.2
    obtain ⟨x, rfl⟩ := b f hf
    obtain ⟨y, rfl⟩ := b g hg
    rw [hT _ _ _ a, hT _ _ _ a]
    refine ⟨degreeBelow_combination_tensorDerivation_mulVec_atEveryPrime h a hO x hf, ?_, op_lc_atEveryPrime h a x⟩
    rw [show cbAtEveryPrime φ x * cbAtEveryPrime φ y = cbAtEveryPrime (fun t q => φ t.1 q * φ t.2 q) fun t : _ × _ => x t.1 * y t.2 from funext fun q => (sum_mul_smul_mul_eq_combination_mul_atEveryPrime x y q q).symm, hT _ _ _ (transformsBy_matrixRepTensor_atEveryPrime a a)]
    ext q
    simp only [kronecker_tensorDerivation_matrixRepTensor h a.1 a.1, Pi.add_apply, Pi.mul_apply, ← sum_mul_smul_mul_eq_combination_mul_atEveryPrime, ← Finset.sum_add_distrib, ← smul_add, ← kroneckerSum_mulVec_mul]
    rfl
  cases isEmpty_or_nonempty n
  · exact ⟨fun k => isEmptyElim k, fun x y => Subsingleton.elim _ _⟩
  classical
  obtain ⟨O, hO⟩ := (rp.2 p X σ n r fa).2.2.2.1 fi
  have key (I : σ →₀ ℕ) := ((an p X).2 O.toSubgroup (I.degree + 1) O.isOpen).2.2
  refine ⟨fun k l I => ?_, fun x y => ?_⟩
  · obtain ⟨d, ρ, φ, a, -, b, -⟩ := key I
    obtain ⟨z, e⟩ := b _ (hO k l I)
    show Continuous (T _)
    rw [e, hT _ _ _ a]; exact continuous_combination_of_transformsBy_atEveryPrime a _
  ext k l I
  obtain ⟨d, ρ, φ, a, -, b, -⟩ := key I
  choose! z hz using fun (s : n × n × (σ →₀ ℕ)) (hs : s.2.2 ≤ I) => b _ (polynomialOnSubgroup_mono_atEveryPrime (hO s.1 s.2.1 s.2.2) le_rfl (Nat.succ_le_succ (Finsupp.degree_mono hs)))
  have := op_co_atEveryPrime h a (κ := n × Finset.HasAntidiagonal.antidiagonal I) (z (k, l, I)) (fun s => z (k, s.1, s.2.1.1)) (fun s => z (s.1, l, s.2.1.2))
  have e1 (m : n) (s : Finset.HasAntidiagonal.antidiagonal I) := hz (k, m, s.1.1) (le_self_add.trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.1 s.2))
  have e2 (m : n) (s : Finset.HasAntidiagonal.antidiagonal I) := hz (m, l, s.1.2) (le_add_self.trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.1 s.2))
  simp only [← hT _ _ _ a, ← hz (k, l, I) le_rfl, ← e1, ← e2, Fintype.sum_prod_type, Finset.sum_add_distrib] at this
  have cm (A B : Matrix n n (PS p σ)) : MvPowerSeries.coeff I ((A * B) k l) = ∑ m, ∑ s : Finset.HasAntidiagonal.antidiagonal I, A k m s.1.1 * B m l s.1.2 := by
    simp only [mul_apply, map_sum, MvPowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun m _ => (Finset.sum_coe_sort _ _).symm
  rw [Matrix.add_apply, map_add, cm, cm]
  exact this (fun x y => by rw [map_mul]; exact cm _ _) x y

end ProPGrothendieck.SurfaceGroupOuterActions
