import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.HighestWeightFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
section

open scoped Matrix Classical Topology
open WeilDeligneTheory (Mat)
open Filter
namespace UnitaryTraceComparison
namespace Wt
variable {n d : ℕ}

def Alg (ξ : GL (Fin n) ℂ →* Mat d ℂ) : Prop :=
  ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i j,
    ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)

theorem eq_of_entire_of_continuous_at_infinity_via_liouville {F G : ℂ → Fin d → ℂ} (hF : Differentiable ℂ F) (hG : Continuous G)
    (h : ∀ z ≠ 0, F z = G z⁻¹) (z z' : ℂ) : F z = F z' := by
  have h1 : Tendsto (fun z : ℂ => G z⁻¹) (cocompact ℂ) (𝓝 (G 0)) := by
    refine (hG.tendsto 0).comp ?_
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h2 : Tendsto F (cocompact ℂ) (𝓝 (G 0)) := by
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (h z hz).symm
  rw [hF.apply_eq_of_tendsto_cocompact z h2, hF.apply_eq_of_tendsto_cocompact z' h2]

theorem diff_eval {σ : Type} (x : ℂ → σ → ℂ) (hx : ∀ p, Differentiable ℂ fun z => x z p)
    (P : MvPolynomial σ ℂ) : Differentiable ℂ fun z => MvPolynomial.eval (x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hx i)

theorem Alg.diff {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) (γ : ℂ → GL (Fin n) ℂ) (c : ℂ)
    (hγ : ∀ i j, Differentiable ℂ fun z => (γ z).val i j) (hc : ∀ z, (γ z).val.det = c)
    (v : Fin d → ℂ) : Differentiable ℂ fun z => ξ (γ z) *ᵥ v := by
  obtain ⟨N, P, hP⟩ := h
  have hc0 : c ≠ 0 := hc 0 ▸ DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne _
  have he : ∀ i j, Differentiable ℂ fun z => ξ (γ z) i j := fun i j => by
    have : (fun z => ξ (γ z) i j) = fun z =>
        MvPolynomial.eval (fun p : Fin n × Fin n => (γ z).val p.1 p.2) (P i j) * (c ^ N)⁻¹ := by
      ext z
      rw [← hP, hc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc0), mul_one]
    rw [this]
    exact (diff_eval (fun z (p : Fin n × Fin n) => (γ z).val p.1 p.2) (fun p => hγ p.1 p.2) (P i j)).mul_const _
  refine differentiable_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Differentiable.fun_sum fun j _ => (he i j).mul_const _

noncomputable def dg : (Fin n → ℂˣ) →* GL (Fin n) ℂ where
  toFun t := ⟨Matrix.diagonal fun i => (t i : ℂ), Matrix.diagonal fun i => ((t i)⁻¹ : ℂˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := by ext; simp
  map_mul' s t := by ext : 1; simp [Matrix.diagonal_mul_diagonal]

theorem diagonalGL_val₃ (t : Fin n → ℂˣ) : (dg t).val = Matrix.diagonal fun i => (t i : ℂ) := rfl

noncomputable def ch (ν : Fin n → ℤ) : (Fin n → ℂˣ) →* ℂ where
  toFun t := ∏ i, (t i : ℂ) ^ ν i
  map_one' := by simp
  map_mul' s t := by simp [mul_zpow, Finset.prod_mul_distrib]

theorem torusCharacter_apply (ν : Fin n → ℤ) (t : Fin n → ℂˣ) : ch ν t = ∏ i, (t i : ℂ) ^ ν i := rfl

theorem torusCharacter_add (μ ν : Fin n → ℤ) (t : Fin n → ℂˣ) : ch (μ + ν) t = ch μ t * ch ν t := by
  simp [torusCharacter_apply, zpow_add₀, Finset.prod_mul_distrib]

theorem torusCharacter_injective₂ : Function.Injective (ch (n := n)) := by
  intro μ ν h
  ext i
  have h1 : ∀ κ : Fin n → ℤ, ch κ (Pi.mulSingle i (Units.mk0 2 two_ne_zero)) = (2 : ℂ) ^ κ i := by
    intro κ
    rw [torusCharacter_apply, Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
    · simp
  have h2 : (2 : ℂ) ^ μ i = 2 ^ ν i := by rw [← h1, ← h1, h]
  have h3 : (2 : ℝ) ^ μ i = 2 ^ ν i := by simpa using congrArg norm h2
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h3

theorem torus_characters_linearIndependent (s : Finset (Fin n → ℤ)) (B : (Fin n → ℤ) → Fin d → ℂ)
    (h : ∀ t, ∑ ν ∈ s, ch ν t • B ν = 0) : ∀ ν ∈ s, B ν = 0 := by
  intro ν hν
  ext k
  have := (linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).comp _ torusCharacter_injective₂
  refine linearIndependent_iff'.1 this s (fun ν => B ν k) ?_ ν hν
  ext t
  have := congrFun (h t) k
  simpa [mul_comm] using this

def TorusCharacterSpan₂ (n : ℕ) : Submodule ℂ ((Fin n → ℂˣ) → ℂ) :=
  Submodule.span ℂ (Set.range fun (ν : Fin n → ℤ) t => ch ν t)

theorem mul_torusCharacter_mem_span {f : (Fin n → ℂˣ) → ℂ} (hf : f ∈ TorusCharacterSpan₂ n) (μ : Fin n → ℤ) :
    (fun t => f t * ch μ t) ∈ TorusCharacterSpan₂ n := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact Submodule.subset_span ⟨ν + μ, by ext t; simp [torusCharacter_add]⟩
  | zero => convert (TorusCharacterSpan₂ n).zero_mem using 1; ext; simp
  | add x y _ _ hx hy => convert (TorusCharacterSpan₂ n).add_mem hx hy using 1; ext; simp [add_mul]
  | smul c x _ hx => convert (TorusCharacterSpan₂ n).smul_mem c hx using 1; ext; simp [mul_assoc]

theorem eval_diagonal_mem_characterSpan (P : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun t => MvPolynomial.eval (fun p : Fin n × Fin n => (dg t).val p.1 p.2) P) ∈ TorusCharacterSpan₂ n := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (fun t => ch (0 : Fin n → ℤ) t) ∈ TorusCharacterSpan₂ n := Submodule.subset_span ⟨0, rfl⟩
    convert (TorusCharacterSpan₂ n).smul_mem a this using 1
    ext t; simp [torusCharacter_apply]
  | add p q hp hq => simp only [map_add]; exact (TorusCharacterSpan₂ n).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    by_cases h : i.1 = i.2
    · convert mul_torusCharacter_mem_span hp (Pi.single i.1 1) using 3 with t
      rw [torusCharacter_apply, Finset.prod_eq_single i.1]
      · simp [diagonalGL_val₃, ← h]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    · convert (TorusCharacterSpan₂ n).zero_mem using 1
      ext t; simp [diagonalGL_val₃, Matrix.diagonal_apply_ne _ h]

theorem Alg.torus {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) :
    ∃ (s : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → Mat d ℂ), ∀ t, ξ (dg t) = ∑ ν ∈ s, ch ν t • A ν := by
  obtain ⟨N, P, hP⟩ := h
  have he : ∀ i j, (fun t => ξ (dg t) i j) ∈ TorusCharacterSpan₂ n := fun i j => by
    convert mul_torusCharacter_mem_span (eval_diagonal_mem_characterSpan (P i j)) (fun _ => -(N : ℤ)) using 2 with t
    rw [← hP, mul_assoc, diagonalGL_val₃, Matrix.det_diagonal, torusCharacter_apply, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    simp
  choose c hc using fun i j => Finsupp.mem_span_range_iff_exists_finsupp.1 (he i j)
  refine ⟨Finset.univ.biUnion fun p : Fin d × Fin d => (c p.1 p.2).support,
    fun ν => Matrix.of fun i j => c i j ν, fun t => ?_⟩
  ext i j
  have := congrFun (hc i j) t
  rw [← this, Finsupp.sum_of_support_subset _
    (Finset.subset_biUnion_of_mem (fun p : Fin d × Fin d => (c p.1 p.2).support)
      (Finset.mem_univ (i, j))) _ (by simp)]
  simp [Matrix.sum_apply, mul_comm]

end Wt
end UnitaryTraceComparison
end
section

open scoped Matrix Classical
open WeilDeligneTheory (Mat)
namespace UnitaryTraceComparison
namespace Wt
variable {n d : ℕ}

noncomputable def tv {i j : Fin n} (h : i ≠ j) (z : ℂ) : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j z)
    (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

theorem transvectionGL_val {i j : Fin n} (h : i ≠ j) (z : ℂ) : (tv h z).val = Matrix.transvection i j z := rfl

theorem Alg.differentiable_transvection_mulVec {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) {i j : Fin n} (hij : i ≠ j) (v) :
    Differentiable ℂ fun z => ξ (tv hij z) *ᵥ v := by
  refine h.diff _ 1 (fun a b => ?_) (fun z => Matrix.det_transvection_of_ne _ _ hij _) v
  simp only [transvectionGL_val, Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> fun_prop

theorem transvectionGL_zero {i j : Fin n} (h : i ≠ j) : tv h 0 = 1 := by
  ext : 1; simp [transvectionGL_val]

theorem swap_mul_transvections_blockTriangular {i j : Fin n} (h : j < i) {z : ℂ} (hz : z ≠ 0) :
    (Matrix.swap ℂ i j * (Matrix.transvection j i (-z⁻¹) * Matrix.transvection i j z)).BlockTriangular id := by
  intro a b hab
  have hab' : b < a := hab
  by_cases ha : a = i
  · subst ha
    rw [Matrix.swap_mul_apply_left, Matrix.transvection_mul_apply_same]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hb : j = b
    · subst hb; simp [h.ne, h.ne', hz]
    · simp [hb, h.ne', hab'.ne']
  · by_cases ha' : a = j
    · subst ha'
      rw [Matrix.swap_mul_apply_right, Matrix.transvection_mul_apply_of_ne _ _ _ _ h.ne']
      simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, hab'.ne', (hab'.trans h).ne']
    · rw [Matrix.swap_mul_of_ne ha ha', Matrix.transvection_mul_apply_of_ne _ _ _ _ ha']
      simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, hab'.ne', Ne.symm ha]

theorem Alg.fix {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) {v}
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = v) (g) : ξ g *ᵥ v = v := by
  have ht : ∀ {i j : Fin n} (hij : i ≠ j) (z : ℂ), ξ (tv hij z) *ᵥ v = v := by
    intro i j hij z
    rcases hij.lt_or_gt with hl | hl
    · refine hv _ fun a b hab => ?_
      have hab' : b < a := hab
      have : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hl hab'
      simp [transvectionGL_val, Matrix.transvection, Matrix.single_apply, this, hab'.ne']
    · have := eq_of_entire_of_continuous_at_infinity_via_liouville (h.differentiable_transvection_mulVec hij v)
        (h.differentiable_transvection_mulVec hij.symm (ξ (Matrix.GeneralLinearGroup.swap ℂ i j) *ᵥ v)).continuous (fun y hy => by
          have h1 := hv (Matrix.GeneralLinearGroup.swap ℂ i j * (tv hij.symm (-y⁻¹) * tv hij y))
            (swap_mul_transvections_blockTriangular hl hy)
          have h2 : tv hij y = tv hij.symm y⁻¹ * Matrix.GeneralLinearGroup.swap ℂ i j *
              (Matrix.GeneralLinearGroup.swap ℂ i j * (tv hij.symm (-y⁻¹) * tv hij y)) := by
            ext : 1
            simp only [Units.val_mul, transvectionGL_val, Matrix.GeneralLinearGroup.val_swap]
            rw [mul_assoc, ← mul_assoc (Matrix.swap ℂ i j), Matrix.swap_mul_self, one_mul, ← mul_assoc,
              Matrix.transvection_mul_transvection_same _ _ hij.symm]
            simp
          show ξ (tv hij y) *ᵥ v = _
          rw [h2, map_mul, ← Matrix.mulVec_mulVec, h1, map_mul, ← Matrix.mulVec_mulVec]) z 0
      simpa [transvectionGL_zero] using this
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ g : GL (Fin n) ℂ, g.val = M → ξ g *ᵥ v = v) g.val (DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne g) ?_ ?_ ?_ g rfl
  · intro D _ g hg
    exact hv g (hg ▸ Matrix.blockTriangular_diagonal D)
  · intro t g hg
    have : g = tv t.hij t.c := Units.ext hg
    rw [this, ht]
  · intro A B hA hB h1 h2 g hg
    have : g = Matrix.GeneralLinearGroup.mkOfDetNeZero A hA * Matrix.GeneralLinearGroup.mkOfDetNeZero B hB :=
      Units.ext hg
    rw [this, map_mul, ← Matrix.mulVec_mulVec, h2 _ rfl, h1 _ rfl]

theorem trivial_of_highestWeight_zero (n d : ℕ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) (h : DefiniteUnitaryGroup.IsHighestWeightRep 0 ξ) : d = 1 ∧ ∀ g, ξ g = 1 := by
  obtain ⟨ha, hi, v, hv0, hv⟩ := h
  have hf := Alg.fix (ξ := ξ) ha (v := v) fun b hb => by simpa using hv b hb
  have hs : ∀ g, ∀ w ∈ ℂ ∙ v, ξ g *ᵥ w = w := fun g w hw => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Matrix.mulVec_smul, hf]
  have ht : (ℂ ∙ v) = ⊤ := (hi.2 _ fun g w hw => by rwa [hs g w hw]).resolve_left (by simpa using hv0)
  refine ⟨?_, fun g => ?_⟩
  · have := finrank_span_singleton (K := ℂ) hv0
    rw [ht] at this
    simpa using this
  · refine Matrix.ext_iff_mulVec.2 fun w => ?_
    rw [hs g w (ht ▸ Submodule.mem_top), Matrix.one_mulVec]

end Wt
end UnitaryTraceComparison
end
section

open scoped Matrix Classical
open WeilDeligneTheory (Mat)
namespace UnitaryTraceComparison
namespace Wt
variable {n d : ℕ}

def IsWeightVector (ξ : GL (Fin n) ℂ →* Mat d ℂ) (ν : Fin n → ℤ) (v : Fin d → ℂ) : Prop :=
  ∀ t, ξ (dg t) *ᵥ v = ch ν t • v

theorem Alg.exists_weight_decomposition {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) : ∃ s : Finset (Fin n → ℤ),
    (∀ ν v, v ≠ 0 → IsWeightVector ξ ν v → ν ∈ s) ∧
    ∀ w, ∃ u : (Fin n → ℤ) → Fin d → ℂ, w = ∑ ν ∈ s, u ν ∧ ∀ ν ∈ s, IsWeightVector ξ ν (u ν) := by
  obtain ⟨s, A, hA⟩ := h.torus
  have hA' : ∀ t w, ξ (dg t) *ᵥ w = ∑ ν ∈ s, ch ν t • A ν *ᵥ w := fun t w => by
    rw [hA, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
  refine ⟨s, fun ν v hv hW => ?_, fun w => ⟨fun ν => A ν *ᵥ w, ?_, fun ν hν t => ?_⟩⟩
  · by_contra hν
    have := torus_characters_linearIndependent (insert ν s) (fun κ => if κ = ν then -v else A κ *ᵥ v) (fun t => by
      rw [Finset.sum_insert hν, if_pos rfl, smul_neg, ← hW t, hA', neg_add_eq_zero]
      exact Finset.sum_congr rfl fun κ hκ => by rw [if_neg (by rintro rfl; exact hν hκ)])
      ν (Finset.mem_insert_self _ _)
    simp [hv] at this
  · simpa using hA' 1 w
  · refine sub_eq_zero.1 (torus_characters_linearIndependent s (fun ν => ξ (dg t) *ᵥ A ν *ᵥ w - ch ν t • A ν *ᵥ w) (fun u => ?_) ν hν)
    have h1 : ξ (dg (t * u)) *ᵥ w = ξ (dg t) *ᵥ ξ (dg u) *ᵥ w := by
      rw [map_mul, map_mul, Matrix.mulVec_mulVec]
    rw [hA' (t * u), hA' u, Matrix.mulVec_sum] at h1
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, Matrix.mulVec_smul, map_mul] at h1 ⊢
    rw [← h1, sub_eq_zero]
    exact Finset.sum_congr rfl fun κ _ => by rw [mul_comm]

def hh (ν : Fin n → ℤ) : ℤ := ∑ i : Fin n, ((i : ℕ) : ℤ) * ν i

noncomputable def lam (z : ℂˣ) : Fin n → ℂˣ := fun i => z ^ (-((i : ℕ) : ℤ))

theorem torusCharacter_cocharacter (ν : Fin n → ℤ) (z : ℂˣ) : ch ν (lam z) = (z : ℂ) ^ (-hh ν) := by
  simp only [torusCharacter_apply, lam, hh, Units.val_zpow_eq_zpow_val, ← zpow_mul, ← Finset.sum_neg_distrib,
    neg_mul]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ z.ne_zero]

theorem det_scaled_triangular_eq_det {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (z : ℂ) :
    (Matrix.of fun i j : Fin n => b.val i j * z ^ ((j : ℕ) - i)).det = b.val.det := by
  rw [Matrix.det_of_isUpperTriangular hb, Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j h
    simp [hb h]

noncomputable def bz {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (z : ℂ) : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (det_scaled_triangular_eq_det hb z ▸ DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne b)

theorem scaledTriangular_val {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (z : ℂ) (i j) :
    (bz hb z).val i j = b.val i j * z ^ ((j : ℕ) - i) := rfl

theorem bz_mul_dg_lam {b : GL (Fin n) ℂ} (hb : b.val.BlockTriangular id) (z : ℂˣ) :
    bz hb z * dg (lam z) = dg (lam z) * b := by
  ext i j
  simp only [Units.val_mul, diagonalGL_val₃, Matrix.mul_diagonal, Matrix.diagonal_mul, scaledTriangular_val, lam,
    Units.val_zpow_eq_zpow_val]
  by_cases h : j < i
  · simp [hb h]
  · have : (i : ℕ) ≤ j := not_lt.1 h
    rw [← zpow_natCast, mul_assoc, ← zpow_add₀ z.ne_zero, mul_comm]
    congr 2
    omega

theorem Alg.tri {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) {μ v} (hv : IsWeightVector ξ μ v)
    (hm : ∀ ν w, w ≠ 0 → IsWeightVector ξ ν w → hh μ ≤ hh ν) {b : GL (Fin n) ℂ}
    (hb : b.val.BlockTriangular id) : ξ b *ᵥ v = (∏ i, b.val i i ^ μ i) • v := by
  obtain ⟨s, -, hs⟩ := h.exists_weight_decomposition
  obtain ⟨u, hu, hu'⟩ := hs (ξ b *ᵥ v)
  have hF := h.diff (bz hb) b.val.det (fun i j => by simp only [scaledTriangular_val]; fun_prop) (det_scaled_triangular_eq_det hb) v
  have := eq_of_entire_of_continuous_at_infinity_via_liouville (G := fun y => ∑ ν ∈ s, y ^ (hh ν - hh μ).toNat • u ν) hF (by fun_prop) (fun z hz => by
    have h1 : ξ (bz hb z) *ᵥ ξ (dg (lam (Units.mk0 z hz))) *ᵥ v =
        ξ (dg (lam (Units.mk0 z hz))) *ᵥ ξ b *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, ← bz_mul_dg_lam hb]
      rfl
    rw [hv, hu, Matrix.mulVec_sum, Matrix.mulVec_smul, torusCharacter_cocharacter] at h1
    have h2 := congrArg (fun x => z ^ hh μ • x) h1
    simp only [smul_smul, Units.val_mk0, ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_smul] at h2
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    by_cases h0 : u ν = 0
    · simp [h0]
    · have h3 := hm ν _ h0 (hu' ν hν)
      rw [hu' ν hν, torusCharacter_cocharacter, smul_smul, Units.val_mk0, ← zpow_add₀ hz, inv_pow, ← zpow_natCast,
        ← zpow_neg]
      congr 2
      omega) 1 0
  have e1 : bz hb 1 = b := by ext i j; simp [scaledTriangular_val]
  have e0 : bz hb 0 = dg fun i => Units.mk0 _ (DefiniteUnitaryGroup.HighestWeightExistence₂.diag_ne hb i) := by
    ext i j
    rw [scaledTriangular_val, diagonalGL_val₃]
    rcases lt_trichotomy i j with h | rfl | h
    · have : (j : ℕ) - i ≠ 0 := by have : (i : ℕ) < j := h; omega
      simp [this, h.ne]
    · simp
    · simp [hb h, h.ne']
  simp only [e1, e0] at this
  rw [this, hv]
  rfl

theorem IsWeightVector.swap {ξ : GL (Fin n) ℂ →* Mat d ℂ} {μ v} (hv : IsWeightVector ξ μ v) (i j : Fin n) :
    IsWeightVector ξ (μ ∘ Equiv.swap i j) (ξ (Matrix.GeneralLinearGroup.swap ℂ i j) *ᵥ v) := by
  intro t
  have h1 : dg t * Matrix.GeneralLinearGroup.swap ℂ i j =
      Matrix.GeneralLinearGroup.swap ℂ i j * dg (t ∘ Equiv.swap i j) := by
    ext a b
    simp only [Units.val_mul, diagonalGL_val₃, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.GeneralLinearGroup.val_swap, Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs with h
    · have : Equiv.swap i j a = b := by simpa using h
      simp [← this]
    · simp
  rw [Matrix.mulVec_mulVec, ← map_mul, h1, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  congr 1
  rw [torusCharacter_apply, torusCharacter_apply, ← Equiv.prod_comp (Equiv.swap i j)]
  simp

theorem ne_of_ne {ξ : GL (Fin n) ℂ →* Mat d ℂ} {v} (hv : v ≠ 0) (g) : ξ g *ᵥ v ≠ 0 := fun h => by
  have : ξ g⁻¹ *ᵥ ξ g *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_zero] at this
  exact hv this.symm

theorem hh_comp_swap_sub (μ : Fin n → ℤ) {i j : Fin n} (h : i ≠ j) :
    hh (μ ∘ Equiv.swap i j) - hh μ = (((j : ℕ) : ℤ) - (i : ℕ)) * (μ i - μ j) := by
  rw [hh, hh, ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {i, j}),
    Finset.sum_pair h]
  · simp; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]

theorem Alg.hw {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : Alg ξ) (hi : WeilDeligneTheory.Irred ξ) :
    ∃ a, Antitone a ∧ DefiniteUnitaryGroup.IsHighestWeightRep a ξ := by
  obtain ⟨s, hs, hs'⟩ := h.exists_weight_decomposition
  obtain ⟨μ, hμ, hm⟩ := (s.filter fun ν => ∃ v ≠ 0, IsWeightVector ξ ν v).exists_min_image hh (by
    obtain ⟨u, hu, hu'⟩ := hs' 1
    by_contra hne
    rw [Finset.sum_eq_zero] at hu
    · simpa using congrFun hu ⟨0, hi.1⟩
    · intro ν hν
      by_contra h0
      exact hne ⟨ν, Finset.mem_filter.2 ⟨hν, _, h0, hu' ν hν⟩⟩)
  obtain ⟨v, hv0, hv⟩ := (Finset.mem_filter.1 hμ).2
  have hm' : ∀ ν w, w ≠ 0 → IsWeightVector ξ ν w → hh μ ≤ hh ν := fun ν w h0 hw =>
    hm ν (Finset.mem_filter.2 ⟨hs ν w h0 hw, w, h0, hw⟩)
  refine ⟨μ, fun i j hij => ?_, h, hi, v, hv0, fun b hb => h.tri hv hm' hb⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := hm' _ _ (ne_of_ne hv0 _) (hv.swap i j)
    have h2 := hh_comp_swap_sub μ hlt.ne
    have h3 : (0 : ℤ) < ((j : ℕ) : ℤ) - (i : ℕ) := by have : (i : ℕ) < j := hlt; omega
    nlinarith

end Wt
end UnitaryTraceComparison
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

def DiscGL {K : Type} [Field K] [NumberField K] {n : ℕ} (V : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)) : Prop :=
  (∃ s : ℂ, s.re = 0 ∧ AutomorphicRepresentationsGL.Cen V s) ∧
  ∃ (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (D : Set (AutomorphicRepresentationsGL.G1 K (Fin n))), μ.IsHaarMeasure ∧
    SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D μ ∧ SymplecticTransfer.CuspRep (AutomorphicRepresentationsGL.Γ1 K (Fin n)) ∅ μ D (V.map AutomorphicRepresentationsGL.res1)
def IsLocalComponentGL {K : Type} [Field K] [NumberField K] {n : ℕ} (V : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ))
    (v : Pl K) (σ : Rp (AutomorphicComparison.GLv (Fin n) v)) : Prop := σ.Good ∧
  ∃ j : σ.Y →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ V) ∧ ∀ g y, j (σ.π g y) = SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (j y)

section
variable (n : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B]

structure Arch where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  φ : I → (E →+* ℂ)
  bij : Function.Bijective fun i => InfinitePlace.mk (φ i)
  ψ : I → (B →+* Matrix (Fin n) (Fin n) ℂ)
  scal : ∀ i a, ψ i (algebraMap E B a) = Matrix.scalar _ (φ i a)
  adj : ∀ i b, ψ i (star b) = (ψ i b)ᴴ
attribute [instance] Arch.fin Arch.dec

variable (E) in
abbrev FiniteAdelicUnits : Type := (Ad E ⊗[E] B)ˣ
variable {n B}
abbrev AdelicAlgebraUnits (A : Arch n (E := E) B) : Type := (A.I → GL (Fin n) ℂ) × FiniteAdelicUnits E B
instance (priority := high) hhMeas (A : Arch n (E := E) B) : MeasurableSpace (AdelicAlgebraUnits A) := borel _
def rationalToFiniteAdelicUnits : Bˣ →* FiniteAdelicUnits E B :=
  Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom.toMonoidHom
def rationalToAdelicUnits (A : Arch n (E := E) B) : Bˣ →* AdelicAlgebraUnits A :=
  (MonoidHom.pi fun i => Units.map (A.ψ i).toMonoidHom).prod rationalToFiniteAdelicUnits
def two (A : Arch n (E := E) B) : AdelicAlgebraUnits A :=
  (fun _ => Matrix.GeneralLinearGroup.scalar _ (Units.mk0 2 two_ne_zero), 1)
def Gam (A : Arch n (E := E) B) : Subgroup (AdelicAlgebraUnits A) := (rationalToAdelicUnits A).range ⊔ Subgroup.zpowers (two A)
def prF (w : Pl E) : FiniteAdelicUnits E B →* (LocalAlgebraAt B w)ˣ := Units.map (pr B w).toRingHom.toMonoidHom
def IsDiscreteSeriesDivisionAlgebra (A : Arch n (E := E) B) (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)) : Prop :=
  ∃ (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ ∧
    SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ
def IsLocalComponentSplitPlace {A : Arch n (E := E) B} (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)) {w : Pl E} (ψ : Spl B n w)
    (ρ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (AdelicAlgebraUnits A → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ x : FiniteAdelicUnits E B, (∀ u, u ≠ w → prF u x = 1) →
    ∀ y, j (ρ.π (Units.map ψ.toRingEquiv.toRingHom.toMonoidHom (prF w x)) y) = SymplecticTransfer.rt ((1, x) : AdelicAlgebraUnits A) (j y)
end

def BadulescuGlobalJacquetLanglands : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 →
  ∀ (A : Arch n (E := E) B) (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)), IsDiscreteSeriesDivisionAlgebra A σ →
    ∃ V : Submodule ℂ (AutomorphicRepresentationsGL.GA E (Fin n) → ℂ), DiscGL V ∧
      ∀ (w : Pl E) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentGL V w ρ

def MoeglinWaldspurgerDiscrete : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)),
  0 < n → DiscGL V → ∃ (m : ℕ) (ρ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (β : SymplecticTransfer.Blocks n) (e : ∀ j, β.B j ≃ Fin m),
    ρ.Unitary ∧ ∀ (v : Pl K) σ, IsLocalComponentGL V v σ →
      AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β (fun j => AutomorphicRepresentationsGL.reidx (e j) (ρ.loc v)) fun j => AutomorphicRepresentationsGL.rhoB β.r j) σ

def ClozelHarrisTaylorOddRank : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k]
  (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
  (C : AdConj k) (S : Finset (Pl k)) (c : Coef B n C S l) (ι : Ql l ≃+* ℂ), 2 ≤ n → n < l → Odd n →
  HasSplitImaginaryQuadratic k l → (∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) → Datum B n C S →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual →
    Pi.Wt (c.wt ι) →
    (∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∃ θ σ σ', c.IsCh ι u w θ ∧ IsJacquetLanglandsTransfer₂ θ σ' ∧ Pi.IsLoc w σ ∧ IsUnramifiedTwist σ σ') →
    ∃ π, Const (RationalPoints B C) (c.τ ι) π ∧ (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) ∧
      ∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ

end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

def OccursIn {G H : Type} [Group G] [TopologicalSpace G] [Group H] (X : SymplecticTransfer.URep G) (i : G → H)
    (V : Submodule ℂ (H → ℂ)) (nrm : (H → ℂ) → ENNReal) : Prop :=
  ∃ (X₀ : Submodule ℂ X.E) (j : X.E →ₗ[ℂ] (H → ℂ)), X₀ ≠ ⊥ ∧ ∀ y ∈ X₀, j y ∈ V ∧ nrm (j y) = ‖y‖ₑ ∧
    ∀ g, X.ρ g y ∈ X₀ ∧ j (X.ρ g y) = SymplecticTransfer.rt (i g) (j y)

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] (A : Arch n (E := E) B)
def Arch.ix (w : AutomorphicRepresentationsGL.CP E) : A.I := (A.bij.2 w.1).choose
def iA (g : A.I → GL (Fin n) ℂ) : AutomorphicRepresentationsGL.GA E (Fin n) :=
  ((1, fun w => if A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w then g (A.ix w)
    else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g (A.ix w))), 1)
def ArchGL (Pi : AutomorphicRepresentationsGL.Cusp E (Fin n)) (X : SymplecticTransfer.URep (A.I → GL (Fin n) ℂ)) : Prop :=
  ∃ (μ : Measure (AutomorphicRepresentationsGL.G1 E (Fin n))) (D : Set (AutomorphicRepresentationsGL.G1 E (Fin n))), μ.IsHaarMeasure ∧
    SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) D μ ∧ OccursIn X (iA A) Pi.1 fun f => eLpNorm (AutomorphicRepresentationsGL.res1 f) 2 (μ.restrict D)
variable {A}
def IsArchimedeanComponent (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)) (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ))
    (X : SymplecticTransfer.URep (A.I → GL (Fin n) ℂ)) : Prop :=
  OccursIn X (fun g => ((g, 1) : AdelicAlgebraUnits A)) σ fun f => eLpNorm f 2 (μ.restrict D)
def IsFiniteDimLocalComponent (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)) (w : Pl E) {d : ℕ} (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) : Prop :=
  IsOpen {g | r g = 1} ∧ WeilDeligneTheory.Irred r ∧ ∃ j : (Fin d → ℂ) →ₗ[ℂ] (AdelicAlgebraUnits A → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧
    ∀ x : FiniteAdelicUnits E B, (∀ u, u ≠ w → prF u x = 1) → ∀ y, j (r (prF w x) *ᵥ y) = SymplecticTransfer.rt ((1, x) : AdelicAlgebraUnits A) (j y)
end

def BadS : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin n)),
  AutomorphicRepresentationsGL.Cen Pi.1 0 → (∀ w : Pl E, IsEmpty (Spl B n w) → ∃ ρ, Pi.IsLoc w ρ ∧ EssSq ρ) →
  ∀ (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
    ∃ σ, SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ ∧ (∀ (w : Pl E) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplitPlace σ ψ ρ ∧ Pi.IsLoc w ρ) ∧
      (∀ w : Pl E, (∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), IsFiniteDimLocalComponent σ w r ∧
        ∃ ρ, Pi.IsLoc w ρ ∧ IsJacquetLanglandsTransfer₂ (fun g => (r g).trace) ρ) ∧
      ∃ X, IsArchimedeanComponent μ D σ X ∧ ArchGL A Pi X

def BadulescuRigidity : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B)
  (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
  ∀ σ σ', SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ → SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ' →
    (∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B n w) (ρ : Rp (AutomorphicComparison.GLv (Fin n) w)), IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentSplitPlace σ' ψ ρ) → σ = σ'

def Bad : Prop := BadulescuGlobalJacquetLanglands ∧ BadS ∧ BadulescuRigidity
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitaryTraceComparison

def BadulescuMultiplicityOne : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B)
  (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
  ∀ σ σ', SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ → SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ' → ∀ X : SymplecticTransfer.URep (AdelicAlgebraUnits A),
    (OccursIn X id σ fun f => eLpNorm f 2 (μ.restrict D)) → (OccursIn X id σ' fun f => eLpNorm f 2 (μ.restrict D)) → σ = σ'

def BadulescuStrongMultiplicityOne : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B)
  (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
  ∀ σ σ', SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ → SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ' →
    (∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B n w) (ρ : Rp (AutomorphicComparison.GLv (Fin n) w)), IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentSplitPlace σ' ψ ρ) →
    (∀ (w : Pl E) (ψ : Spl B n w) ρ, IsLocalComponentSplitPlace σ ψ ρ → IsLocalComponentSplitPlace σ' ψ ρ) ∧
    (∀ (w : Pl E) (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), IsFiniteDimLocalComponent σ w r → IsFiniteDimLocalComponent σ' w r) ∧
    ∀ X, IsArchimedeanComponent μ D σ X → IsArchimedeanComponent μ D σ' X
end UnitaryTraceComparison
end
end
