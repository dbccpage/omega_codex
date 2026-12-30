import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Symb
variable {p : ℕ} [hp : Fact p.Prime] {ι κ : Type} {ε : ℝ}

theorem exists_exponent_eq_add_of_le {a b : PInvertedNaturals p} (h : a ≤ b) : ∃ c, b = c + a := by
  obtain ⟨n, m, e⟩ := a.2
  obtain ⟨n', m', e'⟩ := b.2
  have h1 : ((b : ℚ) - a) * p ^ (n + n') = m' * p ^ n - m * p ^ n' := by rw [← e, ← e']; ring
  have h2 : (0 : ℚ) ≤ m' * p ^ n - m * p ^ n' := h1 ▸ mul_nonneg (sub_nonneg.2 h) (by positivity)
  refine ⟨⟨b - a, n + n', m' * p ^ n - m * p ^ n', ?_⟩, Subtype.ext (by simp)⟩
  rw [h1, Nat.cast_sub (by exact_mod_cast sub_nonneg.1 h2)]; simp

theorem pole_sub {a : Pole p ι} {b : ι → PInvertedNaturals p} (h : ∀ i, b i < a.e i) : ∃ c : Pole p ι, a = c.add b := by
  choose c hc using fun i => exists_exponent_eq_add_of_le (h i).le
  exact ⟨⟨c, fun i => by simpa [hc i] using h i⟩, Pole.ext (funext hc)⟩

@[simp] theorem add_e (a : Pole p ι) (b) : (a.add b).e = a.e + b := rfl
theorem add_add (a : Pole p ι) (b c) : (a.add b).add c = a.add (b + c) := Pole.ext (add_assoc _ _ _)
theorem add_inj (b : ι → PInvertedNaturals p) : Function.Injective fun a : Pole p ι => a.add b :=
  fun _ _ h => Pole.ext (add_right_cancel (congrArg Pole.e h))

def onePole : Pole p ι := ⟨1, fun _ => zero_lt_one⟩

theorem null_iff {S N : Type} [NormedAddCommGroup N] {u : S → N} :
    Tendsto u cofinite (𝓝 0) ↔ ∀ ε > 0, {s | ε ≤ ‖u s‖}.Finite := by
  simp [Metric.tendsto_nhds]

theorem ultra {N : Type} [NormedAddCommGroup N] [IsUltrametricDist N] {x y : N} (h : ‖x‖ ≤ ε) (k : ‖y‖ ≤ ε) :
    ‖x + y‖ ≤ ε := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem ultra_sub {N : Type} [NormedAddCommGroup N] [IsUltrametricDist N] {x y : N} (h : ‖x‖ ≤ ε) (k : ‖y‖ ≤ ε) :
    ‖x - y‖ ≤ ε := by rw [sub_eq_add_neg]; exact ultra h (by simpa)
theorem eq_of_close {N : Type} [NormedAddCommGroup N] {x y : N} (h : ∀ ε > 0, ‖x - y‖ ≤ ε) : x = y :=
  eq_of_forall_dist_le (by simpa only [dist_eq_norm] using h)

scoped instance : NormedSpace ℂ_[p] (M p ι) := ZeroAtInftyContinuousMap.instNormedSpace

theorem apply_le (α : M p ι) (a) : ‖α a‖ ≤ ‖α‖ := α.toBCF.norm_coe_le_norm a
theorem norm_le {α : M p ι} : ‖α‖ ≤ ε ↔ ∀ a, ‖α a‖ ≤ ε :=
  have : Nonempty (Pole p ι) := ⟨onePole⟩
  α.toBCF.norm_le_of_nonempty
scoped instance isUltra : IsUltrametricDist (M p ι) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun α β => norm_le.2 fun a =>
    ultra ((apply_le α a).trans (le_max_left _ _)) ((apply_le β a).trans (le_max_right _ _))
theorem null (α : M p ι) : Tendsto α cofinite (𝓝 0) := by
  simpa only [cocompact_eq_cofinite] using zero_at_infty α
theorem ofFun_apply {c : Pole p ι → ℂ_[p]} (h : Tendsto c cofinite (𝓝 0)) : ⇑(M.ofFun c) = c := by
  rw [M.ofFun, dif_pos h]; rfl
theorem ofFun_eq {c : Pole p ι → ℂ_[p]} {α : M p ι} (h : ∀ a, c a = α a) : M.ofFun c = α := by
  obtain rfl : c = α := funext h
  exact DFunLike.coe_injective (ofFun_apply (null α))
open Classical in
theorem single_apply (a b : Pole p ι) : M.single a b = if b = a then 1 else 0 := by
  rw [M.single, ofFun_apply]
  exact tendsto_const_nhds.congr' ((eventually_cofinite_ne a).mono fun b h => by simp [h])
theorem single_mem (R : Subring ℂ_[p]) (a b : Pole p ι) : M.single a b ∈ R := by
  rw [single_apply]; split_ifs <;> simp
theorem norm_single (a : Pole p ι) : ‖M.single a‖ ≤ 1 := norm_le.2 (single_mem (padicComplexIntegers₄ p) a)

def ev (a : Pole p ι) : M p ι →L[ℂ_[p]] ℂ_[p] :=
  LinearMap.mkContinuous ⟨⟨fun α => α a, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun α => by simpa using apply_le α a
@[simp] theorem ev_apply (a) (α : M p ι) : ev a α = α a := rfl
theorem sum_apply {S : Type} (s : Finset S) (v : S → M p ι) (a) : (∑ k ∈ s, v k) a = ∑ k ∈ s, v k a :=
  map_sum (ev a) v s

section
variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ_[p] N]

theorem summable [IsUltrametricDist N] [CompleteSpace N] (v : Pole p ι → N) {B : ℝ} (h : ∀ a, ‖v a‖ ≤ B) (α : M p ι) :
    Summable fun a => α a • v a :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    ((null α).zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨B, h⟩))

theorem hasSum_single (α : M p ι) : HasSum (fun a => α a • M.single a) α := by
  obtain ⟨β, h⟩ := summable (N := M p ι) M.single norm_single α
  suffices β = α from this ▸ h
  ext b
  refine ((h.mapL (ev b)).unique (_root_.hasSum_single b fun a k => ?_)).trans ?_
  · simp [single_apply, k.symm]
  · simp [single_apply]

theorem clm_ext (L L' : M p ι →L[ℂ_[p]] N) (h : ∀ a, L (.single a) = L' (.single a)) (α) : L α = L' α :=
  ((hasSum_single α).mapL L).unique (by simpa only [map_smul, h] using (hasSum_single α).mapL L')

theorem exists_clm [IsUltrametricDist N] [CompleteSpace N] (v : Pole p ι → N) {B : ℝ} (h : ∀ a, ‖v a‖ ≤ B) :
    ∃ L : M p ι →L[ℂ_[p]] N, (∀ a, L (.single a) = v a) ∧ ∀ α, ‖L α‖ ≤ B * ‖α‖ := by
  have hB := (norm_nonneg _).trans (h onePole)
  let L : M p ι →ₗ[ℂ_[p]] N := ⟨⟨fun α => ∑' a, α a • v a, fun α β => by
    simpa [add_smul] using (summable v h α).tsum_add (summable v h β)⟩, fun c α => by
    simpa [mul_smul] using (summable v h α).tsum_const_smul c⟩
  have hL α : ‖L α‖ ≤ B * ‖α‖ := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun a => by
    rw [norm_smul, mul_comm]; exact mul_le_mul (h a) (apply_le α a) (norm_nonneg _) hB
  refine ⟨L.mkContinuous B hL, fun a => ?_, hL⟩
  show ∑' b, M.single a b • v b = _
  simp [single_apply]
end

def shift (b : ι → PInvertedNaturals p) (α : M p ι) : M p ι := .ofFun fun a => α (a.add b)
@[simp] theorem shift_apply (b) (α : M p ι) (a) : shift b α a = α (a.add b) :=
  congrFun (ofFun_apply ((null α).comp (add_inj b).tendsto_cofinite)) a
theorem shift_single (a : Pole p ι) (b) : shift b (.single (a.add b)) = .single a := by
  ext c
  have : c.add b = a.add b ↔ c = a := (add_inj b).eq_iff
  by_cases h : c = a <;> simp [single_apply, this, h]
theorem shift_single_zero {a : Pole p ι} {b : ι → PInvertedNaturals p} {i} (h : a.e i ≤ b i) : shift b (.single a) = 0 := by
  ext c
  rw [shift_apply, single_apply, if_neg]; rfl
  rintro rfl
  exact (lt_add_of_pos_left _ (c.pos i)).not_ge h

def poleEquiv : Pole p (ι ⊕ κ) ≃ Pole p ι × Pole p κ where
  toFun a := (⟨a.e ∘ .inl, fun _ => a.pos _⟩, ⟨a.e ∘ .inr, fun _ => a.pos _⟩)
  invFun a := ⟨Sum.elim a.1.e a.2.e, Sum.rec a.1.pos a.2.pos⟩
  left_inv a := Pole.ext (Sum.elim_comp_inl_inr a.e)
  right_inv _ := rfl

theorem tmul_apply (α : M p ι) (β : M p κ) (a : Pole p (ι ⊕ κ)) :
    α.tmul β a = α (poleEquiv a).1 * β (poleEquiv a).2 :=
  congrFun (ofFun_apply ((tendsto_mul_cofinite_nhds_zero (null α) (null β)).comp poleEquiv.injective.tendsto_cofinite)) a
theorem norm_tmul (α : M p ι) (β : M p κ) : ‖α.tmul β‖ ≤ ‖α‖ * ‖β‖ := norm_le.2 fun a => by
  rw [tmul_apply]; exact norm_mul_le_of_le (apply_le _ _) (apply_le _ _)

def tmulRightFactor (β : M p κ) : M p ι →L[ℂ_[p]] M p (ι ⊕ κ) :=
  LinearMap.mkContinuous ⟨⟨fun α => α.tmul β, fun _ _ => by ext; simp [tmul_apply, add_mul]⟩,
    fun _ _ => by ext; simp [tmul_apply, mul_assoc]⟩ ‖β‖ fun α => (norm_tmul α β).trans (mul_comm _ _).le
def tmulLeftFactor (α : M p ι) : M p κ →L[ℂ_[p]] M p (ι ⊕ κ) :=
  LinearMap.mkContinuous ⟨⟨fun β => α.tmul β, fun _ _ => by ext; simp [tmul_apply, mul_add]⟩,
    fun _ _ => by ext; simp [tmul_apply, mul_left_comm]⟩ ‖α‖ (norm_tmul α)
@[simp] theorem tmulRightFactor_apply (α : M p ι) (β : M p κ) : tmulRightFactor β α = α.tmul β := rfl
@[simp] theorem tmulLeftFactor_apply (α : M p ι) (β : M p κ) : tmulLeftFactor α β = α.tmul β := rfl
theorem single_tmul (a : Pole p ι) (b : Pole p κ) :
    (M.single a).tmul (.single b) = .single (poleEquiv.symm (a, b)) := by
  ext c
  obtain ⟨⟨c, d⟩, rfl⟩ := poleEquiv.symm.surjective c
  by_cases h : c = a <;> by_cases k : d = b <;> simp [tmul_apply, single_apply, h, k]

end ArtinSoluble.C.Rec.Symb
