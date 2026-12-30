import Gln.GaussianModel.AllRanks.ShtukaField.LatticeEquidistribution
import Gln.GaussianModel.AllRanks.TestFunctions.AdeleComparison
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix Function

variable {n : ℕ} {a : Fin n → ℝ}

def stretch (a : Fin n → ℝ) : GL (Fin n) ℝ := ⟨diagonal fun i => (a i).exp, diagonal fun i => (-a i).exp, by simp [Real.exp_neg], by simp [Real.exp_neg]⟩

def torus (a : Fin n → ℝ) : GL (Fin n) 𝔸 := joinGL (stretch a) 1

theorem val_torus : (torus a).1 = diagonal fun i => ((a i).exp, 1) := by
  ext i j : 1; by_cases e : i = j <;> simp [torus, stretch, joinGL, e]

theorem torus_inv : (torus a)⁻¹ = torus (-a) := by rw [torus, joinGL_inv, inv_one]; exact congrArg (joinGL · 1) (Units.ext rfl)

theorem continuous_torus : Continuous (torus (n := n)) :=
  continuous_joinGL (Units.continuous_iff.2 ⟨.matrix_diagonal (by fun_prop), .matrix_diagonal (by fun_prop)⟩) continuous_const

theorem absDet_torus : absDet (torus a) = (∑ i, a i).exp := by rw [torus, absDet_joinGL _ (one_mem _)]; simp [stretch, ← Real.exp_sum]

theorem tendsto_torus : Tendsto torus atBot (recedingFilter n) := by
  refine tendsto_recedingFilter₂ ?_ (by simp [torus])
  simp only [torus, realGL_joinGL]
  exact (continuous_id.matrix_diagonal.tendsto' 0 0 diagonal_zero).comp <| tendsto_pi_nhds.2 fun i =>
    Real.tendsto_exp_atBot.comp (tendsto_atBot.2 fun b => (eventually_le_atBot fun _ : Fin n => b).mono fun _ h => h i)

theorem reduction (n : ℕ) : ∃ C : Set (GL (Fin n) 𝔸), IsCompact C ∧ ∀ g, ∃ c ∈ C, ∃ a γ, c * torus a * ratGL γ = g := by
  obtain ⟨C, k, h⟩ := RamanujanBound.Cusp.reduction n ℚ
  have d (t : ℝ) : toAdele (t.exp, 1) = (RamanujanBound.Cusp.dilate ℚ t).1 := by
    rw [← show _ = toAdele (t.exp, 1) from withArch_toAdele t.exp 1]
    exact GaussianFoundations.Ideles.Adele.ext (by simp) (by simp)
  have e (a : Fin n → ℝ) : toGL (torus a) = RamanujanBound.Cusp.torus ℚ a := Units.ext (by simp [val_toGL, val_torus, d, RamanujanBound.Cusp.coe_torus])
  refine ⟨_, (k.image toGL.symm.continuous).inv, fun g => ?_⟩
  obtain ⟨γ, a, -, c, m, s⟩ := h (toGL g⁻¹)
  refine ⟨(toGL.symm c)⁻¹, Set.inv_mem_inv.2 ⟨c, m, rfl⟩, -a, γ⁻¹, inv_injective (EquivLike.injective toGL ?_)⟩
  rw [s, ← torus_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv ratGL]; simp only [inv_inv, map_mul, e, toGL_rationalGL, mul_assoc, toGL.apply_symm_apply]

theorem hasBasis_recedingFilter_dual : (recedingFilter n).HasBasis IsCompact fun K : Set (Fin n → 𝔸) => {g | ∀ t, rat t ᵥ* g⁻¹.1 ∈ K → t = 0} := by
  refine hasBasis_recedingFilter.to_hasBasis (fun U m => ?_) fun K k => ?_
  · obtain ⟨C, k, h⟩ := reduction n
    obtain ⟨b, small⟩ := eventually_atBot.1 (tendsto_torus.eventually ((eventually_dense m).recedingFilter_rat.recedingFilter_compact k))
    refine ⟨⋃ i, (fun q : GL (Fin n) 𝔸 × ℝ => fun j => (q.2, 1) * q.1⁻¹.1 i j) '' C ×ˢ Set.Icc 0 (-b i).exp,
      isCompact_iUnion fun i => (k.prod isCompact_Icc).image (continuous_pi fun j => .mul (by fun_prop) (.matrix_elem (by fun_prop) i j)), fun g z => ?_⟩
    obtain ⟨c, m, a, γ, rfl⟩ := h g
    refine small a (fun i => le_of_not_gt fun l => γ.det_ne_zero (det_eq_zero_of_row_eq_zero i (congrFun (z (γ.1 i) ?_)))) c m γ
    refine Set.mem_iUnion.2 ⟨i, (c, (-a i).exp), ⟨m, Real.exp_nonneg _, by simpa using l.le⟩, ?_⟩
    have : rat (γ.1 i) ᵥ* (c * torus a * ratGL γ)⁻¹.1 = (ratGL γ * (c * torus a * ratGL γ)⁻¹).1 i := rfl
    rw [this, _root_.mul_inv_rev, mul_inv_cancel_left, _root_.mul_inv_rev, torus_inv, Units.val_mul, val_torus]
    exact funext fun j => by rw [diagonal_mul]; rfl
  have z : 1 ≠ psi (1 / 2, 0) := fun e => by
    obtain ⟨m, e⟩ := fourierChar_eq_one.1 ((psi_of_mem (zero_mem _)).symm.trans e.symm)
    have : m * 2 = 1 := mod_cast (eq_div_iff two_ne_zero).1 e
    omega
  refine ⟨_, k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun u ξ => psi (ξ ⬝ᵥ u) ≠ psi (1 / 2, 0)) fun ξ _ =>
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using z), fun g d t m => funext fun i => by_contra fun o : t i ≠ 0 => ?_⟩
  obtain ⟨s, h⟩ := d (g.1 *ᵥ -Pi.single i ((1 / 2 / t i, 0) : 𝔸))
  refine h _ m ?_
  rw [address_apply, ← mulVec_sub, dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one, sub_neg_eq_add, dotProduct_add,
    AddChar.map_add_eq_mul, psi_rat, one_mul, dotProduct_single]
  congr 1; ext <;> simp [mul_div_cancel₀, o]

theorem mahler {U : Set (Fin n → 𝔸)} (u : U ∈ 𝓝 0) (D : ℝ) : ∃ C : Set (GL (Fin n) 𝔸), IsCompact C ∧
    ∀ g, absDet g ≤ D → (∀ t, address g t ∈ U → t = 0) → ∃ γ, g * ratGL γ ∈ C := by
  obtain ⟨C, k, h⟩ := reduction n
  have v := k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun u h => h.1 *ᵥ u ∈ U) fun h _ =>
    Continuous.tendsto' (f := fun q : (Fin n → 𝔸) × GL (Fin n) 𝔸 => q.2.1 *ᵥ q.1) (by fun_prop) _ _ (by simp) u
  have (i : Fin n) : ∃ N : ℕ, N ≠ 0 ∧ ∃ b : ℝ, ∀ s ≤ b, ∀ c ∈ C, c.1 *ᵥ Pi.single i (s.exp * N, N) ∈ U := by
    obtain ⟨V, a, V', b, l⟩ := mem_nhds_prod_iff.1 ((continuous_single (A := fun _ => 𝔸) i).tendsto' (0, 0) 0 (Pi.single_zero i) v)
    obtain ⟨N, z, m⟩ := hasBasis_multiples.mem_iff.1 b
    exact ⟨N, z, eventually_atBot.1 (Eventually.mono (Real.tendsto_exp_atBot.mul_const (N : ℝ) (by simpa using a))
      fun s h => @l (_, _) ⟨h, m (mem_multiples.2 ⟨1, one_mem _, by simp [Nat.cast_smul_eq_nsmul]⟩)⟩)⟩
  choose N z b low using this
  obtain ⟨B, bound⟩ := k.bddAbove_image (f := fun c => D / absDet c) (continuous_const.div continuous_absDet fun c => (absDet_pos c).ne').continuousOn
  refine ⟨_, k.mul ((isCompact_Icc (a := b) (b := fun i => b i + (B - ∑ j, b j))).image continuous_torus), fun g d short => ?_⟩
  obtain ⟨c, m, a, γ, rfl⟩ := h g
  have l (i) : b i ≤ a i := le_of_not_ge fun l => z i <| by
    have : (torus a).1 *ᵥ rat (Pi.single i (N i)) = Pi.single i ((a i).exp * N i, (N i : 𝔸f)) := by
      funext j; by_cases e : j = i <;> simp [val_torus, mulVec_diagonal, e, Prod.ext_iff]
    have := short (γ⁻¹.1 *ᵥ Pi.single i (N i)) (by
      rw [address_mul_rat, mulVec_mulVec, Units.mul_inv, one_mulVec, address_mul, address_apply, this]; exact low i _ l c m)
    simpa using eq_zero_of_mulVec_eq_zero γ⁻¹.det_ne_zero this
  refine ⟨γ⁻¹, c, m, _, ⟨a, ⟨l, fun i => ?_⟩, rfl⟩, by simp⟩
  rw [map_mul, map_mul, absDet_rationalGL, mul_one, absDet_torus, ← le_div_iff₀' (absDet_pos c)] at d
  have := Finset.single_le_sum (f := fun i => a i - b i) (fun i _ => sub_nonneg.2 (l i)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at this
  linarith [bound ⟨c, m, rfl⟩, Real.add_one_le_exp (∑ i, a i)]

end Grand.Far
