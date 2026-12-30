import Gln.GaussianModel.ArthurParameters.Arithmetic.RankOne
import Gln.GaussianModel.ArthurParameters.Arithmetic.UnipotentQuotient
import Gln.GaussianModel.ArthurParameters.Arithmetic.CompactForm
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LatticeCount

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open NumberField Matrix Chevalley Cartan
open GaussianFoundations.Ideles hiding ev
open scoped AdeleRing MatrixGroups Pointwise
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (E : Type) [Field E] [NumberField E]

def maximal : Subgroup (GL n 𝔸[E]) :=
  (isometries _ G.posForm).comap (GeneralLinearGroup.map arch) ⊓ G.group ⟨fun _ => (GaussianFoundations.Ideles.integral E).toAddSubgroup, Subring.mul_mem _⟩

theorem bounded_mixed (I J : Type) [Fintype I] [Fintype J] : ∃ r, ∀ k ∈ isometries ((I → ℝ) × (J → ℂ)) G.posForm, ∀ a b, ‖k a b‖ ≤ r := by
  obtain ⟨r, l⟩ := bounded_isometries (posDef_complex G.posDef_posForm)
  refine ⟨|r|, fun k m a b => ?_⟩
  simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  refine ⟨fun w => ?_, fun w => ?_⟩ <;> refine le_trans ?_ (le_abs_self r)
  · simpa using l _ (map_mem_isometries (Complex.ofRealHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))) (by simp) m) a b
  · simpa using l _ (map_mem_isometries ((Pi.evalRingHom _ w).comp (RingHom.snd _ _)) (by simp) m) a b

theorem bounded_maximal : ∃ r, ∀ k ∈ maximal G E, ∀ a b, k a b ∈ cube E r := by
  classical
  obtain ⟨r, l⟩ := bounded_mixed G {w : InfinitePlace E // w.IsReal} {w : InfinitePlace E // w.IsComplex}
  refine ⟨r, fun k m a b => ?_⟩
  rw [maximal, Subgroup.mem_inf, Subgroup.mem_comap, G.mem_group (by exact (GaussianFoundations.Ideles.integral E).one_mem)] at m
  exact ⟨l _ m.1 a b, m.2.2 a b⟩

variable {E}

theorem IsRound.mem {κ : SL(2, 𝔸[E])} (r : IsRound κ) (i) : G.sl (C.simple i) κ ∈ maximal G E :=
  ⟨Subgroup.mem_comap.2 (G.map_sl _ arch κ ▸ G.sl_mem_isometries i r.unitary),
    G.sl_mem_group _ (Subring.one_mem _) (fun _ => (r.small _ _).2) (r.small _ _).2 (r.small _ _).2⟩

theorem iwasawa_adeles {g} (m : g ∈ G.points 𝔸[E]) : ∃ u ∈ G.U 𝔸[E] C.reg, ∃ z, ∃ k ∈ maximal G E, g = u * G.torus z * k := by
  refine G.iwasawa_of_rank_one _ (fun i m => ?_) m
  obtain ⟨d, z, κ, r, rfl⟩ := iwasawa_two m
  refine ⟨_, ?_, _, r.mem G i, map_mul ..⟩
  rw [map_mul, sl_diag, cochar_eq]
  exact mul_mem (G.x_mem_P _ _ (simple_pos i).le d) (G.torus_mem_P _ _)

def pair (t : ι → ℝ) : (ι → ℤ) →+ ℝ := .mk' (fun μ => ∑ i, μ i * t i) (by simp [add_mul, Finset.sum_add_distrib])

theorem height_char (μ) (z : ι → Idele E) : height (char μ z) = pair (fun i => height (z i)) μ := by
  simp [height, char, pair, Real.log_prod fun i _ => zpow_ne_zero (μ i) (inorm_pos (z i)).ne', Finset.sum_div, mul_div_assoc]

theorem char_dilate (μ) (t : ι → ℝ) : char μ (fun i => dilate E (t i)) = dilate E (pair t μ) := by
  simpa [pair, Pi.single_apply] using char_eq μ (.mk' (fun μ => .ofMul (dilate E (pair t μ))) (by simp [dilate_add]))

def Reaches (g : GL n 𝔸[E]) (z : ι → Idele E) : Prop :=
  ∃ γ ∈ G.points E, ∃ u ∈ G.U 𝔸[E] C.reg, ∃ k ∈ maximal G E, GeneralLinearGroup.map (algebraMap E 𝔸[E]) γ * g = u * G.torus z * k

variable (E)

theorem exists_step : ∃ M, ∀ (g : GL n 𝔸[E]) z i, Reaches G g z → height (char (C.A i) z) ≤ M →
    ∃ y, Reaches G g (z * fun j => y ^ (C.simple i).co j) ∧ 1 ≤ height y ∧ height (char (C.A i) z) + height y ≤ 0 := by
  refine (exists_raise E).imp fun M h g z i ⟨γ, hγ, u, hu, k, hk, e⟩ l => ?_
  obtain ⟨c, rfl⟩ := G.exists_prod _ (C.nodup_roots _) (C.mem_roots _) hu
  obtain ⟨c, q, hq, f⟩ := G.prod_split (fun α => (C.mem_roots _ α).1) c i
  obtain ⟨m, d, y, κ, r, o, up⟩ := h _ c l
  set m' := m.map (algebraMap E 𝔸[E]) * SL2.upper c
  refine ⟨y, ⟨_, mul_mem (G.sl_mem_points (C.simple i) m) hγ, _,
    mul_mem (G.U_le _ (fun α p => G.x_mem_U α _ (wall_pos.1 p).1) (G.conj_mem_U _ (G.sl_mem_P _ _ (C.simple_wall i) m') hq))
      (G.x_mem_U _ _ (simple_pos i) (char (C.simple i).wt z * d)), _, mul_mem (r.mem G i) hk, ?_⟩, up⟩
  have := G.sl_mul_torus (C.simple i) z m'
  rw [simple_wt, o, map_mul _ _ κ, map_mul _ (SL2.upper d), sl_upper, sl_diag, cochar_eq, ← mul_assoc, ← mul_assoc, torus_mul_x] at this
  simpa [e, f, m', map_sl, sl_upper, mul_assoc] using congr(G.sl (C.simple i) m' * q * (G.sl (C.simple i) m')⁻¹ * $this * k)

theorem exists_high : ∃ M, ∀ g ∈ G.points 𝔸[E], ∃ z, Reaches G g z ∧ ∀ i, M ≤ height (char (C.A i) z) := by
  refine (exists_step G E).imp fun M step g m => ?_
  obtain ⟨u, hu, z₀, k, hk, e⟩ := iwasawa_adeles G m
  obtain ⟨B, l⟩ := Finite.exists_le fun α : C.Root => height (char α.wt z₀)
  by_contra! no
  have (j : ℕ) : ∃ z, Reaches G g z ∧ (∀ α : C.Root, height (char α.wt z) ≤ B) ∧ height (char 2 z₀) + j ≤ height (char 2 z) := by
    induction j with
    | zero => exact ⟨z₀, ⟨1, one_mem _, u, hu, k, hk, by simpa⟩, l, by simp⟩
    | succ j ih =>
      obtain ⟨z, r, l, up⟩ := ih
      obtain ⟨i, low⟩ := no z r
      obtain ⟨y, r, p, q⟩ := step g z i r low.le
      refine ⟨_, r, fun α => ?_, ?_⟩ <;> rw [map_mul, char_zpow, height_mul, show ∀ k : ℤ, height (y ^ k) = k * height y by simp [height, mul_div_assoc]]
      · have := l (C.s i • α)
        rw [height_char, Root.smul_wt, Root.refl_wt, map_sub, map_zsmul, ← height_char, ← height_char, zsmul_eq_mul, simple_wt] at this
        obtain h | h := le_total 0 ((α.wt ⬝ᵥ (C.simple i).co : ℤ) : ℝ) <;> nlinarith [l α]
      · simp; linarith
  obtain ⟨j, big⟩ := exists_nat_gt (∑ α : C.Root with α.Pos, B - height (char 2 z₀))
  obtain ⟨z, -, l, up⟩ := this j
  have : height (char 2 z) ≤ ∑ α : C.Root with α.Pos, B := by
    rw [height_char, ← C.sum_pos_roots, map_sum]; exact Finset.sum_le_sum fun α _ => height_char _ z ▸ l α
  linarith

def split (s : ι → ℝ) : G.points 𝔸[E] := ⟨G.torus fun i => dilate E (((intMap ℝ C.A)⁻¹ *ᵥ s) i), G.torus_mem _⟩

theorem split_add (s t) : split G E (s + t) = split G E s * split G E t :=
  Subtype.ext (.trans (by simp [split, mulVec_add, dilate_add, Pi.mul_def]) (map_mul G.torus _ _))

@[fun_prop] theorem continuous_torus [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun z : ι → Rˣ => (G.torus z).1 :=
  .matrix_diagonal (continuous_pi fun _ => Units.continuous_val.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _))

@[fun_prop] theorem continuous_split : Continuous (split G E) :=
  G.isClosedEmbedding_points.continuous_iff.2 ((continuous_torus G).comp (continuous_pi fun _ => continuous_dilate.comp (by fun_prop)))

variable (C) in
theorem isUnit_cartan : IsUnit (intMap ℝ C.A).det := by
  refine Ne.isUnit ((Int.cast_det C.A).symm.trans_ne (Int.cast_ne_zero.2 fun e => ?_))
  obtain ⟨x, ne, e⟩ := exists_vecMul_eq_zero_iff.2 e
  exact ne (C.vecMul_injective (by simpa))

theorem pair_simple (s i) : pair ((intMap ℝ C.A)⁻¹ *ᵥ s) (C.A i) = s i :=
  congrFun (show intMap ℝ C.A *ᵥ (intMap ℝ C.A)⁻¹ *ᵥ s = s by simp [mul_nonsing_inv _ (isUnit_cartan C)]) i

theorem reduction : ∃ Z : Set (G.points 𝔸[E]), IsCompact Z ∧ ∀ g, ∃ γ ∈ G.rational E, ∃ s ≥ 0, (split G E s)⁻¹ * γ * g ∈ Z := by
  obtain ⟨M, high⟩ := exists_high G E
  obtain ⟨r, bound⟩ := bounded_maximal G E
  obtain ⟨Z, cZ, unip⟩ := G.cocompact_U E C.reg
  obtain ⟨T, cT, unit⟩ := GaussianFoundations.Ideles.exists_compact (K := E)
  have c₁ := ((isCompact_cube (K := E) (r := 1)).matrix.prod cZ).image (f := fun p => p.1 ⊙ p.2) (continuous_matrix fun a b => by simp; fun_prop)
  have c₂ := (isCompact_pi_infinite fun _ : ι => cT).image ((continuous_torus G).const_mul (split G E fun _ => M).1.1)
  refine ⟨_, G.isClosedEmbedding_points.isCompact_preimage ((c₁.mul c₂).mul (isCompact_cube (r := r)).matrix), fun g => ?_⟩
  obtain ⟨z, ⟨γ, hγ, u, hu, k, hk, e⟩, l⟩ := high g g.2
  choose a ha using fun i => unit ((dilate E (height (z i)))⁻¹ * z i) (by rw [inorm_height]; simp)
  have hu := G.conj_mem_U _ (G.map_mem_P _ (algebraMap E 𝔸[E]) (G.torus_mem_P _ a)) hu
  obtain ⟨δ, hδ, mZ⟩ := unip _ hu
  replace hu := mul_mem (G.map_mem_U _ (algebraMap E 𝔸[E]) hδ) hu
  generalize f : GeneralLinearGroup.map (algebraMap E 𝔸[E]) δ * (_ : GL n 𝔸[E]) = u' at hu mZ
  let s (i) := height (char (C.A i) z) - M
  have pos : s ≥ 0 := fun i => sub_nonneg.2 (l i)
  have m := mul_mem (mul_mem (G.U_le_points _ hδ) (G.torus_mem a)) hγ
  refine ⟨G.mapPoints (algebraMap E _) ⟨_, m⟩, ⟨_, m, rfl⟩, s, pos, _,
    Set.mul_mem_mul (a := ((split G E s).1⁻¹ * u' * (split G E s).1).1) ?_ ⟨_, ha, rfl⟩, k.1, bound k hk, ?_⟩
  · have (a b : n) : ∃ x ∈ cube E 1, x * u' a b = ((split G E s).1⁻¹ * u' * (split G E s).1) a b := by
      simp only [split, ← map_inv, Units.val_mul, coe_torus, mul_diagonal, diagonal_mul]
      by_cases o : u' a b = 0
      · exact ⟨_, mem_of_mem_nhds (cube_mem_nhds one_pos), by simp [o]⟩
      refine ⟨_, cube_mono (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)) (dilate_mem (-pair ((intMap ℝ C.A)⁻¹ *ᵥ s) (G.wt a - G.wt b))), ?_⟩
      · obtain rfl | ne := eq_or_ne a b
        · simp
        exact AddSubsemigroup.closure_induction (Set.forall_mem_range.2 fun i => (pair_simple s i).symm ▸ pos i)
          (fun _ _ _ _ p q => (add_nonneg p q).trans (map_add ..).ge) ((G.isUnipotent_iff.2 hu).2 a b (by simpa [ne]))
      · simp [char_dilate, sub_eq_add_neg, dilate_add, dilate_neg]; ring
    choose x p q using this
    exact ⟨(of x, _), ⟨p, mZ⟩, Matrix.ext q⟩
  have : (split G E s * split G E fun _ => M).1 * G.torus (fun i => (dilate E (height (z i)))⁻¹ * z i * GaussianFoundations.Ideles.diag (a i)) =
      GeneralLinearGroup.map (algebraMap E 𝔸[E]) (G.torus a) * G.torus z := by
    rw [← split_add, show (s + fun _ => M) = intMap ℝ C.A *ᵥ fun i => height (z i) from funext fun i => (sub_add_cancel ..).trans (height_char ..),
      split, map_torus, ← map_mul, ← map_mul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_cartan C), one_mulVec]
    exact congrArg _ (funext fun i => (by simp [← mul_assoc] : _ = z i * GaussianFoundations.Ideles.diag (a i)).trans (mul_comm ..))
  simp only [← Units.val_mul, eq_inv_mul_of_mul_eq this]
  exact congrArg Units.val (by simp [← f, mul_assoc, e])

end ArthurParameters.Arithmetic
