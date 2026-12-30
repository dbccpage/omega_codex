import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.NullValueLowerBound

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H

theorem hom_smul {σ R : Type} [Fintype σ] [CommRing R] {F : MP σ R} {e} (h : F.IsHomogeneous e) (a : R) (x : σ → R) :
    MvPolynomial.eval (a • x) F = a ^ e * MvPolynomial.eval x F := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [this]; ring

theorem limit_thetaNull_mem_zeroSet {g} {u : ℕ → Mat ℂ g} {b : ℕ → ℂ} {y} (h : ∀ k, Sieg (u k)) (y0 : y ≠ 0)
    (t : Tendsto (fun k => b k • nul (u k)) atTop (𝓝 y)) : y ∈ Zs (XC g) := by
  refine ⟨y0, ?_⟩
  rintro _ ⟨F, ⟨⟨e, he⟩, hF⟩, rfl⟩
  refine tendsto_nhds_unique (((MvPolynomial.continuous_eval _).tendsto y).comp t) (tendsto_const_nhds.congr fun k => ?_)
  rw [Function.comp, hom_smul (he.map _), MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hF _ (h k), mul_zero]

def mkL {α β : Type} (p : (β → ℂ) × (β → α)) : (α → ℂ) →ₗ[ℂ] β → ℂ := LinearMap.pi fun j => p.1 j • LinearMap.proj (p.2 j)
def Rt : Set ℂ := {z | z ^ 32 = 1 ∨ z = 0}
theorem cuspLimit_set_finite : Rt.Finite := by
  refine ((Polynomial.nthRoots 32 (1 : ℂ)).toFinset.finite_toSet.union (Set.finite_singleton 0)).subset fun z h => ?_
  simpa [Rt, or_comm] using h
theorem mon_fin (α β : Type) [Finite α] [Finite β] : {p : (β → ℂ) × α | ∀ j, p.1 j ∈ Rt}.Finite :=
  ((Set.Finite.pi' fun _ => cuspLimit_set_finite).prod Set.finite_univ).subset fun _ h => ⟨h, trivial⟩
def Mon (α β : Type) : Set ((α → ℂ) →ₗ[ℂ] β → ℂ) := mkL '' {p | ∀ j, p.1 j ∈ Rt} ∩ {L | Function.Injective L}
theorem Mon_fin (α β : Type) [Finite α] [Finite β] : (Mon α β).Finite := ((mon_fin _ _).image _).inter_of_left _

theorem bd_lim {g H} {u : ℕ → Mat ℂ g} (s : ∀ k, Sieg (u k)) (h : ∃ᶠ k in atTop, AH.Bd H (u k)) :
    ∃ (φ : ℕ → ℕ) (u' : _), StrictMono φ ∧ Sieg u' ∧ Tendsto (u ∘ φ) atTop (𝓝 u') := by
  let K : Set (Fin g → Fin g → ℂ) := Metric.closedBall 0 |H| ∩ ({M | (fun i j => M j i) = M} ∩ {M | Reg H (of M)})
  have c : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right (IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) ?_)
    simp only [Reg, Set.setOf_forall]
    refine isClosed_iInter fun v : Fin g → ℝ => isClosed_le continuous_const ?_
    simp only [dotProduct, mulVec, map_apply, of_apply]
    fun_prop
  have m : ∀ k, AH.Bd H (u k) → (fun i j => u k i j) ∈ Metric.closedBall (0 : Fin g → Fin g → ℂ) |H| := fun k hk => by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg H)).2 fun i => (pi_norm_le_iff_of_nonneg (abs_nonneg H)).2 fun j => ?_
    refine le_trans ?_ (hk.2.trans (le_abs_self H))
    exact (Finset.single_le_sum (f := fun j => ‖u k i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖u k i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))
  obtain ⟨a, ha, φ, hφ, t⟩ := c.tendsto_subseq' (x := fun k i j => u k i j) (h.mono fun k hk => ⟨m k hk, (s k).1, hk.1⟩)
  · refine ⟨φ, a, hφ, ⟨ha.2.1, PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_⟩, t⟩
    · exact (IsSymm.map (A := of a) ha.2.1 im : _)
    · have p : 0 < v ⬝ᵥ v := by simpa using PosDef.one.dotProduct_mulVec_pos hv
      have q : 0 ≤ v ⬝ᵥ (of a).map im *ᵥ v := by
        have : Continuous fun M : Fin g → Fin g → ℂ => v ⬝ᵥ (of M).map im *ᵥ v := by
          simp only [dotProduct, mulVec, map_apply, of_apply]
          fun_prop
        exact ge_of_tendsto' ((this.tendsto a).comp t) fun k => (s (φ k)).2.posSemidef.dotProduct_mulVec_nonneg v
      refine q.lt_of_ne fun e => ?_
      have := ha.2.2 v
      rw [← show (0 : ℝ) = v ⬝ᵥ (of a).map im *ᵥ v from e] at this
      linarith

theorem cusp_lim {n C} (hF : Facts (n + 1)) (hR : RieRow) (i : Fin (n + 1)) {u : ℕ → Mat ℂ (n + 1)} {b : ℕ → ℂ} {y} (h : ∀ k, AH.Red C (u k))
    (t : Tendsto (fun k => (u k i i).im) atTop atTop) (y0 : y ≠ 0) (l : Tendsto (fun k => b k • nul (u k)) atTop (𝓝 y)) :
    ∃ y' ∈ Zs (XC n), ∀ β, y β = if fs β i = 0 then y' (res i β) else 0 := by
  obtain ⟨K, hK⟩ := nul_low hF hR (H := C ^ 2 + 1) (by nlinarith [sq_nonneg C])
  have bb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b) := by
    refine IsBoundedUnder.mono_le (((l.norm.pow 3).const_mul K).add_const 1).isBoundedUnder_le (.of_forall fun k => ?_)
    have a := mul_le_mul_of_nonneg_left (hK _ (h k).1 (red_reg (h k))) (pow_nonneg (norm_nonneg (b k)) 3)
    have := norm_nonneg (b k)
    simp only [Function.comp, norm_smul, mul_pow]
    nlinarith [mul_nonneg this (sq_nonneg (‖b k‖ - 1)), sq_nonneg (‖b k‖ - 1 / 2)]
  have a : ∀ β, Tendsto (fun k => b k * if fs β i = 0 then nul (cut i (u k)) (res i β) else 0) atTop (𝓝 (y β)) := fun β => by
    have := (tendsto_pi_nhds.1 l β).sub (bb.smul_tendsto_zero (cusp i h t β))
    rw [sub_zero] at this
    exact this.congr fun k => by simp [mul_sub]
  have a' : Tendsto (fun k => b k • nul (cut i (u k))) atTop (𝓝 (y ∘ ext i)) := tendsto_pi_nhds.2 fun β => by
    simpa [ext_i, res_ext] using a (ext i β)
  have e : ∀ β, y β = if fs β i = 0 then (y ∘ ext i) (res i β) else 0 := fun β => by
    refine tendsto_nhds_unique (a β) ?_
    split_ifs
    · exact tendsto_pi_nhds.1 a' _
    · simp
  refine ⟨_, limit_thetaNull_mem_zeroSet (fun k => sieg_cut i (h k).1) (fun z => y0 (funext fun β => ?_)) a', e⟩
  rw [e, z]; simp
end H
open H

theorem endsRow_of (hS : Stk) (hR : RieRow) (hT : TrnRow) : EndsRow := fun g => by
  refine ⟨fun g' => (Mon_fin _ _).toFinset, fun g' L h => ((Set.Finite.mem_toFinset _).1 h).2, fun Ω a x s x0 l => ?_⟩
  have hF := (hS.facts g).toFacts
  obtain ⟨C, hC⟩ := hS.red g
  choose U u A sp red act using fun k => hC _ (s k)
  choose π ζ h1 h2 using fun k => hT g _ (sp k)
  choose κ _ hκ using fun k => h2 k _ _ _ (act k)
  obtain ⟨⟨p, hp⟩, fr⟩ : ∃ p : {p : (_ → ℂ) × Equiv.Perm (CharacteristicVector₂ (g + g)) | ∀ j, p.1 j ∈ Rt}, ∃ᶠ k in atTop, (ζ k, π k) = p.1 := by
    have := (mon_fin (Equiv.Perm (CharacteristicVector₂ (g + g))) (CharacteristicVector₂ (g + g))).to_subtype
    exact frequently_exists.1 (.of_forall fun k => ⟨⟨(ζ k, π k), fun j => .inl (h1 k j).1⟩, rfl⟩)
  obtain ⟨o, rfl⟩ := fr.exists
  obtain ⟨φ, hφ, e⟩ := extraction_of_frequently_atTop fr
  have e1 : ∀ k β, nul (Ω (φ k)) β = κ (φ k) * ζ o β * nul (u (φ k)) (π o β) := fun k β => by
    rw [hκ, (Prod.mk.inj (e k)).1, (Prod.mk.inj (e k)).2]
  by_cases c : ∃ i, ∀ n : ℕ, ∃ᶠ k in atTop, (n : ℝ) ≤ (u (φ k) i i).im
  · obtain ⟨i, c⟩ := c
    obtain ⟨ψ, hψ, c⟩ := extraction_forall_of_frequently c
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
    have z : ∀ β, ζ o β ≠ 0 := fun β z => by simpa [z] using (h1 o β).1
    obtain ⟨y', hy, e2⟩ := cusp_lim hF hR i (y := fun β => x ((π o).symm β) / ζ o ((π o).symm β)) (b := fun k => a (φ (ψ k)) * κ (φ (ψ k)))
      (fun k => red (φ (ψ k))) (tendsto_atTop_mono c tendsto_natCast_atTop_atTop)
      (fun h => x0 (funext fun β => by simpa [z] using congrFun h (π o β))) (tendsto_pi_nhds.2 fun β =>
        (((tendsto_pi_nhds.1 l ((π o).symm β)).comp (hφ.comp hψ).tendsto_atTop).div_const _).congr fun k => by
          simp [e1, div_eq_iff (z _)]; ring)
    have e3 : ∀ β, x β = (if fs (π o β) i = 0 then ζ o β else 0) * y' (res i (π o β)) := fun β => by
      have := e2 (π o β)
      simp only [Equiv.symm_apply_apply, div_eq_iff (z _)] at this
      rw [this]; split_ifs <;> ring
    refine .inr ⟨⟨(π o).symm 1, fun δ => ?_⟩, n, n.lt_succ_self, mkL (fun β => if fs (π o β) i = 0 then ζ o β else 0, fun β => res i (π o β)),
      (Set.Finite.mem_toFinset _).2 ⟨⟨_, fun β => ?_, rfl⟩, fun v w h => funext fun β => ?_⟩, y', hy, funext fun β => (e3 β).symm⟩
    · obtain ⟨δ', h⟩ := (h1 o ((π o).symm 1)).2 δ
      rw [e3, h, if_neg, zero_mul]
      have : ∀ t : Fin 4, 1 + t + t ≠ 0 := by decide
      simpa [fs] using this _
    · dsimp only
      split_ifs
      exacts [.inl (h1 o β).1, .inr rfl]
    · simpa [mkL, ext_i, res_ext, z] using congrFun h ((π o).symm (H.ext i β))
  · simp only [not_exists, not_forall, not_frequently, not_le] at c
    choose N hN using c
    choose w B act' using fun k => AH.exists_act (sp o) (red (φ k)).1
    obtain ⟨H', hH⟩ := AH.act_bd (sp o) (C ^ 2 + ∑ _i : Fin g, ∑ j, (1 + |C| * N j))
    obtain ⟨ψ, u', hψ, s', t⟩ := bd_lim (H := H') (fun k => (act' k).1) ((eventually_all.2 hN).mono fun k hk => hH _ _ _ (act' k)
      ⟨reg_mono_of_le (sq_nonneg C) (le_add_of_nonneg_right (by positivity)) (red _).reg, le_add_of_nonneg_of_le (sq_nonneg C)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (norm_le_abs_re_add_abs_im _).trans (add_le_add ((red _).2.1 i j)
          (((red _).2.2.2.1 i j).trans (mul_le_mul (le_abs_self C) (hk j).le ((red _).1.2.diag_pos (i := j)).le (abs_nonneg C)))))⟩).frequently
    refine .inl ⟨φ ∘ ψ, w ∘ ψ, u', hφ.comp hψ, s', t, fun k => ⟨(act' _).1, ?_⟩⟩
    obtain ⟨κ', -, h'⟩ := h2 o _ _ _ (act' (ψ k))
    obtain ⟨β, hβ⟩ := hF.nz _ (act' (ψ k)).1 0
    have : κ' ≠ 0 := fun z => hβ (by simpa [z, nul] using h' β)
    exact ⟨κ (φ (ψ k)) / κ', funext fun β => by simp [e1, h']; field_simp⟩

end MumfordTateTateForms.LG.LevelRing
