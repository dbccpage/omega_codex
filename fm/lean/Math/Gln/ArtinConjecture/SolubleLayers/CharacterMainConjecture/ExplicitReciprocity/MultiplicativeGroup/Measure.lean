import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Generator
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.MultiplicativeGroup.Data
variable {p : ℕ} [hp : Fact p.Prime] {K ι : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Fintype ι] [DecidableEq ι] {Ψ g : K → ℂ_[p]} (S : Data p K ι)

theorem exists_rep (N : ℕ) : ∃ r : K → K, ∀ x y, ‖x - r y‖ ≤ ‖S.U.π‖ ^ N ↔ r x = r y := by
  have := LF.ultra p K
  let s : Setoid K := ⟨(‖· - ·‖ ≤ ‖S.U.π‖ ^ N), by simp, by simp [norm_sub_rev], fun a b => (LF.norm_sub_le_max _ _ _).trans (max_le a b)⟩
  exact ⟨fun x => (Quotient.mk s x).out, fun x y => (Quotient.mk_eq_iff_out (s := s)).symm.trans Quotient.out_inj.symm⟩

def rep (N : ℕ) : K → K := (S.exists_rep N).choose
theorem rep_iff {N x y} : ‖x - S.rep N y‖ ≤ ‖S.U.π‖ ^ N ↔ S.rep N x = S.rep N y := (S.exists_rep N).choose_spec x y

theorem rep_near {δ : ℝ} (h : 0 < δ) : ∀ᶠ N in atTop, ∀ x, ‖x - S.rep N x‖ < δ :=
  ((S.radii.mono_right nhdsWithin_le_nhds).eventually_lt_const h).mono fun _ h _ => (S.rep_iff.2 rfl).trans_lt h

theorem exists_step (h : HasCompactSupport g) (N) : ∃ s, ∀ f : K → ℂ_[p], (∀ x, g x = 0 → f x = 0) → f ∘ S.rep N = S.step s N f := by
  classical
  have := LF.ultra p K
  obtain ⟨t, ht⟩ := h.elim_finite_subcover (fun x => Metric.closedBall (S.rep N x) (‖S.U.π‖ ^ N))
    (fun _ => IsUltrametricDist.isOpen_closedBall _ (by simp [S.U.ne])) fun x _ => by simp [dist_eq_norm, rep_iff]
  refine ⟨t.image (S.rep N), fun f hf => funext fun x => ?_⟩
  rw [step, Finset.sum_apply, Finset.sum_eq_single (S.rep N x)]
  · simp [ball, rep_iff]
  · exact Finset.forall_mem_image.2 fun y _ n => by simp [ball, rep_iff, n.symm]
  · refine fun n => mul_eq_zero_of_left (hf _ (image_eq_zero_of_notMem_tsupport fun m => n ?_)) _
    obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.1 (ht m)
    exact Finset.mem_image.2 ⟨y, hy, (S.rep_iff.1 ((LF.norm_sub_le_max _ _ _).trans
      (max_le (S.rep_iff.2 rfl) (mem_closedBall_iff_norm.1 e)))).symm⟩

theorem isSchwartz_comp_rep (h : HasCompactSupport g) (N) : IsSchwartz (g ∘ S.rep N) := by
  obtain ⟨s, e⟩ := S.exists_step h N
  rw [e g fun _ => id]; exact S.isSchwartz_step ..

theorem exists_lim : ∃ μ : (K → ℂ_[p]) →ₗ[ℂ_[p]] M p ι,
    ∀ g, Continuous g → HasCompactSupport g → Tendsto (fun N => S.Fr 0 (g ∘ S.rep N)) atTop (𝓝 (μ g)) := by
  let C : Submodule ℂ_[p] (K → ℂ_[p]) := ⟨⟨⟨{g | Continuous g ∧ HasCompactSupport g}, fun a b => ⟨a.1.add b.1, a.2.add b.2⟩⟩,
    continuous_const, .zero⟩, fun c _ a => ⟨a.1.const_smul c, a.2.mul_left (f := fun _ => c)⟩⟩
  have (g : C) : CauchySeq fun N => S.Fr 0 (g.1 ∘ S.rep N) := Metric.cauchySeq_iff'.2 fun ε hε => by
    obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt hε ‖S.fr 0 (S.dual 0)‖
    obtain ⟨δ, hδ, u⟩ := Metric.uniformContinuous_iff.1 (g.2.2.uniformContinuous_of_continuous g.2.1) η hη
    obtain ⟨N, hN⟩ := eventually_atTop.1 (S.rep_near hδ)
    simp only [dist_eq_norm] at u ⊢
    have s := S.isSchwartz_comp_rep g.2.2
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ lt⟩
    rw [sub_eq_neg_add, ← neg_one_smul ℂ_[p], ← S.Fr_add 0 (s _) (s _)]
    exact S.norm_Fr (LF.isSchwartz_add (LF.isSchwartz_smul _ (s _)) (s _)) fun y => by
      simpa [neg_add_eq_sub] using Ser.sub_le' (u (hN N le_rfl y)).le (u (hN n hn y)).le
  choose μ hμ using fun g => cauchySeq_tendsto_of_complete (this g)
  have lin (c : ℂ_[p]) (f g : C) : μ (c • f + g) = c • μ f + μ g := tendsto_nhds_unique (hμ _)
    ((((hμ f).const_smul c).add (hμ g)).congr fun N => (S.Fr_add 0 (S.isSchwartz_comp_rep f.2.2 N) (S.isSchwartz_comp_rep g.2.2 N) c).symm)
  have z : μ 0 = 0 := by simpa using lin 1 0 0
  obtain ⟨ν, e⟩ := LinearMap.exists_extend (⟨⟨μ, fun f g => by simpa using lin 1 f g⟩, fun c f => by simpa [z] using lin c f 0⟩ : C →ₗ[ℂ_[p]] M p ι)
  exact ⟨ν, fun g a b => by rw [show ν g = μ ⟨g, a, b⟩ from LinearMap.congr_fun e ⟨g, a, b⟩]; exact hμ ⟨g, a, b⟩⟩

theorem continuous_co (k) : Continuous (S.co k) :=
  continuous_finset_prod _ fun τ _ => ((τ.toLinearMap.continuous_of_finiteDimensional.const_mul _).pow _).const_mul _

theorem tendsto_moment (h : IsSchwartz Ψ) (k) : Tendsto (fun N => S.Fr 0 ((Ψ * S.co k) ∘ S.rep N)) atTop (𝓝 (S.Fr k Ψ)) := by
  choose s hs using S.exists_step h.2
  obtain ⟨δ, hδ, u⟩ := LF.isSchwartz_uniformly_locally_constant h
  have small : ∀ j ∈ Finset.Iio k, Tendsto (fun N => ∑ a ∈ s N, (Ψ * S.co j) a • S.W a (S.Fr (k - j) (S.ball 0 N))) atTop (𝓝 0) := fun j hj => by
    obtain ⟨B, hB⟩ := (h.2.mul_right (f' := S.co j)).exists_bound_of_continuous (h.1.continuous.mul (S.continuous_co j))
    have ne : ∑ τ, (k - j) τ ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using (Pi.lt_def.1 (Finset.mem_Iio.1 hj)).2
    have B0 := (norm_nonneg _).trans (hB 0)
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (pow_lt_one₀ (norm_nonneg _) S.U.lt ne)).mul_const ‖S.fr (k - j) (S.dual 0)‖).const_mul B
    rw [zero_mul, mul_zero] at this
    refine squeeze_zero_norm (fun N => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_) this
    obtain ⟨r, -, r2, e⟩ := S.Fr_scale (k - j) N
    grw [norm_smul, norm_W, e, norm_smul, S.G.norm_act (pow_ne_zero N S.U.ne), r2, hB]
  have := (tendsto_finset_sum _ small).const_sub (S.Fr k Ψ)
  rw [Finset.sum_const_zero, sub_zero] at this
  refine this.congr' ((S.rep_near hδ).mono fun N hN => sub_eq_iff_eq_add.2 ?_)
  have e : Ψ = S.step (s N) N Ψ := .trans (funext fun y => u _ _ (hN y)) (hs N Ψ fun _ => id)
  beta_reduce
  rw [hs N _ (by simp +contextual), congrArg (S.Fr k) e, Fr_step, Fr_step, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fr_expand, S.Fr_shift a, Finset.smul_sum, Finset.Iic_eq_cons_Iio, Finset.sum_cons]; simp [smul_smul]

theorem exists_meas (hc : S.c = 1) (unr : rootDisc p K = 1) : ∃ μ : (K → ℂ_[p]) →ₗ[ℂ_[p]] M p ι,
    (∀ g, Continuous g → HasCompactSupport g → ∀ r : ℝ, (∀ y, ‖g y‖ ≤ r) → ‖μ g‖ ≤ r) ∧
    (∀ g, Continuous g → HasCompactSupport g → (∀ y, g y ∈ CompletedUnramifiedIntegers p K) → ∀ b, μ g b ∈ CompletedUnramifiedIntegers p K) ∧
    ∀ Ψ, IsSchwartz Ψ → ∀ k : Emb p K → ℕ, μ (fun y => Ψ y * ∏ τ : Emb p K, τ y ^ k τ) =
      (∏ τ, ((k τ).factorial : ℂ_[p])) • S.G.frac S.I S.v (fourier S.z Ψ) fun τ => (k τ + 1 : ℕ) := by
  obtain ⟨μ, hμ⟩ := S.exists_lim
  have int : ∀ b, S.fr 0 (S.dual 0) b ∈ CompletedUnramifiedIntegers p K := fun b => by
    obtain ⟨C, m, n, h⟩ := S.integral₀
    rw [unr, mul_one] at n
    simpa [hc, norm_ne_zero_iff.1 (ne_zero_of_eq_one n)] using (CompletedUnramifiedIntegers p K).mul_mem ⟨inv_mem_Wf m, by simp [n]⟩ (h b)
  refine ⟨μ, fun g a b r h => ?_, fun g a b h i => ?_, fun Ψ h k => ?_⟩
  · exact le_of_tendsto' (hμ g a b).norm fun N => (S.norm_Fr (S.isSchwartz_comp_rep b N) fun _ => h _).trans
      (mul_le_of_le_one_left ((norm_nonneg _).trans (h 0)) (M.norm_le_iff.2 fun b => (int b).2))
  · refine (IsRingOfIntegersOfClosed.closed (R := CompletedUnramifiedIntegers p K)).mem_of_tendsto (((at' i).continuous.tendsto _).comp (hμ g a b)) (.of_forall fun N => ?_)
    obtain ⟨s, e⟩ := S.exists_step b N
    simp only [Function.comp_apply, e g fun _ => id, Fr_step, map_sum, map_smul]
    refine Subring.sum_mem _ fun x _ => mul_mem (h x) ?_
    have := S.integral (r := 1) (by rwa [one_smul]) x N i
    rwa [one_smul] at this
  · rw [← fr_eq, ← Fr, tendsto_nhds_unique (S.tendsto_moment h k) (hμ _ (h.1.continuous.mul (S.continuous_co k)) h.2.mul_right), ← map_smul]
    refine congrArg μ (funext fun y => ?_)
    rw [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_left_comm, co, ← Finset.prod_mul_distrib]
    simp [hc, Nat.factorial_ne_zero]

theorem exists_data (z : P.Roots p) (h : Fintype.card ι = Module.finrank ℚ_[p] K) : ∃ S : Data p K ι, S.z = z ∧ S.c = 1 := by
  obtain ⟨G, w, m⟩ := MultiplicativeGroup.exists_isMult (c := 1) h (fun _ => one_mem _) fun _ => one_ne_zero
  obtain ⟨v, v0, q, val⟩ := MultiplicativeGroup.exists_psi m z
  exact ⟨⟨G, w, 1, z, Classical.arbitrary _, _, v, m, MultiplicativeGroup.isBase m (Fintype.equivOfCardEq (h.trans card_emb.symm)).injective v0 q, val⟩, rfl, rfl⟩

end ArtinSoluble.C.Rec.MultiplicativeGroup.Data
