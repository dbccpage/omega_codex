import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspClasses.CuspSectionFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspClasses₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections Filter Topology
open AbsoluteGrothendieck.L0 (Eqv onZ onS form KK)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X}

theorem sum_mul_eq_sum_extend {K : Type} [Field K] {m n : ℕ} (ι : Fin m ↪ Fin n) (θ : Fin m → K) (F : Fin n → K) :
    ∑ j, θ j * F (ι j) = ∑ l, Function.extend ι θ 0 l * F l :=
  Fintype.sum_of_injective ι ι.injective _ _
    (fun l hl => by rw [Function.extend_apply' _ _ _ hl, Pi.zero_apply, zero_mul])
    fun j => by rw [ι.injective.extend_apply]

open Classical in
theorem clusters_of_finrank_eq_card (h1 : ClassesOfPoint p) (z : Pt M) {n : ℕ} (x : Fin n → z.G.CC) (b : M'.B → z.G.CC) (h0 : b 0 = 0)
    (h : ∀ κ, Module.finrank z.G.CC (z.CuspSectionSpace κ) = (Finset.univ.filter fun f => Eqv b (x f) κ).card) (f : Fin n) :
    z.up.RepresentsMarkedClass (x f) := by
  have hf := ((h1 X M z).2.2.2.2.2.2.1 (x f)).1
  have h2 : Module.finrank z.G.CC (z.CuspSectionSpace (x f)) ≤ Module.finrank z.G.CC (z.K (x f)) :=
    Submodule.finrank_mono inf_le_left
  have h3 : 0 < Module.finrank z.G.CC (z.CuspSectionSpace (x f)) := by
    rw [h]
    exact Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ f, 0, by rw [h0, add_zero]⟩⟩
  exact h3.trans_le h2

theorem up_dim_add_pos (M : Mod X) : 0 < M.up.d + 1 + M.up.e := by omega

theorem cn_ne {z : Pt M} {z' : Pt M'} (s : Step z z') : ∃ v, z.β (s.π v) ≠ 0 := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.up.ex
  obtain ⟨v, hv, e⟩ := hP.2.2.2.1 fun _ => (p : ℤ_[p]) ^ s.k
  rw [M.hab v hv] at e
  have h1 : X.pr v ∈ M'.V := (s.hV _).2 ⟨(M.hV v).1 hv, fun i => by rw [e]⟩
  refine ⟨M'.ab (X.pr v), fun h => ?_⟩
  rw [← s.hπ _ h1, e] at h
  have h2 := congrFun (point_beta_eq_zero_imp z.up _ h) ⟨0, up_dim_add_pos M⟩
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2

theorem form_smul_left₆ {h : ℕ} (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (t • c) a = t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

open Classical in
theorem scaled_cusp_class_tendsto {z : Pt M} {z' : Pt M'} (s : Step z z') (a : Fin (M'.d + 1) → ℂ_[p]) :
    Tendsto (fun N : ℕ => ‖∑ l, z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then 1 else (p : ℂ_[p]) ^ N) * z'.G.io (a l) -
      s.φ (∑ l, Function.extend s.ι z.G.θ 0 l * z.G.io (a l))‖) atTop (𝓝 0) := by
  have hp : ‖(p : z'.G.CC)‖ < 1 := by
    rw [← map_natCast z'.G.io, z'.G.io_norm, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h1 := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const
    (∑ l, if l ∈ Set.range s.ι then 0 else z'.G.θ l * z'.G.io (a l))).norm
  rw [zero_mul, norm_zero] at h1
  refine h1.congr fun N => congrArg norm ?_
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ Set.range s.ι
  · rw [if_pos hl, if_pos hl]
    obtain ⟨j, rfl⟩ := hl
    rw [s.ι.injective.extend_apply, map_mul, s.φ_θ, s.mapCompEmbedding, map_one, mul_one, sub_self, mul_zero]
  · rw [if_neg hl, if_neg hl, Function.extend_apply' _ _ _ hl, Pi.zero_apply, zero_mul, map_zero, map_pow,
      map_natCast]
    ring

theorem cuspClassesNearAlongStep_of_hyps (hCu : CuspStatement p) (hIso : KernelClassesInvariant p) (hCL : ClassesOfPoint p) : CuspClassesNearAlongStep p := by
  classical
  intro X M M' z z' s
  obtain ⟨g, n, α, β, y, hM, hC⟩ := (hCu X M').1
  obtain ⟨a, ha⟩ := exists_cusp_section_finrank_eq_card z'.up hM hC
  have h0 : ∀ κ, Module.finrank z.G.CC (z.CuspSectionSpace κ) = (Finset.univ.filter fun f => Eqv (fun v => z.β (s.π v))
      (∑ l, Function.extend s.ι z.G.θ 0 l * z.G.io (a f l)) κ).card := fun κ => by
    rw [← (hIso X M M' z s.k s.π s.hV s.hπ κ _ _ rfl rfl).2]
    refine ha z.G.CC z.G.io _ _ z.G.io_norm (fun v => ?_) (cn_ne s) κ
    rw [← sum_mul_eq_sum_extend]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t => z.G.θ j * z.G.io t) (s.hc j v).symm
  refine ⟨n, _, clusters_of_finrank_eq_card hCL z _ _ (by rw [map_zero]; exact (point_exponentialProperties z.up).cl.zero) h0, h0, fun μ hμ => ?_⟩
  filter_upwards [eventually_all.2 fun f => (scaled_cusp_class_tendsto s (a f)).eventually (ge_mem_nhds hμ)] with N hN
  have h1 : ∀ κ, Module.finrank (s.pt N).G.CC ((s.pt N).CuspSectionSpace κ) = (Finset.univ.filter fun f => Eqv (s.pt N).β
      (∑ l, z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then 1 else (p : ℂ_[p]) ^ N) * z'.G.io (a f l)) κ).card :=
    fun κ => by
      refine ha z'.G.CC z'.G.io _ (s.pt N).β z'.G.io_norm (fun v => Finset.sum_congr rfl fun l _ => ?_)
        ⟨fun _ => 1, fun h => one_ne_zero (congrFun (point_beta_eq_zero_imp (s.pt N).up _ h) ⟨0, up_dim_add_pos M'⟩)⟩ κ
      rw [mul_assoc, ← map_mul]
      exact congrArg (fun t => z'.G.θ l * z'.G.io t) (by
        rw [← form_smul_left₆]
        by_cases hl : l ∈ Set.range s.ι <;> simp only [Pt.scale, Pt.up, hl, if_true, if_false])
  exact ⟨_, hN, clusters_of_finrank_eq_card hCL (s.pt N) _ _ (point_exponentialProperties (s.pt N).up).cl.zero h1, h1⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspClasses₂
