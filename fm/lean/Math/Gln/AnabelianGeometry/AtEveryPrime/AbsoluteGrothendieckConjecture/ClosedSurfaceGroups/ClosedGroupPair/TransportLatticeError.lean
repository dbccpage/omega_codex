import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.TransportLatticeError
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.ArithmeticSymmetries

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem closedPoint_beta_add_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form_map_add, map_add, mul_add, Finset.sum_add_distrib]

theorem closedPoint_beta_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]

theorem closedPoint_continuous_beta_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Continuous z.β :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((AddMonoidHomClass.isometry_of_norm z.G.io z.G.io_norm).continuous.comp (continuous_form_right (z.c j)))

theorem transport_map_add_beta_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    (x : z.G.CC) (b : M.B) : t.map (x + z.β b) = t.map x + z1.β (t.y.q b) := by
  have h : z1.G.io (chi p t.y.σ) * t.γ (z.β b) = z1.β (t.y.q b) := by
    simp only [PtAtEveryPrime.β, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, t.lat.2.2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  unfold TrAtEveryPrime.map
  rw [add_right_comm, map_add, mul_add, h]

theorem norm_transport_map_sub_step_le_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'}
    (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1') (t : TrAtEveryPrime z z1) (t' : TrAtEveryPrime z' z1') (hC : s.Compat s1 t t')
    (hσ : t'.y.σ = 1) (μ : ℝ) (hμ : 0 ≤ μ) (x' : z'.G.CC) (κ : z.G.CC) (hx : ‖x' - s.φ κ‖ ≤ μ)
    (hl : ∀ l, l ∉ Set.range s.ι → ‖z'.G.θ l * z'.G.io (t'.a l)‖ ≤ μ) :
    ‖t'.map x' - s1.φ (t.map κ)‖ ≤ μ := by
  classical
  obtain ⟨h1, -, -, h4, h5⟩ := hC
  have hσ0 : t.y.σ = 1 := h1.symm.trans hσ
  let f : Fin (M'.d + 1) → z'.G.CC := fun l => z'.G.θ l * z'.G.io (t'.a l)
  have hold : ∑ l, (if l ∈ Set.range s.ι then f l else 0) = s.φ (∑ j, z.G.θ j * z.G.io (t.a j)) := by
    rw [sum_eq_sum_embedding_of_eq_zero s.ι _ (fun l h => if_neg h), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos ⟨j, rfl⟩, map_mul, s.φ_θ, s.mapCompEmbedding, ← h5]
  have hsplit : ∑ l, f l = ∑ l, (if l ∈ Set.range s.ι then f l else 0) +
      ∑ l, (if l ∈ Set.range s.ι then 0 else f l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  have e : t'.map x' - s1.φ (t.map κ) =
      t'.γ ((x' - s.φ κ) + ∑ l, (if l ∈ Set.range s.ι then 0 else f l)) := by
    unfold TrAtEveryPrime.map
    rw [hσ, hσ0, chi_map_one₂, map_one, map_one, one_mul, one_mul, ← h4, ← map_sub]
    congr 1
    show x' + ∑ l, f l - _ = _
    rw [hsplit, hold, map_add]
    ring
  rw [e, t'.γ_norm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l _ => ?_
  split_ifs with h
  · simpa using hμ
  · exact hl l h

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twistElement_conj_relation_of_restrict_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'}
    (hEx : ClosedGroupDataExistAtEveryPrime p) (s : StepAtEveryPrime z z') (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1') (hσ : y'.σ = t.y.σ)
    (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (act' : OpenInertiaAction p M'.h) (hP' : SenSplittingMarkedGroup.Pair p X.ρ M'.V act' M'.ab)
    (H H' : Subgroup (padicInertiaSubgroup p))
    (hH : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → t.y.u τ ∈ M.V ∧ ∃ τ1 : X.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = t.y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * t.y.σ⁻¹ ∧
      ∀ v ∈ M.V, X.ρ τ1 (t.y.φ v) = t.y.φ (t.y.u τ * X.ρ τ v * (t.y.u τ)⁻¹))
    (hH' : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H' → y'.u τ ∈ M'.V ∧ ∃ τ1 : X.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y'.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y'.σ⁻¹ ∧
      ∀ v ∈ M'.V, X.ρ τ1 (y'.φ v) = y'.φ (y'.u τ * X.ρ τ v * (y'.u τ)⁻¹))
    (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ H) (hτ' : (τ : padicInertiaSubgroup p) ∈ H') (hτG : (τ : padicInertiaSubgroup p) ∈ act'.G) :
    M.ab (y'.u τ) = M.ab (t.y.u τ) := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  obtain ⟨hu, τ1, hτ1, hr⟩ := hH τ hτ
  obtain ⟨hu', τ1', hτ1', hr'⟩ := hH' τ hτ'
  have hk : τ1' = τ1 := Subtype.ext (Subtype.ext (by rw [hτ1, hτ1', hσ]))
  have hsub : ∀ w ∈ M'.V, w ∈ M.V := fun w hw => ((s.hV w).1 hw).1
  have hK' : ∀ v : X.F, X.ρ τ v ∈ M'.V ↔ v ∈ M'.V := hP'.2.1 τ hτG
  set u := t.y.u τ
  set u' := y'.u τ
  have hcomm : ∀ w ∈ M'.V, u⁻¹ * u' * w = w * (u⁻¹ * u') := by
    intro w hw
    set v := (X.ρ τ)⁻¹ w with hv
    have hρv : X.ρ τ v = w := by simp [hv]
    have hvV : v ∈ M'.V := (hK' v).1 (by rw [hρv]; exact hw)
    have hm' : u' * X.ρ τ v * u'⁻¹ ∈ M'.V :=
      M'.V.mul_mem (M'.V.mul_mem hu' ((hK' v).2 hvV)) (M'.V.inv_mem hu')
    have e1 := hr v (hsub v hvV)
    rw [← hφ v hvV, ← hk, hr' v hvV, hφ _ hm'] at e1
    have hm : u * X.ρ τ v * u⁻¹ ∈ M.V := by
      have : X.ρ τ v ∈ M.V := hsub _ ((hK' v).2 hvV)
      exact M.V.mul_mem (M.V.mul_mem hu this) (M.V.inv_mem hu)
    have e2 := t.y.bij.injOn (hsub _ hm') hm e1
    rw [hρv] at e2
    calc u⁻¹ * u' * w = u⁻¹ * (u' * w * u'⁻¹) * u' := by group
      _ = u⁻¹ * (u * w * u⁻¹) * u' := by rw [e2]
      _ = w * (u⁻¹ * u') := by group
  have hκ : u⁻¹ * u' ∈ M.V := M.V.mul_mem (M.V.inv_mem hu) (hsub _ hu')
  have h0 := ab_eq_zero_of_centralises_open_subgroup_atEveryPrime M M' s.k s.hV act hP hκ hcomm
  rw [ab_mul_of_pair_atEveryPrime p M act hP (M.V.inv_mem hu) (hsub _ hu'), ab_inv_of_pair_atEveryPrime p M act hP hu] at h0
  linear_combination h0

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_bound_solvesTwistedCoboundary_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (c : Fin M.h → ℂ_[p]) (hc : M.FormHasWeight₂ 1 c) :
    ∃ C : ℝ, ∀ (v : X.F) (b : ℂ_[p]), SolvesTwistedCoboundaryAtEveryPrime M v c b → ‖b‖ ≤ C := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_form_right c).continuousOn
  have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V M.ex.1
  have hq : ∀ q : X.F ⧸ M.V, ∃ C : ℝ, ∀ (v : X.F) (b : ℂ_[p]), (v : X.F ⧸ M.V) = q → SolvesTwistedCoboundaryAtEveryPrime M v c b →
      ‖b‖ ≤ C := by
    intro q
    by_cases h : ∃ (v : X.F) (b : ℂ_[p]), (v : X.F ⧸ M.V) = q ∧ SolvesTwistedCoboundaryAtEveryPrime M v c b
    · obtain ⟨v0, b0, h0, hs0⟩ := h
      refine ⟨‖b0‖ + K, fun v b hv hs => ?_⟩
      have hw : v0⁻¹ * v ∈ M.V := QuotientGroup.eq.1 (h0.trans hv.symm)
      rw [solvesTwistedCoboundary_mul_eq_add_form_atEveryPrime M v0 (v0⁻¹ * v) hw c hc b0 b hs0 (by rwa [mul_inv_cancel_left])]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hK _ (Set.mem_univ _)))
    · exact ⟨0, fun v b hv hs => absurd ⟨v, b, hv, hs⟩ h⟩
  choose C hC using hq
  obtain ⟨C0, hC0⟩ := (Set.finite_range C).bddAbove
  exact ⟨C0, fun v b hs => (hC _ v b rfl hs).trans (hC0 ⟨_, rfl⟩)⟩

theorem eventually_norm_added_component_le_atEveryPrime (hEx : ClosedGroupDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}
    (s : StepAtEveryPrime z z') (μ : ℝ) (hμ : 0 < μ) : ∀ᶠ n : ℕ in atTop, ∀ (z2 : PtAtEveryPrime M1') (t' : TrAtEveryPrime (s.pt n) z2) (v : X.F),
      t'.y.Conj v → ∀ l, l ∉ Set.range s.ι → ‖z'.G.θ l * z'.G.io (t'.a l)‖ ≤ μ := by
  choose C hC using fun l => exists_bound_solvesTwistedCoboundary_atEveryPrime M' (z'.c l) (z'.c_wt l)
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hr : ‖(p : ℂ_[p])‖ < 1 := by
    rw [padicComplex_norm_prime₄]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hev : ∀ l, ∀ᶠ n : ℕ in atTop, ‖z'.G.θ l‖ * (‖(p : ℂ_[p])‖ ^ n * C l) ≤ μ := by
    intro l
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr).mul_const (C l)).const_mul
      ‖z'.G.θ l‖
    rw [zero_mul, mul_zero] at h1
    exact h1.eventually (ge_mem_nhds hμ)
  filter_upwards [eventually_all.2 hev] with n hn z2 t' v hv l hl
  have hs := solvesTwistedCoboundary_of_transport_atEveryPrime hEx t' v hv l
  have hcl : (s.pt n).c l = (p : ℂ_[p]) ^ n • z'.c l := by
    simp only [StepAtEveryPrime.pt, PtAtEveryPrime.scale]
    rw [if_neg hl]
  have ha : t'.a l = (p : ℂ_[p]) ^ n * (t'.a l / (p : ℂ_[p]) ^ n) := by field_simp
  rw [hcl, ha] at hs
  have hb := hC l v _ (solvesTwistedCoboundary_of_pow_smul_atEveryPrime M' v _ n _ hs)
  rw [norm_mul, z'.G.io_norm, ha, norm_mul, norm_pow]
  exact le_trans (by gcongr) (hn l)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_compatible_transport_lift_atEveryPrime (hEx : ClosedGroupDataExistAtEveryPrime p) (hEm : EmbeddingStatement p) (hH1 : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime) {X : CtxAtEveryPrime p}
    {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'} (s : StepAtEveryPrime z z')
    (s1 : StepAtEveryPrime z1 z1') (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1') (N' : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p])
    (hσ : y'.σ = t.y.σ) (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (hL' : y'.Lat z' z1' N') (hB : s.Blk s1 N') :
    ∃ t' : TrAtEveryPrime z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t' := by
  obtain ⟨N'', hn'', h1, h2⟩ := hL'.2.1
  have hθ0 : ∀ j, (s1.φ.comp t.γ.toRingHom) (z.G.θ j) =
      ∑ l, z1'.G.θ l * z1'.G.io (N' l (s.ι j)) := by
    intro j
    show s1.φ (t.γ (z.G.θ j)) = _
    rw [t.γ_θ, map_sum, sum_eq_sum_embedding_of_eq_zero s1.ι (fun l => z1'.G.θ l * z1'.G.io (N' l (s.ι j))) (fun l hl => by
      rw [hB l (s.ι j) ⟨fun h => absurd h hl, fun h => absurd ⟨j, rfl⟩ h⟩, map_zero, mul_zero])]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, s1.φ_θ, s1.mapCompEmbedding, block_matrix_eq_transport_atEveryPrime s s1 t y' N' hσ hφ hL' hB]
  obtain ⟨φ', hφ'n, hφ'ψ, hφ'θ, hφ's⟩ := (hEm _ _ z'.G z1'.G y'.σ N' N'' hL'.1 hn'' h2).2 (M.d + 1) z.G
    s.ι s.φ (s1.φ.comp t.γ.toRingHom) s.φ_norm s.mapCompEmbedding s.φ_θ
    (fun a => (s1.φ_norm _).trans (t.γ_norm a))
    (fun a => by
      show s1.φ (t.γ (z.G.io a)) = _
      rw [t.mapEmbeddingEqSmul, s1.mapCompEmbedding, hσ]) hθ0
  have hγio : ∀ a, φ' (z'.G.io a) = z1'.G.io (y'.σ • a) := fun a => by
    rw [← s.mapCompEmbedding, hφ'ψ]
    show s1.φ (t.γ (z.G.io a)) = _
    rw [t.mapEmbeddingEqSmul, s1.mapCompEmbedding, hσ]
  obtain ⟨t0, ht0, -⟩ := exists_transport_of_latticeMatrix_atEveryPrime hEx hEm hH1 X X M' M1' z' z1' y' N' hL'
  obtain ⟨H0, hH0o, hH0⟩ := t0.ha
  rw [ht0] at hH0
  obtain ⟨Ht, hHto, hHt⟩ := t.ha
  obtain ⟨Hy, hHyo, hHyle, -, hHy⟩ := t.y.tw
  obtain ⟨Hy', hHyo', hHyle', -, hHy'⟩ := y'.tw
  obtain ⟨-, -, act', c', up', U', hP', -, -⟩ := M'.ex
  set W : Subgroup (padicInertiaSubgroup p) := Ht ⊓ H0 ⊓ Hy ⊓ Hy' ⊓ act'.G with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := by
    rw [hW, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf]
    exact (((hHto.inter hH0o).inter hHyo).inter hHyo').inter act'.G_open
  refine ⟨⟨y', N', hL', RingEquiv.ofBijective φ' ⟨φ'.injective, hφ's h1⟩, hφ'n, hγio, hφ'θ,
    Function.extend s.ι t.a t0.a, ⟨W, hWo, fun τ hτ j' => ?_⟩⟩, rfl, rfl,
    ⟨hσ, hφ, hB, fun x => hφ'ψ x, fun j => s.ι.injective.extend_apply t.a t0.a j⟩⟩
  obtain ⟨⟨⟨⟨hτt, hτ0⟩, hτy⟩, hτy'⟩, hτG⟩ := hτ
  by_cases hj : ∃ j, s.ι j = j'
  · obtain ⟨j, rfl⟩ := hj
    rw [s.ι.injective.extend_apply t.a t0.a j, s.hc]
    have hu' : y'.u τ ∈ M'.V := (hHy' ⟨τ, hHyle' hτy'⟩ hτy').1
    rw [← s.hπ _ hu']
    have e := twistElement_conj_relation_of_restrict_atEveryPrime (z1' := z1') hEx s t y' hσ hφ act' hP' Hy Hy' hHy hHy' ⟨τ, hHyle' hτy'⟩ hτy hτy' hτG
    simp only at e
    rw [e]
    exact hHt τ hτt j
  · rw [Function.extend_apply' _ _ _ hj]
    exact hH0 τ hτ0 j'

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end
