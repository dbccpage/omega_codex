import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.RiemannSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂
open ArtinSoluble ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem cont_level {V : OpenSubgroup G} (e : (G ⧸ V.toSubgroup) →* ℂ_[p]ˣ) :
    Cont (e.comp (QuotientGroup.mk' V.toSubgroup)) := by
  have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  exact (continuous_of_discreteTopology (f := fun q : G ⧸ V.toSubgroup => (e q : ℂ_[p]))).comp continuous_quotient_mk'

theorem coeff_small (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {lam : G →* ℂ_[p]ˣ} (hl : Cont lam)
    (hθ : ∀ ε : G →* ℂ_[p]ˣ, Cont ε → (∃ n : ℕ, 0 < n ∧ ∀ g, ε g ^ n = 1) → val θ (lam * ε) = 0)
    (V : OpenSubgroup G) {r : ℝ} (hr : 0 < r) (hV : ∀ g ∈ V, ‖(lam g : ℂ_[p]) - 1‖ ≤ r)
    (d : G ⧸ V.toSubgroup) : ‖((ArtinSoluble.Iwasawa.proj V θ).coeff d : ℂ_[p])‖ ≤ r := by
  have : Finite (G ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  obtain ⟨s, hs, ortho⟩ := exists_card_ortho (p := p) (G ⧸ V.toSubgroup)
  set N : ℂ_[p] := (s.card : ℂ_[p]) with hN
  have N0 : 0 < ‖N‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hs.card_pos.ne')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hr N0) (inv_p_lt_one (p := p))
  obtain ⟨U₁, hU₁⟩ := exists_small hl (pow_pos (inv_p_pos (p := p)) n)
  set U : OpenSubgroup G := U₁ ⊓ V with hUdef
  have hUV : U ≤ V := inf_le_right
  let π : (G ⧸ U.toSubgroup) →* G ⧸ V.toSubgroup :=
    QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) hUV
  have hπ : ∀ x : G ⧸ U.toSubgroup, π x = (x.out : G ⧸ V.toSubgroup) := fun x => by
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  let δ : G ⧸ U.toSubgroup → ℂ_[p] := fun x => if π x = d then 1 else 0
  have hsum : ∀ e : (G ⧸ V.toSubgroup) →* ℂ_[p]ˣ,
      ‖levelRiemannSum θ U fun x => (e (π x) : ℂ_[p]) * (lam x.out : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
    intro e
    set ε := e.comp (QuotientGroup.mk' V.toSubgroup)
    have hε : Cont ε := cont_level e
    have hle : Cont (lam * ε) := Continuous.mul hl hε
    have h0 : val θ (lam * ε) = 0 := hθ ε hε ⟨Nat.card (G ⧸ V.toSubgroup), Nat.card_pos, fun g => by
      rw [← map_pow]
      show e ((g ^ Nat.card (G ⧸ V.toSubgroup) : G) : G ⧸ V.toSubgroup) = 1
      rw [QuotientGroup.mk_pow, pow_card_eq_one', map_one]⟩
    have := val_spec θ hle n U (fun g hg => by
      have : ε g = 1 := by
        show e (g : G ⧸ V.toSubgroup) = 1
        rw [(QuotientGroup.eq_one_iff g).2 (hUV hg), map_one]
      rw [MonoidHom.mul_apply, this, mul_one]
      exact hU₁ g hg.1)
    rw [h0, sub_zero] at this
    refine le_of_eq_of_le (congrArg (fun f => ‖levelRiemannSum θ U f‖) (funext fun x => ?_)) this
    rw [hπ, MonoidHom.mul_apply, Units.val_mul, mul_comm]
    rfl
  have norms_le_uniformBound : ‖N * levelRiemannSum θ U fun x => δ x * (lam x.out : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
    rw [← riemannSum_const_mul]
    have e1 : (fun x => N * (δ x * (lam x.out : ℂ_[p]))) =
        fun x => ∑ e ∈ s, (e d⁻¹ : ℂ_[p]) * ((e (π x) : ℂ_[p]) * (lam x.out : ℂ_[p])) := funext fun x => by
      calc N * (δ x * (lam x.out : ℂ_[p]))
          = (N * if π x = d then 1 else 0) * (lam x.out : ℂ_[p]) := by
            by_cases h : π x = d <;> simp [δ, h]
        _ = _ := by
            simp only [← mul_assoc, ← Finset.sum_mul]
            refine congrArg (· * (lam x.out : ℂ_[p])) (Eq.trans ?_ (ortho d (π x)))
            by_cases h : π x = d <;> simp [h]
    rw [e1, riemannSum_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg inv_p_pos.le n) fun e _ => ?_
    rw [riemannSum_const_mul, norm_mul]
    have : ‖(e d⁻¹ : ℂ_[p])‖ = 1 := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective d⁻¹
      rw [← hg]
      exact norm_char (cont_level e) g
    rw [this, one_mul]
    exact hsum e
  have h2 : ‖levelRiemannSum θ U fun x => δ x * (lam x.out : ℂ_[p])‖ ≤ r := by
    rw [norm_mul] at norms_le_uniformBound
    nlinarith
  have h3 : ‖levelRiemannSum θ U fun x => δ x * (lam x.out : ℂ_[p]) - (lam d.out : ℂ_[p]) * δ x‖ ≤ r := by
    refine norm_riemannSum_le θ U hr.le _ fun x => ?_
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (witt_norm _)).trans ?_)
    by_cases h : π x = d
    · simp only [δ, if_pos h, one_mul, mul_one]
      refine close_of_mem hl hV ?_
      rw [← hπ, h, QuotientGroup.out_eq']
    · simp [δ, if_neg h, hr.le]
  have h4 : (lam d.out : ℂ_[p]) * ((ArtinSoluble.Iwasawa.proj V θ).coeff d : ℂ_[p]) =
      levelRiemannSum θ U (fun x => δ x * (lam x.out : ℂ_[p])) -
        levelRiemannSum θ U (fun x => δ x * (lam x.out : ℂ_[p]) - (lam d.out : ℂ_[p]) * δ x) := by
    rw [riemannSum_sub, sub_sub_cancel, riemannSum_const_mul, ← riemannSum_indicator, riemannSum_pushforward θ hUV]
  have h5 := congrArg norm h4
  rw [norm_mul, norm_char hl, one_mul] at h5
  rw [h5, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rwa [norm_neg]))

end ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂ in
theorem ArtinAllFieldsProofs.Z.U.headDense_holds : ArtinAllFieldsProofs.Z.U.HeadDense := by
  unfold ArtinAllFieldsProofs.Z.U.HeadDense
  intro p _ G _ _ _ _ _ lam hl θ hθ
  refine ArtinSoluble.Iwasawa.ext fun U₀ => ?_
  rw [map_zero]
  ext c
  have key : ∀ r : ℝ, 0 < r → ‖((ArtinSoluble.Iwasawa.proj U₀ θ).coeff c : ℂ_[p])‖ ≤ r := by
    intro r hr
    obtain ⟨W, hW⟩ := exists_small hl hr
    have hle : W ⊓ U₀ ≤ U₀ := inf_le_right
    rw [← riemannSum_indicator, riemannSum_pushforward θ hle]
    refine norm_riemannSum_le θ _ hr.le _ fun x => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (coeff_small θ hl hθ _ hr (fun g (hg : g ∈ W ⊓ U₀) => hW g hg.1) x)
    split_ifs <;> simp
  have h0 : ‖((ArtinSoluble.Iwasawa.proj U₀ θ).coeff c : ℂ_[p])‖ ≤ 0 :=
    le_of_forall_pos_le_add fun r hr => by simpa using key r hr
  simpa using h0
