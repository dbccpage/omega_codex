import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology Function
namespace ArtinAllFieldsProofs.LocallyConstantFarShift
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G}

omit [FiniteDimensional ℚ_[p] K] in
theorem exists_ball {P : Kˣ → Prop} (h : ∀ᶠ u in 𝓝 (1 : Kˣ), P u) :
    ∃ j : ℕ, ∀ u : Kˣ, ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) → P u := by
  have h' : {u | P u} ∈ comap ((↑) : Kˣ → K) (𝓝 ((1 : Kˣ) : K)) := by
    rw [← Units.isEmbedding_val₀.toIsInducing.nhds_eq_comap]; exact h
  obtain ⟨t, ht, hsub⟩ := mem_comap.1 h'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨n, fun u hu => hsub (hball ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, Units.val_one]
  calc ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ (n + 1) := hu
    _ ≤ (p : ℝ)⁻¹ ^ n := pow_le_pow_of_le_one (by positivity) hp1.le (Nat.le_succ n)
    _ < ε := hn

theorem norm_mul_sub_one_lt {a b : ℂ_[p]} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have ha1 : ‖a‖ ≤ 1 :=
    calc ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a - 1‖ ‖(1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le ha.le (by simp)
  calc ‖a * b - 1‖ = ‖a * (b - 1) + (a - 1)‖ := by ring_nf
    _ ≤ max ‖a * (b - 1)‖ ‖a - 1‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < 1 := max_lt (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt hb) ha

theorem far_shift' (F : Model 𝔈 K) (s : Bool) (𝒱 : Weight N) (S : Site K E) (θ : Chars G ℂ_[p]) (hlc : IsLocallyConstant θ)
    (hθ1 : ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1) :
    Tendsto (fun y : Pt K × Chars G ℂ_[p] => ((⟨y.1.n, y.1.η, y.1.χ * θ.comp S.π⟩ : Pt K), θ * y.2)) (S.far 𝔈 ℂ_[p]) (S.far 𝔈 ℂ_[p]) ∧
      ∀ χ : Kˣ →ₜ* ℂ_[p]ˣ, F.PosOn s 𝒱 (χ * θ.comp S.π) ↔ F.PosOn s 𝒱 χ := by
  have hmul : ∀ (a b : Kˣ →ₜ* ℂ_[p]ˣ) (u : Kˣ), (a * b) u = a u * b u := fun _ _ _ => rfl
  have hsm : ∀ᶠ u in 𝓝 (1 : Kˣ), (θ.comp S.π) u = 1 := by
    have hc : IsLocallyConstant (fun u : Kˣ => θ (S.π u)) := hlc.comp_continuous S.π.continuous
    filter_upwards [hc.eventually_eq 1] with u hu
    show θ (S.π u) = 1
    rw [hu, map_one, map_one]
  obtain ⟨j0, hj0⟩ := exists_ball hsm
  have hwt : ∀ (χ : Kˣ →ₜ* ℂ_[p]ˣ) (σ : Emb p K), wt (p := p) ⇑(χ * θ.comp S.π) σ = wt (p := p) ⇑χ σ := fun χ σ =>
    wt_congr (hsm.mono fun u hu => by rw [hmul, hu, mul_one]) σ
  have hws : ∀ χ : Kˣ →ₜ* ℂ_[p]ˣ, integerWeights (χ * θ.comp S.π) = integerWeights χ := fun χ => funext fun σ => by
    simp only [integerWeights, hwt]
  have halg : ∀ χ : Kˣ →ₜ* ℂ_[p]ˣ, IsAlg (χ * θ.comp S.π) ↔ IsAlg χ := fun χ =>
    ⟨fun h σ => by rw [← hwt, ← hws]; exact h σ, fun h σ => by rw [hwt, hws]; exact h σ⟩
  have hsmeq : ∀ (χ : Kˣ →ₜ* ℂ_[p]ˣ) (u : Kˣ), (θ.comp S.π) u = 1 → sm (χ * θ.comp S.π) u = sm χ u := by
    intro χ u hu
    have e1 : sm (χ * θ.comp S.π) u = (χ * θ.comp S.π) u / algHom (integerWeights (χ * θ.comp S.π)) u := (div_eq_mul_inv _ _).symm
    have e2 : sm χ u = χ u / algHom (integerWeights χ) u := (div_eq_mul_inv _ _).symm
    rw [e1, e2, hws, hmul, hu, mul_one]
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨?_, fun χ => ?_⟩
  · refine tendsto_inf.2 ⟨Tendsto.prodMk ?_ ?_, tendsto_principal.2 ?_⟩
    · have h1 : Tendsto (fun y : Pt K × Chars G ℂ_[p] => y.1) (S.far 𝔈 ℂ_[p]) (Vec.far 𝔈 K) :=
        tendsto_fst.mono_left (show S.far 𝔈 ℂ_[p] ≤ Vec.far 𝔈 K ×ˢ E.near ℂ_[p] from inf_le_left)
      refine Tendsto.comp (g := fun x : Pt K => (⟨x.n, x.η, x.χ * θ.comp S.π⟩ : Pt K)) ?_ h1
      refine tendsto_iff_eventually.2 fun P hP => ?_
      rw [eventually_far] at hP ⊢
      intro j
      obtain ⟨n0, hn0⟩ := hP (max j j0)
      refine ⟨n0, fun x hn hx => hn0 _ hn ⟨hx.even, (halg x.χ).2 hx.isAlg, fun u hu => ?_, fun u hu => ?_⟩⟩
      · have hu1 : ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) :=
          hu.trans (pow_le_pow_of_le_one (by positivity) hp1 (by omega))
        have hu0 : ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ (j0 + 1) :=
          hu.trans (pow_le_pow_of_le_one (by positivity) hp1 (by omega))
        show (sm (x.χ * θ.comp S.π) u : ℂ_[p]) = _
        rw [hsmeq x.χ u (hj0 u hu0)]
        exact hx.sm_eq u hu1
      · show ‖((x.χ * θ.comp S.π) u : ℂ_[p]) - 1‖ < 1
        rw [hmul, Units.val_mul]
        exact norm_mul_sub_one_lt (hx.pro u hu) (hθ1 (S.π u))
    · exact (E.tendsto_mul θ).comp (tendsto_snd.mono_left (show S.far 𝔈 ℂ_[p] ≤ Vec.far 𝔈 K ×ˢ E.near ℂ_[p] from inf_le_left))
    · have hl : ∀ᶠ y in S.far 𝔈 ℂ_[p], S.Lifts y.2 y.1.χ := mem_inf_of_right (mem_principal_self _)
      filter_upwards [hl] with y hy
      show S.Lifts (θ * y.2) (y.1.χ * θ.comp S.π)
      intro u hu
      show ((θ (S.π u) * y.2 (S.π u) : ℂ_[p]ˣ) : ℂ_[p]) = algebraMap ℂ_[p] ℂ_[p] ((y.1.χ u * θ (S.π u) : ℂ_[p]ˣ) : ℂ_[p])
      rw [Units.val_mul, Units.val_mul, hy u hu]
      exact mul_comm _ _
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(halg χ).1 h1, fun i => by rw [← hws χ]; exact h2 i⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(halg χ).2 h1, fun i => by rw [hws χ]; exact h2 i⟩

end ArtinAllFieldsProofs.LocallyConstantFarShift
