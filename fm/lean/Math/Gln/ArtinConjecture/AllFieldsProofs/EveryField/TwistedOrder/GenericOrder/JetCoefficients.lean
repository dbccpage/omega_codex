import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.Existence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}


theorem spreadA_jet_congr {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯' : Torus K} {m₁ m₂ : Emb p K → ℤ} {A : Type}
    [NormedCommRing A] [NormedAlgebra C.C A] (γ₁ : Path 𝒯' t C m₁) (γ₂ : Path 𝒯' t C m₂) (g₁ g₂ : Chars 𝒯'.G C.C → A)
    (h : ∀ x, g₁ (γ₁.pt x) = g₂ (γ₂.pt x)) : γ₁.jet g₁ = γ₂.jet g₂ := by
  unfold Path.jet
  simp_rw [h]

theorem spreadA_pt_mul {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯' : Torus K} {m₁ m₂ : Emb p K → ℤ}
    (γ₁ : Path 𝒯' t C m₁) (γ₂ : Path 𝒯' t C m₂) (dir : γ₁.toDir = γ₂.toDir) (x : C.C) (g : 𝒯'.G) :
    (γ₁.pt x g : C.C) * γ₂.χ g = γ₂.pt x g * γ₁.χ g := by
  have hκ : γ₁.κ = γ₂.κ := congrArg Dir.κ dir
  simp only [Path.pt, hκ, ContinuousMonoidHom.mul_apply, Units.val_mul]
  ring

theorem spreadA_jet_transfer {𝒯₂ : An.Torus u.K} {e : ℤ} {γ : Path 𝒯 t C m} {γ' : Path 𝒯 t C (m · - e)}
    (dir : γ'.toDir = γ.toDir) {a₂ : 𝒯₂.G →* Rˣ} {f f' : Chars 𝒯₂.G C → C}
    (rel : ∀ χ χ' : Chars 𝒯₂.G C, (∀ g, (χ' g : C) = χ g * restrictToBase ι (a₂ g)) → f' χ = f χ')
    (Q : 𝒯₂.G →ₜ* 𝒯.G) (ν : Chars 𝒯₂.G C) (hν : ∀ g, (γ.χ (Q g) : C) * ν g = γ'.χ (Q g) * restrictToBase ι (a₂ g)) :
    (γ'.jet fun χ => f' (χ.comp Q)) = γ.jet fun χ => f (χ.comp Q * ν) := by
  apply spreadA_jet_congr
  intro x
  apply rel
  intro g
  have h1 := spreadA_pt_mul γ' γ dir x (Q g)
  have h2 := hν g
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul] at h1 h2 ⊢
  have hu : (γ.χ (Q g) : C.C) ≠ 0 := Units.ne_zero _
  apply mul_right_cancel₀ hu
  linear_combination (((γ.pt x) (Q g) : C.C)) * h2 - (restrictToBase ι ↑(a₂ g)) * h1

theorem spreadA_series_unique {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hnt : ∀ ε > (0 : ℝ), ∃ x : 𝕜, x ≠ 0 ∧ ‖x‖ < ε) (a b : ℕ → E) (F : 𝕜 → E) (ha : ∀ᶠ x in 𝓝 0, HasSum (fun n => x ^ n • a n) (F x))
    (hb : ∀ᶠ x in 𝓝 0, HasSum (fun n => x ^ n • b n) (F x)) : a = b := by
  set d : ℕ → E := fun n => a n - b n with hd
  have hz : ∀ᶠ x in 𝓝 (0 : 𝕜), HasSum (fun n => x ^ n • d n) 0 := by
    filter_upwards [ha, hb] with x h1 h2
    have h3 := h1.sub h2
    simpa [hd, smul_sub] using h3
  by_contra hne
  have hex : ∃ n, d n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext fun n => sub_eq_zero.1 (h n))
  classical
  set n₀ := Nat.find hex with hn₀def
  have hn₀ : d n₀ ≠ 0 := Nat.find_spec hex
  have hlow : ∀ n < n₀, d n = 0 := fun n hn => by
    by_contra h
    exact Nat.find_min hex hn h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hz
  obtain ⟨x₁, hx₁0, hx₁δ⟩ := hnt δ hδ
  have hs1 : HasSum (fun n => x₁ ^ n • d n) 0 := hball (by simpa using hx₁δ)
  have ht : Tendsto (fun n => ‖x₁ ^ n • d n‖) atTop (𝓝 0) := by
    simpa using (hs1.summable.tendsto_atTop_zero).norm
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖x₁ ^ n • d n‖ ≤ M := by
    obtain ⟨M, hM⟩ := ht.bddAbove_range
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  have hx₁pos : 0 < ‖x₁‖ := norm_pos_iff.2 hx₁0
  have hdn : ∀ n, ‖d n‖ ≤ M / ‖x₁‖ ^ n := by
    intro n
    rw [le_div_iff₀ (pow_pos hx₁pos n), mul_comm]
    have := hM n
    rwa [norm_smul, norm_pow] at this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set K : ℝ := 2 * (M / ‖x₁‖ ^ n₀) / ‖x₁‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have hdpos : 0 < ‖d n₀‖ := norm_pos_iff.2 hn₀
  obtain ⟨x, hx0, hxs⟩ := hnt (min (min δ (‖x₁‖ / 2)) (‖d n₀‖ / (K + 1))) (by positivity)
  have hxδ : ‖x‖ < δ := lt_of_lt_of_le hxs ((min_le_left _ _).trans (min_le_left _ _))
  have hxh : ‖x‖ < ‖x₁‖ / 2 := lt_of_lt_of_le hxs ((min_le_left _ _).trans (min_le_right _ _))
  have hxK : ‖x‖ < ‖d n₀‖ / (K + 1) := lt_of_lt_of_le hxs (min_le_right _ _)
  have hs : HasSum (fun n => x ^ n • d n) 0 := hball (by simpa using hxδ)
  have hs' : HasSum (fun m => x ^ (m + n₀) • d (m + n₀)) 0 := by
    have h0 : ∑ i ∈ Finset.range n₀, x ^ i • d i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hlow i (Finset.mem_range.1 hi), smul_zero]
    have := (hasSum_nat_add_iff' (f := fun n => x ^ n • d n) n₀).2 hs
    simpa [h0] using this
  have hs'' : HasSum (fun m => x ^ m • d (m + n₀)) 0 := by
    have hxn : (x ^ n₀)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hx0)
    have := hs'.const_smul (x ^ n₀)⁻¹
    simp only [smul_zero, smul_smul] at this
    convert this using 2 with m
    rw [pow_add, mul_comm (x ^ m), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
  have htail : HasSum (fun m => x ^ (m + 1) • d (m + 1 + n₀)) (- d n₀) := by
    have := (hasSum_nat_add_iff' (f := fun m => x ^ m • d (m + n₀)) 1).2 hs''
    simpa using this
  set r : ℝ := ‖x‖ / ‖x₁‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 / 2 := by
    rw [hr, div_lt_iff₀ hx₁pos]; linarith
  have hgeo : HasSum (fun m : ℕ => (M / ‖x₁‖ ^ n₀) * r ^ (m + 1)) ((M / ‖x₁‖ ^ n₀) * r * (1 - r)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left ((M / ‖x₁‖ ^ n₀) * r)
    have e : (fun m : ℕ => (M / ‖x₁‖ ^ n₀) * r ^ (m + 1)) = fun i => (M / ‖x₁‖ ^ n₀) * r * r ^ i := by
      funext m; ring
    rw [e]; exact this
  have hbound : ∀ m : ℕ, ‖x ^ (m + 1) • d (m + 1 + n₀)‖ ≤ (M / ‖x₁‖ ^ n₀) * r ^ (m + 1) := by
    intro m
    rw [norm_smul, norm_pow]
    have h1 := hdn (m + 1 + n₀)
    calc ‖x‖ ^ (m + 1) * ‖d (m + 1 + n₀)‖ ≤ ‖x‖ ^ (m + 1) * (M / ‖x₁‖ ^ (m + 1 + n₀)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (M / ‖x₁‖ ^ n₀) * r ^ (m + 1) := by
          rw [hr, div_pow, pow_add]
          field_simp
          try ring
  have hle := htail.norm_le_of_bounded hgeo hbound
  rw [norm_neg] at hle
  have h2 : (M / ‖x₁‖ ^ n₀) * r * (1 - r)⁻¹ ≤ K * ‖x‖ := by
    have h1r : 1 / 2 < 1 - r := by linarith
    have : r * (1 - r)⁻¹ ≤ 2 * r := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; nlinarith
    calc (M / ‖x₁‖ ^ n₀) * r * (1 - r)⁻¹ = (M / ‖x₁‖ ^ n₀) * (r * (1 - r)⁻¹) := by ring
      _ ≤ (M / ‖x₁‖ ^ n₀) * (2 * r) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * ‖x‖ := by
          rw [hK, hr]
          field_simp
          try ring
  have h3 : K * ‖x‖ < ‖d n₀‖ := by
    have := (lt_div_iff₀ (by linarith : (0:ℝ) < K + 1)).1 hxK
    nlinarith [norm_nonneg x]
  linarith

theorem spreadA_jet_coeff {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯' : Torus K} {m₁ : Emb p K → ℤ} {A : Type}
    [NormedCommRing A] [NormedAlgebra C.C A] (hnt : ∀ ε > (0 : ℝ), ∃ x : C.C, x ≠ 0 ∧ ‖x‖ < ε)
    (γ₁ : Path 𝒯' t C m₁) (g : Chars 𝒯'.G C.C → A) (b : ℕ → A)
    (h : ∀ᶠ x in 𝓝 (0 : C.C), HasSum (fun n => x ^ n • b n) (g (γ₁.pt x))) (n : ℕ) :
    PowerSeries.coeff n (γ₁.jet g) = b n := by
  have hP : ∃ a : PowerSeries A, ∀ᶠ x in 𝓝 (0 : C.C), HasSum (fun n => x ^ n • PowerSeries.coeff n a) (g (γ₁.pt x)) := by
    refine ⟨PowerSeries.mk b, ?_⟩
    simp only [PowerSeries.coeff_mk]
    exact h
  have hs : ∀ᶠ x in 𝓝 (0 : C.C), HasSum (fun n => x ^ n • PowerSeries.coeff n (γ₁.jet g)) (g (γ₁.pt x)) :=
    Classical.epsilon_spec hP
  exact congrFun (spreadA_series_unique hnt _ b _ hs h) n

end ArtinAllFieldsProofs.RetractionTameTwist
