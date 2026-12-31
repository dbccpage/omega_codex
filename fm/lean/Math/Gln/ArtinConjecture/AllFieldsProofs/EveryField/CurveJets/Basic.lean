import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFieldsProofs.CurveJets
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.Companions₂
open ArtinSoluble.P (padicLogarithm)
open ArtinAllFields.EF.LocalAtP (OfType)
open ArtinAllFields.EF.An.Runge (fn)

variable {p : ℕ} [hp : Fact p.Prime]

section Series
variable {C V : Type} [NormedField C] [NormedAddCommGroup V] [NormedSpace C V] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℚ_[p] C] [IsUltrametricDist V]

variable (p) in
include p in
theorem series_zero {a : ℕ → V} (h : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a n) 0) (n : ℕ) : a n = 0 := by
  obtain ⟨k, hk⟩ := Runge.exists_disc p h
  have := Runge.cauchy p (C := C) (a := fun n => ((p : C) ^ k) ^ n • a n) (f := fun _ : PadicAlgCl p => (0 : V))
    (fun x e => by simpa [smul_smul, mul_pow] using hk (algebraMap _ C x) (by simp [e])) (M := 0) (fun _ _ => by simp) n
  rw [norm_le_zero_iff, smul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ (pow_ne_zero _ (Runge.p_ne p C)))

variable (p) in
include p in
theorem series_unique {a b : ℕ → V} {F : C → V} (ha : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a n) (F x))
    (hb : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • b n) (F x)) : a = b := by
  funext n
  refine sub_eq_zero.1 (series_zero p (C := C) (a := fun n => a n - b n) ?_ n)
  filter_upwards [ha, hb] with x u v
  simpa [smul_sub] using u.sub v

variable (p) in
include p in
theorem series_bound {G : Type} [CommGroup G] [TopologicalSpace G] [CompleteSpace V] {U : Set (Chars G C)}
    {f : Chars G C → V} (hf : Chars.Approx U f) (hU : Chars.Affinoid U) {φ : ℕ → G → C} {Φ : C → Chars G C}
    (m : ∀ x : C, ‖x‖ ≤ 1 → Φ x ∈ U) (s : ∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => x ^ n • φ n) (fn (Φ x))) :
    ∃ a : ℕ → V, (∀ x : C, ‖x‖ < 1 → HasSum (fun n => x ^ n • a n) (f (Φ x))) ∧
      ∀ M : ℝ, (∀ χ ∈ U, ‖f χ‖ ≤ M) → ∀ n, ‖a n‖ ≤ M := by
  obtain ⟨F, B, u, bd⟩ := Runge.exists_seq hf hU
  have c (L : (G → C) →L[C] V) {M : ℝ} (le : ∀ χ ∈ U, ‖L (fn χ)‖ ≤ M) (n : ℕ) : ‖L (φ n)‖ ≤ M := by
    refine Runge.cauchy p (C := C) (a := fun n => L (φ n)) (f := fun x : PadicAlgCl p => L (fn (Φ (algebraMap _ C x))))
      (fun x e => ?_) (fun x e => le _ (m _ (by simp [e]))) n
    simpa only [map_smul] using L.hasSum (s (algebraMap (PadicAlgCl p) C x) (by simp [e]))
  have ex (n : ℕ) : ∃ a, Tendsto (fun j => F j (φ n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε e => by
      refine (Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn _ (half_pos e)).imp fun N h i a j b => ?_
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self e)
      exact c (F i - F j) (fun χ hχ => by simpa [← dist_eq_norm] using (h i a j b χ hχ).le) n
  choose a ha using ex
  refine ⟨a, fun x lt => ?_, fun M hM n => le_of_forall_pos_le_add fun ε e => ?_⟩
  · have sm : Summable fun n => ‖x‖ ^ n * B := (summable_geometric_of_lt_one (norm_nonneg x) lt).mul_right B
    have le (j n : ℕ) : ‖x ^ n • F j (φ n)‖ ≤ ‖x‖ ^ n * B := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (c (F j) (bd j) n) (by positivity)
    have li (n : ℕ) := (ha n).const_smul (x ^ n)
    refine (Summable.hasSum_iff (Summable.of_norm_bounded sm fun n => le_of_tendsto' (li n).norm fun j => le j n)).2 ?_
    refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence sm li (.of_forall le)) ?_
    refine (u.tendsto_at (m x lt.le)).congr fun j => ?_
    simpa only [map_smul] using ((F j).hasSum (s x lt.le)).tsum_eq.symm
  · refine le_of_tendsto (ha n).norm ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 u ε e] with j h
    refine c (F j) (fun χ hχ => ?_) n
    have h' := (h χ hχ).le
    rw [dist_eq_norm] at h'
    linarith [norm_le_insert (f χ) (F j (fn χ)), hM χ hχ]

end Series

section Weights
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [IndComplete p C]

theorem wt_ofType {δ : Kˣ →ₜ* Cˣ} {k : Emb p K → ℤ} (h : OfType δ k) (σ : Emb p K) : wt δ σ = (k σ : C) := by
  refine (wt_congr (δ' := ⇑(∏ σ, LocalCharacterWeights.char C σ ^ k σ)) ((LocalCharacterWeights.eventually_norm p K).mono fun u hu => Units.ext ?_) σ).trans
    (wt_prod_char k σ)
  rw [h u hu]
  simp [Blk.mono, Units.val_zpow_eq_zpow_val]

end Weights

section Path
variable [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {m : Emb p K → ℤ} (γ : Path 𝒯 t C m)

def lg : 𝒯.G → C := fun g => algebraMap ℂ_[p] C (padicLogarithm (γ.κ g).1)

theorem pt_eq (x : C) : γ.pt x = γ.χ * An.expChar (x • lg γ) := rfl

theorem continuous_directionLog : Continuous (lg γ) :=
  (continuous_algebraMap ℂ_[p] C).comp (Chars.continuous_padicLog_char p γ.κ)

theorem directionLog_mul (a b : 𝒯.G) : lg γ (a * b) = lg γ a + lg γ b := by
  simp only [lg]; rw [← map_add, Chars.padicLog_char_apply_mul p]

theorem expChar_smul_directionLog_mem_ball {ε : ℝ} (e : 0 < ε) : ∀ᶠ x : C in 𝓝 0, An.expChar (x • lg γ) ∈ Chars.ball C .univ ε ∧
    ∀ g, ‖(An.expChar (x • lg γ) g : C) - 1‖ < (p : ℝ)⁻¹ ∧ padicLogarithm (An.expChar (x • lg γ) g : C) = x * lg γ g := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  exact Runge.ev_exp (continuous_directionLog γ) (directionLog_mul γ) e

theorem pt_zero : γ.pt 0 = γ.χ := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have h0 : An.expChar ((0 : C) • lg γ) = 1 := Chars.ext_val fun g => by
    rw [(Runge.exp_spec (p := p) (continuous_directionLog γ) (directionLog_mul γ) (x := 0) (by simp [hp.out.pos]) g).2.2]
    simp
  rw [pt_eq, h0, mul_one]

theorem pt_mem : ∀ᶠ x : C in 𝓝 0, γ.pt x ∈ 𝒯.hyp t C m := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨k, hk, hk0⟩ := γ.type
  let κC : Chars 𝒯.G C := Chars.map (algebraMap ℂ_[p] C) (norm_algebraMap' C) γ.κ
  have hκ : OfType (κC.comp 𝒯.S.π) k := fun u hu =>
    (congrArg (algebraMap ℂ_[p] C) (hk u hu)).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _).symm
  filter_upwards [expChar_smul_directionLog_mem_ball γ one_half_pos] with x hx σ hσ
  have hc0 : An.expChar (x • lg γ) ∈ An.hyp C 𝒯.S.π (cmType K t) 0 := fun τ hτ => by
    refine (Runge.wt_eq_of_plog_eq_sum _ _ (fun σ => x * wt (κC.comp 𝒯.S.π) σ) (fun u hu => ?_)).trans ?_
    · have hl : lg γ (𝒯.S.π u) = padicLogarithm (κC (𝒯.S.π u) : C) :=
        ((HasLog.of_compact p γ.κ (𝒯.S.π u)).padicLog_map (algebraMap ℂ_[p] C) (continuous_algebraMap _ _)).symm
      rw [(hx.2 _).2, hl, Runge.plog_char_unit_eq_sum_wt κC 𝒯.S.π hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm _ _ _)
    · simp only [wt_ofType hκ τ, hk0 τ hτ]; simp
  exact Runge.hyp_shift (m := m) (fun τ _ => wt_ofType γ.centre τ) hc0 σ hσ

theorem exists_disc_pt : ∃ t0 : C, t0 ≠ 0 ∧ ∃ U ⊆ 𝒯.hyp t C m, Chars.Affinoid U ∧ (∀ x : C, ‖x‖ ≤ 1 → γ.pt (x * t0) ∈ U) ∧
    ∃ φ : ℕ → 𝒯.G → C, ∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => x ^ n • φ n) (fn (γ.pt (x * t0))) := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨r, r0, r1, hr⟩ := Chars.exists_ball (p := p) γ.χ
  obtain ⟨j, H⟩ := Runge.exists_disc p ((pt_mem γ).and (expChar_smul_directionLog_mem_ball γ r0))
  refine ⟨(p : C) ^ j, pow_ne_zero j (Runge.p_ne p C), 𝒯.hyp t C m ∩ Chars.ball C .univ r, Set.inter_subset_left,
    (Chars.affinoid_ball (p := p) r1).mono Set.inter_subset_right,
    fun x hx => ⟨(H x hx).1, Chars.mul_mem_ball r1 hr (H x hx).2.1⟩,
    fun n => fn γ.χ * ((n.factorial : C)⁻¹ • ((p : C) ^ j • lg γ) ^ n), fun x hx => ?_⟩
  have := (Runge.hasSum_exp (p := p) (d := lg γ) (φ := fn (An.expChar ((x * (p : C) ^ j) • lg γ))) (H x hx).2.2).mul_left (fn γ.χ)
  rw [← map_mul] at this
  simpa only [pt_eq, mul_smul_comm] using this

variable {A : Type} [NormedCommRing A] [NormedAlgebra C A] [IsUltrametricDist A] {f g : Chars 𝒯.G C → A}

theorem jet_eq {a : A⟦X⟧} (h : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a.coeff n) (f (γ.pt x))) : γ.jet f = a := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have e := Classical.epsilon_spec
    (p := fun a : A⟦X⟧ => ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a.coeff n) (f (γ.pt x))) ⟨a, h⟩
  have := series_unique p (C := C) e h
  exact PowerSeries.ext fun n => congrFun this n

theorem jet_congr (h : Set.EqOn f g (𝒯.hyp t C m)) : γ.jet f = γ.jet g := by
  refine congrArg Classical.epsilon (funext fun a => propext (eventually_congr ?_))
  filter_upwards [pt_mem γ] with x hx
  rw [h hx]

theorem jet_const (a : A) : γ.jet (fun _ => a) = .C a := by
  refine jet_eq γ (.of_forall fun x => ?_)
  have := hasSum_single (f := fun n => x ^ n • (PowerSeries.C a).coeff n) 0 (fun n hn => by simp [PowerSeries.coeff_C, hn])
  simpa using this

theorem jet_char (g : 𝒯.G) (n : ℕ) :
    (γ.jet fun χ => (χ g : C)).coeff n = γ.χ g * algebraMap ℂ_[p] C (padicLogarithm (γ.κ g).1) ^ n / n.factorial := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have key : γ.jet (fun χ => (χ g : C)) = PowerSeries.mk fun n => (γ.χ g : C) * lg γ g ^ n / n.factorial := by
    refine jet_eq γ ?_
    filter_upwards [expChar_smul_directionLog_mem_ball γ one_half_pos] with x hx
    have s := Runge.hasSum_exp (p := p) (d := lg γ) (x := x) (t := 1) (φ := fn (An.expChar (x • lg γ)))
      (fun g => ⟨(hx.2 g).1, by simpa using (hx.2 g).2⟩)
    have s' := ((Pi.hasSum.1 s) g).mul_left (γ.χ g : C)
    refine (s'.congr_fun fun n => ?_).trans ?_
    · simp only [PowerSeries.coeff_mk, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, one_mul]; ring
    · simp [pt_eq]
  rw [key, PowerSeries.coeff_mk]; rfl

theorem jet_le [CompleteSpace A] : ∃ U ⊆ 𝒯.hyp t C m, Chars.Affinoid U ∧ ∃ c : ℝ, ∀ (f : Chars 𝒯.G C → A) M,
    Chars.Approx U f → (∀ χ ∈ U, ‖f χ‖ ≤ M) → ∀ n, ‖(γ.jet f).coeff n‖ ≤ M * c ^ n := by
  letI : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨t0, ne, U, sub, aff, hm, φ, hs⟩ := exists_disc_pt γ
  refine ⟨U, sub, aff, ‖t0‖⁻¹, fun f M hf hM n => ?_⟩
  obtain ⟨a, ha, hb⟩ := series_bound p hf aff hm hs
  have key : γ.jet f = PowerSeries.mk fun n => (t0⁻¹) ^ n • a n := by
    refine jet_eq γ ?_
    have : ∀ᶠ x : C in 𝓝 0, ‖x / t0‖ < 1 :=
      ((continuous_id.div_const t0).norm.tendsto 0).eventually_lt_const (by simp)
    filter_upwards [this] with x hx
    have h := ha _ hx
    rw [div_mul_cancel₀ x ne] at h
    simpa [smul_smul, mul_pow, div_eq_mul_inv] using h
  rw [key, PowerSeries.coeff_mk, norm_smul, norm_pow, norm_inv, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hb M hM n) (by positivity)

end Path
end ArtinAllFieldsProofs.CurveJets
