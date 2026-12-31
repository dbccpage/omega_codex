import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open ArtinSoluble.L.Pow
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {ι K M A B C : Type}
  [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [NormedField M] [NormedAlgebra ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormedCommRing B] [NormedAlgebra (PadicAlgCl p) B]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

namespace LocalCharacterWeights
theorem continuous_emb (σ : Emb p K) : Continuous σ := by exact σ.toLinearMap.continuous_of_finiteDimensional
variable (A) in
def char (σ : Emb p K) : Kˣ →ₜ* Aˣ :=
  ⟨Units.map ((algebraMap (PadicAlgCl p) A).comp σ.toRingHom).toMonoidHom,
    Continuous.units_map _ ((continuous_algebraMap (PadicAlgCl p) A).comp (continuous_emb σ))⟩
@[simp] theorem coe_char (σ : Emb p K) (u : Kˣ) : (char A σ u : A) = algebraMap _ A (σ u) := rfl
variable (p A) in
theorem tower [NormedAlgebra ℚ_[p] A] : IsScalarTower ℚ_[p] (PadicAlgCl p) A :=
  .of_algebraMap_eq fun x => (Padic.denseRange_ratCast p).induction_on x (isClosed_eq (continuous_algebraMap _ _)
    ((continuous_algebraMap (PadicAlgCl p) A).comp (continuous_algebraMap _ _))) <|
      DFunLike.congr_fun (RingHom.ext_rat ((algebraMap ℚ_[p] A).comp (Rat.castHom _))
        (((algebraMap (PadicAlgCl p) A).comp (algebraMap ℚ_[p] _)).comp (Rat.castHom _)))
variable (p K) in
include p in
theorem ultra : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
variable (p K) in
include p in
theorem eventually_norm : ∀ᶠ u : Kˣ in 𝓝 1, ‖(u : K)‖ = 1 :=
  have := ultra p K
  ((Units.continuous_val.tendsto (1 : Kˣ)).eventually (eventually_norm_sub_lt _ one_pos)).mono fun _ => norm_of_sub_one
variable (p) in
include p in
theorem eventually_exists_padicLog_eq {s : Set Kˣ} (hs : s ∈ 𝓝 1) : ∀ᶠ x in 𝓝 0, ∃ u ∈ s, padicLogarithm (u : K) = x := by
  have := ultra p K
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at hs
  obtain ⟨ε, hε, h⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 hs
  filter_upwards [tendsto_norm_zero.eventually_lt_const hε, tendsto_norm_zero.eventually_lt_const (inv_p_pos p)] with x a b
  obtain ⟨u, k, e⟩ := HasLog.exists_padicLog_eq_of_norm_lt b
  exact ⟨.mk0 u (by rintro rfl; simpa [← k] using b.trans (inv_p_lt p)), h (by simpa [dist_eq_norm, k]), e⟩
variable (p) in
theorem tendsto_pow_mul (x : K) : Tendsto (fun n : ℕ => (p : K) ^ n * x) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_p p K).trans_lt (inv_p_lt p))).mul_const x
variable (p) in
include p in
theorem exists_padicLog_eq_nat_mul {s : Set Kˣ} (hs : s ∈ 𝓝 1) (x : K) : ∃ n : ℕ, n ≠ 0 ∧ ∃ u ∈ s, padicLogarithm (u : K) = n * x :=
  ((tendsto_pow_mul p x).eventually (eventually_exists_padicLog_eq p hs)).exists.elim fun n h => ⟨p ^ n, pow_ne_zero n hp.out.ne_zero, by simpa⟩
variable (p K) in
theorem span_emb : Submodule.span (PadicAlgCl p) (.range fun (x : K) (σ : Emb p K) => σ x) = ⊤ :=
  span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom K (PadicAlgCl p)).comp
    (fun σ : Emb p K => (σ : K →* PadicAlgCl p)) AlgHom.coe_monoidHom_injective)
theorem exists_form {s : Set Kˣ} (hs : s ∈ 𝓝 1) (v : Emb p K → PadicAlgCl p) : ∃ c : Kˣ →₀ PadicAlgCl p,
    (∀ u ∈ c.support, u ∈ s) ∧ ∀ σ : Emb p K, (c.sum fun u a => a * σ (padicLogarithm (u : K))) = v σ := by
  have : v ∈ Submodule.span (PadicAlgCl p) ((fun (u : Kˣ) (σ : Emb p K) => σ (padicLogarithm (u : K))) '' s) := by
    refine Submodule.span_le.2 ?_ ((span_emb p K).ge trivial)
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn, u, hu, e⟩ := exists_padicLog_eq_nat_mul p hs x
    exact (Submodule.smul_mem_iff _ (show (n : PadicAlgCl p) ≠ 0 by simpa)).1 (Submodule.subset_span ⟨u, hu, by ext; simp [e]⟩)
  obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 this
  exact ⟨c, hc, by simp [Finsupp.linearCombination_apply, Finsupp.sum]⟩
theorem hasLog_emb_and_emb_padicLog (σ : Emb p K) {x : K} (h : ‖x‖ = 1) : HasLog p (σ x) ∧ σ (padicLogarithm x) = padicLogarithm (σ x) :=
  have := ultra p K
  ⟨(HasLog.of_norm p h).map σ (continuous_emb σ), ((HasLog.of_norm p h).padicLog_map σ (continuous_emb σ)).symm⟩
theorem norm_emb (σ : Emb p K) (x : K) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x, NormedAlgebra.norm_eq_spectralNorm ℚ_[p] (σ x), spectralNorm,
    minpoly.algHom_eq σ σ.injective]; rfl
open Classical in
theorem emb_norm (i : K →ₐ[ℚ_[p]] M) (σ : Emb p K) (x : M) :
    σ (@Algebra.norm K M _ _ i.toAlgebra x) = ∏ τ : Emb p M with τ.comp i = σ, τ x := by
  algebraize [i.toRingHom, σ.toRingHom]
  have := FiniteDimensional.right ℚ_[p] K M
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  refine (Algebra.norm_eq_prod_embeddings K (PadicAlgCl p) x).trans (Finset.prod_bij (fun τ _ => τ.restrictScalars ℚ_[p])
    (fun τ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, AlgHom.ext τ.commutes⟩) (fun _ _ _ _ h => AlgHom.restrictScalars_injective _ h)
    (fun τ h => ⟨⟨τ.toRingHom, AlgHom.congr_fun (Finset.mem_filter.1 h).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl)
theorem emb_padicLog_eq_sum_of_eq_prod {σ : Emb p K} {s : Finset (Emb p M)} {y : K} {x : M} (h : ‖x‖ = 1) (e : σ y = ∏ τ ∈ s, τ x) :
    σ (padicLogarithm y) = ∑ τ ∈ s, τ (padicLogarithm x) := by
  rw [(hasLog_emb_and_emb_padicLog σ (by rw [← norm_emb σ, e]; simp [norm_emb, h])).2, e, HasLog.padicLog_prod₂ fun τ _ => (hasLog_emb_and_emb_padicLog τ h).1]
  simp only [(hasLog_emb_and_emb_padicLog _ h).2]
theorem padicLog_algebraNorm_eq_sum {x : K} (h : ‖x‖ = 1) : algebraMap ℚ_[p] _ (padicLogarithm (Algebra.norm ℚ_[p] x)) = ∑ σ : Emb p K, σ (padicLogarithm x) :=
  emb_padicLog_eq_sum_of_eq_prod (σ := Algebra.ofId ℚ_[p] (PadicAlgCl p)) h (Algebra.norm_eq_prod_embeddings ℚ_[p] (PadicAlgCl p) x)
end LocalCharacterWeights

theorem HasWeights.wt_eq {δ : Kˣ → Aˣ} {w : Emb p K → A} (h : HasWeights δ w) : wt δ = w := by
  classical
  have k : HasWeights (p := p) δ (wt δ) := Classical.epsilon_spec ⟨w, h⟩
  have : Fintype.linearCombination (PadicAlgCl p) (wt δ) = Fintype.linearCombination _ w := LinearMap.ext_on_range (LocalCharacterWeights.span_emb p K) fun x => by
    obtain ⟨u, hu⟩ := ((((LocalCharacterWeights.tendsto_pow_mul p x).const_add 1).eventually_ne (b₂ := 0) (by simp)).mono fun _ => Ne.isUnit).choice
    exact tendsto_nhds_unique (k x u hu) (h x u hu)
  ext σ; simpa using LinearMap.congr_fun this (Pi.single σ 1)
theorem LocalCharacterWeights.tendsto_one {x : K} {u : ℕ → Kˣ} (h : ∀ᶠ n in atTop, (u n : K) = 1 + (p : K) ^ n * x) : Tendsto u atTop (𝓝 1) :=
  Units.isEmbedding_val₀.tendsto_nhds_iff.2 ((tendsto_congr' h).2 (by simpa using (LocalCharacterWeights.tendsto_pow_mul p x).const_add 1))
theorem wt_congr {δ δ' : Kˣ → Aˣ} (h : ∀ᶠ u in 𝓝 1, δ u = δ' u) (σ : Emb p K) : wt δ σ = wt δ' σ := by
  have : HasWeights (p := p) δ = HasWeights δ' := funext fun w => propext <| forall₃_congr fun x u hu =>
    tendsto_congr' (((LocalCharacterWeights.tendsto_one hu).eventually h).mono fun n e => by simp only [e])
  rw [wt, this, wt]
theorem wt_of_smooth {δ : Kˣ → Aˣ} (h : ∀ᶠ u in 𝓝 1, δ u = 1) (σ : Emb p K) : wt δ σ = 0 :=
  (wt_congr h σ).trans (congrFun (HasWeights.wt_eq (w := 0) fun _ _ _ => by simp) σ)
theorem wt_of_unramified {δ : Kˣ → Aˣ} (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → δ u = 1) (σ : Emb p K) : wt δ σ = 0 :=
  wt_of_smooth ((LocalCharacterWeights.eventually_norm p K).mono h) σ
@[simp] theorem wt_one (σ : Emb p K) : wt ⇑(1 : Kˣ →ₜ* Aˣ) σ = 0 := wt_of_smooth (.of_forall fun _ => rfl) σ
@[simp] theorem wt_θ_comp {G : Type} [CommGroup G] [TopologicalSpace G] (E : Edge p G) (z : Roots p C) (n : ℕ) (φ : Kˣ →ₜ* G)
    (σ : Emb p K) : wt ⇑((E.θ z n).comp φ) σ = 0 :=
  wt_of_smooth (((continuous_ofAdd.comp ((continuous_toAdd.comp (map_continuous (E.ℓ.comp φ))).div_const ((p : ℚ_[p]) ^ n))).tendsto' 1 1
    (by simp)).eventually z.eventually_eq_one) σ
@[simp] theorem wt_θ (E : Edge p Kˣ) (z : Roots p C) (n : ℕ) (σ : Emb p K) : wt ⇑(E.θ z n) σ = 0 := by exact wt_θ_comp E z n (.id _) σ

variable [IsUltrametricDist A] [NormedAlgebra ℚ_[p] A] [IndComplete p A] [IsUltrametricDist B] [NormedAlgebra ℚ_[p] B] [IndComplete p B]
  [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C] [IndComplete p C]
section
variable (δ δ' : Kˣ →ₜ* Aˣ)
namespace LocalCharacterWeights
variable (p) in
theorem hasLog {u : Kˣ} (h : ‖(u : K)‖ = 1) : HasLog p (δ u : A) := (Recurrent.of_norm p h).hasLog p δ
theorem tendsto_val : Tendsto (fun u => (δ u : A)) (𝓝 1) (𝓝 1) := (Units.continuous_val.comp (map_continuous δ)).tendsto' 1 1 (by simp)
omit [NormedAlgebra (PadicAlgCl p) A] in
theorem tendsto_iff {l : Filter ι} {z : ι → A} (h : Tendsto z l (𝓝 1)) (c : ι → ℚ_[p]) {a : A} :
    Tendsto (fun i => c i • algebraLog (z i)) l (𝓝 a) ↔ Tendsto (fun i => c i • (z i - 1)) l (𝓝 a) := by
  refine Asymptotics.IsEquivalent.tendsto_nhds_iff (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  filter_upwards [h.eventually_le_const (inv_p_pos p), (h.const_mul (p : ℝ)).eventually_le_const (u := ε) (by simpa)] with i a b
  grw [Pi.sub_apply, ← smul_sub, norm_smul, norm_smul, HasLog.norm_algebraLog_sub_le a, ← b]
  exact le_of_eq (by ring)
theorem hasWeights {w : Emb p K → A} (h : ∀ᶠ u : Kˣ in 𝓝 1, algebraLog (δ u : A) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • w σ) : HasWeights δ w := by
  intro x u hu
  have := ultra p K
  have := tower p A
  have t := tendsto_one hu
  have a := (tendsto_iff (z := fun n => (u n : K)) ((Units.continuous_val.tendsto 1).comp t) (fun n => ((p : ℚ_[p]) ^ n)⁻¹) (a := x)).2
    (tendsto_const_nhds.congr' (hu.mono fun n e => by
      simp [e, Algebra.smul_def, norm_pos_iff.1 ((inv_p_pos p).trans_eq (norm_p p K).symm)]))
  refine ((tendsto_iff ((tendsto_val δ).comp t) fun n => ((p : ℚ_[p]) ^ n)⁻¹).1 ((tendsto_finsetSum _ fun σ _ =>
    (((continuous_emb σ).tendsto x).comp a).smul_const (w σ)).congr' ((t.eventually h).mono fun n e => ?_))).congr fun n => ?_
  · simp [e, Finset.smul_sum]
  · rw [← algebraMap_smul (PadicAlgCl p)]; simp
variable (p) in
theorem exists_linear : ∃ L : K →ₗ[ℚ_[p]] A, ∀ u : Kˣ, ‖(u : K)‖ = 1 → algebraLog (δ u : A) = L (padicLogarithm (u : K)) := by
  have := ultra p K
  have mul {u v : Kˣ} (hu : ‖(u : K)‖ = 1) (hv : ‖(v : K)‖ = 1) : algebraLog (δ (u * v) : A) = algebraLog (δ u : A) + algebraLog (δ v : A) := by
    rw [map_mul]; exact (hasLog p δ hu).algebraLog_mul (hasLog p δ hv)
  have key {u v : Kˣ} (hu : ‖(u : K)‖ = 1) (hv : ‖(v : K)‖ = 1) (e : padicLogarithm (u : K) = padicLogarithm (v : K)) : algebraLog (δ u : A) = algebraLog (δ v : A) := by
    have h : ‖((u / v : Kˣ) : K)‖ = 1 := by simp [hu, hv]
    have := (HasLog.of_norm p h).padicLog_eq_zero_iff.1 (by simp [(HasLog.of_norm p hu).padicLog_div (.of_norm p hv), e])
    rw [← div_mul_cancel u v, mul h hv, algebraLog_eq_zero_of_isOfFinOrder (Units.isOfFinOrder_val.2
      (show IsOfFinOrder (δ (u / v)) from δ.toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.1 this))), zero_add]
  choose n hn u hu e using exists_padicLog_eq_nat_mul p (eventually_norm p K)
  replace hu (x) : ‖(u x : K)‖ = 1 := hu x
  have n0 (x) : (n x : ℚ_[p]) ≠ 0 := mod_cast hn x
  obtain ⟨L, hL⟩ : ∃ L : K → A, ∀ (x : K) (m : ℕ) (v : Kˣ), ‖(v : K)‖ = 1 → padicLogarithm (v : K) = m * x → algebraLog (δ v : A) = (m : ℚ_[p]) • L x := by
    refine ⟨fun x => (n x : ℚ_[p])⁻¹ • algebraLog (δ (u x) : A), fun x m v hv k => ?_⟩
    rw [smul_comm, eq_inv_smul_iff₀ (n0 x)]
    simpa [(hasLog p δ hv).algebraLog_pow, (hasLog p δ (hu x)).algebraLog_pow, Algebra.smul_def] using key (u := v ^ n x) (v := u x ^ m)
      (by simp [hv]) (by simp [hu]) (by simp only [Units.val_pow_eq_pow_val, (HasLog.of_norm p hv).padicLog_pow, (HasLog.of_norm p (hu x)).padicLog_pow, k, e]; ring)
  have hl (x) := HasLog.of_norm p (hu x)
  let F : K →+ A := .mk' L fun x y => by
    have := mul (u := u x ^ n y) (v := u y ^ n x) (by simp [hu]) (by simp [hu])
    rw [hL (x + y) (n x * n y) _ (by simp [hu]), hL x (n x * n y) _ (by simp [hu]), hL y (n x * n y) _ (by simp [hu]), ← smul_add] at this
    · exact smul_right_injective A (by simp [hn]) this
    all_goals push_cast; simp only [((hl _).pow _).padicLog_mul ((hl _).pow _), (hl _).padicLog_pow, e]; ring
  have hF (v : Kˣ) (hv : ‖(v : K)‖ = 1) : algebraLog (δ v : A) = F (padicLogarithm (v : K)) := by simpa [F] using hL (padicLogarithm (v : K)) 1 v hv (by simp)
  have hc : Continuous F := continuous_of_continuousAt_zero F fun s hs => by
    have := Tendsto.comp (HasLog.one (p := p)).continuousAt_algebraLog (tendsto_val δ) (show s ∈ _ by simpa using hs)
    refine (eventually_exists_padicLog_eq p (inter_mem (mem_map.1 this) (eventually_norm p K))).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    change F _ ∈ s
    rw [← hF v hv.2]; exact hv.1
  exact ⟨⟨F.toAddHom, fun a x => show F (a • x) = a • F x from (Padic.denseRange_ratCast p).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun q => map_ratCast_smul F ℚ_[p] ℚ_[p] q x⟩, hF⟩
theorem exists_sum (L : K →ₗ[ℚ_[p]] A) : ∃ w : Emb p K → A, ∀ x, L x = ∑ σ : Emb p K, σ x • w σ := by
  have := tower p A
  let b := Module.finBasis ℚ_[p] K
  refine ⟨fun σ => ∑ i, σ (b i) • L (b.traceDual i), fun x => ?_⟩
  conv_lhs => rw [← b.traceDual.sum_repr x]
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← trace_eq_sum_embeddings, algebraMap_smul]; simp
end LocalCharacterWeights
theorem wt_eq_of_eventually_alog_eq {w : Emb p K → A} (h : ∀ᶠ u : Kˣ in 𝓝 1, algebraLog (δ u : A) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • w σ) : wt δ = w :=
  (LocalCharacterWeights.hasWeights δ h).wt_eq
theorem wt_eq_of_units (w : Emb p K → A) (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → algebraLog (δ u : A) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • w σ)
    {σ : Emb p K} : wt δ σ = w σ := congrFun (wt_eq_of_eventually_alog_eq δ ((LocalCharacterWeights.eventually_norm p K).mono h)) σ
variable (p) in
theorem alog_eq_sum_padicLog_smul_wt {u : Kˣ} (h : ‖(u : K)‖ = 1) : algebraLog (δ u : A) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • wt δ σ := by
  obtain ⟨L, hL⟩ := LocalCharacterWeights.exists_linear p δ
  obtain ⟨w, hw⟩ := LocalCharacterWeights.exists_sum L
  simp only [hw] at hL
  simp only [wt_eq_of_units δ w hL, hL u h]
variable (p) in
theorem hasWeights_wt : HasWeights (p := p) δ (wt δ) := LocalCharacterWeights.hasWeights δ ((LocalCharacterWeights.eventually_norm p K).mono fun _ => alog_eq_sum_padicLog_smul_wt p δ)
theorem wt_mul (σ : Emb p K) : wt ⇑(δ * δ') σ = wt δ σ + wt δ' σ :=
  wt_eq_of_units _ (wt δ + wt δ') fun u h => by
    simp [(LocalCharacterWeights.hasLog p δ h).algebraLog_mul (LocalCharacterWeights.hasLog p δ' h), alog_eq_sum_padicLog_smul_wt p _ h, Finset.sum_add_distrib]
variable (A) in
def LocalCharacterWeights.hom (σ : Emb p K) : Additive (Kˣ →ₜ* Aˣ) →+ A := .mk' (fun δ => wt ⇑δ.toMul σ) fun _ _ => by rw [toMul_add, wt_mul]
theorem wt_zpow (n : ℤ) (σ : Emb p K) : wt ⇑(δ ^ n) σ = n * wt δ σ := by
  have e (δ : Kˣ →ₜ* Aˣ) : wt δ σ = LocalCharacterWeights.hom A σ (.ofMul δ) := by rw [LocalCharacterWeights.hom, AddMonoidHom.mk'_apply, toMul_ofMul]
  rw [e, e, ofMul_zpow, map_zsmul, zsmul_eq_mul]
theorem wt_pow (n : ℕ) (σ : Emb p K) : wt ⇑(δ ^ n) σ = n * wt δ σ := by simpa using wt_zpow δ n σ
theorem wt_inv (σ : Emb p K) : wt ⇑δ⁻¹ σ = -wt δ σ := by simpa using wt_zpow δ (-1) σ
theorem wt_div (σ : Emb p K) : wt ⇑(δ / δ') σ = wt δ σ - wt δ' σ := by rw [div_eq_mul_inv, wt_mul, wt_inv, sub_eq_add_neg]
theorem wt_prod (s : Finset ι) (δ : ι → Kˣ →ₜ* Aˣ) (σ : Emb p K) : wt ⇑(∏ i ∈ s, δ i) σ = ∑ i ∈ s, wt (δ i) σ := by
  induction s using Finset.cons_induction <;> simp only [Finset.prod_empty, Finset.sum_empty, Finset.prod_cons, Finset.sum_cons, wt_one, wt_mul, *]
theorem wt_of_finOrder (h : IsOfFinOrder δ) (σ : Emb p K) : wt δ σ = 0 :=
  wt_eq_of_units δ 0 fun u _ => by
    simpa using algebraLog_eq_zero_of_isOfFinOrder (x := (δ u : A)) (MonoidHom.isOfFinOrder (⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩ : (Kˣ →ₜ* Aˣ) →* A) h)
theorem eventually_eq_of_wt (h : ∀ σ : Emb p K, wt δ σ = wt δ' σ) : ∀ᶠ u in 𝓝 1, δ u = δ' u := by
  have (δ : Kˣ →ₜ* Aˣ) := (LocalCharacterWeights.tendsto_val δ).eventually (eventually_norm_sub_lt _ (inv_p_pos p))
  filter_upwards [this δ, this δ', LocalCharacterWeights.eventually_norm p K] with u a b c
  exact Units.ext (HasLog.eq_of_algebraLog_eq a b (by simp only [alog_eq_sum_padicLog_smul_wt p _ c, h]))
theorem wt_eq_zero_iff : (∀ σ : Emb p K, wt δ σ = 0) ↔ ∀ᶠ u in 𝓝 1, δ u = 1 :=
  ⟨fun h => eventually_eq_of_wt δ 1 fun σ => (h σ).trans (wt_one σ).symm, wt_of_smooth⟩
theorem wt_char (σ τ : Emb p K) [Decidable (τ = σ)] : wt (LocalCharacterWeights.char A σ) τ = if τ = σ then 1 else 0 := by
  classical
  refine (wt_eq_of_units _ (Pi.single σ 1) fun u h => ?_).trans (by simp [Pi.single_apply])
  rw [LocalCharacterWeights.coe_char, (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ h).1.algebraLog_map _ (continuous_algebraMap _ A)]
  simp [Pi.single_apply, Algebra.smul_def, (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ h).2]
theorem wt_prod_char (k : Emb p K → ℤ) (τ : Emb p K) : wt ⇑(∏ σ, LocalCharacterWeights.char A σ ^ k σ) τ = k τ := by
  classical simp [wt_prod, wt_zpow, wt_char]
theorem LocalCharacterWeights.coe_prod_char (k : Emb p K → ℤ) (u : Kˣ) : ((∏ σ, LocalCharacterWeights.char A σ ^ k σ) u : A) = algebraMap _ A (∏ σ : Emb p K, σ u ^ k σ) := by
  let f : (Kˣ →ₜ* Aˣ) →* Aˣ := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
  change (f _ : A) = _
  rw [map_prod, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [map_zpow, show f (LocalCharacterWeights.char A σ) = LocalCharacterWeights.char A σ u from rfl, ← map_zpow, LocalCharacterWeights.coe_char]; simp
theorem wt_eq_int_iff (k : Emb p K → ℤ) :
    (∀ σ, wt δ σ = k σ) ↔ ∀ᶠ u : Kˣ in 𝓝 1, (δ u : A) = algebraMap _ A (∏ σ : Emb p K, σ u ^ k σ) := by
  simp only [← LocalCharacterWeights.coe_prod_char, ← wt_prod_char, Units.val_inj]
  exact ⟨eventually_eq_of_wt _ _, wt_congr⟩
theorem wt_of_norm_zpow {k : ℤ} (h : ∀ᶠ u : Kˣ in 𝓝 1, (δ u : A) = algebraMap ℚ_[p] A (Algebra.norm ℚ_[p] (u : K) ^ k))
    (σ : Emb p K) : wt δ σ = k :=
  have := LocalCharacterWeights.tower p A
  (wt_eq_int_iff δ fun _ => k).2 (h.mono fun u e => by
    rw [e, Finset.prod_zpow, ← Algebra.norm_eq_prod_embeddings, ← map_zpow₀ (algebraMap ℚ_[p] _), ← IsScalarTower.algebraMap_apply]) σ
theorem wt_of_log_norm {a : A} (h : ∀ᶠ u : Kˣ in 𝓝 1, algebraLog (δ u : A) = padicLogarithm (Algebra.norm ℚ_[p] (u : K)) • a) (σ : Emb p K) :
    wt δ σ = a :=
  have := LocalCharacterWeights.tower p A
  congrFun (wt_eq_of_eventually_alog_eq δ (w := fun _ => a) ((h.and (LocalCharacterWeights.eventually_norm p K)).mono fun u h => by
    rw [h.1, ← Finset.sum_smul, ← LocalCharacterWeights.padicLog_algebraNorm_eq_sum h.2, algebraMap_smul])) σ
theorem HasWeights.map {δ : Kˣ → Aˣ} {w : Emb p K → A} (hw : HasWeights δ w) (f : A →+* B) (hf : Continuous f)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (ha : ∀ a : PadicAlgCl p, f (algebraMap _ A a) = algebraMap _ B (g a))
    {η : Kˣ → Bˣ} (h : ∀ u, (η u : B) = f (δ u)) : HasWeights η fun σ : Emb p K => f (w (g.symm.toAlgHom.comp σ)) := fun x u hu => by
  have e (a : PadicAlgCl p) (y) : f (a • y) = g a • f y := by simp only [Algebra.smul_def, map_mul, ha]
  convert (hf.tendsto _).comp (hw x u hu) using 2
  · simp [e, h]
  · rw [map_sum]
    exact Fintype.sum_bijective g.symm.toAlgHom.comp (AlgEquiv.arrowCongr .refl g.symm).bijective _ _ (by simp [e])
theorem wt_map (f : A →+* B) (hf : Continuous f) (ha : ∀ a : PadicAlgCl p, f (algebraMap _ A a) = algebraMap _ B a)
    {η : Kˣ → Bˣ} (h : ∀ u, (η u : B) = f (δ u)) (σ : Emb p K) : wt η σ = f (wt δ σ) :=
  congrFun ((hasWeights_wt p δ).map f hf .refl ha h).wt_eq σ
theorem wt_map_gal (f : A →+* B) (hf : Continuous f) (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (ha : ∀ a : PadicAlgCl p, f (algebraMap _ A a) = algebraMap _ B (g a)) {η : Kˣ → Bˣ} (h : ∀ u, (η u : B) = f (δ u))
    (σ : Emb p K) : wt η (g.toAlgHom.comp σ) = f (wt δ σ) := by
  simp [((hasWeights_wt p δ).map f hf g ha h).wt_eq, ← AlgHom.comp_assoc]
open Classical in
theorem wt_incl (i : M →ₐ[ℚ_[p]] K) (η : Mˣ →ₜ* Aˣ) (h : ∀ u, η u = δ (Units.map i.toMonoidHom u)) (τ : Emb p M) :
    wt η τ = ∑ σ : Emb p K with σ.comp i = τ, wt δ σ := by
  refine wt_eq_of_units η (fun τ => ∑ σ : Emb p K with σ.comp i = τ, wt δ σ) fun u hu => ?_
  have σ : Emb p K := IsAlgClosed.lift
  have hv : ‖(Units.map i.toMonoidHom u : K)‖ = 1 := (LocalCharacterWeights.norm_emb σ _).symm.trans ((LocalCharacterWeights.norm_emb (σ.comp i) _).trans hu)
  rw [h, alog_eq_sum_padicLog_smul_wt p δ hv, ← Finset.sum_fiberwise _ fun σ : Emb p K => σ.comp i]
  simp only [Finset.smul_sum, (LocalCharacterWeights.hasLog_emb_and_emb_padicLog _ hv).2, (LocalCharacterWeights.hasLog_emb_and_emb_padicLog _ hu).2]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ k => by rw [← (Finset.mem_filter.1 k).2]; rfl
theorem wt_equiv (i : M ≃ₐ[ℚ_[p]] K) (η : Mˣ →ₜ* Aˣ) (h : ∀ u, η u = δ (Units.map i.toAlgHom.toMonoidHom u)) (σ : Emb p K) :
    wt η (σ.comp i.toAlgHom) = wt δ σ := by
  classical simp [wt_incl δ i.toAlgHom η h, AlgHom.cancel_right (f := i.toAlgHom) i.surjective, Finset.sum_filter]
theorem wt_norm (i : K →ₐ[ℚ_[p]] M) (η : Mˣ →ₜ* Aˣ) (h : ∀ u, η u = δ (Units.map (@Algebra.norm K M _ _ i.toAlgebra) u))
    (τ : Emb p M) : wt η τ = wt δ (τ.comp i) := by
  classical
  refine wt_eq_of_units η (fun τ => wt δ (τ.comp i)) fun u hu => ?_
  rw [h, alog_eq_sum_padicLog_smul_wt p δ (by rw [← LocalCharacterWeights.norm_emb (τ.comp i), Units.coe_map, LocalCharacterWeights.emb_norm]; simp [LocalCharacterWeights.norm_emb, hu]),
    ← Finset.sum_fiberwise _ fun τ : Emb p M => τ.comp i]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.coe_map, LocalCharacterWeights.emb_padicLog_eq_sum_of_eq_prod hu (LocalCharacterWeights.emb_norm i σ _), Finset.sum_smul]
  exact Finset.sum_congr rfl fun τ k => by rw [(Finset.mem_filter.1 k).2]
theorem LocalCharacterWeights.finsupp_sum_smul_alog_eq {c : Kˣ →₀ PadicAlgCl p} (h : ∀ u ∈ c.support, ‖(u : K)‖ = 1) :
    (c.sum fun u a => a • algebraLog (δ u : A)) = ∑ σ : Emb p K, (c.sum fun u a => a * σ (padicLogarithm (u : K))) • wt δ σ := by
  simp only [Finsupp.sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u k => by rw [alog_eq_sum_padicLog_smul_wt p δ (h u k), Finset.smul_sum]
end

variable (C) in
theorem exists_logForm_wt {s : Set Kˣ} (hs : s ∈ 𝓝 1) (σ : Emb p K) :
    ∃ c : Kˣ →₀ C, (∀ u ∈ c.support, u ∈ s ∧ ‖(u : K)‖ = 1) ∧ ∀ χ : Chars Kˣ C, wt χ σ = Chars.logForm c χ := by
  classical
  obtain ⟨c, hc, e⟩ := LocalCharacterWeights.exists_form (inter_mem hs (LocalCharacterWeights.eventually_norm p K)) (Pi.single σ 1)
  refine ⟨c.mapRange (algebraMap _ C) (map_zero _), fun u h => hc u (Finsupp.support_mapRange h), fun χ => ?_⟩
  rw [Chars.logForm, Finsupp.sum_mapRange_index (by simp)]
  simpa [e, Pi.single_apply, Algebra.smul_def] using (LocalCharacterWeights.finsupp_sum_smul_alog_eq χ fun u h => (hc u h).2).symm
theorem hol_wt (σ : Emb p K) : Chars.Hol fun χ : Chars Kˣ C => wt χ σ := by
  obtain ⟨c, hc, e⟩ := exists_logForm_wt C univ_mem σ
  simpa only [e] using Chars.hol_logForm' p fun u h => .of_norm p (hc u h).2
theorem Basic.hol_P (W : Basic) : Chars.Hol fun χ : Chars Kˣ C => W.P p χ :=
  .prod _ fun σ _ => .prod _ fun _ _ => .prod _ fun _ _ => (hol_wt σ).add (.const _)
variable (p K C) in
theorem linearIndependent_wt : LinearIndependent C fun (σ : Emb p K) (χ : Chars Kˣ C) => wt χ σ :=
  Fintype.linearIndependent_iff.2 fun g h σ => by classical simpa [wt_char] using congrFun h (LocalCharacterWeights.char C σ)
theorem exists_wt_eq [IsAlgClosed C] (w : Emb p K → C) : ∃ χ : Chars Kˣ C, wt χ = w := by
  have := LocalCharacterWeights.ultra p K
  let l (x : K) : C := ∑ σ : Emb p K, σ x • w σ
  have hl : Continuous l := continuous_finsetSum _ fun σ _ => (LocalCharacterWeights.continuous_emb σ).smul continuous_const
  obtain ⟨r, h0, hr⟩ := Metric.eventually_nhds_iff.1 ((hl.tendsto 0).norm.eventually_lt_const (u := (p : ℝ)⁻¹) (by simp [l, hp.out.pos]))
  obtain ⟨s, s0, hs⟩ := exists_between (lt_min h0 (inv_p_pos p))
  rw [lt_min_iff] at hs
  let U := nearOne K s0.le (hs.2.trans (inv_p_lt p))
  have hU : ∀ᶠ u in 𝓝 1, u ∈ U := ((Units.continuous_val.tendsto (1 : Kˣ)).eventually (eventually_norm_sub_lt _ s0)).mono fun _ => le_of_lt
  have lt (u : U) : ‖(u.1 : K) - 1‖ < (p : ℝ)⁻¹ := lt_of_le_of_lt u.2 hs.2
  have lg (u : U) := HasLog.of_lt p ((lt u).trans (inv_p_lt p))
  obtain ⟨ψ, hψ⟩ := Chars.exists_char_padicLog_eq_of_norm_lt p (l := fun u : U => l (padicLogarithm (u.1 : K)))
    (hl.comp (continuous_iff_continuousAt.2 fun u => Tendsto.comp (g := padicLogarithm) (lg u).continuousAt_padicLog
      ((Units.continuous_val.comp continuous_subtype_val).tendsto u)))
    (fun u v => by simp [l, (lg u).padicLog_mul (lg v), add_smul, Finset.sum_add_distrib])
    fun u => hr (by rw [dist_zero_right, HasLog.norm_padicLog_eq₂ (lt u)]; exact lt_of_le_of_lt u.2 hs.1)
  obtain ⟨χ, rfl⟩ := Chars.exists_extend_of_isOpenMap (φ := ⟨U.subtype, continuous_subtype_val⟩)
    (U.isOpen_of_mem_nhds hU).isOpenMap_subtype_val ψ fun u h => by rw [show u = 1 from Subtype.ext h, map_one]
  exact ⟨χ, wt_eq_of_eventually_alog_eq χ (hU.mono fun u h => by rw [algebraLog_eq_padicLog]; exact (hψ ⟨u, h⟩).2)⟩

example (K : PField p) [FiniteDimensional ℚ_[p] K] (χ : Chars Kˣ ℂ_[p]) (ψ : Chars Kˣ (PadicAlgCl p)) (σ : Emb p K) :
    wt ⇑χ⁻¹ σ = -wt χ σ ∧ wt ⇑ψ⁻¹ σ = -wt ψ σ := by rw [wt_inv, wt_inv]; simp
end ArtinSoluble.L
