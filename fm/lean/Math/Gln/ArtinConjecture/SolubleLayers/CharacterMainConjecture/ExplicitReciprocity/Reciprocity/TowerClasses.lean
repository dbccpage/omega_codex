import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Chart
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.ExtensionToAllCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.ExponentialDeterminant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
noncomputable section
open PadicHodge Function Matrix Filter Topology
namespace ArtinSoluble.C.Rec.Ops
variable {k σ : Type} [Field k] [CharZero k] [Fintype σ] [DecidableEq σ] {m n : ℕ}

theorem alt_det (f : (σ → k) [⋀^Fin m]→ₗ[k] k) (E : Fin m → σ → k)
    (h : ∀ I, Injective I → (f fun i => Pi.single (I i) 1) = (Matrix.of fun i l => E l (I i)).det) (c) :
    f c = (Matrix.of fun i l => c i ⬝ᵥ E l).det :=
  alt_eq f ((minor k id).compLinearMap (Matrix.of fun s l => E l s).vecMulLinear) (fun I hI => by simp [h I hI, minor_apply]) c

theorem alt_comb (f : (Fin n → k) [⋀^Fin m]→ₗ[k] k) (u : σ → Fin n → k) (v : σ → Fin m → k) (d : k)
    (h : ∀ I : Fin m → σ, (f fun i => u (I i)) = d * (Matrix.of fun i => v (I i)).det) (c : Fin m → σ → k) :
    (f fun i l => ∑ s, c i s * u s l) = d * (Matrix.of fun i l => ∑ s, c i s * v s l).det :=
  alt_eq (f.compLinearMap (Matrix.of u).vecMulLinear) (d • (minor k id).compLinearMap (Matrix.of v).vecMulLinear)
    (fun I _ => by simp [h I, minor_apply]) c

theorem alt_restrict {W G : Type} [AddCommMonoid W] [Module k W] (c : k) (Q : W →ₗ[k] W) (f : (Fin n → k) [⋀^Fin m]→ₗ[k] W)
    (g : Fin n → G) : ∃ Y : (G → k) [⋀^Fin m]→ₗ[k] W, ∀ h, Y h = c • Q (f fun i l => h i (g l)) :=
  ⟨c • Q.compAlternatingMap (f.compLinearMap (LinearMap.funLeft k k g)), fun _ => rfl⟩
end ArtinSoluble.C.Rec.Ops

namespace ArtinSoluble.C.Rec.Tower
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {U : Unif p K} {N j : ℕ} (T : Tower U N) (A : Ab K 𝒢) (z : P.Roots p) (hj : j ≤ N)

theorem chart_limit {n : ℕ} (μ : Fin n → Char p 𝒢 → M p (Fin 1) →L[ℂ_[p]] ℂ_[p]) (hμ : ∀ l, (T.G 0 N.zero_le).IsForm U A.art (μ l))
    {d} (hd : d ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (y : Char p 𝒢 → (Fin n → ℂ_[p]) [⋀^Fin (j + 1)]→ₗ[ℂ_[p]] M p (Fin (j + 1)))
    (y1 : ∀ u : Char p 𝒢 → _ → _ → ℂ_[p], (∀ i l, (u · i l) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) → IsFam (CompletedUnramifiedIntegers p K) fun χ => y χ (u χ))
    (y2 : ∀ χ k, χ.Pos A.art k → ∀ c : Fin (j + 1) → Emb p K → ℂ_[p],
      y χ (fun i l => c i ⬝ᵥ T.leg z A.art (μ l) χ k) - d χ ^ 2 • T.Y z hj (χ.on A.art) k c ∈ (T.G j hj).cob U (χ.on A.art U.π))
    {χ : Char p 𝒢} {k I} (hI : Injective I) (hχ : HasIntegerWeights (χ.on A.art) k) (hk : ∀ i, 1 ≤ k (I i)) :
    y χ (fun i l => T.leg z A.art (μ l) χ k (I i)) - d χ ^ 2 • T.F z hj (χ.on A.art) k I ∈ (T.G j hj).cob U (χ.on A.art U.π) := by
  obtain ⟨θ, w, h1, h2, h3⟩ := Ops.exists_limit A z hχ
  have lim : Tendsto (fun m => y (θ m) fun i l => T.leg z A.art (μ l) (θ m) (w m) (I i)) atTop
      (𝓝 (y χ fun i l => T.leg z A.art (μ l) χ k (I i))) := by
    obtain ⟨S, _, J, hJ⟩ := Ops.exists_minors ℂ_[p] (M p (Fin (j + 1))) (j + 1) n
    rw [hJ]
    refine Tendsto.congr (fun m => (hJ _ _).symm) (tendsto_finset_sum _ fun s _ => Tendsto.smul ?_
      ((y1 (fun _ i => Pi.single (J s i) 1) fun i l => iwasawaFunctionRing₂.const_mem (by
        rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _])).tendsto h1))
    have : Continuous (Ops.minor ℂ_[p] (J s)) := by
      rw [funext (Ops.minor_apply (J s))]
      exact (continuous_matrix fun i l => continuous_apply_apply i (J s l)).matrix_det
    exact (this.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l =>
      Ops.tendsto_form (fun a => (hμ l).mem _ fun b => iwasawaFunctionRing₂.const_mem (Symb.single_mem _ a b)) h1 (h3 _ _ _ _ (T.isBase_leg (I i)) fun _ => hk i))
  refine Ops.mem_cob_of_tendsto _ U (Ops.norm_on χ _ U.ne) (fun m => Ops.norm_on (θ m) A.art U.ne)
    (by simpa only [Ops.on_unit _ _ U.ne] using h1 _)
    (lim.sub (((iwasawaFunctionRing₂.tendsto hd h1).pow 2).smul (h3 _ _ _ _ (T.isBase_vec hj hI) hk))) (h2.mono fun m h => ?_)
  simpa only [T.Y_single z hj h I hI, single_dotProduct, _root_.one_mul, F] using y2 _ _ h fun i => Pi.single (I i) 1

set_option maxHeartbeats 400000 in
theorem exists_isY_tower : ∃ y, A.IsReciprocityClassMap z U (T.G j hj) y := by
  obtain ⟨s, hs⟩ : ∃ s : Fin (N + 1) → Γ p, Bijective (emb K ∘ s) := by
    let e := (Fintype.equivFinOfCardEq (card_emb.trans T.rank)).symm
    obtain ⟨s, hs : emb K ∘ s = e⟩ := (emb_surjective K).comp_left e
    exact ⟨s, hs ▸ e.bijective⟩
  obtain ⟨μ, a, hμ, leg⟩ := T.exists_legs A z
  obtain ⟨C, hW, hC, gen, g1, g2⟩ := T.exists_gen z A.art hs.1
  have cancel (χ : Char p 𝒢) (b : 𝒢) : χ.toC b⁻¹ * χ.toC b = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have span {χ k h} (hχ : Char.Pos χ A.art k) (ne : χ ≠ A.eps) (H : IsCocycle K (A.toGal χ) h) :
      ∃ c : Emb p K → ℂ_[p], ∀ g : comm K, h g = c ⬝ᵥ T.leg z A.art (μ g) χ k := by
    obtain ⟨_, -, -, ex⟩ := A.exists_oneLeg z (T.isStd 0 T.pos)
    choose _ ex using fun i => ex (s i) _ (T.isBase_leg _)
    choose e he _ using fun i => ex i χ k hχ.1 (hχ.2 _)
    obtain ⟨c, hc⟩ := Ab.IsExps.exists_sum (A := A) (z := z) ⟨hχ.1, he⟩ hs ne H
    refine ⟨∑ i, Pi.single (emb K (s i)) (c i * χ.toC (a (s i))⁻¹), fun g => ?_⟩
    rw [hc g g.2, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [single_dotProduct, leg _ _ _ _ hχ.1 (he i)]; linear_combination -c i * e i g * cancel χ (a (s i))
  have (g : Fin (N + 1) → comm K) : ∃ d : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ k, χ.Pos A.art k →
      d.1 χ = C * gammaStar z U (χ.on A.art) k * (Matrix.of fun i l => T.leg z A.art (μ (g l)) χ k ((emb K ∘ s) i)).det := by
    obtain ⟨ν, hν, e⟩ := T.exists_form z le_rfl (fun l => μ (g l)) fun _ => hμ _
    refine ⟨⟨_, hν.mem _ g1⟩, fun χ k hχ => ?_⟩
    have := hν.cob χ _ (g2 χ k hχ)
    rwa [map_sub, sub_eq_zero, map_smul, e χ k hχ _ hs.1] at this
  choose d hd using this
  have rad (u v : 𝒢) (f : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (hf : ∀ χ, f.1 χ = (χ.toC u - 1) * (χ.toC v - A.eps.toC v)) :
      f ∈ (Ideal.span (Set.range d)).radical := by
    refine Ideal.radical_mono ?_ (A.pow_mem_span_det z U hs hW hC (fun g => ⟨_, iwasawaFunctionRing₂.toC_mem_iwasawa (∏ i, a (s i))⁻¹⟩ * d g) (fun g χ k h H => ?_) u v f hf)
    · exact Ideal.span_le.2 (Set.range_subset_iff.2 fun g => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl⟩))
    have e := det_mul_column (fun i => χ.toC (a (s i))) (.of fun i j => h i (g j))
    simp only [of_apply, ← map_prod] at e
    simp only [Subring.coe_mul, Pi.mul_apply, hd g χ k ⟨H.wts, hs.2.forall.2 fun i => (H.exp i).1⟩, Function.comp_apply,
      fun i => leg _ χ k _ H.wts (H.exp i), e]
    rw [mul_left_comm, ← mul_assoc (χ.toC _), cancel, _root_.one_mul]
  have cover (χ) (r : A.Reg χ) : ∃ g, (d g).1 χ ≠ 0 := by
    have ne {η} (h : χ ≠ η) : ∃ u, χ.toC u - η.toC u ≠ 0 :=
      (DFunLike.ne_iff.1 h).imp fun u h e => h (Units.ext ((algebraMap (Qp p) ℂ_[p]).injective (sub_eq_zero.1 e)))
    obtain ⟨u, hu⟩ := ne r.1
    obtain ⟨v, hv⟩ := ne r.2
    rw [show (1 : Char p 𝒢).toC u = 1 from map_one (algebraMap (Qp p) ℂ_[p])] at hu
    by_contra! H
    exact mul_ne_zero hu hv ((RingHom.ker_isPrime ((Pi.evalRingHom _ χ).comp (iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)).subtype)).radical_le_iff.2
      (Ideal.span_le.2 (Set.range_subset_iff.2 H)) (rad u v ⟨_, mul_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa u) (one_mem _))
        (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa v) (iwasawaFunctionRing₂.const_mem (A.eps_mem v)))⟩ fun _ => rfl))
  choose! g₀ ne using id cover
  choose y y1 y2 using fun g : Fin (N + 1) → comm K => T.exists_chart z hs g1 g2 (fun l => μ (g l)) (fun _ => hμ _) (hd g) hj (d g).2
  obtain ⟨Q, Q1, Q2⟩ := exists_projector ((T.G j hj).isOver_act U.ne)
    (fun α => by simpa using (T.G j hj).norm_sub_act U norm_one α) (A.art (.mk0 U.π U.ne))
  have Qeq {χ α β} : α - β ∈ (T.G j hj).cob U (Char.on χ A.art U.π) ↔ Q χ α = Q χ β := by
    rw [Ops.on_unit _ _ U.ne, Cover.cob, ← (Q2 χ _).2, map_sub, sub_eq_zero]
  obtain ⟨Y, hY⟩ : ∃ Y : Char p 𝒢 → (Γ p → ℂ_[p]) [⋀^Fin (j + 1)]→ₗ[ℂ_[p]] M p (Fin (j + 1)),
      ∀ χ h, Y χ h = ((d (g₀ χ)).1 χ ^ 2)⁻¹ • Q χ (y (g₀ χ) χ fun i l => h i (g₀ χ l)) := by
    choose Y hY using fun χ => Ops.alt_restrict ((d (g₀ χ)).1 χ ^ 2)⁻¹ (Q χ).toLinearMap (y (g₀ χ) χ) fun l => (g₀ χ l).1
    exact ⟨Y, fun χ h => by rw [hY, ContinuousLinearMap.coe_coe]⟩
  have mem (g : comm K) := (Ops.toGal_comm A 1 g).1
  have fam {h : Fin (j + 1) → _} (H : ∀ i, A.IsFamCocycle (h i)) (g) :=
    y1 g (fun χ i l => h i χ (g l)) fun i l => (H i).mem _ (mem _)
  refine ⟨Y, fun χ h h' e => ?_, fun h H => ?_, fun t v hv => ?_, fun g hg => ?_⟩
  · simp only [hY, fun i (g : comm K) => e i g g.2]
  · refine Ops.glue A d _ cover rad fun g => ⟨_, Q1 _ (fam H g), fun χ r => ?_⟩
    rw [hY, smul_comm, eq_inv_smul_iff₀ (pow_ne_zero 2 (ne χ r))]
    generalize g₀ χ = g'
    ext b
    refine Ops.dense A (Ops.smul_mem (pow_mem (d g').2 2) (Q1 _ (fam H g)) b) (Ops.smul_mem (pow_mem (d g).2 2) (Q1 _ (fam H g')) b)
      (fun χ ne hχ => ?_) r.2
    have pos : χ.Pos A.art 1 := ⟨hχ, fun _ => le_rfl⟩
    choose c hc using fun i => span pos ne ((H i).cocycle χ)
    simp only [hc, fun g => Qeq.1 (y2 g χ 1 pos c), _root_.map_smul, Pi.pow_apply]
    rw [smul_comm]
  · obtain ⟨b, hb⟩ := Ops.exists_change U z A.art hv (T.isBase_vec hj hv.inj)
    refine ⟨(∏ i, a (t i))⁻¹ * b, fun χ k h r H => Qeq.2 ?_⟩
    have e := Qeq.1 (T.chart_limit A z hj _ (fun _ => hμ _) (d (g₀ χ)).2 _ (y1 _) (y2 _) hv.inj H.wts fun i => (H.exp i).1)
    have e1 : (fun i l => T.leg z A.art (μ (g₀ χ l)) χ k ((emb K ∘ t) i)) = fun i => χ.toC (a (t i)) • fun l => h i (g₀ χ l) :=
      funext₂ fun i l => leg _ χ k _ H.wts (H.exp i) _
    rw [e1, AlternatingMap.map_smul_univ, ← map_prod, _root_.map_smul, _root_.map_smul, F, Qeq.1 (hb χ k H.wts fun i => (H.exp i).1)] at e
    rw [hY, _root_.map_smul, (Q2 χ _).1, inv_smul_eq_iff₀ (pow_ne_zero 2 (ne χ r)), _root_.map_mul, ← smul_smul, _root_.map_smul, smul_comm, ← e, smul_smul, cancel, one_smul]
  · obtain ⟨g, rfl⟩ : ∃ g' : Fin (j + 1) → comm K, (fun l => (g' l).1) = g := ⟨fun l => ⟨g l, hg l⟩, rfl⟩
    obtain ⟨ν, hν, e⟩ := T.exists_form z hj (fun l => μ (g l)) fun _ => hμ _
    have νeq {χ α β} (h : α - β ∈ (T.G j hj).cob U (Char.on χ A.art U.π)) : ν χ α = ν χ β := by
      rw [← sub_eq_zero, ← map_sub]; exact hν.cob χ _ h
    refine ⟨ν, hν.mem, hν.cob, fun χ h r H => ?_⟩
    rw [hY, _root_.map_smul, νeq (Qeq.2 (Q2 χ _).1), inv_smul_eq_iff₀ (pow_ne_zero 2 (ne χ r)), smul_eq_mul]
    generalize g₀ χ = g'
    have key {h : Fin (j + 1) → _} (H : ∀ i, A.IsFamCocycle (h i)) :
        ν χ (y g' χ fun i l => h i χ (g' l)) = (d g').1 χ ^ 2 * (Matrix.of fun i l => h i χ (g l)).det := by
      have : (fun χ => (Matrix.of fun i l => h i χ (g l)).det) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) := by
        convert Ops.det_mem _ (B := .of fun i l => (h i · (g l))) fun i l => (H i).mem _ (mem _) using 1
        funext χ; simp [det_apply']
      refine Ops.dense A (hν.mem _ (fam H g')) (mul_mem (pow_mem (d g').2 2) this) (fun χ ne hχ => ?_) r.2
      have pos : χ.Pos A.art 1 := ⟨hχ, fun _ => le_rfl⟩
      choose c hc using fun i => span pos ne ((H i).cocycle χ)
      simp only [Pi.mul_apply, Pi.pow_apply, hc, νeq (y2 g' χ 1 pos c), _root_.map_smul, smul_eq_mul]
      exact congrArg _ (Ops.alt_det ((ν χ).toLinearMap.compAlternatingMap (T.Y z hj (χ.on A.art) 1)) _
        (fun I hI => (congrArg (ν χ) (T.Y_single z hj pos I hI)).trans (e χ 1 pos I hI)) c)
    obtain ⟨n, b, hb, sp⟩ := A.exists_famCocycles
    choose c hc using fun i => sp χ _ r.2 (H i)
    simp only [fun i (g : comm K) => hc i g (mem g)]
    exact Ops.alt_comb ((ν χ).toLinearMap.compAlternatingMap (y g' χ)) (fun i l => b i χ (g' l)) (fun i l => b i χ (g l)) _
      (fun I => key fun i => hb (I i)) c

end ArtinSoluble.C.Rec.Tower
