import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.PolynomialGrowth
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.RankOne
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LatticeIndependence
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Existence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Ramified (Decays)
open _root_.ArthurParameters.Spectrum.Induce hiding act dot sum conv cell cut
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓡" => localRep G v

variable {G v}

theorem Slow.levi (h : Slow G v) : Slow (G.levi σ) v := by
  obtain ⟨c, c0, N, h⟩ := h
  obtain ⟨b, b0, le⟩ := size_part G σ v
  obtain ⟨B, low⟩ : ∃ B : ℕ, ∀ i j, -B ≤ C.A i j := (eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (C.A i j).natAbs).mono (by omega)).exists
  have top := sum_nonneg (face_dominant σ)
  refine ⟨b * (c * (1 + B * ∑ i, face σ i : ℤ) ^ N), by positivity, N, fun ν d => ?_⟩
  have pos := sum_nonneg d
  have dom : C.IsDominant ((B * ∑ j, ν j) • face σ + Function.extend σ ν 0) := fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    obtain ⟨j, rfl⟩ | p := face_cases σ i
    · simpa [Cusp.dot_levi] using d j
    have : -B * ∑ j, ν j ≤ C.A i ⬝ᵥ Function.extend σ ν 0 := by
      rw [← dot_extend, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (low ..) (nonneg_of_dominant d j)
    nlinarith [mul_nonneg B.cast_nonneg pos]
  have := le (X ((B * ∑ j, ν j) • face σ + Function.extend σ ν 0)) (-(B * ∑ j, ν j))
  rw [← X_add, neg_smul, neg_add_cancel_left, part_extend] at this
  grw [this, h _ dom]
  have e : ∑ i, Function.extend σ ν 0 i = ∑ j, ν j := by rw [← one_dotProduct, ← dot_extend, ← one_dotProduct ν]; rfl
  have := sum_nonneg dom
  rw [mul_assoc, mul_assoc, ← mul_pow, ← Int.cast_mul]
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, e, smul_eq_mul, ← Finset.mul_sum]
  nlinarith [mul_nonneg B.cast_nonneg top]

variable {m : Type} [Fintype m] [DecidableEq m] {F : Chevalley C m}

theorem exists_isometry₂ (α : G.points 𝔸[E] →* F.points 𝔸[E]) (meas : Measurable α) (onto : Function.Surjective α) (rat : ∀ x ∈ G.rational E, α x ∈ F.rational E) :
    ∃ U : _ →ₗᵢ[ℂ] _, ∀ x f, U (automorphic F E (α x) f) = automorphic G E x (U f) := by
  obtain ⟨ε, mε, equi⟩ : ∃ ε : G.Space E → F.Space E, Measurable ε ∧ ∀ x ω, ε (x • ω) = α x • ε ω := by
    refine ⟨fun ω => α (Arithmetic.sec _ ω), QuotientGroup.continuous_mk.measurable.comp (meas.comp Arithmetic.measurable_sec), fun x ω => ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← map_inv, ← map_mul, ← map_mul]
    refine rat _ ?_
    rw [← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, Arithmetic.mk_sec, Arithmetic.mk_sec]
  have : SMulInvariantMeasure (F.points 𝔸[E]) _ ((G.measure E).map ε) := ⟨onto.forall.2 fun x s ms => by
    rw [Measure.map_apply mε ms, Measure.map_apply mε (measurable_const_smul _ ms), ← measure_preimage_smul _ x (ε ⁻¹' s)]
    simp only [Set.preimage_preimage, equi]⟩
  have : IsProbabilityMeasure ((G.measure E).map ε) := ⟨by simp [Measure.map_apply mε]⟩
  have p : MeasurePreserving ε (G.measure E) (F.measure E) := ⟨mε, F.eq_measure _⟩
  refine ⟨Lp.compMeasurePreservingₗᵢ ℂ ε p, fun x f => Lp.ext ?_⟩
  refine (Lp.coeFn_compMeasurePreserving _ p).trans ((p.quasiMeasurePreserving.ae_eq_comp (coe_regular _ f)).trans (((coe_regular x _).trans
    ((measurePreserving_smul x⁻¹ _).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f p))).trans (.of_forall fun ω => ?_)).symm)
  simp only [Function.comp_apply, equi, map_inv]

theorem N_eq (i) : (⟨G.N i, G.N_mem i⟩ : G.points K) = root G (C.simple i) 1 * root G (-C.simple i) (-1) * root G (C.simple i) 1 :=
  Subtype.ext (Units.ext (by simp only [Subgroup.coe_mul, Units.val_mul, root, coe_x, E_simple, E_neg_simple]; rfl))

theorem size_le_comp {O k : Type} [CommRing O] [Field k] [Algebra O k] [TopologicalSpace k] [IsTopologicalRing k] {L : Setting G O k} {L' : Setting F O k} (β : G.points k ≃* F.points k)
    (q : L'.q = L.q) (level : ∀ x, β x ∈ L'.I ↔ x ∈ L.I) (transl : ∀ μ, β (L.transl μ) = L'.transl μ) (refl : ∀ i, β ⟨G.N i, G.N_mem i⟩ = ⟨F.N i, F.N_mem i⟩)
    (π : F.points k →* H ≃ₗᵢ[ℂ] H) {μ} (d : C.IsDominant μ) : size L' π (X μ) ≤ size L (π.comp β.toMonoidHom) (X μ) := by
  have same : fixed π L'.I = fixed (π.comp β.toMonoidHom) L.I := Submodule.ext fun _ => β.surjective.forall.trans (forall_congr' fun g => imp_congr_left (level g))
  have key (x) : coset π L'.I (β x) = coset (π.comp β.toMonoidHom) L.I x := by simp only [coset, Change.proj, same]; rfl
  generalize π.comp β.toMonoidHom = ρ at same key
  have : oper L' π (theta L' (X μ) * st L') = oper L ρ (theta L (X μ) * st L) * oper L' π (st L') := ContinuousLinearMap.ext fun f => by
    have := (st_eq_self L' π (ξ := oper L' π (st L') f)).1 (by rw [oper_oper, st_st])
    simp only [same, ess_eq, oper_heckeT, ← refl, key, q] at this
    simp only [map_mul, mul_apply_eq_comp]
    rw [(st_eq_self L ρ).2 (by simpa only [ess_eq, oper_heckeT] using this)]
    simp only [theta_X _ d, map_smul, oper_heckeT, ← transl, key, q]
  rw [size, this]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ ⟨IsIdempotentElem.map (st_st _) _, star_st _ _⟩))

theorem Slow.of_hom (h : Slow G v) (α : G.points 𝔸[E] ≃* F.points 𝔸[E]) (β : G.points K ≃* F.points K) (meas : Measurable α) (rational : ∀ x, α x ∈ F.rational E ↔ x ∈ G.rational E)
    (place : ∀ x, α (G.place v x) = F.place v (β x)) (level : ∀ x, β x ∈ (setting F v).I ↔ x ∈ (𝓛).I) (transl : ∀ μ, β ((𝓛).transl μ) = (setting F v).transl μ)
    (refl : ∀ i, β ⟨G.N i, G.N_mem i⟩ = ⟨F.N i, F.N_mem i⟩) : Slow F v := by
  obtain ⟨U, e⟩ := exists_isometry₂ α.toMonoidHom meas α.surjective fun x => (rational x).2
  replace e (x f) : U (((localRep F v).comp β.toMonoidHom) x f) = 𝓡 x (U f) := by simpa [place] using e (G.place v x) f
  obtain ⟨c, c0, N, h⟩ := h
  exact ⟨c, c0, N, fun μ d => (size_le_comp (L := 𝓛) (L' := setting F v) β rfl level transl refl (localRep F v) d).trans ((norm_oper_le 𝓛 𝓡 U e _).trans (h μ d))⟩

theorem slow_iff {j} (h : IsSummand G F j) : Slow G v ↔ Slow F v := by
  have meas : MeasurableEmbedding (h.equiv 𝔸[E]) := by
    have := Maass.Adelic.AdelicHaarMeasure.polish (G := F.points 𝔸[E])
    refine Continuous.measurableEmbedding (G.isClosedEmbedding_points.continuous_iff.2 ?_) (h.equiv _).injective
    exact (F.isClosedEmbedding_points.continuous.matrix_submatrix j j).congr fun x => (Matrix.ext (h.proj_apply x)).symm
  have rational (x) : h.equiv _ x ∈ G.rational E ↔ x ∈ F.rational E := h.proj_mem _ x
  have integral (x) : h.equiv _ x ∈ G.integral v ↔ x ∈ F.integral v := h.proj_mem _ x
  have place (x) : h.equiv _ (F.place v x) = G.place v (h.equiv _ x) := Subtype.ext (Units.ext (Matrix.ext fun a b => by
    simp only [IsSummand.equiv, MulEquiv.ofBijective_apply, h.proj_apply, coe_place, Arithmetic.matrixAt_apply, h.injective.eq_iff]))
  have transl (μ) : h.equiv _ ((setting F v).transl μ) = (𝓛).transl μ := Subtype.ext (Units.ext (Matrix.ext fun a b => (h.proj_apply _ a b).trans (by
    simp only [Cusp.coe_toral, ← cochar_eq, coe_cochar, diagonal_apply, h.injective.eq_iff, h.wt]; rfl)))
  have roots (i) (c : K) : h.equiv _ (root F (C.simple i) c) = root G (C.simple i) c ∧ h.equiv _ (root F (-C.simple i) c) = root G (-C.simple i) c := by
    constructor <;> refine Subtype.ext (Units.ext (Matrix.ext fun a b => (h.proj_apply _ a b).trans ?_)) <;> simp only [root, coe_x, E_simple, E_neg_simple]
    exacts [congr($((h.exp i c).1.1) a b), congr($((h.exp i c).2.1) a b)]
  have refl (i) : h.equiv K ⟨F.N i, F.N_mem i⟩ = ⟨G.N i, G.N_mem i⟩ := by simp only [N_eq, map_mul, roots]
  have down {x} (m : x ∈ (setting F v).I) : h.equiv _ x ∈ (𝓛).I := mem_I.2 ⟨G.points_le_scheme (h.equiv _ x).2, fun a b => by
    simpa [IsSummand.equiv, h.proj_apply, one_apply, h.injective.eq_iff, h.wt] using (mem_I.1 m).2 (j a) (j b)⟩
  have level (x) : h.equiv _ x ∈ (𝓛).I ↔ x ∈ (setting F v).I := ⟨fun m => mem_I_of_mem (Q := (𝓛).I.comap (h.equiv K).toMonoidHom) (fun _ => down)
    (fun i m => root_notMem G v i ((roots i 1).2 ▸ m)) ((integral x).1 ((𝓛).le m)) m, down⟩
  have back : Measurable (h.equiv 𝔸[E]).symm := fun s ms => (h.equiv 𝔸[E]).image_eq_preimage_symm s ▸ meas.measurableSet_image.2 ms
  generalize h.equiv 𝔸[E] = α at *
  generalize h.equiv K = β at *
  exact ⟨(·.of_hom α.symm β.symm back (by simp [← rational]) (by simp [α.symm_apply_eq, place]) (by simp [← level]) (fun μ => β.symm_apply_eq.2 (transl μ).symm)
    fun i => β.symm_apply_eq.2 (refl i).symm), (·.of_hom α β meas.measurable rational place level transl refl)⟩

theorem Slow.decays (h : Slow G v) : ∃ c N, Decays 𝓡 c N := by
  obtain ⟨c, c0, N, h⟩ := h
  obtain ⟨f, eq⟩ : ∃ f : C.AffWeyl → ℝ, ∀ x, f x = ‖oper 𝓛 𝓡 (st 𝓛 * (cell₃ 𝓛 x * st 𝓛))‖ := ⟨_, fun _ => rfl⟩
  have one : (1 : ℝ) ≤ v.asIdeal.absNorm := Nat.one_le_cast.2 (𝓛).ne.bot_lt
  have near {A B : Hecke 𝓛} (e : -((𝓛).q : ℂ)⁻¹ • B = A ∨ -((𝓛).q : ℂ)⁻¹ • A = B) : ‖oper 𝓛 𝓡 A‖ ≤ (𝓛).q * ‖oper 𝓛 𝓡 B‖ := by
    obtain rfl | rfl := e <;> rw [map_smul, norm_smul, norm_neg]
    exacts [mul_le_mul_of_nonneg_right ((𝓛).norm_lt.le.trans one) (norm_nonneg _), by simp [(𝓛).ne]]
  have move (a b : C.Weyl) : ∃ k ≥ 0, ∀ x, f (linear a * x * linear b) ≤ k * f x := by
    refine Weyl.pos_induction (Weyl.induction ⟨1, by simp⟩ (fun i a ⟨k, _, h⟩ => ?_) a) (fun b i _ ⟨k, _, h⟩ => ?_) b <;>
      refine ⟨(𝓛).q * k, by positivity, fun x => ?_⟩ <;> grw [mul_assoc _ k, ← h, eq, eq]
    · rw [map_mul linear, ← mul_assoc _ (linear b)]
      exact near ((mul_ess 𝓛 (linear a * x * linear b) i).imp (fun e => by rw [← e]; simp [mul_assoc]) fun e => by rw [← e]; simp [mul_assoc])
    · exact near ((ess_mul 𝓛 (linear a * x) i).imp (fun e => by simp [mul_assoc (linear _), ← e, ← mul_assoc (st 𝓛)]) fun e => by simp [mul_assoc (linear _), ← e, ← mul_assoc (st 𝓛)])
  choose k _ move using move
  obtain ⟨D, high⟩ := (eventually_all.2 fun a => (eventually_ge_atTop (linear a).length).and (eventually_all.2 fun b => tendsto_natCast_atTop_atTop.eventually_ge_atTop (k a b))).exists
  refine ⟨v.asIdeal.absNorm ^ D * (D * (c * (1 + D) ^ N)), N, fun ξ s x => ?_⟩
  rw [isSteinberg_iff] at s
  have : ‖⟪ξ, 𝓡 x ξ⟫_ℂ‖ ≤ f (G.pos (disc v) x) * ‖ξ‖ ^ 2 := by
    have m := proj_eq_self.2 ((st_eq_self ..).1 s).1
    rw [eq, ← pos_eq, ← heckeT_eq₂, show ⟪ξ, 𝓡 x ξ⟫_ℂ = ⟪ξ, oper 𝓛 𝓡 (st 𝓛 * (elementT 𝓛 x * st 𝓛)) ξ⟫_ℂ by
      rw [← oper_oper, ← oper_oper, s, ← star_st, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, s, oper_heckeT, coset_apply, ← inner_proj, m]]
    grw [norm_inner_le_norm, ContinuousLinearMap.le_opNorm]; linarith
  grw [this, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  generalize G.pos (disc v) x = w
  obtain ⟨a, μ, b, d, e⟩ := exists_double w
  obtain ⟨S, sum⟩ := Int.eq_ofNat_of_zero_le (sum_nonneg d)
  have three (x y z : C.AffWeyl) := ((x * y).length_mul_le z).trans (Nat.add_le_add_right (x.length_mul_le y) _)
  have p := e ▸ three (linear a) ⟨μ, 1⟩ (linear b)
  have q := three (linear a)⁻¹ w (linear b)⁻¹
  rw [show (linear a)⁻¹ * w * (linear b)⁻¹ = ⟨μ, 1⟩ by simp [← e, mul_assoc], AffWeyl.length_inv, AffWeyl.length_inv] at q
  have := And.intro (length_transl d) (And.intro (high a).1 (high b).1)
  have main : v.asIdeal.absNorm ^ S * f ⟨μ, 1⟩ ≤ c * ((1 + D) * (1 + w.length)) ^ N := calc
    _ = ‖oper 𝓛 𝓡 (st 𝓛) * oper 𝓛 𝓡 (theta 𝓛 (X μ) * st 𝓛)‖ := by
      rw [← map_mul, theta_X _ d, heckeT_eq₂, pos_transl, smul_mul_assoc, mul_smul_comm, map_smul, norm_smul, eq, sum]; simp [setting]
    _ ≤ 1 * (c * _) := norm_mul_le_of_le (IsStarProjection.norm_le _ ⟨IsIdempotentElem.map (st_st _) _, star_st _ _⟩) (h μ d)
    _ ≤ _ := by rw [one_mul, sum]; gcongr; norm_cast; rw [add_mul, mul_add D]; omega
  grw [pow_le_pow_right₀ (Real.one_le_sqrt.2 one) (show w.length ≤ 2 * (D + S) by omega), show f w ≤ D * f ⟨μ, 1⟩ from
    e ▸ (move a b _).trans (mul_le_mul_of_nonneg_right ((high a).2 b) (eq _ ▸ norm_nonneg _))]
  swap; exact eq _ ▸ norm_nonneg _
  grw [pow_mul, Real.sq_sqrt (by positivity), pow_add, mul_assoc, mul_left_comm _ _ (f _), main, mul_pow]
  simp only [mul_assoc, le_refl]

variable (G) in
theorem _root_.ArthurParameters.Ramified.decay (h : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n),
    (∀ i, ∃ j ≠ i, C.A i j ≠ 0) → G.HeckeBound) : G.Decay := fun _ _ _ v =>
  let ⟨_, _, _, D, σ, high⟩ := C.exists_embedding
  ((slow_iff (isSummand_inl G _)).2 ((slow_iff (isSummand_inr G _)).1 ((slow_of_bound v (h D.standard high)).levi σ))).decays

end ArthurParameters.Change.KatoIdentity.Sign
