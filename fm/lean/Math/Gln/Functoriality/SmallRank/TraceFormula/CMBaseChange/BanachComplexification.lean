import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.TwistedConjugationNorms
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
section
open scoped Topology ContDiff
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
section ring
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
theorem norm_pow_le_one_add_norm_one_mul (x : A) (k : ℕ) : ‖x ^ k‖ ≤ (1 + ‖(1 : A)‖) * ‖x‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · calc _ ≤ ‖x‖ ^ k := norm_pow_le' _ h
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by have := norm_nonneg (1 : A); linarith)
theorem add_pow_le {a b : A} (h : Commute a b) {C C' ε : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (ha : ∀ k, ‖a ^ k‖ ≤ C * ε ^ k) (hb : ∀ k, ‖b ^ k‖ ≤ C' * ε ^ k) (k : ℕ) :
    ‖(a + b) ^ k‖ ≤ C * C' * (2 * ε) ^ k := by
  rw [h.add_pow']
  calc _ ≤ ∑ m ∈ Finset.HasAntidiagonal.antidiagonal k, ‖k.choose m.1 • (a ^ m.1 * b ^ m.2)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.HasAntidiagonal.antidiagonal k, (k.choose m.1 : ℝ) * (C * C' * ε ^ k) := Finset.sum_le_sum fun m hm => by
      refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hm, pow_add]
      calc _ ≤ ‖a ^ m.1‖ * ‖b ^ m.2‖ := norm_mul_le _ _
        _ ≤ (C * ε ^ m.1) * (C' * ε ^ m.2) := by gcongr; exact ha _; exact hb _
        _ = _ := by ring
    _ = C * C' * (2 * ε) ^ k := by
      rw [← Finset.sum_mul, mul_pow]
      have : (∑ m ∈ Finset.HasAntidiagonal.antidiagonal k, (k.choose m.1 : ℝ)) = 2 ^ k := ?_
      · rw [this]; ring
      
      rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.sum_range_choose, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      push_cast; rfl

theorem eq_of_one_add_sq_eq {a b : A} (h : Commute a b) {C C' ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (ha : ∀ k, ‖a ^ k‖ ≤ C * ε ^ k) (hb : ∀ k, ‖b ^ k‖ ≤ C' * ε ^ k) (e : (1 + a) * (1 + a) = (1 + b) * (1 + b)) :
    a = b := by
  set D := a - b with hD
  have h1 : D * (a + b) = (-2 : ℝ) • D := by
    have e1 : (1 + a) * (1 + a) - (1 + b) * (1 + b) = 0 := sub_eq_zero.2 e
    have e2 : D * (a + b) + (2 : ℝ) • D = (1 + a) * (1 + a) - (1 + b) * (1 + b) := by
      simp only [hD, two_smul, mul_add, add_mul, sub_mul, one_mul, mul_one, h.eq]; abel
    rw [e1] at e2
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e2
  have h2 : ∀ k : ℕ, D * (a + b) ^ k = (-2 : ℝ) ^ k • D := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mul_assoc, h1, smul_mul_assoc, ih, smul_smul, pow_succ']
  have h3 : ∀ k : ℕ, ‖D‖ ≤ ‖D‖ * (C * C') * ε ^ k := fun k => by
    have this : 2 ^ k * ‖D‖ ≤ ‖D‖ * ‖(a + b) ^ k‖ := by
      have nk : 2 ^ k * ‖D‖ = ‖D * (a + b) ^ k‖ := by rw [h2 k, norm_smul, norm_pow, norm_neg, Real.norm_ofNat]
      rw [nk]; exact norm_mul_le _ _
    have hb2 := add_pow_le h hε hC hC' ha hb k
    have p : (0 : ℝ) < 2 ^ k := by positivity
    refine le_of_mul_le_mul_left ?_ p
    calc _ ≤ ‖D‖ * ‖(a + b) ^ k‖ := this
      _ ≤ ‖D‖ * (C * C' * (2 * ε) ^ k) := mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  have h4 : Tendsto (fun k : ℕ => ‖D‖ * (C * C') * ε ^ k) atTop (𝓝 (‖D‖ * (C * C') * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hε hε1).const_mul _
  have h5 : ‖D‖ ≤ 0 := by
    have := ge_of_tendsto' h4 h3
    simpa using this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
theorem sq_small {u : A} (h : ‖u - 1‖ ≤ 1) : ‖u - 1‖ ≤ ‖u * u - 1‖ := by
  have e : (2 : ℝ) • (u - 1) = (u * u - 1) - (u - 1) * (u - 1) := by
    simp only [two_smul, mul_sub, sub_mul, one_mul, mul_one]; abel
  have h1 : 2 * ‖u - 1‖ ≤ ‖u * u - 1‖ + ‖u - 1‖ * ‖u - 1‖ := by
    calc 2 * ‖u - 1‖ = ‖(2 : ℝ) • (u - 1)‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  nlinarith [norm_nonneg (u - 1)]
end ring
section cx
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A']
theorem sq_nhds {ρ : ℝ} (hρ : 0 < ρ) : {w : A | ∃ u, ‖u - 1‖ < ρ ∧ u * u = w} ∈ 𝓝 (1 : A) := by
  let D : A ≃L[ℝ] A := ContinuousLinearEquiv.equivOfInverse ((2 : ℝ) • ContinuousLinearMap.id ℝ A)
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ A) (fun x => by simp [smul_smul]) (fun x => by simp [smul_smul])
  have h : HasStrictFDerivAt (fun x : A => x * x) (D : A →L[ℝ] A) 1 := by
    refine ((hasStrictFDerivAt_id (𝕜 := ℝ) (1 : A)).mul' (hasStrictFDerivAt_id (1 : A))).congr_fderiv ?_
    ext x
    simp [D, two_smul]
  have := h.map_nhds_eq_of_equiv
  simp only [mul_one] at this
  rw [← this, mem_map]
  filter_upwards [Metric.ball_mem_nhds (1 : A) hρ] with u hu
  exact ⟨u, by simpa [dist_eq_norm] using hu, rfl⟩
structure Cx (A A' : Type) [NormedRing A] [NormedAlgebra ℝ A] [NormedRing A'] [NormedAlgebra ℝ A'] where
  c : A →L[ℝ] A'
  re : A' →L[ℝ] A
  im : A' →L[ℝ] A
  I : A'
  c_one : c 1 = 1
  c_mul : ∀ a b, c (a * b) = c a * c b
  I_mul : ∀ y, I * y = y * I
  I_sq : I * I = -1
  dec : ∀ y, c (re y) + I * c (im y) = y
  re_c : ∀ a b, re (c a + I * c b) = a
  im_c : ∀ a b, im (c a + I * c b) = b
variable (X : Cx A A')
def Cx.Φ (p : A × A) : A' := Ring.inverse (1 - X.I * X.c p.2) * X.c p.1 * (1 + X.I * X.c p.2)
def Cx.L : A × A →L[ℝ] A' := (ContinuousLinearMap.mul ℝ A' X.I).comp (X.c.comp (ContinuousLinearMap.snd ℝ A A))
theorem Cx.L_apply (p : A × A) : X.L p = X.I * X.c p.2 := rfl
def Cx.D : (A × A) ≃L[ℝ] A' := ContinuousLinearEquiv.equivOfInverse
  (X.c.comp (ContinuousLinearMap.fst ℝ A A) + (2 : ℝ) • X.L) (X.re.prod ((1 / 2 : ℝ) • X.im))
  (fun p => by
    have e : X.c p.1 + (2 : ℝ) • (X.I * X.c p.2) = X.c p.1 + X.I * X.c ((2 : ℝ) • p.2) := by simp
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smul_apply, X.L_apply, ContinuousLinearMap.prod_apply, e, X.re_c, X.im_c]
    ext <;> simp [smul_smul])
  (fun y => by
    have := X.dec y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smul_apply, X.L_apply, ContinuousLinearMap.prod_apply]
    simp only [map_smul, mul_smul_comm, smul_smul]
    simpa using this)
theorem Cx.D_apply (p : A × A) : X.D p = X.c p.1 + (2 : ℝ) • (X.I * X.c p.2) := rfl
theorem Cx.Φ0 : X.Φ (1, 0) = 1 := by simp [Cx.Φ, X.c_one]
theorem Cx.cd (n : WithTop ℕ∞) : ContDiffAt ℝ n X.Φ ((1 : A), (0 : A)) := by
  have hL : ContDiff ℝ n X.L := X.L.contDiff
  have h0 : 1 - X.L ((1 : A), (0 : A)) = ((1 : A'ˣ) : A') := by simp [X.L_apply]
  have h1 : ContDiffAt ℝ n (fun p => Ring.inverse (1 - X.L p)) ((1 : A), (0 : A)) :=
    ContDiffAt.comp (g := Ring.inverse) (f := fun p => 1 - X.L p) _
      (by rw [h0]; exact contDiffAt_ringInverse ℝ 1) (contDiff_const.sub hL).contDiffAt
  have h2 : ContDiff ℝ n fun p : A × A => X.c p.1 := X.c.contDiff.comp contDiff_fst
  exact (h1.mul h2.contDiffAt).mul (contDiff_const.add hL).contDiffAt
theorem Cx.fd : HasFDerivAt X.Φ (X.D : A × A →L[ℝ] A') ((1 : A), (0 : A)) := by
  have hL := X.L.hasFDerivAt (x := ((1 : A), (0 : A)))
  have h0 : 1 - X.L ((1 : A), (0 : A)) = ((1 : A'ˣ) : A') := by simp [X.L_apply]
  have hI : HasFDerivAt Ring.inverse _ (1 - X.L ((1 : A), (0 : A))) := h0 ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : A'ˣ)
  have h1 := hI.comp ((1 : A), (0 : A)) (hL.const_sub 1)
  have h2 := (X.c.comp (ContinuousLinearMap.fst ℝ A A)).hasFDerivAt (x := ((1 : A), (0 : A)))
  have h3 := (h1.mul' h2).mul' (hL.const_add 1)
  refine h3.congr_fderiv ?_
  ext p <;> simp [X.L_apply, X.D_apply, X.c_one, two_smul]
theorem Cx.lift : ∃ g : A' → A × A, ∃ W', IsOpen W' ∧ (1 : A') ∈ W' ∧ (∀ y ∈ W', ContDiffAt ℝ ∞ g y ∧ X.Φ (g y) = y) ∧
    ∀ᶠ p in 𝓝 ((1 : A), (0 : A)), X.Φ p ∈ W' ∧ g (X.Φ p) = p ∧ ContinuousAt X.Φ p := by
  have hf := X.cd ω
  have hf' := X.fd
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' hf' hn
  have e1 := hf.to_localInverse hf' hn
  have ev1 := e1.eventually (by simp)
  have ev2 : ∀ᶠ y in 𝓝 (X.Φ (1, 0)), X.Φ (hf.localInverse hf' hn y) = y := hs.eventually_right_inverse
  have ev3 : ∀ᶠ p in 𝓝 ((1 : A), (0 : A)), hf.localInverse hf' hn (X.Φ p) = p := hs.eventually_left_inverse
  have hS := ev1.and ev2
  refine ⟨hf.localInverse hf' hn, interior {y | ContDiffAt ℝ ω (hf.localInverse hf' hn) y ∧
    X.Φ (hf.localInverse hf' hn y) = y}, isOpen_interior, ?_, fun y hy => ?_, ?_⟩
  · rw [← X.Φ0]; exact mem_interior_iff_mem_nhds.2 hS
  · have := interior_subset hy
    exact ⟨this.1.of_le (by simp), this.2⟩
  · have := hf.continuousAt.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hS))
    filter_upwards [this, ev3, hf.eventually (by simp)] with p a b c
    exact ⟨a, b, c.continuousAt⟩
end cx
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Topology
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula SimpleTraceFormula.Desc
theorem nrm2 {H : Type} [Group H] (θ : H → H) (δ : H) : nrm θ 2 δ = θ δ * δ := by
  rw [nrm_succ, nrm_succ, nrm_zero]; simp
section tp
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G']
structure Tw (j : G →* G') (θ : G' →* G') (R : G → Prop) : Prop where
  ce : IsClosedEmbedding j
  cθ : Continuous θ
  θj : ∀ x, θ (j x) = j x
  θθ : ∀ g, θ (θ g) = g
  fix : ∀ g, θ g = g → ∃ x, j x = g
  cm' : ∀ γ, R γ → ∀ a b, Commute a (j γ) → Commute b (j γ) → Commute a b
  pr : ∀ γ, R γ → IsTwistedConjProperMod (ElementCentralizer (j γ)).subtype id (j γ)
  h90 : ∀ s, θ s * s = 1 → ∃ k, (θ k)⁻¹ * k = s ∧ ∀ t, Commute t s → Commute t k
variable {j : G →* G'} {θ : G' →* G'} {R : G → Prop} (W : Tw j θ R)
include W
theorem Tw.θT {γ : G} {t : G'} (ht : Commute t (j γ)) : Commute (θ t) (j γ) := by
  have := ht.map θ; rwa [W.θj] at this
theorem Tw.cm {γ : G} (hγ : R γ) {a b : G'} (ha : a ∈ ElementCentralizer (j γ)) (hb : b ∈ ElementCentralizer (j γ)) : a * b = b * a :=
  W.cm' γ hγ a b (Subgroup.mem_centralizer_singleton_iff.1 ha) (Subgroup.mem_centralizer_singleton_iff.1 hb)
theorem Tw.hilbert90_centralizer {γ : G} {c : G'} (hc : Commute c (j γ)) (h : θ c * c = 1) :
    ∃ k, Commute k (j γ) ∧ (θ k)⁻¹ * k = c := by
  obtain ⟨k, e, hk⟩ := W.h90 c h
  exact ⟨k, (hk _ hc.symm).symm, e⟩
theorem Tw.twisted_orbit_proper_of_norm_eq {γ : G} (hγ : R γ) {δ : G'} (h1 : Commute δ (j γ)) (h2 : θ δ * δ = j γ) :
    IsTwistedConjProperMod (j.comp (ElementCentralizer γ).subtype) θ δ := by
  intro Q hQ
  have mem := fun {a : G'} (h : Commute a (j γ)) => (Subgroup.mem_centralizer_singleton_iff.2 h.eq : a ∈ ElementCentralizer (j γ))
  have unm := fun {a : G'} (h : a ∈ ElementCentralizer (j γ)) => (Subgroup.mem_centralizer_singleton_iff.1 h : a * j γ = j γ * a)
  have cθ := W.cθ
  let N : G' → G' := fun c => θ c * c
  have Nc : Continuous N := by fun_prop
  have hδ : δ ∈ ElementCentralizer (j γ) := mem h1
  obtain ⟨C1, hC1, h1C⟩ := W.pr γ hγ _ (hQ.image Nc)
  let f2 : G' × G' → G' := fun p => θ p.1 * p.2 * p.1⁻¹ * δ⁻¹
  have hf2 : Continuous f2 := by fun_prop
  have clT : IsClosed (ElementCentralizer (j γ) : Set G') := Set.isClosed_centralizer _
  obtain ⟨C3, hC3, hC3T, h3⟩ := lift_tw (ElementCentralizer (j γ)) clT (fun a ha b hb => W.cm hγ ha hb) θ cθ
    (fun t ht => mem (W.θT (Commute.eq (unm ht)))) N Nc
    (fun c hc h => by
      obtain ⟨k, a, b⟩ := W.hilbert90_centralizer (γ := γ) (unm hc) h
      exact ⟨k, mem a, b⟩)
    (fun t _ => by simp only [N, map_mul, map_inv, W.θθ]; group)
    (f2 '' (C1 ×ˢ Q)) ((hC1.prod hQ).image hf2)
  refine ⟨(fun p : G' × G' => p.1 * p.2) '' (C3 ×ˢ C1), (hC3.prod hC1).image continuous_mul, fun x hx => ?_⟩
  have hxN : (id x)⁻¹ * j γ * x ∈ N '' Q := ⟨_, hx, by
    simp only [N, map_mul, map_inv, W.θθ, id]
    rw [← h2]; group⟩
  obtain ⟨t, q, hq, rfl⟩ := h1C x hxN
  have htd : (t : G') * δ = δ * t := W.cm hγ t.2 hδ
  have hQ2 : (θ t)⁻¹ * t ∈ f2 '' (C1 ×ˢ Q) := ⟨(q, _), ⟨hq, hx⟩, by
    simp only [f2, Subgroup.coe_subtype, map_mul]
    calc _ = (θ t)⁻¹ * (δ * t) * δ⁻¹ := by group
      _ = _ := by rw [← htd]; group⟩
  obtain ⟨c, hc3, hce⟩ := h3 t t.2 hQ2
  have hcT := hC3T hc3
  have hθt : θ t ∈ ElementCentralizer (j γ) := mem (W.θT (Commute.eq (unm t.2)))
  have hθc : θ c ∈ ElementCentralizer (j γ) := mem (W.θT (Commute.eq (unm hcT)))
  have hfix : θ (c⁻¹ * t) = c⁻¹ * t := by
    rw [map_mul, map_inv]
    exact tw_aux (W.cm hγ hθc hθt) (W.cm hγ t.2 hθc) (W.cm hγ t.2 hθt) hce
  obtain ⟨z, hz⟩ := W.fix _ hfix
  have hzT : j z ∈ ElementCentralizer (j γ) := hz ▸ (ElementCentralizer (j γ)).mul_mem ((ElementCentralizer _).inv_mem hcT) t.2
  have hzγ : z ∈ ElementCentralizer γ := Subgroup.mem_centralizer_singleton_iff.2 (W.ce.injective (by
    rw [map_mul, map_mul]; exact unm hzT))
  refine ⟨⟨z, hzγ⟩, c * q, ⟨(c, q), ⟨hc3, hq⟩, rfl⟩, ?_⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hz]
  rw [← mul_assoc, ← W.cm hγ hcT ((ElementCentralizer _).mul_mem ((ElementCentralizer _).inv_mem hcT) t.2), mul_inv_cancel_left]
theorem Tw.tp : TwistedCentraliserProperties j θ 2 R := by
  refine ⟨W.ce, fun γ hγ δ h1 h2 => ?_⟩
  rw [nrm2] at h2
  have mem := fun {a : G'} (h : Commute a (j γ)) => (Subgroup.mem_centralizer_singleton_iff.2 h.eq : a ∈ ElementCentralizer (j γ))
  refine ⟨W.twisted_orbit_proper_of_norm_eq hγ h1 h2, fun t ht => ?_, fun δ' h1' h2' => ?_⟩
  · have : Commute (j t) (j γ) := (Subgroup.mem_centralizer_singleton_iff.1 ht : t * γ = γ * t) |> fun e =>
      (show Commute t γ from e).map j
    exact W.cm' γ hγ _ _ h1 this
  · rw [nrm2] at h2'
    have cd := W.cm' γ hγ _ _ h1 h1'
    have c1 := W.θT h1
    have c2 := W.θT h1'
    have s1 : Commute (δ⁻¹ * δ') (j γ) := (h1.inv_left).mul_left h1'
    have e : θ (δ⁻¹ * δ') * (δ⁻¹ * δ') = 1 := by
      have a1 : Commute (θ δ') δ := W.cm' γ hγ _ _ c2 h1
      have a2 : Commute (θ δ') δ⁻¹ := a1.inv_right
      rw [map_mul, map_inv]
      calc (θ δ)⁻¹ * θ δ' * (δ⁻¹ * δ') = (θ δ)⁻¹ * (θ δ' * δ⁻¹) * δ' := by group
        _ = (θ δ)⁻¹ * (δ⁻¹ * θ δ') * δ' := by rw [a2.eq]
        _ = (θ δ * δ)⁻¹ * θ δ' * δ' := by
          rw [W.cm' γ hγ _ _ c1 h1 |>.eq]; group
        _ = (θ δ * δ)⁻¹ * (θ δ' * δ') := by group
        _ = 1 := by rw [h2, h2']; group
    obtain ⟨k, ck, ek⟩ := W.hilbert90_centralizer s1 e
    refine ⟨k, ck, ?_⟩
    have a3 : Commute δ (θ k)⁻¹ := (W.cm' γ hγ _ _ h1 (W.θT ck)).inv_right
    calc δ' = δ * (δ⁻¹ * δ') := by group
      _ = δ * (θ k)⁻¹ * k := by rw [← ek]; group
      _ = _ := by rw [a3.eq]
end tp
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula SimpleTraceFormula.Desc
section push
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G']
structure IsEquivariantProperOnSupport (j : G →* G') (e : G' → G) (B : G' → NNReal) : Prop where
  ce : IsClosedEmbedding j
  mB : Measurable B
  me : Measurable e
  inv : ∀ g x, B (j g * x) = B x
  eq : ∀ g x, B x ≠ 0 → e (j g * x) = g * e x
  cpt : ∀ K, IsCompact K → ∃ K', IsCompact K' ∧ ∀ x, B x ≠ 0 → e x ∈ K → x ∈ K'
  bd : ∃ c, ∀ x, B x ≤ c
  pos : ∃ V : Set G', IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, B x ≠ 0
variable {j : G →* G'} {e : G' → G} {B : G' → NNReal} (P : IsEquivariantProperOnSupport j e B) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ']
def dm (B : G' → NNReal) (μ' : Measure G') : Measure G' := μ'.withDensity fun x => (B x : ℝ≥0∞)
include P
theorem IsEquivariantProperOnSupport.mB' : Measurable fun x => (B x : ℝ≥0∞) := P.mB.coe_nnreal_ennreal
theorem IsEquivariantProperOnSupport.map_mul_left_descentMeasure (g : G) : (dm B μ').map (j g * ·) = dm B μ' := by
  have mL : Measurable (j g * · : G' → G') := measurable_const_mul _
  ext S hS
  rw [Measure.map_apply mL hS, dm, withDensity_apply _ (mL hS), withDensity_apply _ hS]
  have := (measurePreserving_mul_left μ' (j g)).setLIntegral_comp_preimage hS P.mB'
  rw [← this]
  simp only [P.inv]
theorem IsEquivariantProperOnSupport.left (g : G) : ((dm B μ').map e).map (g * ·) = (dm B μ').map e := by
  have mL : Measurable (j g * · : G' → G') := measurable_const_mul _
  have mL' : Measurable (g * · : G → G) := measurable_const_mul _
  conv_rhs => rw [← P.map_mul_left_descentMeasure μ' g]
  rw [Measure.map_map mL' P.me, Measure.map_map P.me mL]
  refine Measure.map_congr ?_
  refine (ae_withDensity_iff P.mB').2 (.of_forall fun x hx => ?_)
  have : B x ≠ 0 := by simpa using hx
  simp [P.eq g x this]
theorem IsEquivariantProperOnSupport.fin (K : Set G) (hK : IsCompact K) : (dm B μ').map e K < ⊤ := by
  obtain ⟨K', cK', h⟩ := P.cpt K hK
  obtain ⟨c, hc⟩ := P.bd
  have mK := hK.measurableSet
  rw [Measure.map_apply P.me mK, dm, withDensity_apply _ (P.me mK), ← lintegral_indicator (P.me mK)]
  calc _ ≤ ∫⁻ x, K'.indicator (fun _ => (c : ℝ≥0∞)) x ∂μ' := lintegral_mono fun x => by
        by_cases hx : x ∈ e ⁻¹' K
        · by_cases h0 : B x = 0
          · simp [Set.indicator, hx, h0]
          · have := h x h0 hx
            simp [Set.indicator, hx, this, hc x]
        · simp [Set.indicator, hx]
    _ = c * μ' K' := by rw [lintegral_indicator_const cK'.measurableSet]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) cK'.measure_lt_top
theorem IsEquivariantProperOnSupport.ex : ∃ C : NNReal, C ≠ 0 ∧ (dm B μ').map e = C • μ := by
  have : ((dm B μ').map e).IsMulLeftInvariant := ⟨fun g => P.left μ' g⟩
  have : IsFiniteMeasureOnCompacts ((dm B μ').map e) := ⟨fun K hK => P.fin μ' K hK⟩
  have hc := Measure.isMulLeftInvariant_eq_smul ((dm B μ').map e) μ
  refine ⟨_, fun h0 => ?_, hc⟩
  rw [h0, zero_smul, Measure.map_eq_zero_iff P.me.aemeasurable] at hc
  obtain ⟨V, oV, nV, hV⟩ := P.pos
  have h1 : dm B μ' V = 0 := by rw [hc]; rfl
  rw [dm, withDensity_apply_eq_zero' P.mB'.aemeasurable] at h1
  have : {x | (B x : ℝ≥0∞) ≠ 0} ∩ V = V := Set.inter_eq_right.2 fun x hx => by simpa using hV x hx
  rw [this] at h1
  exact (oV.measure_pos μ' nV).ne' h1
end push
section oi
theorem map_wd {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) {e : X → Y} (he : Measurable e)
    {a : Y → ℝ≥0∞} (ha : Measurable a) : (m.withDensity (a ∘ e)).map e = (m.map e).withDensity a := by
  ext S hS
  rw [Measure.map_apply he hS, withDensity_apply _ (he hS), withDensity_apply _ hS, setLIntegral_map hS ha he]
  rfl
variable {G G' T : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G'] [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T]
variable {j : G →* G'} {e : G' → G} {B : G' → NNReal} (P : IsEquivariantProperOnSupport j e B) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ']
  (ν : Measure T) [IsTwoSidedHaarMeasure ν] (i : T →* G) (hi : IsClosedEmbedding i)
theorem IsEquivariantProperOnSupport.oi (P : IsEquivariantProperOnSupport j e B) (hi : IsClosedEmbedding i) {C : NNReal} (hC : (dm B μ').map e = C • μ) (F : G → ℂ)
    (mF : Measurable F) (iF : Inv i F) :
    ∫ x, (B x : ℂ) * F (e x) ∂qm (j.comp i) ν μ' = C * ∫ x, F x ∂qm i ν μ := by
  have hj : IsClosedEmbedding (j.comp i) := P.ce.comp hi
  have mB := P.mB'
  obtain ⟨a, ha⟩ := (qm' _ _ ν μ i hi).1
  obtain ⟨a', ha'⟩ := (qm' _ _ ν μ' (j.comp i) hj).1
  let a2 : G' → ℝ≥0∞ := fun x => if B x ≠ 0 then a (e x) else a' x
  have mS : MeasurableSet {x | B x ≠ 0} := (P.mB (measurableSet_singleton 0)).compl
  have ma2 : Measurable a2 := Measurable.ite mS (ha.1.comp P.me) ha'.1
  have b2 : IsBruhatFunction (j.comp i) ν a2 := ⟨ma2, fun x => by
    by_cases hx : B x = 0
    · simpa [a2, P.inv, hx] using ha'.2 x
    · simpa [a2, P.inv, hx, P.eq _ _ hx] using ha.2 (e x)⟩
  let F' : G' → ℂ := fun x => (B x : ℂ) * F (e x)
  have mF' : Measurable F' := (Complex.measurable_ofReal.comp (measurable_coe_nnreal_real.comp P.mB)).mul (mF.comp P.me)
  have iF' : Inv (j.comp i) F' := fun t x => by
    by_cases hx : B x = 0
    · simp [F', P.inv, hx]
    · simp [F', P.inv, P.eq _ _ hx, iF t (e x)]
  have h1 := (((qm' _ _ ν μ' _ hj).2.1 a2 b2).2 F' mF' iF').2
  have h2 := (((qm' _ _ ν μ _ hi).2.1 a ha).2 F mF iF).2
  rw [h1, h2]
  have e1 : ∫ x, F' x ∂μ'.withDensity a2 = ∫ x, F (e x) ∂(μ'.withDensity a2).withDensity fun x => (B x : ℝ≥0∞) := by
    rw [integral_withDensity_eq_integral_smul P.mB]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [F', NNReal.smul_def]
  have e2 : (μ'.withDensity a2).withDensity (fun x => (B x : ℝ≥0∞)) = (dm B μ').withDensity (a ∘ e) := by
    rw [dm, ← withDensity_mul _ ma2 mB, ← withDensity_mul _ mB (ha.1.comp P.me)]
    congr 1
    ext x
    by_cases hx : B x = 0
    · simp [hx]
    · simp [a2, hx, mul_comm]
  rw [e1, e2, ← integral_map_of_stronglyMeasurable P.me mF.stronglyMeasurable, map_wd _ P.me ha.1, hC]
  rw [show (C • μ) = (C : ℝ≥0∞) • μ from rfl, withDensity_smul_measure]
  rw [integral_smul_measure]
  simp [Complex.real_smul]
end oi
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ENNReal Classical
open MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula SimpleTraceFormula.Desc
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G']
structure Dg (j : G →* G') (θ : G' →* G') (R : G → Prop) (J0 U : Set G) : Prop where
  W : Tw j θ R
  cm : ∀ γ, R γ → ∀ a b, Commute a γ → Commute b γ → Commute a b
  cj : ∀ γ, R γ → ∀ t γ', t⁻¹ * j γ * t = j γ' → ∃ h, γ' = h⁻¹ * γ * h
  rt : ∀ w ∈ U, ∃ v ∈ J0, v * v = w
  tor : ∀ v v' : G, Commute v v' → (∃ h, h⁻¹ * v * h ∈ J0) → (∃ h, h⁻¹ * v' * h ∈ J0) → v * v = v' * v' → v = v'
structure IsLeftActionSlice (j : G →* G') (S : Set G') (e : G' → G) (B : G' → NNReal) : Prop where
  s1 : ∀ x, B x ≠ 0 → (j (e x))⁻¹ * x ∈ S
  s2 : ∀ g, ∀ s ∈ S, e (j g * s) = g
structure IsTwistedDescentFunction (j : G →* G') (θ : G' →* G') (J0 : Set G) (S : Set G') (B : G' → NNReal) (f : G → ℂ) (φ : G' → ℂ) : Prop where
  a : ∀ u ∈ J0, ∀ s ∈ S, B s ≠ 0 → φ ((θ s)⁻¹ * j u * s) = B s * f (u * u)
  b : ∀ y, φ y ≠ 0 → ∃ u ∈ J0, ∃ s ∈ S, y = (θ s)⁻¹ * j u * s ∧ φ y = B s * f (u * u)
variable {j : G →* G'} {θ : G' →* G'} {R : G → Prop} {J0 U : Set G} (D : Dg j θ R J0 U)
include D
theorem Dg.nt (δ x : G') : θ ((θ x)⁻¹ * δ * x) * ((θ x)⁻¹ * δ * x) = x⁻¹ * (θ δ * δ) * x := by
  simp only [map_mul, map_inv, D.W.θθ]; group
theorem Dg.nj (u : G) (s : G') : θ ((θ s)⁻¹ * j u * s) * ((θ s)⁻¹ * j u * s) = s⁻¹ * j (u * u) * s := by
  rw [D.nt, D.W.θj, map_mul]
theorem Dg.conjugation₂ {γ : G} (hγ : R γ) {δ x s : G'} {u : G} (h2 : θ δ * δ = j γ) (e : (θ x)⁻¹ * δ * x = (θ s)⁻¹ * j u * s) :
    (x * s⁻¹)⁻¹ * j γ * (x * s⁻¹) = j (u * u) ∧ ∃ h, u * u = h⁻¹ * γ * h := by
  have e1 := D.nj u s
  rw [← e, D.nt, h2] at e1
  have e2 : (x * s⁻¹)⁻¹ * j γ * (x * s⁻¹) = j (u * u) := by
    calc _ = s * (x⁻¹ * j γ * x) * s⁻¹ := by group
      _ = _ := by rw [e1]; group
  exact ⟨e2, D.cj γ hγ _ _ e2⟩
theorem Dg.red (g : G) (s : G') (u v : G) (h : j v = j g * j u * (j g)⁻¹) :
    (θ (j g * s))⁻¹ * j v * (j g * s) = (θ s)⁻¹ * j u * s := by
  rw [h, map_mul, D.W.θj]; group
theorem Dg.uq {γ : G} (hγ : R γ) {v u g : G} (hv : v * v = γ) (h0 : ∃ h, h⁻¹ * v * h ∈ J0) (hu : u ∈ J0)
    (e : u * u = g⁻¹ * γ * g) : g * u * g⁻¹ = v := by
  have p : (g * u * g⁻¹) * (g * u * g⁻¹) = γ := by
    calc _ = g * (u * u) * g⁻¹ := by group
      _ = _ := by rw [e]; group
  have c1 : Commute (g * u * g⁻¹) γ := by
    rw [← p]; exact (Commute.refl _).mul_right (Commute.refl _)
  have c2 : Commute v γ := by
    rw [← hv]; exact (Commute.refl _).mul_right (Commute.refl _)
  exact D.tor _ _ (D.cm γ hγ _ _ c1 c2) ⟨g, by simpa [mul_assoc] using hu⟩ h0 (p.trans hv.symm)
theorem Dg.key {γ : G} (hγ : R γ) {v u : G} (hv : v * v = γ) (h0 : ∃ h, h⁻¹ * v * h ∈ J0) (hu : u ∈ J0) {x s : G'}
    (e : (θ x)⁻¹ * j v * x = (θ s)⁻¹ * j u * s) : ∃ g, x = j g * s ∧ g⁻¹ * v * g = u := by
  have W := D.W
  have h2 : θ (j v) * j v = j γ := by rw [W.θj, ← map_mul, hv]
  obtain ⟨e1, g, hg⟩ := D.conjugation₂ hγ h2 e
  set t := x * s⁻¹ with ht
  have e0 : (θ t)⁻¹ * j v * t = j u := by
    rw [ht, map_mul, map_inv]
    calc _ = θ s * ((θ x)⁻¹ * j v * x) * s⁻¹ := by group
      _ = _ := by rw [e]; group
  have c1 : Commute (t * (j g)⁻¹) (j γ) := by
    rw [hg, map_mul, map_mul, map_inv] at e1
    show t * (j g)⁻¹ * j γ = j γ * (t * (j g)⁻¹)
    calc t * (j g)⁻¹ * j γ = t * ((j g)⁻¹ * j γ * j g) * (j g)⁻¹ := by group
      _ = _ := by rw [← e1]; group
  have cv : Commute v γ := by
    rw [← hv]; exact (Commute.refl _).mul_right (Commute.refl _)
  have c2 := W.cm' γ hγ _ _ c1 (cv.map j)
  have uq := D.uq hγ hv h0 hu hg
  have e2 : j g * j u * (j g)⁻¹ = j v := by rw [← map_inv, ← map_mul, ← map_mul, uq]
  obtain ⟨z, hz⟩ := W.fix (t * (j g)⁻¹) (by
    rw [map_mul, map_inv, W.θj]
    have e3 : θ t = j v * t * (j u)⁻¹ := by rw [← e0]; group
    calc θ t * (j g)⁻¹ = j v * (t * (j g)⁻¹) * (j g * (j u)⁻¹ * (j g)⁻¹) := by rw [e3]; group
      _ = j v * (t * (j g)⁻¹) * (j v)⁻¹ := by rw [← e2]; group
      _ = _ := by rw [← c2.eq]; group)
  have c3 : z * v = v * z := W.ce.injective (by rw [map_mul, map_mul, hz, c2.eq])
  refine ⟨z * g, by rw [map_mul, hz, ht]; group, ?_⟩
  rw [show (z * g)⁻¹ * v * (z * g) = g⁻¹ * z⁻¹ * (v * z) * g by group, ← c3,
    show g⁻¹ * z⁻¹ * (z * v) * g = g⁻¹ * v * g by group, ← uq]
  group
variable {S : Set G'} {e : G' → G} {B : G' → NNReal} {f : G → ℂ} {φ : G' → ℂ}
  (P : IsEquivariantProperOnSupport j e B) (L : IsLeftActionSlice j S e B) (Q : IsTwistedDescentFunction j θ J0 S B f φ) (fU : ∀ g, f g ≠ 0 → g ∈ U)
include P L Q fU
theorem Dg.pt {γ : G} (hγ : R γ) {v : G} (hv : v * v = γ) (h0 : ∃ h, h⁻¹ * v * h ∈ J0) (x : G') :
    φ ((θ x)⁻¹ * j v * x) = B x * f ((e x)⁻¹ * γ * e x) := by
  by_cases hy : φ ((θ x)⁻¹ * j v * x) = 0
  · rw [hy]
    by_contra hc
    have hB : B x ≠ 0 := fun h => hc (by simp [h])
    have hF : f ((e x)⁻¹ * γ * e x) ≠ 0 := fun h => hc (by simp [h])
    obtain ⟨u, hu, hue⟩ := D.rt _ (fU _ hF)
    have uq := D.uq hγ hv h0 hu hue
    have hs := L.s1 x hB
    set s := (j (e x))⁻¹ * x with hs'
    have hx : x = j (e x) * s := by rw [hs']; group
    have hBs : B s ≠ 0 := by rw [hx, P.inv] at hB; exact hB
    have := Q.a u hu s hs hBs
    have e1 := D.red (e x) s u v (by rw [← map_inv, ← map_mul, ← map_mul, uq])
    rw [← hx] at e1
    rw [← e1, hy, hue] at this
    exact (mul_ne_zero (by simpa using hBs) hF) this.symm
  · obtain ⟨u, hu, s, hs, ey, eφ⟩ := Q.b _ hy
    obtain ⟨g, rfl, hg⟩ := D.key hγ hv h0 hu ey
    rw [eφ, L.s2 g s hs, P.inv, ← hv, ← hg]
    congr 2
    group
theorem Dg.om (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ'] {C : NNReal} (hC : (dm B μ').map e = C • μ)
    (cf : Continuous f) (cφ : Continuous φ) : OrbitalIntegralsMatch j θ 2 μ μ' R (C : ℂ) φ f := by
  intro γ hγ
  have W := D.W
  have root : (∃ g, f (g⁻¹ * γ * g) ≠ 0) → ∃ v, v * v = γ ∧ ∃ h, h⁻¹ * v * h ∈ J0 := fun ⟨g, hg⟩ => by
    obtain ⟨w, hw, e⟩ := D.rt _ (fU _ hg)
    refine ⟨g * w * g⁻¹, ?_, g, by simpa [mul_assoc] using hw⟩
    calc _ = g * (w * w) * g⁻¹ := by group
      _ = _ := by rw [e]; group
  have cv : ∀ v, v * v = γ → Commute (j v) (j γ) ∧ nrm θ 2 (j v) = j γ := fun v hv => by
    have : Commute v γ := by
      rw [← hv]; exact (Commute.refl _).mul_right (Commute.refl _)
    exact ⟨this.map j, by rw [nrm2, W.θj, ← map_mul, hv]⟩
  refine ⟨fun δ h1 h2 ν hν => ?_, fun h => ?_⟩
  · by_cases hg : ∃ g, f (g⁻¹ * γ * g) ≠ 0
    · obtain ⟨v, hv, h0⟩ := root hg
      obtain ⟨k, ck, rfl⟩ := (W.tp.2 γ hγ _ (cv v hv).1 (cv v hv).2).2.2 δ h1 h2
      have cT : IsClosed (ElementCentralizer γ : Set G) := Set.isClosed_centralizer _
      have := LG.sub _ cT
      have mc : ∀ t : ElementCentralizer γ, Commute t.1 γ := fun t => Subgroup.mem_centralizer_singleton_iff.1 t.2
      have cc : ∀ a ∈ ElementCentralizer γ, ∀ b ∈ ElementCentralizer γ, a * b = b * a := fun a ha b hb =>
        D.cm γ hγ _ _ (Subgroup.mem_centralizer_singleton_iff.1 ha) (Subgroup.mem_centralizer_singleton_iff.1 hb)
      have : IsTwoSidedHaarMeasure ν := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (cc _ x.2 _ y.2)
      have cj' : ∀ t ∈ ElementCentralizer γ, Commute (j t) (j γ) := fun t ht =>
        (show Commute t γ from Subgroup.mem_centralizer_singleton_iff.1 ht).map j
      rw [omB G G' μ' j θ φ γ (j v) k ν W.ce W.cθ W.θj cφ cT cc hν
        (fun t ht => W.cm' γ hγ _ _ (cv v hv).1 (cj' t ht)) (fun t ht => W.cm' γ hγ _ _ ck (cj' t ht))]
      let F : G → ℂ := fun x => f (x⁻¹ * γ * x)
      have := P.oi μ μ' ν (ElementCentralizer γ).subtype cT.isClosedEmbedding_subtypeVal hC F (cf.comp (by fun_prop)).measurable fun t x => by
        simp only [F, Subgroup.subtype_apply]
        rw [show (t * x)⁻¹ * γ * (t * x) = x⁻¹ * (t : G)⁻¹ * (γ * t) * x by group, ← (mc t).eq]
        congr 1; group
      simp only [TwistedOrbitalIntegral₂, id, D.pt P L Q fU hγ hv h0]
      exact this
    · have h3 : ∀ x, φ ((θ x)⁻¹ * δ * x) = 0 := fun x => by
        by_contra hc
        obtain ⟨u, hu, s, hs, ey, eφ⟩ := Q.b _ hc
        rw [nrm2] at h2
        obtain ⟨-, h, hh⟩ := D.conjugation₂ hγ h2 ey
        refine hg ⟨h, fun z => hc ?_⟩
        rw [eφ, hh, z, mul_zero]
      have h4 : ∀ x, f (x⁻¹ * γ * x) = 0 := fun x => not_not.1 fun z => hg ⟨x, z⟩
      simp [TwistedOrbitalIntegral₂, h3, h4]
  · obtain ⟨v, hv, -⟩ := root h
    exact ⟨_, cv v hv⟩
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical
open Filter MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula
section cx
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A'] (X : Cx A A')
theorem Cx.c_zero : X.c 0 = 0 := map_zero _
theorem Cx.re_c' (a : A) : X.re (X.c a) = a := by simpa [X.c_zero] using X.re_c a 0
theorem Cx.im_c' (a : A) : X.im (X.c a) = 0 := by simpa [X.c_zero] using X.im_c a 0
theorem Cx.c_mul_dec (a : A) (y : A') : X.c a * y = X.c (a * X.re y) + X.I * X.c (a * X.im y) := by
  conv_lhs => rw [← X.dec y]
  rw [mul_add, X.c_mul, X.c_mul, ← mul_assoc, ← mul_assoc, X.I_mul]
theorem Cx.re_mul (a : A) (y : A') : X.re (X.c a * y) = a * X.re y := by rw [X.c_mul_dec, X.re_c]
theorem Cx.im_mul (a : A) (y : A') : X.im (X.c a * y) = a * X.im y := by rw [X.c_mul_dec, X.im_c]
def Cx.cH : A →* A' := { toFun := X.c, map_one' := X.c_one, map_mul' := X.c_mul }
theorem Cx.c_unit {a : A} (h : IsUnit a) : IsUnit (X.c a) := h.map X.cH
theorem ext_smooth {g : A' → A × A} {W' : Set A'} (oW : IsOpen W') (hW : ∀ y ∈ W', ContDiffAt ℝ ∞ g y ∧ X.Φ (g y) = y)
    {ψ : A × A → ℂ} (cψ : ContDiff ℝ ∞ ψ) {K : Set (A × A)} (cK : IsCompact K)
    (hK : ∀ p ∈ K, X.Φ p ∈ W' ∧ ContinuousAt X.Φ p) (sK : ∀ p, ψ p ≠ 0 → p ∈ K) :
    ContDiff ℝ ∞ fun y => if y ∈ W' then ψ (g y) else 0 := by
  have cI : IsCompact (X.Φ '' K) := cK.image_of_continuousOn fun p hp => (hK p hp).2.continuousWithinAt
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ W'
  · refine ContDiffAt.congr_of_eventuallyEq (cψ.contDiffAt.comp y (hW y hy).1) ?_
    filter_upwards [oW.mem_nhds hy] with z hz
    simp [hz]
  · have hy' : y ∉ X.Φ '' K := fun ⟨p, hp, e⟩ => hy (e ▸ (hK p hp).1)
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ))) ?_
    filter_upwards [cI.isClosed.isOpen_compl.mem_nhds hy'] with z hz
    by_cases h1 : z ∈ W'
    · simp only [h1, if_true]
      by_contra h2
      exact hz ⟨g z, sK _ h2, (hW z h1).2⟩
    · simp [h1]
end cx
section ifc
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A'] {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G']
  [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
structure IsUnitGroupRealisation (X : Cx A A') (j : G →* G') (θ : G' →* G') (P : G →* A) (P' : G' →* A') : Prop where
  oP : IsOpenEmbedding P
  oP' : IsOpenEmbedding P'
  uP : ∀ a, IsUnit a → ∃ g, P g = a
  uP' : ∀ a, IsUnit a → ∃ g, P' g = a
  jP : ∀ g, P' (j g) = X.c (P g)
  θP : ∀ y, P' (θ y) = X.c (X.re (P' y)) - X.I * X.c (X.im (P' y))
variable {X : Cx A A'} {j : G →* G'} {θ : G' →* G'} {P : G →* A} {P' : G' →* A'} (I : IsUnitGroupRealisation X j θ P P')
section
variable (X P P')
def rr (x : G') : A := X.re (P' x)
def Mx (x : G') : A := Ring.inverse (rr X P' x) * X.im (P' x)
def ee (x : G') : G := if IsUnit (rr X P' x) then Function.invFun P (rr X P' x) else 1
def BB (b : A → NNReal) (x : G') : NNReal := if IsUnit (rr X P' x) then b (Mx X P' x) else 0
end
include I
theorem IsUnitGroupRealisation.pu (g : G) : IsUnit (P g) := (Group.isUnit g).map P
theorem IsUnitGroupRealisation.pu' (g : G') : IsUnit (P' g) := (Group.isUnit g).map P'
theorem IsUnitGroupRealisation.P_e {x : G'} (h : IsUnit (rr X P' x)) : P (ee X P P' x) = rr X P' x := by
  simp only [ee, h, if_true]
  exact Function.invFun_eq (I.uP _ h)
theorem IsUnitGroupRealisation.r_j (g : G) (x : G') : rr X P' (j g * x) = P g * rr X P' x := by
  simp only [rr, map_mul, I.jP, X.re_mul]
theorem IsUnitGroupRealisation.i_j (g : G) (x : G') : X.im (P' (j g * x)) = P g * X.im (P' x) := by
  simp only [map_mul, I.jP, X.im_mul]
theorem IsUnitGroupRealisation.u_j (g : G) (x : G') : IsUnit (rr X P' (j g * x)) ↔ IsUnit (rr X P' x) := by
  obtain ⟨u, hu⟩ := I.pu g
  rw [I.r_j, ← hu, Units.isUnit_units_mul]
theorem IsUnitGroupRealisation.M_j (g : G) {x : G'} (h : IsUnit (rr X P' x)) : Mx X P' (j g * x) = Mx X P' x := by
  obtain ⟨u, hu⟩ := I.pu g
  obtain ⟨v, hv⟩ := h
  simp only [Mx, I.r_j, I.i_j, ← hu, ← hv]
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit]
  simp [mul_assoc]
theorem IsUnitGroupRealisation.e_j (g : G) {x : G'} (h : IsUnit (rr X P' x)) : ee X P P' (j g * x) = g * ee X P P' x :=
  I.oP.injective (by rw [I.P_e ((I.u_j g x).2 h), map_mul, I.P_e h, I.r_j])
theorem IsUnitGroupRealisation.oΩ : IsOpen {x : G' | IsUnit (rr X P' x)} :=
  Units.isOpen.preimage (X.re.continuous.comp I.oP'.continuous)
theorem IsUnitGroupRealisation.cM : ContinuousOn (Mx X P') {x : G' | IsUnit (rr X P' x)} := fun x hx => by
  obtain ⟨v, hv⟩ := hx
  have c0 : Continuous (rr X P') := X.re.continuous.comp I.oP'.continuous
  have c1 : ContinuousAt Ring.inverse (rr X P' x) := hv ▸ NormedRing.inverse_continuousAt v
  exact ((c1.comp c0.continuousAt).mul (X.im.continuous.comp I.oP'.continuous).continuousAt).continuousWithinAt
theorem IsUnitGroupRealisation.ce : ContinuousOn (ee X P P') {x : G' | IsUnit (rr X P' x)} := by
  rw [I.oP.isInducing.continuousOn_iff]
  have c0 : Continuous (rr X P') := X.re.continuous.comp I.oP'.continuous
  exact c0.continuousOn.congr fun x hx => I.P_e hx
theorem IsUnitGroupRealisation.Pu_ee_BB (ce : IsClosedEmbedding j) {b : A → NNReal} (cb : Continuous b) {Kb : Set A} (cKb : IsCompact Kb)
    (hb : ∀ m, b m ≠ 0 → m ∈ Kb) (uKb : ∀ m ∈ Kb, IsUnit (1 + X.I * X.c m)) (b0 : b 0 ≠ 0) :
    IsEquivariantProperOnSupport j (ee X P P') (BB X P' b) := by
  have mΩ := I.oΩ.measurableSet
  have nz : ∀ {x}, BB X P' b x ≠ 0 → IsUnit (rr X P' x) ∧ b (Mx X P' x) ≠ 0 := fun {x} h => by
    by_cases hx : IsUnit (rr X P' x)
    · simp only [BB, hx, if_true] at h; exact ⟨hx, h⟩
    · simp [BB, hx] at h
  refine ⟨ce, ?_, ?_, fun g x => ?_, fun g x h => I.e_j g (nz h).1, fun K hK => ?_, ?_, ?_⟩
  · have := (cb.comp_continuousOn I.cM).measurable_piecewise (continuousOn_const (c := (0 : NNReal))) mΩ
    convert this using 1
    ext x
    by_cases hx : IsUnit (rr X P' x) <;> simp [BB, Set.piecewise, hx]
  · have := I.ce.measurable_piecewise (continuousOn_const (c := (1 : G))) mΩ
    convert this using 1
    ext x
    by_cases hx : IsUnit (rr X P' x) <;> simp [ee, Set.piecewise, hx]
  · by_cases hx : IsUnit (rr X P' x)
    · simp [BB, I.u_j, hx, I.M_j g hx]
    · simp [BB, I.u_j, hx]
  · let Z : Set A' := (fun p : A × A => X.c p.1 * (1 + X.I * X.c p.2)) '' ((P '' K) ×ˢ Kb)
    have cZ : IsCompact Z := ((hK.image I.oP.continuous).prod cKb).image (by fun_prop)
    have sZ : Z ⊆ Set.range P' := by
      rintro _ ⟨⟨_, m⟩, ⟨⟨k, -, rfl⟩, hm⟩, rfl⟩
      exact I.uP' _ ((X.c_unit (I.pu k)).mul (uKb m hm))
    refine ⟨P' ⁻¹' Z, ?_, fun x hB he => ?_⟩
    · rw [I.oP'.isInducing.isCompact_iff, Set.image_preimage_eq_of_subset sZ]; exact cZ
    · obtain ⟨hu, hm⟩ := nz hB
      refine ⟨(P (ee X P P' x), Mx X P' x), ⟨⟨_, he, rfl⟩, hb _ hm⟩, ?_⟩
      simp only [I.P_e hu]
      rw [mul_add, mul_one, ← mul_assoc, ← X.I_mul, mul_assoc, ← X.c_mul, Mx, ← mul_assoc, Ring.mul_inverse_cancel _ hu,
        one_mul]
      exact X.dec _
  · obtain ⟨c, hc⟩ := (cKb.image cb).bddAbove
    refine ⟨c, fun x => ?_⟩
    by_cases h0 : BB X P' b x = 0
    · rw [h0]; exact zero_le
    · simp only [BB, (nz h0).1, if_true]
      exact hc ⟨_, hb _ (nz h0).2, rfl⟩
  · have e1 : rr X P' (1 : G') = 1 := by simp [rr, ← X.c_one, X.re_c']
    have e2 : Mx X P' (1 : G') = 0 := by simp [Mx, ← X.c_one, X.im_c']
    refine ⟨{x | IsUnit (rr X P' x)} ∩ Mx X P' ⁻¹' {m | b m ≠ 0}, I.cM.isOpen_inter_preimage I.oΩ (isOpen_ne.preimage cb),
      ⟨1, ?_, ?_⟩, fun x hx => ?_⟩
    · show IsUnit (rr X P' (1 : G')); rw [e1]; exact isUnit_one
    · show b (Mx X P' (1 : G')) ≠ 0; rw [e2]; exact b0
    · have : IsUnit (rr X P' x) := hx.1
      simp only [BB, this, if_true]
      exact hx.2
theorem IsUnitGroupRealisation.sl (b : A → NNReal) : IsLeftActionSlice j {s | rr X P' s = 1} (ee X P P') (BB X P' b) := by
  refine ⟨fun x h => ?_, fun g s hs => ?_⟩
  · have hu : IsUnit (rr X P' x) := by
      by_contra hx
      simp [BB, hx] at h
    show rr X P' _ = 1
    rw [← map_inv, I.r_j, ← I.P_e hu, ← map_mul]; simp
  · have hs' : rr X P' s = 1 := hs
    have e1 : rr X P' (j g * s) = P g := by rw [I.r_j, hs', mul_one]
    exact I.oP.injective (by rw [I.P_e (e1 ▸ I.pu g), e1])
end ifc
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical
open Filter MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula
section
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A']
structure Lc (X : Cx A A') (g : A' → A × A) (W' : Set A') (ρ : ℝ) : Prop where
  oW : IsOpen W'
  hW : ∀ y ∈ W', ContDiffAt ℝ ∞ g y ∧ X.Φ (g y) = y
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ 1 / 2
  gd : ∀ u m, ‖u - 1‖ ≤ ρ → ‖m‖ ≤ ρ → X.Φ (u, m) ∈ W' ∧ g (X.Φ (u, m)) = (u, m) ∧ ContinuousAt X.Φ (u, m)
  un : ∀ m, ‖m‖ ≤ ρ → ‖X.I * X.c m‖ < 1
theorem Cx.lc (X : Cx A A') : ∃ g W' ρ, Lc X g W' ρ := by
  obtain ⟨g, W', oW, -, hW, hev⟩ := X.lift
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 hev
  set t := ‖X.I‖ * ‖X.c‖ with ht
  have t0 : 0 ≤ t := by positivity
  set M := min (r / 2) (1 / 2 : ℝ) with hM
  have m0 : 0 < M := lt_min (half_pos r0) (by norm_num)
  have m1 : M ≤ r / 2 := min_le_left _ _
  have m2 : M ≤ 1 / 2 := min_le_right _ _
  have ρ0 : 0 < M / (1 + t) := div_pos m0 (by linarith)
  have ρle : M / (1 + t) ≤ M := div_le_self m0.le (by linarith)
  have ρt : M / (1 + t) * (1 + t) = M := div_mul_cancel₀ _ (by linarith)
  refine ⟨g, W', M / (1 + t), oW, hW, ρ0, ρle.trans m2, fun u m hu hm => hr ?_, fun m hm => ?_⟩
  · rw [Prod.dist_eq]
    simp only [dist_eq_norm, sub_zero]
    exact max_lt (by linarith) (by linarith)
  · calc ‖X.I * X.c m‖ ≤ ‖X.I‖ * ‖X.c m‖ := norm_mul_le _ _
      _ ≤ ‖X.I‖ * (‖X.c‖ * ‖m‖) := by gcongr; exact X.c.le_opNorm m
      _ = t * ‖m‖ := by rw [ht]; ring
      _ ≤ t * (M / (1 + t)) := by gcongr
      _ < 1 := by nlinarith
theorem one_sub_unit {x : A} (h : ‖x‖ < 1) : IsUnit (1 - x) := ⟨Units.oneSub x h, rfl⟩
theorem one_add_unit {x : A} (h : ‖x‖ < 1) : IsUnit (1 + x) := by
  simpa using one_sub_unit (x := -x) (by simpa using h)
theorem near_unit {u : A} (h : ‖u - 1‖ < 1) : IsUnit u := by
  simpa using one_add_unit (x := u - 1) h
theorem pow_bd {p q a : A} (h1 : p * q = 1) (h2 : q * p = 1) {ε : ℝ} (ha : ‖a‖ ≤ ε) (k : ℕ) :
    ‖(p * a * q) ^ k‖ ≤ (‖p‖ * ‖q‖ * (1 + ‖(1 : A)‖)) * ε ^ k := by
  have e : (p * a * q) ^ k = p * a ^ k * q := by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = p * a ^ k * (q * p) * a * q := by simp only [mul_assoc]
        _ = _ := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e]
  have e0 : 0 ≤ ε := (norm_nonneg _).trans ha
  calc _ ≤ ‖p‖ * ‖a ^ k‖ * ‖q‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ ‖p‖ * ((1 + ‖(1 : A)‖) * ε ^ k) * ‖q‖ := by
      gcongr
      exact (norm_pow_le_one_add_norm_one_mul a k).trans (by gcongr)
    _ = _ := by ring
variable [FiniteDimensional ℝ A]
def bu {ρ : ℝ} (h : 0 < ρ) (c : A) : ContDiffBump c := ⟨ρ / 2, ρ, half_pos h, half_lt_self h⟩
def bn {ρ : ℝ} (h : 0 < ρ) : A → NNReal := fun m => Real.toNNReal (bu h (0 : A) m)
def ps {ρ : ℝ} (h : 0 < ρ) (ft : A → ℂ) (p : A × A) : ℂ :=
  (bu h (1 : A) p.1 : ℂ) * (bu h (0 : A) p.2 : ℂ) * ft (p.1 * p.1)
theorem norm_sub_lt_of_bu_ne_zero {ρ : ℝ} (h : 0 < ρ) {c x : A} (hx : bu h c x ≠ 0) : ‖x - c‖ < ρ := by
  have : x ∈ Function.support (bu h c) := hx
  rw [ContDiffBump.support_eq] at this
  have h3 : dist x c < ρ := this
  rwa [dist_eq_norm] at h3
theorem coe_bn_eq_bu {ρ : ℝ} (h : 0 < ρ) (m : A) : (bn h m : ℝ) = bu h (0 : A) m :=
  Real.coe_toNNReal _ (ContDiffBump.nonneg _)
theorem norm_lt_of_bn_ne_zero {ρ : ℝ} (h : 0 < ρ) {m : A} (hm : bn h m ≠ 0) : ‖m‖ < ρ := by
  have : bu h (0 : A) m ≠ 0 := fun z => hm (by simp [bn, z])
  simpa using norm_sub_lt_of_bu_ne_zero h this
theorem bump_zero_ne_zero {ρ : ℝ} (h : 0 < ρ) : bn h (0 : A) ≠ 0 := by
  have : bu h (0 : A) 0 = 1 := ContDiffBump.one_of_mem_closedBall _ (by simpa [bu] using (half_pos h).le)
  simp [bn, this]
theorem continuous_bump_algebra {ρ : ℝ} (h : 0 < ρ) : Continuous (bn (A := A) h) :=
  continuous_real_toNNReal.comp (ContDiffBump.continuous _)
theorem ps_K {ρ : ℝ} (h : 0 < ρ) {ft : A → ℂ} {p : A × A} (hp : ps h ft p ≠ 0) :
    ‖p.1 - 1‖ < ρ ∧ ‖p.2‖ < ρ ∧ ft (p.1 * p.1) ≠ 0 := by
  have h1 : bu h (1 : A) p.1 ≠ 0 := fun z => hp (by simp [ps, z])
  have h2 : bu h (0 : A) p.2 ≠ 0 := fun z => hp (by simp [ps, z])
  exact ⟨norm_sub_lt_of_bu_ne_zero h h1, by simpa using norm_sub_lt_of_bu_ne_zero h h2, fun z => hp (by simp [ps, z])⟩
theorem contDiff_cutoffTransfer {ρ : ℝ} (h : 0 < ρ) {ft : A → ℂ} (cf : ContDiff ℝ ∞ ft) : ContDiff ℝ ∞ (ps h ft) := by
  have a1 : ContDiff ℝ ∞ fun p : A × A => (bu h (1 : A) p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((ContDiffBump.contDiff _).comp contDiff_fst)
  have a2 : ContDiff ℝ ∞ fun p : A × A => (bu h (0 : A) p.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((ContDiffBump.contDiff _).comp contDiff_snd)
  exact (a1.mul a2).mul (cf.comp (contDiff_fst.mul contDiff_fst))
end
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical
open Filter MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula
theorem orbitalMatching_scale_inv {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group G'] [TopologicalSpace G']
    [MeasurableSpace G'] {j : G →* G'} {θ : G' → G'} {d : ℕ} {μ : Measure G} {μ' : Measure G'} {R : G → Prop} {c : ℂ}
    {φ : G' → ℂ} {f : G → ℂ} (h : OrbitalIntegralsMatch j θ d μ μ' R c φ f) (hc : c ≠ 0) : OrbitalIntegralsMatch j θ d μ μ' R 1 (fun x => c⁻¹ * φ x) f := by
  intro γ hγ
  obtain ⟨a, b⟩ := h γ hγ
  refine ⟨fun δ h1 h2 ν hν => ?_, b⟩
  have := a δ h1 h2 ν hν
  simp only [TwistedOrbitalIntegral₂] at this ⊢
  rw [integral_const_mul, this]
  field_simp
section
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A'] [FiniteDimensional ℝ A] {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
variable {X : Cx A A'} {j : G →* G'} {θ : G' →* G'} {P : G →* A} {P' : G' →* A'} (I : IsUnitGroupRealisation X j θ P P')
include I
theorem IsUnitGroupRealisation.inv (y : G') : P' y⁻¹ = Ring.inverse (P' y) := by
  have := Ring.inverse_unit (Units.map P' (toUnits y))
  simpa using this.symm
theorem IsUnitGroupRealisation.P_tw {s : G'} (hs : rr X P' s = 1) (u : G) : P' ((θ s)⁻¹ * j u * s) = X.Φ (P u, X.im (P' s)) := by
  have d : P' s = 1 + X.I * X.c (X.im (P' s)) := by
    have := X.dec (P' s)
    rw [show X.re (P' s) = 1 from hs, X.c_one] at this
    exact this.symm
  have t : P' (θ s) = 1 - X.I * X.c (X.im (P' s)) := by rw [I.θP, show X.re (P' s) = 1 from hs, X.c_one]
  simp only [map_mul, I.inv, t, I.jP, Cx.Φ]
  rw [← d]
theorem IsUnitGroupRealisation.BB_apply_of_rr_eq_one {s : G'} (hs : rr X P' s = 1) (b : A → NNReal) : BB X P' b s = b (X.im (P' s)) := by
  simp [BB, hs, Mx]
def J0 (P : G →* A) (ρ : ℝ) : Set G := {v | ‖P v - 1‖ ≤ ρ / 2}
def SquareRootNeighbourhood (P : G →* A) (ρ : ℝ) : Set G := P ⁻¹' ({w | ∃ u, ‖u - 1‖ < ρ / 2 ∧ u * u = w} ∩ Metric.ball 1 (ρ / 2))
theorem IsUnitGroupRealisation.squareRootNeighbourhood_mem_nhds_one {ρ : ℝ} (h : 0 < ρ) : SquareRootNeighbourhood P ρ ∈ 𝓝 (1 : G) := by
  refine I.oP.continuous.continuousAt.preimage_mem_nhds ?_
  rw [map_one]
  exact inter_mem (sq_nhds (half_pos h)) (Metric.ball_mem_nhds _ (half_pos h))
theorem IsUnitGroupRealisation.dg {R : G → Prop} (W : Tw j θ R) (cm : ∀ γ, R γ → ∀ a b, Commute a γ → Commute b γ → Commute a b)
    (cj : ∀ γ, R γ → ∀ t γ', t⁻¹ * j γ * t = j γ' → ∃ h, γ' = h⁻¹ * γ * h) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) :
    Dg j θ R (J0 P ρ) (SquareRootNeighbourhood P ρ) := by
  refine ⟨W, cm, cj, fun w hw => ?_, fun v v' c ⟨h, hh⟩ ⟨h', hh'⟩ e => ?_⟩
  · obtain ⟨⟨u, hu, e⟩, -⟩ := hw
    obtain ⟨v, rfl⟩ := I.uP u (near_unit (by linarith))
    exact ⟨v, hu.le, I.oP.injective (by rw [map_mul, e])⟩
  · have bd : ∀ (v h : G), h⁻¹ * v * h ∈ J0 P ρ → ∀ k, ‖(P v - 1) ^ k‖ ≤
        (‖P h‖ * ‖P h⁻¹‖ * (1 + ‖(1 : A)‖)) * (ρ / 2) ^ k := fun v h hv k => by
      have e1 : P v - 1 = P h * (P (h⁻¹ * v * h) - 1) * P h⁻¹ := by
        rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul]; simp [mul_assoc]
      rw [e1]
      exact pow_bd (by rw [← map_mul]; simp) (by rw [← map_mul]; simp) hv k
    have cc : Commute (P v - 1) (P v' - 1) := by
      have := c.map P
      exact (this.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
    have := eq_of_one_add_sq_eq cc (ε := ρ / 2) (by positivity) (by linarith) (by positivity) (by positivity) (bd v h hh) (bd v' h' hh')
      (by simp only [add_sub_cancel]; rw [← map_mul, ← map_mul, e])
    exact I.oP.injective (sub_left_injective this)
variable {g : A' → A × A} {W' : Set A'} {ρ : ℝ} (Lh : Lc X g W' ρ) {ft : A → ℂ}
def pt (g : A' → A × A) (W' : Set A') {ρ : ℝ} (h : 0 < ρ) (ft : A → ℂ) (y : A') : ℂ :=
  if y ∈ W' then ps h ft (g y) else 0
include Lh
theorem IsUnitGroupRealisation.pa {u : G} (hu : u ∈ J0 P ρ) {s : G'} (hs : rr X P' s = 1) (hB : BB X P' (bn Lh.ρ0) s ≠ 0) :
    pt g W' Lh.ρ0 ft (P' ((θ s)⁻¹ * j u * s)) = BB X P' (bn Lh.ρ0) s * ft (P (u * u)) := by
  rw [I.BB_apply_of_rr_eq_one hs] at hB ⊢
  have hm := norm_lt_of_bn_ne_zero Lh.ρ0 hB
  have hu' : ‖P u - 1‖ ≤ ρ / 2 := hu
  obtain ⟨a, b, -⟩ := Lh.gd (P u) (X.im (P' s)) (by linarith [Lh.ρ0]) hm.le
  have h1 : bu Lh.ρ0 (1 : A) (P u) = 1 := ContDiffBump.one_of_mem_closedBall _ (by
    simpa [bu, dist_eq_norm] using hu')
  rw [I.P_tw hs, pt, if_pos a, b, ps, h1, map_mul, coe_bn_eq_bu]
  simp
theorem IsUnitGroupRealisation.ph (hU : ∀ g', ft (P g') ≠ 0 → g' ∈ SquareRootNeighbourhood P ρ) :
    IsTwistedDescentFunction j θ (J0 P ρ) {s | rr X P' s = 1} (BB X P' (bn Lh.ρ0)) (ft ∘ P) (pt g W' Lh.ρ0 ft ∘ P') := by
  refine ⟨fun u hu s hs hB => I.pa Lh hu hs hB, fun y hy => ?_⟩
  have ρ0 := Lh.ρ0
  have ρ1 := Lh.ρ1
  have hz : P' y ∈ W' := by
    by_contra hz
    exact hy (by simp [pt, hz])
  have hp : ps ρ0 ft (g (P' y)) ≠ 0 := fun z => hy (by simp [pt, hz, z])
  obtain ⟨k1, k2, k3⟩ := ps_K ρ0 hp
  have eΦ := (Lh.hW _ hz).2
  rcases hgy : g (P' y) with ⟨u', m'⟩
  simp only [hgy] at k1 k2 k3 eΦ hp
  obtain ⟨u, rfl⟩ := I.uP u' (near_unit (by linarith))
  rw [← map_mul] at k3
  have hU' := hU _ k3
  have k4 : ‖P (u * u) - 1‖ < ρ / 2 := by
    have := hU'.2
    simpa [dist_eq_norm] using this
  have hu : u ∈ J0 P ρ := by
    have := sq_small (u := P u) (by linarith)
    rw [← map_mul] at this
    exact (this.trans k4.le)
  obtain ⟨s, hs⟩ := I.uP' _ (one_add_unit (Lh.un m' k2.le))
  have hr : rr X P' s = 1 := by
    have := X.re_c 1 m'
    rwa [X.c_one, ← hs] at this
  have hi : X.im (P' s) = m' := by
    have := X.im_c 1 m'
    rwa [X.c_one, ← hs] at this
  have ey : y = (θ s)⁻¹ * j u * s := I.oP'.injective (by rw [I.P_tw hr, hi, ← eΦ])
  have hB : BB X P' (bn ρ0) s ≠ 0 := by
    rw [I.BB_apply_of_rr_eq_one hr, hi]
    intro z
    have z2 : bu ρ0 (0 : A) m' = 0 := by rw [← coe_bn_eq_bu, z]; rfl
    exact hp (by simp [ps, z2])
  refine ⟨u, hu, s, hr, ey, ?_⟩
  simp only [Function.comp]
  rw [ey]
  exact I.pa Lh hu hr hB
end
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical
open Filter MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula
section
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A'] [FiniteDimensional ℝ A] {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
variable {X : Cx A A'} {j : G →* G'} {θ : G' →* G'} {P : G →* A} {P' : G' →* A'} (I : IsUnitGroupRealisation X j θ P P')
include I
theorem IsUnitGroupRealisation.desc {R : G → Prop} (W : Tw j θ R) (cm : ∀ γ, R γ → ∀ a b, Commute a γ → Commute b γ → Commute a b)
    (cj : ∀ γ, R γ → ∀ t γ', t⁻¹ * j γ * t = j γ' → ∃ h, γ' = h⁻¹ * γ * h) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ'] :
    ∃ U ∈ 𝓝 (1 : G), ∀ ft : A → ℂ, ContDiff ℝ ∞ ft → (∀ g, ft (P g) ≠ 0 → g ∈ U) →
      ∃ q : A' → ℂ, ContDiff ℝ ∞ q ∧ HasCompactSupport (q ∘ P') ∧ OrbitalIntegralsMatch j θ 2 μ μ' R 1 (q ∘ P') (ft ∘ P) := by
  obtain ⟨g, W', ρ, Lh⟩ := X.lc
  have ρ0 := Lh.ρ0
  have ρ1 := Lh.ρ1
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  have D := I.dg W cm cj ρ0 ρ1
  have Pu' := I.Pu_ee_BB W.ce (continuous_bump_algebra ρ0) (isCompact_closedBall (0 : A) ρ) (fun m h => by simpa using (norm_lt_of_bn_ne_zero ρ0 h).le)
    (fun m hm => one_add_unit (Lh.un m (by simpa using hm))) (bump_zero_ne_zero ρ0)
  obtain ⟨C, hC0, hC⟩ := Pu'.ex μ μ'
  refine ⟨SquareRootNeighbourhood P ρ, I.squareRootNeighbourhood_mem_nhds_one ρ0, fun ft cf hU => ?_⟩
  have Q := I.ph Lh hU
  let K : Set (A × A) := Metric.closedBall 1 ρ ×ˢ Metric.closedBall 0 ρ
  have cK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK : ∀ p ∈ K, ‖p.1 - 1‖ ≤ ρ ∧ ‖p.2‖ ≤ ρ := fun p hp =>
    ⟨by simpa [dist_eq_norm] using hp.1, by simpa using hp.2⟩
  have sK : ∀ p, ps ρ0 ft p ≠ 0 → p ∈ K := fun p hp => by
    obtain ⟨a, b, -⟩ := ps_K ρ0 hp
    exact ⟨by simpa [dist_eq_norm] using a.le, by simpa using b.le⟩
  have cpt : ContDiff ℝ ∞ (pt g W' ρ0 ft) := ext_smooth X Lh.oW Lh.hW (contDiff_cutoffTransfer ρ0 cf) cK
    (fun p hp => ⟨(Lh.gd p.1 p.2 (hK p hp).1 (hK p hp).2).1, (Lh.gd p.1 p.2 (hK p hp).1 (hK p hp).2).2.2⟩) sK
  have om := D.om Pu' (I.sl _) Q (fun g' h => hU g' h) μ μ' hC (cf.continuous.comp I.oP.continuous)
    (cpt.continuous.comp I.oP'.continuous)
  have hc : (C : ℂ) ≠ 0 := by exact_mod_cast hC0
  refine ⟨fun y => (C : ℂ)⁻¹ * pt g W' ρ0 ft y, contDiff_const.mul cpt, ?_, orbitalMatching_scale_inv om hc⟩
  have cZ : IsCompact (X.Φ '' K) := cK.image_of_continuousOn fun p hp =>
    (Lh.gd p.1 p.2 (hK p hp).1 (hK p hp).2).2.2.continuousWithinAt
  have sZ : X.Φ '' K ⊆ Set.range P' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, b⟩ := hK p hp
    refine I.uP' _ ?_
    have u1 : IsUnit (1 - X.I * X.c p.2) := one_sub_unit (Lh.un _ b)
    have u2 : IsUnit (1 + X.I * X.c p.2) := one_add_unit (Lh.un _ b)
    have u3 : IsUnit p.1 := near_unit (by linarith)
    obtain ⟨v, hv⟩ := u1
    simp only [Cx.Φ]
    rw [← hv, Ring.inverse_unit]
    exact ((Units.isUnit _).mul (X.c_unit u3)).mul u2
  refine HasCompactSupport.intro (K := P' ⁻¹' (X.Φ '' K)) ?_ fun y hy => ?_
  · rw [I.oP'.isInducing.isCompact_iff, Set.image_preimage_eq_of_subset sZ]; exact cZ
  · simp only [Function.comp]
    by_contra hne
    have h1 : pt g W' ρ0 ft (P' y) ≠ 0 := fun z => hne (by rw [z, mul_zero])
    have hz : P' y ∈ W' := by
      by_contra hz
      exact h1 (by simp [pt, hz])
    have hp : ps ρ0 ft (g (P' y)) ≠ 0 := fun z => h1 (by simp [pt, hz, z])
    exact hy ⟨_, sK _ hp, (Lh.hW _ hz).2⟩
end
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical
open Filter MeasureTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula
section
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A'] (X : Cx A A')
theorem Cx.conj_dec (y : A') : X.c (X.re y) - X.I * X.c (X.im y) = X.c (X.re y) + X.I * X.c (-X.im y) := by
  rw [map_neg, mul_neg, sub_eq_add_neg]
theorem Cx.complexification_re_conj (y : A') : X.re (X.c (X.re y) - X.I * X.c (X.im y)) = X.re y := by rw [X.conj_dec, X.re_c]
theorem Cx.complexification_im_conj (y : A') : X.im (X.c (X.re y) - X.I * X.c (X.im y)) = -X.im y := by rw [X.conj_dec, X.im_c]
theorem Cx.complexification_re_mul_coe (y : A') (a : A) : X.re (y * X.c a) = X.re y * a := by
  conv_lhs => rw [← X.dec y]
  rw [add_mul, ← X.c_mul, mul_assoc, ← X.c_mul, X.re_c]
theorem Cx.c_inj : Function.Injective X.c := fun a b h => by rw [← X.re_c' a, h, X.re_c']
end
section
variable {A A' : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing A'] [NormedAlgebra ℝ A']
  [CompleteSpace A'] {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
variable {X : Cx A A'} {j : G →* G'} {θ : G' →* G'} {P : G →* A} {P' : G' →* A'} (I : IsUnitGroupRealisation X j θ P P')
include I
theorem IsUnitGroupRealisation.cj : Continuous j := by
  rw [I.oP'.isInducing.continuous_iff]
  have : (P' ∘ j) = X.c ∘ P := funext fun g => I.jP g
  rw [this]; exact X.c.continuous.comp I.oP.continuous
theorem IsUnitGroupRealisation.cθ : Continuous θ := by
  rw [I.oP'.isInducing.continuous_iff]
  have : (P' ∘ θ) = fun y => X.c (X.re (P' y)) - X.I * X.c (X.im (P' y)) := funext fun g => I.θP g
  rw [this]
  have c := I.oP'.continuous
  have c1 := X.c.continuous
  have c2 := X.re.continuous
  have c3 := X.im.continuous
  fun_prop
theorem IsUnitGroupRealisation.θj (x : G) : θ (j x) = j x := I.oP'.injective (by
  rw [I.θP, I.jP, X.re_c', X.im_c', map_zero, mul_zero, sub_zero])
theorem IsUnitGroupRealisation.θθ (y : G') : θ (θ y) = y := I.oP'.injective (by
  rw [I.θP, I.θP, X.complexification_re_conj, X.complexification_im_conj, map_neg, mul_neg, sub_neg_eq_add, X.dec])
theorem IsUnitGroupRealisation.fix (y : G') (h : θ y = y) : ∃ x, j x = y := by
  have e : P' y = X.c (X.re (P' y)) - X.I * X.c (X.im (P' y)) := by rw [← I.θP, h]
  have m0 : X.im (P' y) = 0 := by
    have := congrArg X.im e
    rw [X.complexification_im_conj] at this
    have h2 : (2 : ℝ) • X.im (P' y) = 0 := by
      rw [two_smul]; nth_rw 1 [this]; simp
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have e2 : P' y = X.c (X.re (P' y)) := by
    have := X.dec (P' y)
    rw [m0, X.c_zero, mul_zero, add_zero] at this
    exact this.symm
  have u1 : X.re (P' y) * X.re (P' y⁻¹) = 1 := by
    rw [← X.re_mul, ← e2, ← map_mul]; simp [← X.c_one, X.re_c']
  have u2 : X.re (P' y⁻¹) * X.re (P' y) = 1 := by
    rw [← X.complexification_re_mul_coe, ← e2, ← map_mul]; simp [← X.c_one, X.re_c']
  obtain ⟨x, hx⟩ := I.uP _ ⟨⟨_, _, u1, u2⟩, rfl⟩
  exact ⟨x, I.oP'.injective (by rw [I.jP, hx, ← e2])⟩
theorem IsUnitGroupRealisation.cle : IsClosedEmbedding j := by
  have inj : Function.Injective j := fun a b h => I.oP.injective (X.c_inj (by rw [← I.jP, ← I.jP, h]))
  have emb : IsEmbedding X.c := Function.LeftInverse.isEmbedding (f := X.re) (g := X.c) X.re_c' X.re.continuous X.c.continuous
  have ind : IsInducing (P' ∘ j) := by
    have : (P' ∘ j) = X.c ∘ P := funext fun g => I.jP g
    rw [this]; exact emb.isInducing.comp I.oP.isInducing
  have rng : Set.range j = {y | θ y = y} := Set.ext fun y =>
    ⟨fun ⟨x, e⟩ => e ▸ I.θj x, fun h => I.fix y h⟩
  exact ⟨⟨IsInducing.of_comp I.cj I.oP'.continuous ind, inj⟩, rng ▸ isClosed_eq I.cθ continuous_id⟩
theorem IsUnitGroupRealisation.tw {R : G → Prop} (cm' : ∀ γ, R γ → ∀ a b, Commute a (j γ) → Commute b (j γ) → Commute a b)
    (pr : ∀ γ, R γ → IsTwistedConjProperMod (ElementCentralizer (j γ)).subtype id (j γ))
    (h90 : ∀ s, θ s * s = 1 → ∃ k, (θ k)⁻¹ * k = s ∧ ∀ t, Commute t s → Commute t k) : Tw j θ R :=
  ⟨I.cle, I.cθ, I.θj, I.θθ, I.fix, cm', pr, h90⟩
end
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical ComplexConjugate
open Filter MeasureTheory Topology Matrix
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula
section
variable (ι : Type) [Fintype ι] (n : ℕ)
abbrev RealMatrixProduct₂ := ι → Matrix (Fin n) (Fin n) ℝ
abbrev ComplexMatrixProduct := ι → Matrix (Fin n) (Fin n) ℂ
def cL : RealMatrixProduct₂ ι n →ₗ[ℝ] ComplexMatrixProduct ι n where
  toFun a w := (a w).map Complex.ofRealHom
  map_add' a b := by ext w i k; simp
  map_smul' r a := by ext w i k; simp
def reL : ComplexMatrixProduct ι n →ₗ[ℝ] RealMatrixProduct₂ ι n where
  toFun y w := (y w).map Complex.re
  map_add' a b := by ext w i k; simp
  map_smul' r a := by ext w i k; simp
def imL : ComplexMatrixProduct ι n →ₗ[ℝ] RealMatrixProduct₂ ι n where
  toFun y w := (y w).map Complex.im
  map_add' a b := by ext w i k; simp
  map_smul' r a := by ext w i k; simp
theorem ent (a b : RealMatrixProduct₂ ι n) (w i k) : ((cL ι n a + (fun _ => Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) : ComplexMatrixProduct ι n) * cL ι n b : ComplexMatrixProduct ι n) w) i k =
    (a w i k : ℂ) + Complex.I * (b w i k : ℂ) := by
  simp [cL, Matrix.map_apply]
def XX : Cx (RealMatrixProduct₂ ι n) (ComplexMatrixProduct ι n) where
  c := LinearMap.toContinuousLinearMap (cL ι n)
  re := LinearMap.toContinuousLinearMap (reL ι n)
  im := LinearMap.toContinuousLinearMap (imL ι n)
  I := fun _ => Complex.I • (1 : Matrix _ _ ℂ)
  c_one := by
    ext w i k
    simp [cL, Matrix.one_apply]
  c_mul a b := by
    funext w
    simp only [LinearMap.coe_toContinuousLinearMap', Pi.mul_apply]
    exact Matrix.map_mul
  I_mul y := by
    ext w i k
    simp
  I_sq := by
    ext w i k
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  dec y := by
    ext w i k
    have := ent ι n (reL ι n y) (imL ι n y) w i k
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [this]
    simp only [reL, imL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
    rw [mul_comm]; exact Complex.re_add_im _
  re_c a b := by
    ext w i k
    simp only [LinearMap.coe_toContinuousLinearMap']
    simp only [reL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
    rw [ent]; simp
  im_c a b := by
    ext w i k
    simp only [LinearMap.coe_toContinuousLinearMap']
    simp only [imL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
    rw [ent]; simp
end
theorem hilbert90_exists_isUnit_smul_one_add_conj_smul {n : ℕ} (s : Matrix (Fin n) (Fin n) ℂ) : ∃ l : ℂ, IsUnit (l • (1 : Matrix _ _ ℂ) + conj l • s) := by
  set q := (-s).charpoly with hq
  have q0 : q ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have den : ∀ t : ℝ, (1 : ℂ) - t * Complex.I ≠ 0 := fun t h => by
    have := congrArg Complex.re h
    simp at this
  let w : ℝ → ℂ := fun t => (1 + t * Complex.I) / (1 - t * Complex.I)
  have wi : Function.Injective w := fun a b h => by
    simp only [w] at h
    rw [div_eq_div_iff (den a) (den b)] at h
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (Set.infinite_range_of_injective wi).exists_notMem_finset q.roots.toFinset
  have e1 : q.eval (w t) ≠ 0 := fun h => ht (by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots q0]; exact h)
  rw [hq, Matrix.eval_charpoly] at e1
  refine ⟨1 + t * Complex.I, ?_⟩
  have cj : conj ((1 : ℂ) + t * Complex.I) = 1 - t * Complex.I := by simp [sub_eq_add_neg]
  rw [cj]
  have e2 : ((1 : ℂ) + t * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + (1 - t * Complex.I) • s =
      (1 - t * Complex.I) • (Matrix.scalar _ (w t) - -s) := by
    rw [sub_neg_eq_add, smul_add, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul]
    congr 2
    simp only [w]
    field_simp [den t]
  rw [e2, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (den t)) e1
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped Topology ContDiff ENNReal Classical ComplexConjugate
open Filter MeasureTheory Topology Matrix
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M.MatrixAlgebraDescent
open SimpleTraceFormula UnitaryWhittaker.R.BanachComplexificationDescent
section
variable (R C : Type) [Fintype R] [Fintype C] (n : ℕ)
abbrev Q := R ⊕ C × Fin 2
abbrev BaseMatrixAlgebra := RealMatrixProduct₂ R n × ComplexMatrixProduct C n
abbrev ExtensionMatrixAlgebra := ComplexMatrixProduct (Q R C) n
def sg : Q R C → ℂ
  | .inl _ => Complex.I
  | .inr (_, k) => if k = 0 then Complex.I else -Complex.I
theorem imaginaryUnit_mul_self (q : Q R C) : sg R C q * sg R C q = -1 := by
  rcases q with p | ⟨p, k⟩
  · simp [sg]
  · by_cases h : k = 0 <;> simp [sg, h]
def cM : BaseMatrixAlgebra R C n →ₗ[ℝ] ExtensionMatrixAlgebra R C n where
  toFun a q := match q with
    | .inl p => (a.1 p).map Complex.ofRealHom
    | .inr (p, _) => a.2 p
  map_add' a b := by
    funext q
    rcases q with p | ⟨p, k⟩
    · ext i l; simp
    · rfl
  map_smul' r a := by
    funext q
    rcases q with p | ⟨p, k⟩
    · ext i l; simp
    · rfl
def reM : ExtensionMatrixAlgebra R C n →ₗ[ℝ] BaseMatrixAlgebra R C n where
  toFun y := (fun p => (y (.inl p)).map Complex.re, fun p => (1 / 2 : ℝ) • (y (.inr (p, 0)) + y (.inr (p, 1))))
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · funext p; ext i l; simp
    · funext p; ext i l; simp; ring
  map_smul' r a := by
    refine Prod.ext ?_ ?_
    · funext p; ext i l; simp
    · funext p; ext i l; simp; ring
def imM : ExtensionMatrixAlgebra R C n →ₗ[ℝ] BaseMatrixAlgebra R C n where
  toFun y := (fun p => (y (.inl p)).map Complex.im,
    fun p => (-Complex.I / 2) • (y (.inr (p, 0)) - y (.inr (p, 1))))
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · funext p; ext i l; simp
    · funext p; ext i l; simp; ring
  map_smul' r a := by
    refine Prod.ext ?_ ?_
    · funext p; ext i l; simp
    · funext p; ext i l; simp; ring
theorem ent_l (a b : BaseMatrixAlgebra R C n) (p i l) : (cM R C n a (.inl p) + (sg R C (.inl p) • (1 : Matrix (Fin n) (Fin n) ℂ)) * cM R C n b (.inl p)) i l =
    (a.1 p i l : ℂ) + Complex.I * (b.1 p i l : ℂ) := by
  simp [cM, sg, Matrix.map_apply]
theorem ent_r (a b : BaseMatrixAlgebra R C n) (p k i l) : (cM R C n a (.inr (p, k)) + (sg R C (.inr (p, k)) • (1 : Matrix (Fin n) (Fin n) ℂ)) * cM R C n b (.inr (p, k))) i l =
    a.2 p i l + sg R C (.inr (p, k)) * b.2 p i l := by
  simp [cM]
def ComplexCombination (a b : BaseMatrixAlgebra R C n) : ExtensionMatrixAlgebra R C n := cM R C n a + (fun q => sg R C q • (1 : Matrix _ _ ℂ)) * cM R C n b
theorem YY_apply_inl (a b : BaseMatrixAlgebra R C n) (p i l) : ComplexCombination R C n a b (.inl p) i l = (a.1 p i l : ℂ) + Complex.I * (b.1 p i l : ℂ) :=
  ent_l R C n a b p i l
theorem YY_apply_inr (a b : BaseMatrixAlgebra R C n) (p k i l) : ComplexCombination R C n a b (.inr (p, k)) i l = a.2 p i l + sg R C (.inr (p, k)) * b.2 p i l :=
  ent_r R C n a b p k i l
def MatrixComplexification : Cx (BaseMatrixAlgebra R C n) (ExtensionMatrixAlgebra R C n) where
  c := LinearMap.toContinuousLinearMap (cM R C n)
  re := LinearMap.toContinuousLinearMap (reM R C n)
  im := LinearMap.toContinuousLinearMap (imM R C n)
  I := fun q => sg R C q • (1 : Matrix _ _ ℂ)
  c_one := by
    funext q
    rcases q with p | ⟨p, k⟩
    · ext i l; simp [cM, Matrix.one_apply]
    · rfl
  c_mul a b := by
    funext q
    rcases q with p | ⟨p, k⟩
    · exact Matrix.map_mul (f := Complex.ofRealHom)
    · rfl
  I_mul y := by
    funext q
    simp
  I_sq := by
    funext q
    simp [smul_smul, imaginaryUnit_mul_self]
  dec y := by
    funext q
    rcases q with p | ⟨p, k⟩
    · ext i l
      have := ent_l R C n (reM R C n y) (imM R C n y) p i l
      simp only [LinearMap.coe_toContinuousLinearMap', Pi.add_apply, Pi.mul_apply]
      rw [this]
      simp only [reM, imM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
      rw [mul_comm]; exact Complex.re_add_im _
    · ext i l
      have := ent_r R C n (reM R C n y) (imM R C n y) p k i l
      simp only [LinearMap.coe_toContinuousLinearMap', Pi.add_apply, Pi.mul_apply]
      rw [this]
      fin_cases k
      · simp [reM, imM, sg]
        ring_nf; simp; ring
      · simp [reM, imM, sg]
        ring_nf; simp; ring
  re_c a b := by
    refine Prod.ext ?_ ?_
    · funext p; ext i l
      show Complex.re (ComplexCombination R C n a b (.inl p) i l) = _
      rw [YY_apply_inl]; simp
    · funext p; ext i l
      show (1 / 2 : ℝ) • (ComplexCombination R C n a b (.inr (p, 0)) i l + ComplexCombination R C n a b (.inr (p, 1)) i l) = _
      rw [YY_apply_inr, YY_apply_inr]
      simp [sg]
      ring
  im_c a b := by
    refine Prod.ext ?_ ?_
    · funext p; ext i l
      show Complex.im (ComplexCombination R C n a b (.inl p) i l) = _
      rw [YY_apply_inl]; simp
    · funext p; ext i l
      show (-Complex.I / 2) • (ComplexCombination R C n a b (.inr (p, 0)) i l - ComplexCombination R C n a b (.inr (p, 1)) i l) = _
      rw [YY_apply_inr, YY_apply_inr]
      simp [sg]
      ring_nf
      simp
def cjM (Y : ExtensionMatrixAlgebra R C n) : ExtensionMatrixAlgebra R C n := (MatrixComplexification R C n).c ((MatrixComplexification R C n).re Y) - (MatrixComplexification R C n).I * (MatrixComplexification R C n).c ((MatrixComplexification R C n).im Y)
theorem conjMatrix_eq_complexCombination (Y : ExtensionMatrixAlgebra R C n) : cjM R C n Y = ComplexCombination R C n (reM R C n Y) (-imM R C n Y) := by
  rw [cjM, (MatrixComplexification R C n).conj_dec]; rfl
theorem cjM_apply_inl (Y : ExtensionMatrixAlgebra R C n) (p) : cjM R C n Y (.inl p) = (Y (.inl p)).map (starRingEnd ℂ) := by
  rw [conjMatrix_eq_complexCombination]
  ext i l
  rw [YY_apply_inl]
  apply Complex.ext <;> simp [reM, imM]
theorem cjM_apply_inr (Y : ExtensionMatrixAlgebra R C n) (P k) : cjM R C n Y (.inr (P, k)) = Y (.inr (P, k + 1)) := by
  rw [conjMatrix_eq_complexCombination]
  ext i l
  rw [YY_apply_inr]
  fin_cases k
  · simp [reM, imM, sg]
    ring_nf; simp; ring
  · simp [reM, imM, sg]
    ring_nf; simp; ring
theorem hilbert90_matrixAlgebra (s : ExtensionMatrixAlgebra R C n) (hs : cjM R C n s * s = 1) : ∃ k : ExtensionMatrixAlgebra R C n, IsUnit k ∧ cjM R C n k * s = k ∧
    ∀ t : ExtensionMatrixAlgebra R C n, Commute t s → Commute t k := by
  choose l hl using fun p : R => hilbert90_exists_isUnit_smul_one_add_conj_smul (s (.inl p))
  have a0 : ∀ P, s (.inr (P, 1)) * s (.inr (P, 0)) = 1 := fun P => by
    have := congrFun hs (.inr (P, 0))
    rwa [Pi.mul_apply, cjM_apply_inr, zero_add] at this
  have a1 : ∀ P, s (.inr (P, 0)) * s (.inr (P, 1)) = 1 := fun P => by
    have := congrFun hs (.inr (P, 1))
    rwa [Pi.mul_apply, cjM_apply_inr, show (1 : Fin 2) + 1 = 0 from rfl] at this
  have al : ∀ p, (s (.inl p)).map (starRingEnd ℂ) * s (.inl p) = 1 := fun p => by
    have := congrFun hs (.inl p)
    rwa [Pi.mul_apply, cjM_apply_inl] at this
  let k : ExtensionMatrixAlgebra R C n := fun q => match q with
    | .inl p => l p • (1 : Matrix _ _ ℂ) + conj (l p) • s (.inl p)
    | .inr (P, i) => if i = 0 then s (.inr (P, 0)) else 1
  have k0 : ∀ P, k (.inr (P, 0)) = s (.inr (P, 0)) := fun P => rfl
  have k1 : ∀ P, k (.inr (P, 1)) = 1 := fun P => rfl
  have f2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨k, Pi.isUnit_iff.2 fun q => ?_, funext fun q => ?_, fun t ht => ?_⟩
  · rcases q with p | ⟨P, i⟩
    · exact hl p
    · rcases f2 i with rfl | rfl
      · rw [k0]; exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse (a0 P))
      · rw [k1]; exact isUnit_one
  · rcases q with p | ⟨P, i⟩
    · rw [Pi.mul_apply, cjM_apply_inl]
      show (l p • (1 : Matrix _ _ ℂ) + conj (l p) • s (.inl p)).map (starRingEnd ℂ) * s (.inl p) =
        l p • (1 : Matrix _ _ ℂ) + conj (l p) • s (.inl p)
      have e4 : (l p • (1 : Matrix _ _ ℂ) + conj (l p) • s (.inl p)).map (starRingEnd ℂ) =
          conj (l p) • (1 : Matrix _ _ ℂ) + l p • (s (.inl p)).map (starRingEnd ℂ) := by
        ext i m
        by_cases h : i = m <;> simp [Matrix.one_apply, h]
      rw [e4, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, al, add_comm]
    · rw [Pi.mul_apply, cjM_apply_inr]
      rcases f2 i with rfl | rfl
      · rw [zero_add, k1, k0, one_mul]
      · rw [show (1 : Fin 2) + 1 = 0 from rfl, k0, k1, a1]
  · show t * k = k * t
    funext q
    have h := fun q => congrFun (show t * s = s * t from ht) q
    simp only [Pi.mul_apply] at h ⊢
    rcases q with p | ⟨P, i⟩
    · show t (.inl p) * (l p • (1 : Matrix _ _ ℂ) + conj (l p) • s (.inl p)) =
        (l p • (1 : Matrix _ _ ℂ) + conj (l p) • s (.inl p)) * t (.inl p)
      rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h, mul_one, one_mul]
    · rcases f2 i with rfl | rfl
      · rw [k0]; exact h _
      · rw [k1, mul_one, one_mul]
end
end UnitaryWhittaker.M.MatrixAlgebraDescent
end
end
