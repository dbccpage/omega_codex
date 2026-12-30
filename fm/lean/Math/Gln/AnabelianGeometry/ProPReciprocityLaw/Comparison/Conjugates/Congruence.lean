import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Conjugates.Closure
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Conjugates.Taylor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Conjugates
open MvPowerSeries Filter Topology Matrix MumfordTateTateForms.LG Family Analytic

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y y' : Fin n → ℂ} {Z : LevelRing.Lin n g} {τ : ℂ ≃+* ℂ}
  {F F' : ThetaLaw ℂ_[p] g} {U U' V W : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} {φ φ' : Mx g ℤ}
  {γ : Mx g ℤ_[p]} {Q Q' : Φ.ι → MvPolynomial Φ.ι ℂ_[p]} {ψ ψ' : Fin g → MvPowerSeries (Fin g) ℂ_[p]}
  {f : MvPowerSeries (Fin g) ℂ_[p]} {ρ : ℝ}

variable (ι τ) in
def conjugate : MvPowerSeries (Fin g) ℂ_[p] →+* MvPowerSeries (Fin g) ℂ_[p] :=
  MvPowerSeries.map (Rational.transfer ι τ : ℂ_[p] →+* ℂ_[p])

variable (ι r) in
def formAt (j : Option (Fin g)) (V : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]) : MvPowerSeries (Fin g) ℂ_[p] :=
  ∑ i, ι (r j i) • V i

theorem formAt_mul (j) : formAt ι r j (fun i => V i * f) = formAt ι r j V * f := by
  simp [formAt, Finset.sum_mul]

theorem formAt_subst (h0 : ∀ a, constantCoeff (ψ a) = 0) (j) :
    formAt ι r j (fun i => subst ψ (V i)) = subst ψ (formAt ι r j V) := by
  simp only [formAt, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero h0), map_sum, map_smul]

variable (Φ ι y φ) in
def graphCone : Set (Φ.ι ⊕ Φ.ι → ℂ_[p]) :=
  {v | ∃ x c d, (∀ i, v (.inl i) = c * ι (Φ.θ i y (Φ.P y *ᵥ x))) ∧
    ∀ i, v (.inr i) = d * ι (Φ.θ i y (Φ.P y *ᵥ φ.map (Int.cast : ℤ → ℂ) *ᵥ x))}

variable (Φ ι r y φ) in
def graphChart : Set (Φ.ι ⊕ Φ.ι → ℂ_[p]) :=
  {v | ∃ x d, form Φ r y none (Φ.P y *ᵥ x) ≠ 0 ∧ (∀ i, v (.inl i) = ι (ratio Φ r y i (Φ.P y *ᵥ x))) ∧
    ∀ i, v (.inr i) = d * ι (Φ.θ i y (Φ.P y *ᵥ φ.map (Int.cast : ℤ → ℂ) *ᵥ x))}

theorem inClosure_graphChart (h : InClosure (graphCone Φ ι y φ) (Sum.elim V W))
    (hf : formAt ι r none V * f = 1) :
    InClosure (graphChart Φ ι r y φ) (Sum.elim (fun i => V i * f) fun i => W i * f) := by
  rw [show Sum.elim (fun i => V i * f) (fun i => W i * f) = fun i => Sum.elim V W i * f from
    (Sum.comp_elim (· * f) V W).symm]
  refine h.divide (∑ i, ι (r none i) • .X (.inl i)) (by simpa [formAt] using hf) ?_
  rintro v ⟨x, c, d, hc, hd⟩
  have e : MvPolynomial.eval v (∑ i, ι (r none i) • .X (.inl i)) =
      c * ι (form Φ r y none (Φ.P y *ᵥ x)) := by simp [hc, form, Finset.mul_sum, mul_left_comm]
  rw [e, mul_ne_zero_iff]
  refine fun h0 => ⟨x, d / (c * ι (form Φ r y none (Φ.P y *ᵥ x))), by simpa using h0.2,
    fun i => ?_, fun i => ?_⟩
  · simp only [hc, ratio, map_div₀, mul_div_mul_left _ _ h0.1]
  · simp only [hd, div_mul_eq_mul_div]

section model
variable (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U)
include G M

theorem formAt_none : formAt ι r none U = 1 := M.sum_none G

theorem formAt_some (a) : formAt ι r (some a) U = X a := M.sum_some G a

theorem formAt_none_subst (h0 : ∀ a, constantCoeff (ψ a) = 0) :
    formAt ι r none (fun i => subst ψ (U i)) = 1 := by
  rw [formAt_subst h0, formAt_none G M, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero h0), map_one]

theorem formAt_some_subst (h0 : ∀ a, constantCoeff (ψ a) = 0) (a) :
    formAt ι r (some a) (fun i => subst ψ (U i)) = ψ a := by
  rw [formAt_subst h0, formAt_some G M, subst_X (hasSubst_of_constantCoeff_zero h0)]

theorem inClosure_graphCone (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ) (hy' : y' ∈ Φ.T)
    (hγ : IsTateMatrix τ (Z y) (Z y') γ)
    (hφ : φ'.map (Int.cast : ℤ → ℤ_[p]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[p])) :
    InClosure (graphCone Φ ι y' φ')
      (Sum.elim (fun i => conjugate ι τ (U i)) fun i => conjugate ι τ (MvPolynomial.aeval U (Q i))) := by
  have h := ((inClosure_torsion G M).image (Sum.elim .X Q)
    (T := {v | (fun i => Rational.transfer ι τ (v i)) ∈ graphCone Φ ι y' φ'}) ?_).conjugate
      (T := graphCone Φ ι y' φ') (Rational.transfer ι τ) (conjugate ι τ) (fun c => map_C _ c) fun _ => id
  · convert h using 1
    funext i
    cases i <;> simp
  rintro _ ⟨a, m, h0, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : Fin (g + g) → ℤ, (fun i => (m' i : ZMod (p ^ a))) =
      γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (p ^ a)) := ZMod.intCast_surjective.comp_left _
  have cast (φ : Mx g ℤ) (m : Fin (g + g) → ℤ) : (fun i => ((φ *ᵥ m) i : ZMod (p ^ a))) =
      (φ.map (Int.cast : ℤ → ℤ_[p])).map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (p ^ a)) := by
    ext
    simp [mulVec, dotProduct]
  obtain ⟨c, hc⟩ := exists_conjugate_torsion G.std G.integral.mem hy' hγ a m m' hm'
  obtain ⟨d, hd⟩ := exists_conjugate_torsion G.std G.integral.mem hy' hγ a (φ *ᵥ m) (φ' *ᵥ m')
    (by simp only [cast, hm', mulVec_mulVec, ← Matrix.map_mul, hφ])
  obtain ⟨e, he⟩ := hψ.formula _ h0
  simp only [RingHom.coe_coe] at he
  refine ⟨torsionVector (p ^ a) m', ι (c / τ (form Φ r y none (Φ.P y *ᵥ torsionVector (p ^ a) m))),
    Rational.transfer ι τ e * ι d, fun i => ?_, fun i => ?_⟩
  · simp [ratio, hc, div_mul_eq_mul_div]
  · simp only [Sum.elim_inr, he, mulVec_torsionVector, map_mul, Rational.transfer_apply_apply, hd,
      mul_assoc]

theorem eq_subst_of_inClosure (h : InClosure (graphChart Φ ι r y φ) (Sum.elim V W))
    (hV : ∀ i, constantCoeff (V i) = ι (Φ.θ i y 0))
    (h0 : ∀ a, constantCoeff (formAt ι r (some a) V) = 0) :
    V = fun i => subst (fun a => formAt ι r (some a) V) (U i) := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨E, hE⟩ := exists_isQuadrics hΦ G.parameters
  have hy := G.integral.mem
  have hs := hasSubst_of_constantCoeff_zero h0
  let j := (ι : ℂ →+* ℂ_[p]).comp (regularValue Φ y)
  refine Quadrics.Solves.unique (E := E) (φ := C.comp j) (x := fun a => formAt ι r (some a) V)
    (fun i => ?_) (fun i => ?_) (by simp [j, hV, hE.origin_eq y hy])
    (by simp [j, Analytic.constantCoeff_subst h0, M.constantCoeff_ratio G, hE.origin_eq y hy])
  · let v (i : Φ.ι) : MvPolynomial (Φ.ι ⊕ Φ.ι) ℂ_[p] := .X (.inl i) - .C (j (E.origin i))
    have := h.aeval_eq (v i) (∑ a, .C (j (E.linear i a)) * ∑ k, ι (r (some a) k) • .X (.inl k) -
      ∑ s, .C (j (E.quadratic i s)) * (v s.1 * v s.2)) fun w ⟨x, _, hx, hw, _⟩ => by
        have e (a u) : parameter Φ r y a u = ∑ k, r (some a) k * ratio Φ r y k u := by
          rw [parameter, form, Finset.sum_div]
          simp only [ratio, mul_div_assoc]
        simpa [v, j, hw, e] using congrArg ι (hE.solves y hy _ hx i)
    simpa [v, formAt, c_eq_algebraMap] using this
  · simpa [j, subst_X hs] using (M.solves G hE).map (substAlgHom (R := ℂ_[p]) hs).toRingHom i

theorem subst_mul_formAt (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ)
    {χ : Fin g → MvPowerSeries (Fin g) ℂ_[p]} (h0 : ∀ a, constantCoeff (χ a) = 0)
    (h : InClosure (graphChart Φ ι r y φ) (Sum.elim (fun i => subst χ (U i)) W)) (a : Fin g) :
    subst χ (ψ a) * formAt ι r none W = formAt ι r (some a) W := by
  have hs := hasSubst_of_constantCoeff_zero h0
  obtain ⟨q, -, q1, hq⟩ := hψ.series
  have key (i j) : subst χ (subst ψ (U i)) * W j = W i * subst χ (subst ψ (U j)) := by
    have := h.aeval_eq ((Q i).rename .inl * .X (.inr j)) (.X (.inr i) * (Q j).rename .inl)
      fun v ⟨x, d, hx, hv, hw⟩ => by
        obtain ⟨c, hc⟩ := hψ.formula x hx
        simp only [RingHom.coe_coe] at hc
        simp only [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X, Function.comp_def, hv, hw, hc]
        ring
    simp only [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
      ← Analytic.subst_aeval hs, hq, subst_mul hs] at this
    have hu : IsUnit (subst χ q) := by
      simp [isUnit_iff_constantCoeff, Analytic.constantCoeff_subst h0, q1]
    exact hu.mul_left_cancel (by linear_combination this)
  have : formAt ι r (some a) (fun i => subst χ (subst ψ (U i))) * formAt ι r none W =
      formAt ι r (some a) W * formAt ι r none fun i => subst χ (subst ψ (U i)) := by
    simp only [formAt, Finset.sum_mul_sum, smul_mul_smul_comm, key]
  rwa [formAt_subst h0, formAt_subst h0, formAt_some_subst G M hψ.constantCoeff_eq,
    formAt_none_subst G M hψ.constantCoeff_eq, ← substAlgHom_apply hs 1, map_one, mul_one] at this

theorem exists_change_of_parameters (G' : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y' Z)
    (M' : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y' F' U') (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ)
    (hψ' : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y' F' U' φ' Q' ψ') (hγ : IsTateMatrix τ (Z y) (Z y') γ)
    (hφ : φ'.map (Int.cast : ℤ → ℤ_[p]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[p])) :
    ∃ χ : Fin g → MvPowerSeries (Fin g) ℂ_[p], (∀ a, constantCoeff (χ a) = 0) ∧
      (∀ a, χ a * formAt ι r none (fun i => conjugate ι τ (U i)) =
        formAt ι r (some a) fun i => conjugate ι τ (U i)) ∧
      ∀ a, subst χ (ψ' a) * formAt ι r none (fun i => conjugate ι τ (subst ψ (U i))) =
        formAt ι r (some a) fun i => conjugate ι τ (subst ψ (U i)) := by
  obtain ⟨c, hc⟩ := exists_conjugate_torsion G.std G.integral.mem G'.integral.mem hγ 0 0 0
    (funext fun _ => Subsingleton.elim (α := ZMod 1) _ _)
  simp only [torsionVector_zero, mulVec_zero] at hc
  have c0 : ι c ≠ 0 := fun h => by
    simpa [form, hc, ι.map_eq_zero_iff.1 h] using congrArg τ (G.form_zero none)
  have hU (i) : constantCoeff (conjugate ι τ (U i)) = ι c * ι (Φ.θ i y' 0) := by
    simp [conjugate, M.constantCoeff_ratio G, hc]
  have hform (j) : constantCoeff (formAt ι r j fun i => conjugate ι τ (U i)) =
      ι c * ι (form Φ r y' j 0) := by simp [formAt, hU, form, Finset.mul_sum, mul_left_comm]
  simp only [G'.form_zero] at hform
  set w := (formAt ι r none fun i => conjugate ι τ (U i))⁻¹
  have hw : (formAt ι r none fun i => conjugate ι τ (U i)) * w = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by simpa [hform] using c0)
  have h := inClosure_graphChart (inClosure_graphCone G M hψ G'.integral.mem hγ hφ) hw
  have h0 (a) : constantCoeff (formAt ι r (some a) fun i => conjugate ι τ (U i) * w) = 0 := by
    simp [formAt_mul, hform]
  have e := eq_subst_of_inClosure G' M' h
    (fun i => by simp [w, hU, hform, mul_right_comm _ _ (ι c)⁻¹, mul_inv_cancel₀ c0]) h0
  rw [e] at h
  refine ⟨_, h0, fun a => by rw [formAt_mul, mul_right_comm, mul_assoc, hw, mul_one], fun a => ?_⟩
  obtain ⟨q, -, q1, hq⟩ := hψ.series
  have := subst_mul_formAt G' M' hψ' h0 h a
  simp only [hq, mul_comm q, map_mul, formAt_mul] at this ⊢
  have hu : IsUnit (conjugate ι τ q * w) :=
    .mul (.map _ (by simp [isUnit_iff_constantCoeff, q1])) (.of_mul_eq_one_right _ hw)
  exact hu.mul_right_cancel (by linear_combination this)

end model

theorem boundedBy_conjugate (hτ : Count.IsLocal ι τ) (hf : BoundedBy ρ f) :
    BoundedBy ρ (conjugate ι τ f) := fun d => (Rational.norm_transfer hτ _).trans_le (hf d)

theorem boundedBy_sub_conjugate (hτ : Count.IsLocal ι τ) (hρ : ρ ∈ Set.Ioo 0 1)
    (hr : ∀ j i, ‖ι (r j i) - ι (τ (r j i))‖ ≤ ρ) (hV : ∀ i, BoundedBy 1 (V i))
    (h1 : formAt ι r none V = 1) {a : Fin g} {x : MvPowerSeries (Fin g) ℂ_[p]}
    (hx : formAt ι r (some a) V = x) (bx : BoundedBy 1 x)
    (hf : f * formAt ι r none (fun i => conjugate ι τ (V i)) =
      formAt ι r (some a) fun i => conjugate ι τ (V i)) : BoundedBy ρ (f - conjugate ι τ x) := by
  have key (j) : BoundedBy ρ
      (formAt ι r j (fun i => conjugate ι τ (V i)) - conjugate ι τ (formAt ι r j V)) := by
    rw [formAt, formAt, map_sum, ← Finset.sum_sub_distrib]
    refine Analytic.boundedBy_sum hρ.1.le fun i _ => ?_
    simpa [smul_eq_C_mul, conjugate, sub_mul] using
      Analytic.boundedBy_smul (hr j i) (boundedBy_conjugate hτ (hV i))
  have b := key none
  have b' := key (some a)
  rw [h1, map_one] at b
  rw [hx, ← hf] at b'
  generalize formAt ι r none (fun i => conjugate ι τ (V i)) = q at b b'
  have q1 : ‖constantCoeff q‖ = 1 := by
    have : ‖constantCoeff q - 1‖ < ‖(1 : ℂ_[p])‖ := by simpa using (b 0).trans_lt hρ.2
    simpa using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne).trans (max_eq_right this.le)
  have bq : BoundedBy 1 q := by simpa using (boundedBy_mono b hρ.2.le).add Analytic.boundedBy_one
  convert (b'.sub (mul_one ρ ▸ b.mul (boundedBy_conjugate hτ bx))).mul (Analytic.boundedBy_inv bq q1)
    using 1
  · ring
  · rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (norm_ne_zero_iff.1 (by simp [q1]))]
    ring

theorem exists_boundedBy_sub (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) (G' : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y' Z)
    (M' : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y' F' U') (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ)
    (hψ' : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y' F' U' φ' Q' ψ') (hγ : IsTateMatrix τ (Z y) (Z y') γ)
    (hφ : φ'.map (Int.cast : ℤ → ℤ_[p]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[p]))
    (hτ : Count.IsInertial ι τ) (hy : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) :
    ∃ ρ ∈ Set.Ioo 0 1, ∀ a, BoundedBy ρ (ψ' a - ψ a) := by
  obtain ⟨χ, h0, hχ, hχψ⟩ := exists_change_of_parameters G M G' M' hψ hψ' hγ hφ
  obtain ⟨K, _, hK⟩ := hψ.finite (Rational.isAlgebraic_coordinate G hy)
  obtain ⟨ρ₀, h1, hρ₀⟩ := Rational.exists_norm_transfer_sub_le hτ K
  have ge {x : ℝ} (hx : x < 1) : ∀ᶠ ρ in 𝓝[<] 1, x ≤ ρ := nhdsWithin_le_nhds (le_mem_nhds hx)
  have small (j i) : ‖ι (r j i) - ι (τ (r j i))‖ < 1 :=
    (norm_sub_rev _ _).trans_lt (hτ.2 _ (G.norm_const_le_one _))
  have hp : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨ρ, hp, h1, hr, hρ⟩ := ((ge hp).and ((ge h1).and ((eventually_all.2 fun j =>
    eventually_all.2 fun i => ge (small j i)).and (Ioo_mem_nhdsLT one_pos)))).exists
  refine ⟨ρ, hρ, fun a => ?_⟩
  have bχ (a) : BoundedBy ρ (χ a - X a) := by
    simpa [conjugate] using boundedBy_sub_conjugate hτ.1 hρ hr M.boundedBy (formAt_none G M)
      (formAt_some G M a) (Analytic.boundedBy_X a) (hχ a)
  have b₁ := boundedBy_subst_sub_subst (hψ'.integral a) constantCoeff_X h0 hρ Analytic.boundedBy_X bχ
  have b₂ := boundedBy_sub_conjugate hτ.1 hρ hr
    (fun i => (M.boundedBy i).subst hψ.constantCoeff_eq hψ.integral)
    (formAt_none_subst G M hψ.constantCoeff_eq) (formAt_some_subst G M hψ.constantCoeff_eq a)
    (hψ.integral a) (hχψ a)
  obtain ⟨h, -, hh, b₃⟩ := hK a
  replace b₃ := boundedBy_mono b₃ hp
  have b₄ : BoundedBy ρ (conjugate ι τ h - h) := fun d => (hρ₀ _ (hh d)).trans h1
  convert (((b₂.sub b₁).add (boundedBy_conjugate hτ.1 b₃)).add b₄).sub b₃ using 1
  rw [subst_self, id, map_sub]
  ring

end MainClauses.AnabelianReciprocity.ProP.Comparison.Conjugates
