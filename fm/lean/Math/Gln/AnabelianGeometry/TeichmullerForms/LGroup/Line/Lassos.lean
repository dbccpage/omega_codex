import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Sheets

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

variable {k Ω G : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [Group G] {r : ℕ}

def ofTransitions (r : ℕ) (w : ℕ → G) : SurfaceGroup 0 (r + 1) →* G :=
  lift ![] ![] (Fin.cons (w r * (w 0)⁻¹) fun i => w i * (w (i + 1))⁻¹) (by
    have : (List.ofFn fun i : Fin r => w i * (w (i + 1))⁻¹).prod = w 0 * (w r)⁻¹ := by
      induction r with
      | zero => simp
      | succ r ih => rw [List.ofFn_succ']; simp [ih]
    simp [AnabelianReciprocityLaw.surfaceWord, this])

theorem mem_range_ofTransitions (w : ℕ → G) {n : ℕ} (h : n ≤ r) : w 0 * (w n)⁻¹ ∈ (ofTransitions r w).range := by
  induction n with
  | zero => rw [mul_inv_cancel]; exact one_mem _
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    exact ⟨x * c (Fin.succ ⟨n, h⟩), by rw [map_mul, hx, ofTransitions, lift_c, Fin.cons_succ]; simp⟩

variable [TopologicalSpace G] (j : k →+* ℂ) (T : Fin r → ℂ) (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G)

def IsLassoMonodromy (Z : Set ℂ) (p : Point k Ω) (z : Option ℂ) (x : G) : Prop :=
  ∀ᶠ ε in 𝓝[>] 0, ∃ (q : Point k Ω) (γ : Ω ≃ₐ[RatFunc k] Ω), μ γ = x ∧ Joins j Z p q ∧
    Follows (fun _ => j) (cuspLoop z ε) (γ • q) q

structure AreLassos (p : Point k Ω) (ρ : SurfaceGroup 0 (r + 1) →* G) : Prop where
  loops : μ '' {γ | Joins j (Set.range T) (γ • p) p} = Set.range ρ
  lasso : ∀ i, IsLassoMonodromy j μ (Set.range T) p (Fin.cases none (fun i => some (T i)) i) (ρ (c i))

structure Gluing (κ : ℝ) where
  lower : Point k Ω → G
  upper : Point k Ω → G
  transition : ℕ → G
  isLower : IsSheetNumber j (rays κ T (-1)) μ lower
  isUpper : IsSheetNumber j (rays κ T 1) μ upper
  upper_eq : ∀ {n} {p : Point k Ω}, p.const = j → p.coord ∈ strip κ T n → upper p = lower p * transition n

variable {j T μ} {κ : ℝ} {Z : Set ℂ} {p q : Point k Ω} {γ : Ω ≃ₐ[RatFunc k] Ω}

theorem IsLassoMonodromy.conj {z x} (h : IsLassoMonodromy j μ Z p z x) (hγ : Joins j Z (γ • p) p) :
    IsLassoMonodromy j μ Z p z (μ γ * x * (μ γ)⁻¹) :=
  h.mono fun _ ⟨q, δ, hδ, hq, h⟩ => ⟨γ • q, γ * δ * γ⁻¹, by simp [hδ], hγ.symm.trans (hq.smul γ),
    by simpa [smul_smul] using h.smul γ⟩

namespace Gluing
variable (W : Gluing j T μ κ) {f : ℝ → ℂ} {m n : ℕ}

theorem upper_first (h : Follows (fun _ => j) (fun s => f (2 * Real.pi * s)) (γ • q) q) (hq : W.lower q = 1)
    (first : ∀ θ, 0 ≤ Real.sin θ → f θ ∉ rays κ T 1) (second : ∀ θ, Real.sin θ ≤ 0 → f θ ∉ rays κ T (-1))
    (start : f 0 ∈ strip κ T m) (middle : f Real.pi ∈ strip κ T n) :
    μ γ = W.transition n * (W.transition m)⁻¹ := by
  obtain ⟨x, hx, h₁, h₂⟩ := h.halves first second
  obtain ⟨hj, hz⟩ : q.const = j ∧ q.coord = f 0 := by simpa using h.source
  have := W.isUpper.eq h₁
  rw [W.isUpper.smul γ hj (notMem_rays_of_mem_strip (hz ▸ start)), W.upper_eq hj (hz ▸ start),
    W.upper_eq h₁.target_mem.1 (hx ▸ middle), W.isLower.eq h₂, hq, one_mul, one_mul] at this
  exact eq_mul_inv_of_mul_eq this

theorem lower_first (h : Follows (fun _ => j) (fun s => f (2 * Real.pi * s)) (γ • q) q) (hq : W.lower q = 1)
    (first : ∀ θ, 0 ≤ Real.sin θ → f θ ∉ rays κ T (-1)) (second : ∀ θ, Real.sin θ ≤ 0 → f θ ∉ rays κ T 1)
    (start : f 0 ∈ strip κ T m) (middle : f Real.pi ∈ strip κ T n) :
    μ γ = W.transition m * (W.transition n)⁻¹ := by
  obtain ⟨x, hx, h₁, h₂⟩ := h.halves first second
  obtain ⟨hj, hz⟩ : q.const = j ∧ q.coord = f 0 := by simpa using h.source
  have := W.isUpper.eq h₂
  rw [W.upper_eq hj (hz ▸ start), W.upper_eq h₁.target_mem.1 (hx ▸ middle), ← W.isLower.eq h₁,
    W.isLower.smul γ hj (notMem_rays_of_mem_strip (hz ▸ start)), hq, one_mul, mul_one] at this
  exact eq_mul_inv_of_mul_eq this

theorem circle {i : Fin r} {R : ℝ} (hR : R ≠ 0) (near : ∀ θ, circleMap (T i) R θ ∈ wideStrip κ T i)
    (h : Follows (fun _ => j) (cuspLoop (some (T i)) R) (γ • q) q) (hq : W.lower q = 1) :
    μ γ = ofTransitions r W.transition (c i.succ) := by
  have avoid {e θ} (he : e ≠ 0) (h : 0 ≤ e * (R * Real.sin θ)) : circleMap (T i) R θ ∉ rays κ T e :=
    notMem_rays_of_mem_wideStrip he (near θ) (circleMap_ne_center hR) (by simpa [circleMap, mul_add] using h)
  rw [ofTransitions, lift_c, Fin.cons_succ]
  obtain hR | hR := hR.lt_or_gt
  · exact W.lower_first (f := circleMap (T i) R) h hq (fun _ _ => avoid (by simp) (by nlinarith))
      (fun _ _ => avoid (by simp) (by nlinarith)) (mem_strip_left (near _) (by simpa [abscissa, circleMap]))
      (mem_strip_right (near _) (by simpa [abscissa, circleMap]))
  · exact W.upper_first (f := circleMap (T i) R) h hq (fun _ _ => avoid (by simp) (by nlinarith))
      (fun _ _ => avoid (by simp) (by nlinarith)) (mem_strip_right (near _) (by simpa [abscissa, circleMap]))
      (mem_strip_left (near _) (by simpa [abscissa, circleMap]))

theorem eventually_circle (hT : StrictMono fun i => abscissa κ (T i)) (i : Fin (r + 1)) :
    let z : Option ℂ := Fin.cases none (fun i => some (T i)) i
    ∀ᶠ ε in 𝓝[>] 0, cuspLoop z ε 0 ∉ rays κ T (-1) ∧ ∀ (q : Point k Ω) (γ : Ω ≃ₐ[RatFunc k] Ω),
      Follows (fun _ => j) (cuspLoop z ε) (γ • q) q → W.lower q = 1 → μ γ = ofTransitions r W.transition (c i) := by
  cases i using Fin.cases with
  | zero =>
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually <| (eventually_gt_atTop 0).and <|
      (eventually_notMem_rays κ T (.inl rfl)).and <| (eventually_notMem_rays κ T (.inr rfl)).and <|
      eventually_mem_strip κ T] with ε ⟨hε, up, down, right, left⟩
    have far (θ) : ε⁻¹ ≤ ‖(circleMap 0 ε θ)⁻¹‖ := by simpa using le_abs_self ε⁻¹
    have im (θ) : (circleMap 0 ε θ)⁻¹.im = -(ε⁻¹ * Real.sin θ) := by
      rw [circleMap_zero_inv, circleMap_zero_im, Real.sin_neg, mul_neg]
    refine ⟨notMem_rays_of_mem_strip (n := r) (by simpa [cuspLoop, circleMap] using right), fun q γ h hq => ?_⟩
    rw [ofTransitions, lift_c, Fin.cons_zero]
    exact W.lower_first (f := fun θ => (circleMap 0 ε θ)⁻¹) h hq
      (fun θ _ => down _ (far θ) (by rw [im]; nlinarith)) (fun θ _ => up _ (far θ) (by rw [im]; nlinarith))
      (by simpa [circleMap] using right) (by simpa [circleMap] using left)
  | succ i =>
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (eventually_closedBall_subset (wideStrip_mem_nhds (i := i) hT))] with ε (hε : 0 < ε) ball
    have near (θ) := ball (circleMap_mem_closedBall (T i) hε.le θ)
    exact ⟨notMem_rays_of_mem_strip (mem_strip_right (near _) (by simpa [abscissa, cuspLoop, circleMap])),
      fun q γ => W.circle hε.ne' near⟩

theorem mem_range (hT : StrictMono fun i => abscissa κ (T i)) (hp : p.coord ∉ rays κ T (-1))
    (hW : W.lower p = 1) (h : Joins j (Set.range T) (γ • p) p) : μ γ ∈ (ofTransitions r W.transition).range := by
  let H := (ofTransitions r W.transition).range
  have := (h.anti (rays_inter_subset hT)).eq_of_cover (f := fun x => (W.lower x : G ⧸ H))
    (f' := fun x => ↑(W.upper x * (W.transition 0)⁻¹)) isClosed_rays isClosed_rays
    (fun _ _ h => by rw [W.isLower.eq h]) (fun _ _ h => by rw [W.isUpper.eq h]) (fun x hj h₁ h₂ => by
      obtain ⟨n, hn, hx⟩ := exists_mem_strip hT h₁ h₂
      simpa [QuotientGroup.eq, W.upper_eq hj hx, mul_assoc] using H.inv_mem (mem_range_ofTransitions _ hn))
    (by simpa) hp
  simpa only [QuotientGroup.eq, W.isLower.smul γ h.target_mem.1 hp, hW, mul_one, inv_mem_iff] using this

end Gluing

theorem continuous_cuspLoop {ε : ℝ} : ∀ z, Continuous (cuspLoop z ε)
  | none => show Continuous fun s : I => (circleMap 0 ε (2 * Real.pi * s))⁻¹ by
    simp only [circleMap_zero_inv]; fun_prop
  | some z => show Continuous fun s : I => circleMap z ε (2 * Real.pi * s) by fun_prop

theorem cuspLoop_one (z : Option ℂ) (ε : ℝ) : cuspLoop z ε 1 = cuspLoop z ε 0 := by
  cases z <;> simp [cuspLoop, circleMap]

theorem IsLassoMonodromy.mem_image {z x} (h : IsLassoMonodromy j μ Z p z x) (hZ : Z.Finite) :
    x ∈ μ '' {γ | Joins j Z (γ • p) p} := by
  obtain ⟨ε, ⟨q, γ, hγ, hq, h⟩, hε : 0 < ε, avoid⟩ := (h.and <| eventually_mem_nhdsWithin.and <|
    (nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0)
      (hZ.image fun y => ‖z.elim y⁻¹ (y - ·)‖).compl_mem_cofinite).exists
  refine ⟨γ, ((hq.smul γ).trans (joins_iff.2 ⟨_, fun s hs => avoid ⟨_, hs, ?_⟩, h⟩)).trans hq.symm, hγ⟩
  cases z <;> simp [cuspLoop, hε.le]

variable [IsAlgClosure (RatFunc k) Ω] [CharZero k]

theorem Gluing.areLassos (W : Gluing j T μ κ) (hT : StrictMono fun i => abscissa κ (T i)) (hj : p.const = j)
    (hp : p.coord ∉ rays κ T (-1)) (hW : W.lower p = 1) : AreLassos j T μ p (ofTransitions r W.transition) := by
  have lasso (i) : IsLassoMonodromy j μ (Set.range T) p _ _ := (W.eventually_circle hT i).mono fun ε ⟨start, h⟩ => by
    obtain ⟨q, hz, hq⟩ := exists_joins_over hj ((isSlit_rays (.inr rfl)).joinedIn hp start)
    obtain ⟨γ, hγ⟩ := exists_follows_loop (continuous_cuspLoop _) (cuspLoop_one ..) hq.target_mem.1 hz
    exact ⟨q, γ, h q γ hγ (W.isLower.eq hq ▸ hW), hq.anti range_subset_rays, hγ⟩
  let M : Subgroup (Ω ≃ₐ[RatFunc k] Ω) :=
    { carrier := {γ | Joins j (Set.range T) (γ • p) p}
      one_mem' := JoinedIn.refl ⟨hj, fun h => hp (range_subset_rays h)⟩
      mul_mem' := fun {γ _} h h' => (Joins.smul γ h').trans h
      inv_mem' := fun {γ} h => by simpa [Joins] using (Joins.smul γ⁻¹ h).symm }
  exact ⟨(Set.image_subset_iff.2 fun _ => W.mem_range hT hp hW).antisymm <| Set.range_subset_iff.2 <|
    mem_of_generators ((M.map μ.toMonoidHom).comap (ofTransitions r W.transition)) (·.elim0) (·.elim0)
      fun i => (lasso i).mem_image (Set.finite_range T), lasso⟩

theorem UnramifiedOff.exists_gluing [TotallyDisconnectedSpace G]
    {S : Fin r → k} (hμ : UnramifiedOff S μ) (hS : Set.range (j ∘ S) ⊆ Set.range T) (hj : p.const = j)
    (hp : p.coord ∉ rays κ T (-1)) : ∃ W : Gluing j T μ κ, W.lower p = 1 := by
  obtain ⟨D, hD, h⟩ := hμ.exists_isSheetNumber (isSlit_rays (.inr rfl)) (hS.trans range_subset_rays) hj hp
  have slit : IsSlit (rays κ T 1) := isSlit_rays (.inl rfl)
  obtain ⟨z, hz⟩ := slit.exists_notMem
  obtain ⟨q, hq, rfl⟩ := exists_point Ω j z
  obtain ⟨U, hU, -⟩ := hμ.exists_isSheetNumber slit (hS.trans range_subset_rays) hq hz
  suffices ∀ n, ∃ w, ∀ x : Point k Ω, x.const = j → x.coord ∈ strip κ T n → U x = D x * w by
    choose w hw using this
    exact ⟨⟨D, U, w, hD, hU, hw _ _⟩, h⟩
  intro n
  by_cases! empty : ∀ x : Point k Ω, x.const = j → x.coord ∉ strip κ T n
  · exact ⟨1, fun x hj hx => (empty x hj hx).elim⟩
  obtain ⟨x, hj, hx⟩ := empty
  refine ⟨(D x)⁻¹ * U x, fun y hj' hy => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_joins_smul (Z := (strip κ T n)ᶜ) hj hj'
    (.of_segment_subset (by simpa using convex_strip.segment_subset hx hy))
  have key {e F} (hF : IsSheetNumber j (rays κ T e) μ F) : F y = μ γ * F x := by
    rw [← hF.eq (hγ.anti fun _ h h' => notMem_rays_of_mem_strip h' h), hF.smul γ hj (notMem_rays_of_mem_strip hx)]
  simp [key hD, key hU]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
