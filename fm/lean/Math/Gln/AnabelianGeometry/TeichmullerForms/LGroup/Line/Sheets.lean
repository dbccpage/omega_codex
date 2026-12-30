import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Slits
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Lifting

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] {j : k →+* ℂ} {Z Z' : Set ℂ} {p q : Point k Ω}

theorem joins_of_convex {P : ℝ → Point k Ω} (hP : Continuous P) (hj : ∀ s, (P s).const = j) {J : Set ℝ}
    (hJ : Convex ℝ J) (hZ : ∀ s ∈ J, (P s).coord ∉ Z) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    Joins j Z (P s) (P t) :=
  let ⟨ℓ, hℓ⟩ := JoinedIn.of_segment_subset (hJ.segment_subset hs ht)
  ⟨ℓ.map hP, fun u => ⟨hj _, hZ _ (hℓ u)⟩⟩

theorem Follows.halves {f : ℝ → ℂ} (h : Follows (fun _ => j) (fun s => f (2 * Real.pi * s)) p q)
    (first : ∀ θ, 0 ≤ Real.sin θ → f θ ∉ Z) (second : ∀ θ, Real.sin θ ≤ 0 → f θ ∉ Z') :
    ∃ m : Point k Ω, m.coord = f Real.pi ∧ Joins j Z p m ∧ Joins j Z' m q := by
  obtain ⟨P, hP⟩ := h
  have hπ := Real.pi_pos
  have coord {s} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : (P.extend s).coord = f (2 * Real.pi * s) := by
    rw [P.extend_apply ⟨h₀, h₁⟩, (hP _).2]
  have key {Z s t} (h : s ≤ t) hZ := joins_of_convex (Z := Z) P.continuous_extend (fun _ => (hP _).1)
    (convex_Icc s t) hZ ⟨le_rfl, h⟩ ⟨h, le_rfl⟩
  refine ⟨P.extend 2⁻¹, by rw [coord (by norm_num) (by norm_num)]; congr 1; ring, ?_, ?_⟩
  · simpa only [P.extend_zero] using key (s := 0) (t := 2⁻¹) (by norm_num) fun s ⟨h₀, h₁⟩ =>
      coord h₀ (by linarith) ▸ first _ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  · simpa only [P.extend_one] using key (s := 2⁻¹) (t := 1) (by norm_num) fun s ⟨h₀, h₁⟩ =>
      coord (by linarith) h₁ ▸ second _ ((Real.sin_sub_two_pi _).ge.trans
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)))

theorem Joins.eq_of_cover {Y : Type} {f f' : Point k Ω → Y} (h : Joins j (Z ∩ Z') p q) (hZ : IsClosed Z)
    (hZ' : IsClosed Z') (hf : ∀ x y, Joins j Z x y → f x = f y) (hf' : ∀ x y, Joins j Z' x y → f' x = f' y)
    (agree : ∀ x : Point k Ω, x.const = j → x.coord ∉ Z → x.coord ∉ Z' → f x = f' x) (hp : p.coord ∉ Z)
    (hq : q.coord ∉ Z) : f p = f q := by
  classical
  obtain ⟨P, hP⟩ := h
  let F (x : Point k Ω) := if x.coord ∈ Z then f' x else f x
  have near {Z s} (hZ : IsClosed Z) (hs : (P.extend s).coord ∉ Z) :
      ∀ᶠ t in 𝓝 s, Joins j Z (P.extend t) (P.extend s) := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1
      (hZ.isOpen_compl.preimage (Point.continuous_coord.comp P.continuous_extend)) s hs
    exact mem_of_superset (Metric.ball_mem_nhds s hε) fun t ht =>
      joins_of_convex P.continuous_extend (fun _ => (hP _).1) (convex_ball s ε) h ht (Metric.mem_ball_self hε)
  have : IsLocallyConstant fun s => F (P.extend s) := (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
    obtain hs | hs := not_and_or.1 (show (P.extend s).coord ∉ Z ∩ Z' from (hP _).2)
    · exact (near hZ hs).mono fun t ht => by simpa [F, hs, ht.source_mem.2] using hf _ _ ht
    · have (x : Point k Ω) (hx : x.const = j ∧ x.coord ∉ Z') : F x = f' x :=
        ite_eq_left_iff.2 fun h => agree x hx.1 h hx.2
      exact (near hZ' hs).mono fun t ht => by rw [this _ ht.source_mem, this _ ht.target_mem, hf' _ _ ht]
  simpa [F, hp, hq] using this.apply_eq_of_preconnectedSpace 0 1

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] {G : Type} [Group G] [TopologicalSpace G]
  {r : ℕ} {S : Fin r → k} {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G} {γ : Ω ≃ₐ[RatFunc k] Ω} {z : ℂ}

variable (j Z μ) in
structure IsSheetNumber (F : Point k Ω → G) : Prop where
  smul : ∀ (γ : Ω ≃ₐ[RatFunc k] Ω) {p : Point k Ω}, p.const = j → p.coord ∉ Z → F (γ • p) = μ γ * F p
  eq : ∀ {p q}, Joins j Z p q → F p = F q

variable [IsAlgClosure (RatFunc k) Ω] [CharZero k]

theorem exists_joins_over (hp : p.const = j) (h : JoinedIn Zᶜ p.coord z) :
    ∃ q : Point k Ω, q.coord = z ∧ Joins j Z p q := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨q, hq⟩ := exists_follows (js := fun _ => j) (fun _ => continuous_const) ℓ.continuous p (by simpa)
  exact ⟨q, by simpa using hq.target.2, joins_iff.2 ⟨ℓ, hℓ, hq⟩⟩

theorem exists_joins_smul (hp : p.const = j) (hq : q.const = j) (h : JoinedIn Zᶜ p.coord q.coord) :
    ∃ γ : Ω ≃ₐ[RatFunc k] Ω, Joins j Z (γ • p) q := by
  obtain ⟨x, hx, joins⟩ := exists_joins_over hp h
  obtain ⟨γ, rfl⟩ := Point.exists_smul_eq (joins.target_mem.1.trans hq.symm) hx
  exact ⟨γ, joins.smul γ⟩

theorem exists_follows_loop {ℓ : I → ℂ} (hℓ : Continuous ℓ) (loop : ℓ 1 = ℓ 0) (hj : p.const = j)
    (hz : p.coord = ℓ 0) : ∃ γ : Ω ≃ₐ[RatFunc k] Ω, Follows (fun _ => j) ℓ (γ • p) p := by
  obtain ⟨q, hq⟩ := exists_follows (js := fun _ => j) (fun _ => continuous_const) hℓ p ⟨hj, hz⟩
  obtain ⟨γ, h⟩ := Point.exists_smul_eq (hq.target.1.trans hj.symm) (by rw [hq.target.2, loop, hz])
  exact ⟨γ, by simpa only [h] using hq.smul γ⟩

variable [TotallyDisconnectedSpace G]

theorem UnramifiedOff.free_homotopy (hμ : UnramifiedOff S μ) (H : I → I → ℂ) (hH : Continuous ↿H)
    (hS : ∀ s u, H s u ∉ Set.range (j ∘ S)) (loop : ∀ s, H s 1 = H s 0)
    (h : Follows (fun _ => j) (H 0) (γ • p) p) :
    ∃ (q : Point k Ω) (δ : Ω ≃ₐ[RatFunc k] Ω), μ γ = μ δ ∧ Follows (fun _ => j) (H 1) (δ • q) q := by
  obtain ⟨q, hq⟩ := exists_follows (js := fun _ => j) (ℓ := (H · 1)) (fun _ => continuous_const)
    (hH.comp (.prodMk_left 1)) p h.target
  obtain ⟨δ, hδ⟩ := exists_follows_loop (ℓ := H 1) (hH.comp (.prodMk_right 1)) (loop 1) hq.target.1
    (hq.target.2.trans (loop 1))
  refine ⟨q, δ, ?_, hδ⟩
  simpa [mul_inv_eq_one] using hμ.square (js := fun _ => j) (p' := γ • q) (γ := γ * δ⁻¹) H hH hS
    (by simpa only [loop] using hq.smul γ) hq h (by simpa [smul_smul] using hδ.smul (γ * δ⁻¹))

theorem UnramifiedOff.eq_one_of_isSlit (hμ : UnramifiedOff S μ) (hZ : IsSlit Z) (hS : Set.range (j ∘ S) ⊆ Z)
    (h : Joins j Z (γ • p) p) : μ γ = 1 := by
  obtain ⟨ℓ, hℓ, h⟩ := joins_iff.1 h
  have cont := h.continuous
  have loop : ℓ 1 = ℓ 0 := by rw [← h.source.2, ← h.target.2, Point.smul_coord]
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨v, flow, ball⟩ := hZ R
  have small (s u : I) : (σ s : ℝ) * ℓ u + v ∉ Set.range (j ∘ S) := fun h => ball _ (by
    rw [norm_mul, Complex.norm_of_nonneg (σ s).2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (σ s).2.2).trans (hR u trivial)) (hS h)
  obtain ⟨p₁, γ₁, e₁, h₁⟩ := hμ.free_homotopy (γ := γ) (p := p) (fun s u => ℓ u + (s : ℝ) * v) (by fun_prop)
    (fun s u h => flow _ (hℓ u) s (hS h)) (by simp [loop]) (by simpa using h)
  obtain ⟨p₂, γ₂, e₂, h₂⟩ := hμ.free_homotopy (γ := γ₁) (p := p₁) (fun s u => (σ s : ℝ) * ℓ u + v) (by fun_prop)
    small (by simp [loop]) (by simpa using h₁)
  replace h₂ : Follows (fun _ => j) (fun _ => v) (γ₂ • p₂) p₂ := by simpa using h₂
  have still : Follows (fun _ => j) (fun _ => v) p₂ p₂ := ⟨.refl _, fun _ => h₂.target⟩
  rw [e₁, e₂]
  exact hμ.square (js := fun _ => j) (fun _ _ => v) continuous_const (fun _ _ => by simpa using small 1 0)
    (still.smul γ₂) still h₂ (still.smul γ₂)

theorem UnramifiedOff.exists_isSheetNumber (hμ : UnramifiedOff S μ) (hZ : IsSlit Z)
    (hS : Set.range (j ∘ S) ⊆ Z) (hj : p.const = j) (hp : p.coord ∉ Z) : ∃ F, IsSheetNumber j Z μ F ∧ F p = 1 := by
  choose! f hf using fun (q : Point k Ω) (hq : q.const = j ∧ q.coord ∉ Z) =>
    exists_joins_smul hj hq.1 (hZ.joinedIn hp hq.2)
  have key {q} (δ : Ω ≃ₐ[RatFunc k] Ω) (h : Joins j Z (δ • p) q) : μ (f q) = μ δ := by
    simpa [inv_mul_eq_one] using hμ.eq_one_of_isSlit (γ := (f q)⁻¹ * δ) (p := p) hZ hS
      (by simpa [smul_smul] using Joins.smul (f q)⁻¹ (h.trans (hf q h.target_mem).symm))
  refine ⟨fun q => μ (f q), ⟨fun γ q hj hq => ?_, fun h => key _ ((hf _ h.target_mem).trans h.symm)⟩,
    (key 1 (.refl ⟨hj, hp⟩)).trans (map_one μ)⟩
  exact (key (γ * f q) ((hf q ⟨hj, hq⟩).smul γ)).trans (map_mul ..)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
