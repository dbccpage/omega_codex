import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.DenseMonodromy
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Lassos
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Inertia
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology Markings
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k] {r : ℕ} {j : k →+* ℂ}
  {S : Fin r → k} {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (r + 1)} {p : Point k Ω}

private theorem withInfinity_injective {L : Type} {S : Fin r → L} (hS : Injective S) : Injective (withInfinity S) :=
  Fin.cons_injective_iff.2 ⟨by simp, (Option.some_injective _).comp hS⟩

omit [CharZero k] in
theorem UnramifiedOff.of_isMarking (hμ : IsMarking (withInfinity S) μ) : UnramifiedOff S μ := fun p hp γ hγ =>
  hμ.eq_one_of_fixes p.hom (by simpa [withInfinity, Point.hom_algebraMap, sub_eq_zero, eq_comm (a := p.coord)] using hp) γ
    fun f => by simpa using congr(($hγ).hom (γ • f)).symm

omit [IsAlgClosed k] in
theorem UnramifiedOff.exists_areLassos (hμ : UnramifiedOff S μ) (hS : Injective S) (j : k →+* ℂ) :
    ∃ (p : Point k Ω) (ρ : _), AreLassos j (j ∘ S) μ p ρ := by
  obtain ⟨κ, π, hπ⟩ := exists_strictMono_abscissa (j.injective.comp hS)
  have range : Set.range ((j ∘ S) ∘ π) = Set.range (j ∘ S) := π.surjective.range_comp _
  obtain ⟨z, hz⟩ := (isSlit_rays (κ := κ) (T := (j ∘ S) ∘ π) (.inr rfl)).exists_notMem
  obtain ⟨p, hj, rfl⟩ := exists_point Ω j z
  obtain ⟨W, hW⟩ := hμ.exists_gluing range.ge hj hz
  obtain ⟨loops, lasso⟩ := W.areLassos hπ hj hz hW
  rw [range] at loops lasso
  let e := Equiv.Perm.decomposeFin.symm (0, π.symm)
  obtain ⟨f, hf⟩ := exists_perm_cusps (g := 0) e
  refine ⟨p, (ofTransitions r W.transition).comp f, loops.trans (f.surjective.range_comp _).symm, fun i => ?_⟩
  obtain ⟨x, hx⟩ := isConj_iff.1 (hf i)
  obtain ⟨γ, hγ, h⟩ := loops.ge ⟨x, rfl⟩
  convert (lasso (e i)).conj hγ using 1
  · cases i using Fin.cases <;> simp [e]
  · simp [← hx, h]

theorem AreLassos.exists_isBetti {ρ} (h : AreLassos j (j ∘ S) μ p ρ) (hr : 2 ≤ r)
    (hμ : IsMarking (withInfinity S) μ) :
    ∃ ν, IsMarking (withInfinity S) ν ∧ IsBetti j S ν p ∧ ∀ γ x, μ γ = ρ x → ν γ = η x := by
  obtain ⟨hj, hp⟩ := JoinedIn.target_mem (h.loops.ge ⟨1, rfl⟩).choose_spec.1
  have onto : Surjective (Completion.lift ρ) := by
    rw [← Set.range_eq_univ, range_lift, ← h.loops]
    exact (hμ.surjective.denseRange.dense_image (map_continuous μ)
      (by simpa only [hj] using dense_monodromy (Set.countable_range _) p hp)).closure_eq
  obtain ⟨α, hα⟩ : ∃ α : Aut (ProSurface 0 (r + 1)), ∀ x, ρ x = α (η x) :=
    ⟨.ofBijective _ ⟨Completion.injective_of_surjective _ onto, onto⟩, fun x => (Completion.lift_η ρ x).symm⟩
  have keeps (i) : MapsCusp α i i := by
    obtain ⟨V, hV, γ, hγ, e⟩ := Limit.exists_mem_inertiaAt (j := j) (z := withInfinity S i)
      (isClosed_eq (map_continuous μ) (continuous_const (y := ρ (c i))))
      ((h.lasso i).mono fun ε ⟨q, γ, e, _, h⟩ => ⟨q, γ, e, by cases i using Fin.cases <;> exact h⟩)
    obtain ⟨d, hd⟩ := hμ.cusp i V hV
    obtain ⟨x, hx, e⟩ := hd.le ⟨γ, hγ, e⟩
    obtain ⟨m, rfl⟩ := mem_inertia.1 hx
    exact (mapsCusp_iff (by omega)).2 ⟨d, m, (e.trans (hα _)).symm⟩
  have value (γ x) (h : μ γ = ρ x) : α⁻¹ (μ γ) = η x := by simp [h, hα]
  refine ⟨α⁻¹.hom.comp μ, ⟨(EquivLike.surjective α⁻¹).comp hμ.surjective,
    (μ.toMonoidHom.ker_comp_of_injective α⁻¹.hom.toMonoidHom (EquivLike.injective α⁻¹)).trans hμ.ker, fun i V hV => ?_⟩,
    ⟨(Set.image_comp ⇑α⁻¹ μ _).trans ?_, fun i => (h.lasso i).mono fun _ ⟨q, γ, e, h⟩ => ⟨q, γ, value _ _ e, h⟩⟩, value⟩
  · obtain ⟨d, hd⟩ := hμ.cusp i V hV
    refine ((keeps i).inv.mul (mapsCusp_innerAut d i)).imp fun _ => Eq.trans ((Set.image_comp ⇑α⁻¹ μ _).trans ?_)
    rw [hd, Set.image_image]
    rfl
  · rw [h.loops, ← Set.range_comp]
    simp [comp_def, hα]

variable (Ω) in
theorem exists_isBetti [RiemannLine] (j : k →+* ℂ) (hr : 2 ≤ r) {S : Fin r → k} (hS : Injective S) :
    ∃ μ, ∃ p : Point k Ω, IsMarking (withInfinity S) μ ∧ IsBetti j S μ p := by
  obtain ⟨μ, hμ⟩ := exists_isMarking Ω (withInfinity_injective hS)
  obtain ⟨p, ρ, h⟩ := (UnramifiedOff.of_isMarking hμ).exists_areLassos hS j
  obtain ⟨ν, hν, B, -⟩ := h.exists_isBetti hr hμ
  exact ⟨ν, p, hν, B⟩

def rotate : MulAut (SurfaceGroup 0 3) :=
  MonoidHom.toMulEquiv (lift a b (fun i => c (i + 1)) (by simp [AnabelianReciprocityLaw.surfaceWord, Tripod.c_two]))
    (lift a b (fun i => c (i + 2)) (by simp [AnabelianReciprocityLaw.surfaceWord, Tripod.c_two]))
    (by ext <;> simp [add_assoc]) (by ext <;> simp [add_assoc])

theorem rotate_c (i : Fin 3) : rotate (c i) = c (i + 1) := by simp [rotate]

theorem mem_pointOver {q : Point ℂ Functions} {z : ℂ} : q.hom ∈ PointOver z ↔ q.const = .id ℂ ∧ q.coord = z :=
  ⟨fun h => ⟨RingHom.ext fun x => (h (C x)).trans eval_C, (h X).trans eval_X⟩,
    fun h f => by rw [q.hom_algebraMap, h.1, h.2, eval₂_id]⟩

theorem isMonodromy_iff {p : Point ℂ Functions} {ℓ : ℝ → ℂ} {γ : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ)} :
    IsMonodromy p.hom ℓ γ ↔ Follows (fun _ => .id ℂ) (fun s => ℓ (2 * Real.pi * s)) (γ • p) p := by
  have hπ := Real.two_pi_pos
  constructor
  · rintro ⟨q, above, hq⟩
    have : Follows (fun _ => .id ℂ) (fun s => ℓ (2 * Real.pi * s)) p (γ⁻¹ • p) :=
      ⟨⟨⟨fun s => ⟨q (2 * Real.pi * s)⟩, Point.continuous_iff.2 fun f => (hq f).1.comp_continuous (by fun_prop)
          fun s : I => ⟨mul_nonneg hπ.le s.2.1, mul_le_of_le_one_right hπ.le s.2.2⟩⟩,
        Point.ext fun f => by simp [(hq f).2.1], Point.ext fun f => by simp [(hq f).2.2]⟩,
        fun s => mem_pointOver.1 (above _)⟩
    simpa using this.smul γ
  · intro h
    obtain ⟨P, hP⟩ := h.smul γ⁻¹
    have (s : ℝ) : ∃ q ∈ PointOver (ℓ s), s ∈ Set.Icc 0 (2 * Real.pi) → q = (P.extend (s / (2 * Real.pi))).hom := by
      by_cases hs : s ∈ Set.Icc 0 (2 * Real.pi)
      · refine ⟨_, mem_pointOver.2 ?_, fun _ => rfl⟩
        simp only [P.extend_apply (unitInterval.div_mem hs.1 hπ.le hs.2), hP, mul_div_cancel₀ _ hπ.ne', and_self]
      · exact ⟨_, mem_pointOver.2 (exists_point Functions _ _).choose_spec, (hs · |>.elim)⟩
    choose q above hq using this
    exact ⟨q, above, fun f => ⟨.congr (f := fun s => (P.extend (s / (2 * Real.pi))).hom f) (by fun_prop)
      fun s hs => congr($(hq s hs) f), by simp [hq 0 ⟨le_rfl, hπ.le⟩], by simp [hq _ ⟨hπ.le, le_rfl⟩]⟩⟩

variable [RiemannLine]

theorem exists_marking_circles : ∃ (μ : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ) →ₜ* Tripod) (p : Point ℂ Functions),
    IsMarking (withInfinity ![(0 : ℂ), 1]) ((hatAut rotate).hom.comp μ) ∧
    IsBetti (.id ℂ) ![0, 1] ((hatAut rotate).hom.comp μ) p ∧ p.const = .id ℂ ∧ p.coord = 1 / 2 ∧
    (∀ γ, Follows (fun _ => .id ℂ) (cuspLoop (some 0) (1 / 2)) (γ • p) p → μ γ = η (c 0)) ∧
    ∀ γ, Follows (fun _ => .id ℂ) (cuspLoop (some 1) (-1 / 2)) (γ • p) p → μ γ = η (c 1) := by
  obtain ⟨μ, hμ⟩ := exists_isMarking Functions
    (withInfinity_injective (S := ![(0 : ℂ), 1]) (by simp [Injective, Fin.forall_fin_two]))
  obtain ⟨p, hj, hz⟩ := exists_point Functions (.id ℂ) (1 / 2)
  have hp : p.coord ∉ rays 0 (RingHom.id ℂ ∘ ![0, 1]) (-1) := by norm_num [rays, abscissa, hz]
  obtain ⟨W, hW⟩ := (UnramifiedOff.of_isMarking hμ).exists_gluing subset_rfl hj hp
  obtain ⟨ν, hν, B, value⟩ :=
    (W.areLassos (by simp [Fin.strictMono_iff_lt_succ, abscissa]) hj hp hW).exists_isBetti le_rfl hμ
  obtain ⟨ν, rfl⟩ : ∃ ν', (hatAut rotate).hom.comp ν' = ν :=
    ⟨(hatAut rotate)⁻¹.hom.comp ν, DFunLike.ext _ _ fun γ => Aut.apply_inv_self (hatAut rotate) (ν γ)⟩
  have key (i : Fin 2) (R : ℝ) (hR : R ≠ 0) (near γ h) : ν γ = η (c i.castSucc) :=
    EquivLike.injective (hatAut rotate) ((value γ _ (W.circle (i := i) hR near h hW)).trans (by simp [rotate_c]))
  refine ⟨ν, p, hν, B, hj, hz, key 0 (1 / 2) (by norm_num) fun θ => ?_, key 1 (-1 / 2) (by norm_num) fun θ => ?_⟩
  all_goals
    norm_num [wideStrip, Fin.forall_fin_two, abscissa, circleMap]
    linarith [Real.cos_le_one θ]

theorem exists_isStandardMarking : ∃ μ, IsStandardMarking μ ∧
    IsMarking (withInfinity ![(0 : ℂ), 1]) ((hatAut rotate).hom.comp μ) ∧
    ∃ p, IsBetti (.id ℂ) ![0, 1] ((hatAut rotate).hom.comp μ) p := by
  obtain ⟨μ, p, hμ, B, hj, hz, h₀, h₁⟩ := exists_marking_circles
  have loop (z R) := exists_follows_loop (continuous_cuspLoop (some z)) (cuspLoop_one _ R) hj
  obtain ⟨γ₀, hγ₀⟩ := loop 0 (1 / 2) (by norm_num [hz, cuspLoop, circleMap])
  obtain ⟨γ₁, hγ₁⟩ := loop 1 (-1 / 2) (by norm_num [hz, cuspLoop, circleMap])
  refine ⟨μ, ⟨fun z z₀ z₁ q hq γ hγ => ?_,
    p.hom, γ₀, γ₁, isMonodromy_iff.2 hγ₀, isMonodromy_iff.2 hγ₁, h₀ _ hγ₀, h₁ _ hγ₁⟩, hμ, p, B⟩
  exact (EmbeddingLike.map_eq_one_iff (f := hatAut rotate)).1
    (hμ.eq_one_of_fixes q (by simp [withInfinity, hq _, or_imp, forall_and, sub_eq_zero, z₀, z₁]) γ hγ)

theorem isStandardMarking_conj {μ μ'} (h : IsStandardMarking μ) (h' : IsStandardMarking μ') :
    ∃ d, ∀ γ, μ' γ = d * μ γ * d⁻¹ := by
  obtain ⟨ν, p, hν, -, hj, hz, h₀, h₁⟩ := exists_marking_circles
  suffices ∀ μ, IsStandardMarking μ → ∃ d, ∀ γ, μ γ = inn d (ν γ) by
    obtain ⟨d, hd⟩ := this μ h
    obtain ⟨d', hd'⟩ := this μ' h'
    exact ⟨d' * d⁻¹, by simp [hd, hd', mul_assoc]⟩
  rintro μ ⟨unramified, q, γ₀, γ₁, hγ₀, hγ₁, e₀, e₁⟩
  replace hγ₀ := (isMonodromy_iff (p := ⟨q⟩)).1 hγ₀
  replace hγ₁ := (isMonodromy_iff (p := ⟨q⟩)).1 hγ₁
  obtain ⟨δ, hδ⟩ := Point.exists_smul_eq (hγ₀.target.1.trans hj.symm) (by simp [hγ₀.target.2, hz, circleMap])
  have move {ℓ} {γ : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ)} (h : Follows (fun _ => .id ℂ) ℓ (γ • ⟨q⟩) ⟨q⟩) :
      Follows (fun _ => .id ℂ) ℓ ((δ * γ * δ⁻¹) • p) p := by simpa [← hδ, smul_smul] using h.smul δ
  have ker (γ) (hγ : ν γ = 1) : μ γ = 1 := by
    refine inertiaOff_le (H := μ.ker) (isClosed_singleton.preimage (map_continuous μ)) ?_
      (hν.ker.le ((congrArg (hatAut rotate) hγ).trans (map_one _)))
    rintro (_ | z) hz V hV γ hγ
    · exact (hz ⟨0, rfl⟩).elim
    · obtain ⟨x, hx, e⟩ := hV.exists_point
      exact unramified z (fun h => hz ⟨1, h ▸ rfl⟩) (fun h => hz ⟨2, h ▸ rfl⟩) x hx γ (e.le hγ)
  refine ⟨ν δ, fun γ => ?_⟩
  have (w : Tripod) : inn (ν δ) (ν (word γ₀ γ₁ w)) = w := by
    rw [map_word, map_word]
    simp only [innerAut_apply, ← map_inv, ← map_mul, h₀ _ (move hγ₀), h₁ _ (move hγ₁), word_self]
  have := ker (γ⁻¹ * word γ₀ γ₁ (inn (ν δ) (ν γ))) (by
    rw [map_mul, EquivLike.injective _ (this (inn (ν δ) (ν γ))), map_inv, inv_mul_cancel])
  rwa [map_mul, map_word, e₀, e₁, word_self, map_inv, inv_mul_eq_one] at this

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
