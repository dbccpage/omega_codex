import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.DenseMonodromy

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k]
  {k' Ω' : Type} [Field k'] [Field Ω'] [Algebra k'[X] Ω'] [Algebra (RatFunc k') Ω']
  [IsScalarTower k'[X] (RatFunc k') Ω'] [IsAlgClosure (RatFunc k') Ω'] [IsAlgClosed k'] [CharZero k']
  {r : ℕ} {j : k →+* ℂ} {j' : k' →+* ℂ} {S : Fin r → k} {S' : Fin r → k'}
  {μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* ProSurface 0 (r + 1)} {μ' : (Ω' ≃ₐ[RatFunc k'] Ω') →ₜ* ProSurface 0 (r + 1)}
  {p q : Point k Ω} {p' q' : Point k' Ω'} {ℓ : I → ℂ} {γ δ : Ω ≃ₐ[RatFunc k] Ω}

set_option linter.unusedSectionVars false

namespace Betti

theorem eventually_avoids (T : Fin r → ℂ) (z : Option ℂ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ s, cuspLoop z ε s ∉ Set.range T := by
  have key (d : ℂ → ℝ) : ∀ᶠ ε in 𝓝[>] 0, ∀ i, d (T i) ≠ |ε| := by
    filter_upwards [self_mem_nhdsWithin, (nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)
      (Set.finite_range (d ∘ T)).compl_mem_cofinite] with ε hε h i hi
    exact h ⟨i, hi.trans (abs_of_pos hε)⟩
  cases z with
  | none => exact (key (‖·⁻¹‖)).mono fun ε h s ⟨i, hi⟩ => h i (by simp [hi, cuspLoop])
  | some z => exact (key (‖· - z‖)).mono fun ε h s ⟨i, hi⟩ => h i (by simp [hi, cuspLoop])

theorem eq_one (hμ : UnramifiedOff S μ) (hℓ : ∀ s, ℓ s ∉ Set.range (j ∘ S))
    (h : Follows (fun _ => j) ℓ p q) (h' : Follows (fun _ => j) ℓ p (γ • q)) : μ γ = 1 :=
  (hμ.unique (γ := 1) hℓ h h').symm.trans (map_one μ)

theorem exists_follows_smul (hℓ : Continuous ℓ) (hp : p.const = j ∧ p.coord = ℓ 0)
    (hq : q.const = j ∧ q.coord = ℓ 1) : ∃ γ : Ω ≃ₐ[RatFunc k] Ω, Follows (fun _ => j) ℓ p (γ • q) := by
  obtain ⟨x, hx⟩ := exists_follows (js := fun _ => j) (fun _ => continuous_const) hℓ p hp
  obtain ⟨γ, rfl⟩ := Point.exists_smul_eq (hq.1.trans hx.target.1.symm) (hq.2.trans hx.target.2.symm)
  exact ⟨γ, hx⟩

variable (j j' S S' μ μ') in
structure Transport (h : ℂ → ℂ) (R : Point k Ω → Point k' Ω' → Prop) : Prop where
  avoids : ∀ z ∉ Set.range (j ∘ S), h z ∉ Set.range (j' ∘ S')
  total : ∀ q : Point k Ω, q.const = j → ∃ q', R q q'
  smul : ∀ {q q'} (γ : Ω ≃ₐ[RatFunc k] Ω), R q q' → ∃ γ', μ' γ' = μ γ ∧ R (γ • q) (γ' • q')
  follows : ∀ {p p' q q' ℓ}, R p p' → R q q' → (∀ s, ℓ s ∉ Set.range (j ∘ S)) →
    Follows (fun _ => j) ℓ p q → ∃ δ, μ' δ = 1 ∧ Follows (fun _ => j') (h ∘ ℓ) p' (δ • q')

variable {h : ℂ → ℂ} {R : Point k Ω → Point k' Ω' → Prop}

theorem Transport.loop (T : Transport j j' S S' μ μ' h R) (hq : R q q') (hℓ : ∀ s, ℓ s ∉ Set.range (j ∘ S))
    (H : Follows (fun _ => j) ℓ (γ • q) q) :
    ∃ γ', μ' γ' = μ γ ∧ Follows (fun _ => j') (h ∘ ℓ) (γ' • q') q' := by
  obtain ⟨γ', hγ, hR⟩ := T.smul γ hq
  obtain ⟨δ, hδ, H⟩ := T.follows hR hq hℓ H
  exact ⟨δ⁻¹ * γ', by simp [hδ, hγ], by simpa [mul_smul] using H.smul δ⁻¹⟩

theorem Transport.loops (T : Transport j j' S S' μ μ' h R) (hp : R p p') :
    μ '' {γ | Joins j (Set.range (j ∘ S)) (γ • p) p} ⊆
      μ' '' {γ | Joins j' (Set.range (j' ∘ S')) (γ • p') p'} := by
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨ℓ, hℓ, H⟩ := joins_iff.1 hγ
  obtain ⟨γ', hγ, H⟩ := T.loop hp hℓ H
  exact ⟨γ', joins_iff.2 ⟨_, fun s => T.avoids _ (hℓ s), H⟩, hγ⟩

theorem Transport.isBetti (T : Transport j j' S S' μ μ' h R) (hp : R p p') (B : IsBetti j S μ p)
    (back : μ' '' {γ | Joins j' (Set.range (j' ∘ S')) (γ • p') p'} ⊆
      μ '' {γ | Joins j (Set.range (j ∘ S)) (γ • p) p})
    (circles : ∀ i, ∀ᶠ ε in 𝓝[>] 0, h ∘ cuspLoop (Fin.cases none (fun i => some (j (S i))) i) ε =
      cuspLoop (Fin.cases none (fun i => some (j' (S' i))) i) ε) : IsBetti j' S' μ' p' := by
  refine ⟨(back.antisymm (T.loops hp)).trans B.loops, fun i => ?_⟩
  filter_upwards [B.lasso i, circles i, eventually_avoids (j ∘ S) (Fin.cases none (fun i => some (j (S i))) i)]
    with ε ⟨q, γ, hγ, hq, H⟩ hε hS
  obtain ⟨q', hR⟩ := T.total q H.target.1
  obtain ⟨γ', hγ', H⟩ := T.loop hR hS H
  obtain ⟨ℓ, hℓ, L⟩ := joins_iff.1 hq
  obtain ⟨δ, hδ, L⟩ := T.follows hp hR hℓ L
  exact ⟨δ • q', δ * γ' * δ⁻¹, by simp [hδ, hγ', hγ], joins_iff.2 ⟨_, fun s => T.avoids _ (hℓ s), L⟩,
    by simpa [mul_smul, hε] using H.smul δ⟩

theorem transport_isotopy (hμ : UnramifiedOff S μ) {js : I → k →+* ℂ} (hj : ∀ x, Continuous (js · x))
    {h : I → ℂ → ℂ} (hc : Continuous ↿h) (h₀ : ∀ z, h 0 z = z) (hi : ∀ s, Injective (h s))
    (hS : ∀ s i, h s (js 0 (S i)) = js s (S i)) :
    Transport (js 0) (js 1) S S μ μ (h 1) fun q q' => Follows js (h · q.coord) q q' := by
  have avoids (s z) (hz : z ∉ Set.range (js 0 ∘ S)) : h s z ∉ Set.range (js s ∘ S) :=
    fun ⟨i, e⟩ => hz ⟨i, hi s ((hS s i).trans e)⟩
  refine ⟨avoids 1, fun q hq => exists_follows hj (by fun_prop) q ⟨hq, (h₀ _).symm⟩,
    fun γ H => ⟨γ, rfl, by simpa using H.smul γ⟩, fun {p p' q q' ℓ} hp hq hℓ H => ?_⟩
  have := H.continuous
  rw [H.source.2] at hp
  rw [H.target.2] at hq
  obtain ⟨δ, hδ⟩ := exists_follows_smul (ℓ := h 1 ∘ ℓ) (by fun_prop) hp.target hq.target
  exact ⟨δ, hμ.square (fun s u => h s (ℓ u)) (by fun_prop) (fun s u => avoids s _ (hℓ u)) hp hq
    (by simpa only [h₀] using H) hδ, hδ⟩

end Betti
open Betti

namespace IsBetti

theorem base (B : IsBetti j S μ p) : p.const = j ∧ p.coord ∉ Set.range (j ∘ S) :=
  have ⟨_, h, _⟩ := B.loops.ge ⟨1, rfl⟩
  (JoinedIn.target_mem h :)

theorem of_joins (B : IsBetti j S μ p) (h : Joins j (Set.range (j ∘ S)) p q) : IsBetti j S μ q :=
  ⟨.trans (congrArg _ (Set.ext fun γ => ⟨fun H => ((h.smul γ).trans H).trans h.symm,
    fun H => ((h.smul γ).symm.trans H).trans h⟩)) B.loops,
    fun i => (B.lasso i).mono fun _ ⟨x, γ, hγ, hx, H⟩ => ⟨x, γ, hγ, h.symm.trans hx, H⟩⟩

theorem exists_over (B : IsBetti j S μ p) {z : ℂ} (hz : z ∉ Set.range (j ∘ S)) :
    ∃ q : Point k Ω, q.coord = z ∧ IsBetti j S μ q := by
  obtain ⟨rfl, hp⟩ := B.base
  exact (p.exists_joins (Set.countable_range _) hp hz).imp fun _ => .imp_right B.of_joins

theorem conj (B : IsBetti j S μ (δ • p)) : IsBetti j S ((inn (μ δ)).hom.comp μ) p := by
  refine ⟨.trans (Set.Subset.antisymm ?_ ?_) B.loops, fun i => (B.lasso i).mono ?_⟩
  · rintro _ ⟨γ, h, rfl⟩
    exact ⟨δ * γ * δ⁻¹, by simpa [mul_smul] using Joins.smul δ h, by simp⟩
  · rintro _ ⟨γ, h, rfl⟩
    exact ⟨δ⁻¹ * γ * δ, by simpa [mul_smul] using Joins.smul δ⁻¹ h, by simp [mul_assoc]⟩
  · exact fun _ ⟨q, γ, hγ, hq, H⟩ => ⟨δ⁻¹ • q, δ⁻¹ * γ * δ, by simp [mul_assoc, hγ],
      by simpa using hq.smul δ⁻¹, by simpa [mul_smul] using H.smul δ⁻¹⟩

theorem mappingClass (B : IsBetti j S μ p) {f} (hf : f ∈ PureAut 0 (r + 1)) :
    IsBetti j S ((hatAut f).hom.comp μ) p := by
  refine ⟨(Set.image_comp (hatAut f) μ _).trans ?_, fun i => (B.lasso i).mono fun _ ⟨q, γ, hγ, hq, H⟩ => ?_⟩
  · rw [B.loops, ← Set.range_comp, ← f.surjective.range_comp η]
    simp [comp_def]
  obtain ⟨x, hx⟩ := isConj_iff.1 (inv_mem hf i)
  obtain ⟨δ, hδ, e⟩ := B.loops.ge ⟨x, rfl⟩
  refine ⟨δ • q, δ * γ * δ⁻¹, ?_, (JoinedIn.symm hδ).trans (hq.smul δ), by simpa [mul_smul] using H.smul δ⟩
  simpa [e, hγ] using congr(η (f $hx))

theorem exists_mappingClass (B : IsBetti j S μ p) (hμ : UnramifiedOff S μ)
    (hη : Injective (η (G := SurfaceGroup 0 (r + 1)))) {α : Aut (ProSurface 0 (r + 1))}
    (B' : IsBetti j S (α.hom.comp μ) q) : ∃ f ∈ PureAut 0 (r + 1), outer α = outer (hatAut f) := by
  wlog e : q = p generalizing α q
  · obtain ⟨q, hq, B'⟩ := B'.exists_over B.base.2
    obtain ⟨δ, rfl⟩ := Point.exists_smul_eq (B.base.1.trans B'.base.1.symm) hq.symm
    simpa using this (α := inn (α (μ δ)) * α) B'.conj rfl
  subst e
  have image : α '' Set.range η = Set.range η := by rw [← B.loops, ← Set.image_comp, B.loops]; exact B'.loops
  choose f hf using fun x => image.le ⟨_, ⟨x, rfl⟩, rfl⟩
  let F : MulAut (SurfaceGroup 0 (r + 1)) := .ofBijective (MonoidHom.mk' f fun x y => hη (by simp [hf]))
    ⟨fun x y e => hη (by simpa [hf] using congrArg η e), fun y => by
      obtain ⟨_, ⟨x, rfl⟩, e⟩ := image.ge ⟨y, rfl⟩
      exact ⟨x, hη ((hf x).trans e)⟩⟩
  have hF (x) : η (F x) = α (η x) := hf x
  refine ⟨F, fun i => ?_, congrArg _ (Aut.ext (Completion.ext (by simp [hF])))⟩
  obtain ⟨ε, ⟨x, γ, hγ, hx, H⟩, ⟨y, γ', hγ', hy, H'⟩, hε⟩ := ((B.lasso i).and ((B'.lasso i).and
    (eventually_avoids (j ∘ S) (Fin.cases none (fun i => some (j (S i))) i)))).exists
  obtain ⟨δ, rfl⟩ := Point.exists_smul_eq (H.target.1.trans H'.target.1.symm) (H.target.2.trans H'.target.2.symm)
  obtain ⟨d, hd⟩ := B.loops.le ⟨δ, (hx.smul δ).trans hy.symm, rfl⟩
  have := eq_one (γ := δ * γ * δ⁻¹ * γ'⁻¹) hμ hε (H.smul δ)
    (by simpa [mul_smul] using H'.smul (δ * γ * δ⁻¹ * γ'⁻¹))
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  exact (isConj_iff.2 ⟨F d, hη (by simpa [hF, hd, hγ, ← this] using hγ')⟩).symm

theorem fill (B : IsBetti j S μ p) {n : ℕ} (h : n ≤ r)
    (hμ : UnramifiedOff (S ∘ Fin.castLE h) ((hat (fill (Nat.add_le_add_right h 1))).comp μ)) :
    IsBetti j (S ∘ Fin.castLE h) ((hat (fill (Nat.add_le_add_right h 1))).comp μ) p := by
  have sub : Set.range (j ∘ S ∘ Fin.castLE h) ⊆ Set.range (j ∘ S) := Set.range_comp_subset_range _ (j ∘ S)
  have h' := Nat.add_le_add_right h 1
  refine ⟨Set.Subset.antisymm ?_ ?_, fun i => (B.lasso (i.castLE h')).mono fun _ ⟨q, γ, hγ, hq, H⟩ =>
    ⟨q, γ, by simp [hγ, i.is_le], hq.anti sub, by cases i using Fin.cases <;> exact H⟩⟩
  · rintro _ ⟨γ, H, rfl⟩
    obtain ⟨δ, hδ, H⟩ := hμ.exists_joins (Set.countable_range (j ∘ S)) (by simpa using B.base.2) B.base.2 H
    obtain ⟨x, hx⟩ := B.loops.le ⟨δ * γ, H, rfl⟩
    exact ⟨SurfaceGroup.fill h' x, by rw [← hat_η, hx]; simpa using hδ⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := fill_surjective h' x
    obtain ⟨γ, H, e⟩ := B.loops.ge ⟨x, rfl⟩
    exact ⟨γ, Joins.anti H sub, by simp [e]⟩

theorem comap {τ : k →+* k'} (B : IsBetti (j'.comp τ) S μ p) (hμ : UnramifiedOff S μ)
    {ρ : (Ω' ≃ₐ[RatFunc k'] Ω') →ₜ* (Ω ≃ₐ[RatFunc k] Ω)} (hρ : Surjective ρ) {F : Point k' Ω' → Point k Ω}
    (hF : Continuous F) (const : ∀ x, (F x).const = x.const.comp τ) (coord : ∀ x, (F x).coord = x.coord)
    (smul : ∀ γ x, F (γ • x) = ρ γ • F x) : ∃ p', IsBetti j' (τ ∘ S) (μ.comp ρ) p' := by
  have down {ℓ x y} : Follows (fun _ => j') ℓ x y → Follows (fun _ => j'.comp τ) ℓ (F x) (F y) :=
    fun ⟨P, hP⟩ => ⟨P.map hF, by simp [const, coord, hP]⟩
  have T : Transport (j'.comp τ) j' S (τ ∘ S) μ (μ.comp ρ) id fun q q' => q'.const = j' ∧ F q' = q := by
    refine ⟨fun _ => id, fun q hq => ?_, fun γ h => ?_, ?_⟩
    · obtain ⟨x, hj, hz⟩ := exists_point Ω' j' q.coord
      obtain ⟨γ, hγ⟩ := hρ.exists.1 (Point.exists_smul_eq (p := F x) (q := q) (by simp [*]) (by simp [*]))
      exact ⟨γ • x, by simp [*]⟩
    · obtain ⟨γ, rfl⟩ := hρ γ
      exact ⟨γ, rfl, by simp [h, smul]⟩
    · rintro _ x _ y ℓ ⟨hx, rfl⟩ ⟨hy, rfl⟩ hℓ H
      obtain ⟨δ, hδ⟩ := exists_follows_smul H.continuous ⟨hx, coord x ▸ H.source.2⟩ ⟨hy, coord y ▸ H.target.2⟩
      exact ⟨δ, eq_one (γ := ρ δ) hμ hℓ H (smul δ y ▸ down hδ), hδ⟩
  obtain ⟨p', hp, rfl⟩ := T.total p B.base.1
  refine ⟨p', T.isBetti ⟨hp, rfl⟩ B ?_ fun _ => .of_forall fun _ => rfl⟩
  rintro _ ⟨γ, H, rfl⟩
  obtain ⟨ℓ, hℓ, H⟩ := joins_iff.1 H
  exact ⟨ρ γ, joins_iff.2 ⟨ℓ, hℓ, smul γ p' ▸ down H⟩, rfl⟩

theorem move {js : I → k →+* ℂ} (B : IsBetti (js 0) S μ p) (hμ : UnramifiedOff S μ)
    (hj : ∀ x, Continuous (js · x)) {n : Fin r} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (near : ∀ s, dist (js s (S n)) w < ρ / 2) (fixed : ∀ i ≠ n, ∀ s u, js s (S i) = js u (S i))
    (far : ∀ i ≠ n, ∀ s, 2 * ρ < dist (js s (S i)) w) : ∃ q, IsBetti (js 1) S μ q := by
  obtain ⟨b, lip, one, zero⟩ : ∃ b : ℂ → ℝ, LipschitzWith 1 b ∧ (∀ z, dist z w < ρ → b z = ρ) ∧
      ∀ z, 2 * ρ < dist z w → b z = 0 :=
    ⟨fun z => max 0 (min ρ (2 * ρ - dist z w)), .const_max (.const_min
      (by simpa using (LipschitzWith.const (2 * ρ)).sub (.dist_left w)) _) _, by grind, by grind⟩
  have := lip.continuous
  let h (s u : I) (z : ℂ) := z + (b z / ρ) • (js u (S n) - js s (S n))
  have inside (s u) {z} (hz : dist z w < ρ) : h s u z = z + (js u (S n) - js s (S n)) := by
    simp [h, one z hz, hρ.ne']
  have outside (s u) {z} (hz : 2 * ρ < dist z w) : h s u z = z := by simp [h, zero z hz]
  have inj (s u) : Injective (h s u) := fun x y e => by_contra fun ne => by
    have : x - y = ((b y - b x) / ρ) • (js u (S n) - js s (S n)) := by
      simp only [h] at e
      linear_combination (norm := module) e
    have e := congrArg norm this
    rw [norm_smul, norm_div, Real.norm_of_nonneg hρ.le, div_mul_eq_mul_div, eq_div_iff hρ.ne'] at e
    simp only [← dist_eq_norm] at e
    refine e.not_gt (mul_lt_mul' (by simpa [dist_comm] using lip.dist_le_mul x y) ?_ dist_nonneg (dist_pos.2 ne))
    linarith [dist_triangle_right (js u (S n)) (js s (S n)) w, near s, near u]
  have T (v : I → I) (hv : Continuous v) := transport_isotopy hμ (js := fun s => js (v s))
    (fun x => (hj x).comp hv) (h := fun s => h (v 0) (v s))
    (continuous_snd.add ((by fun_prop : Continuous fun x : I × ℂ => b x.2 / ρ).smul
      (((hj _).comp hv.fst').sub continuous_const))) (by simp [h]) (fun _ => inj _ _) fun s i => by
      obtain rfl | hi := eq_or_ne i n
      · simp [inside _ _ ((near _).trans (half_lt_self hρ))]
      · exact (outside _ _ (far i hi _)).trans (fixed i hi ..)
  have large : ∀ᶠ z in Bornology.cobounded ℂ, 2 * ρ < dist z w :=
    (Metric.tendsto_dist_right_cobounded_atTop w).eventually_gt_atTop _
  obtain ⟨z, hz, hS⟩ := (large.and (Set.finite_range (js 0 ∘ S)).isBounded).exists
  obtain ⟨p, rfl, B⟩ := B.exists_over hS
  obtain ⟨q, hq⟩ := (T id continuous_id).total p B.base.1
  refine ⟨q, (T id continuous_id).isBetti hq B ?_ fun i => ?_⟩
  · simp only [outside _ _ hz] at hq
    simpa using (T σ unitInterval.continuous_symm).loops (p := q) (p' := p)
      ⟨hq.choose.symm, fun s => by simpa [hq.target.2, outside _ _ hz] using hq.choose_spec (σ s)⟩
  have circle {z : ℂ} {P : ℂ → Prop} (hP : ∀ᶠ x in 𝓝[≠] z, P x) : ∀ᶠ ε in 𝓝[>] 0, ∀ θ, P (circleMap z ε θ) := by
    obtain ⟨d, hd, H⟩ := Metric.mem_nhdsWithin_iff.1 hP
    filter_upwards [Ioo_mem_nhdsGT hd] with ε hε θ
    exact H ⟨Metric.sphere_subset_ball hε.2 (circleMap_mem_sphere z hε.1.le θ), circleMap_ne_center hε.1.ne'⟩
  have cont (z) : Tendsto (dist · w) (𝓝[≠] z) (𝓝 (dist z w)) :=
    (tendsto_id.dist tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  cases i using Fin.cases with
  | zero => exact (circle (tendsto_inv₀_nhdsNE_zero.eventually large)).mono fun ε H => funext fun _ => outside _ _ (H _)
  | succ i =>
    obtain rfl | hi := eq_or_ne i n
    · refine (circle ((cont _).eventually_lt_const ((near 0).trans (half_lt_self hρ)))).mono
        fun ε H => funext fun _ => (inside _ _ (H _)).trans ?_
      simp only [cuspLoop, circleMap, Fin.cases_succ, id]
      ring
    · exact (circle ((cont _).eventually_const_lt (far i hi 0))).mono
        fun ε H => funext fun _ => (outside _ _ (H _)).trans (by simp [cuspLoop, fixed i hi 0 1])

theorem deform {js : ℝ → k →+* ℂ} (B : IsBetti (js 0) S μ p) (hμ : UnramifiedOff S μ) (hS : Injective S)
    (hj : ∀ x, Continuous (js · x)) (n : Fin r) (fixed : ∀ i ≠ n, ∀ s u, js s (S i) = js u (S i)) :
    ∃ q, IsBetti (js 1) S μ q := by
  refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun s => ∃ q, IsBetti (js s) S μ q)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_) 0 1).mp ⟨p, B⟩
  obtain ⟨ρ, hρ, far⟩ := Eventually.exists_gt (a := (0 : ℝ)) <| (Set.toFinite {i | i ≠ n}).eventually_all.2
    fun i hi => eventually_lt_nhds (half_pos (dist_pos.2 ((js s).injective.ne (hS.ne hi))))
  have key {u v : ℝ} : JoinedIn {u | dist (js u (S n)) (js s (S n)) < ρ / 2} u v →
      (∃ q, IsBetti (js u) S μ q) → ∃ q, IsBetti (js v) S μ q := fun ⟨P, hP⟩ ⟨q, B⟩ => by
    simpa using move (js := fun x => js (P x)) (p := q) (by simpa using B) hμ
      (fun x => (hj x).comp P.continuous) hρ hP (fun i hi _ _ => fixed i hi ..)
      fun i hi x => by rw [fixed i hi _ s]; linarith [far i hi]
  filter_upwards [pathComponentIn_mem_nhds ((hj (S n)).continuousAt (x := s) (Metric.ball_mem_nhds _ (half_pos hρ)))]
    with u hu
  exact propext ⟨key (JoinedIn.symm hu), key hu⟩

end IsBetti

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
