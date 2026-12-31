import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {Q C : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [NormedField C] (O : OpenNormalSubgroup Q)
theorem continuous_of_left_translation_additive (l φ : Q → C) (hl : ContinuousOn l O) (h : ∀ o ∈ O, ∀ q, φ (o * q) = l o + φ q) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h0 : ContinuousAt (fun z : Q => z * q⁻¹) q := by fun_prop
  have h1 : (O : Set Q) ∈ nhds (q * q⁻¹) := by rw [mul_inv_cancel]; exact O.toOpenSubgroup.mem_nhds_one
  have h2 : ContinuousAt (fun z : Q => l (z * q⁻¹) + φ q) q := (ContinuousAt.comp (f := fun z : Q => z * q⁻¹) (hl.continuousAt h1) h0).add continuousAt_const
  refine h2.congr (mem_of_superset (h0 h1) fun z hz => ?_)
  have := h _ hz q
  rw [inv_mul_cancel_right] at this
  exact this.symm

omit [IsTopologicalGroup Q] in
theorem conj_mem_subgroup_iff {o : Q} (f : Q) : f * o * f⁻¹ ∈ O ↔ o ∈ O :=
  ⟨fun h => by have := O.isNormal'.conj_mem _ h f⁻¹; rwa [show f⁻¹ * (f * o * f⁻¹) * f⁻¹⁻¹ = o by group] at this, fun h => O.isNormal'.conj_mem _ h f⟩

theorem exists_continuous_vertex_functions_with_values {V ι : Type} (D : V → Subgroup Q) (f : ι → Q) (v : ι → V) (R : ∀ q u, ∃! i, v i = u ∧ ∃ o ∈ O, ∃ d ∈ D u, q = o * f i * d)
    (l : Q → C) (hl : ContinuousOn l O) (ha : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b) (h0 : ∀ q u, ∀ d ∈ D u, d ∈ O → l (q * d * q⁻¹) = 0) (w : ι → C) :
    ∃ φ : V → Q → C, (∀ u, Continuous (φ u)) ∧ (∀ u q, ∀ d ∈ D u, φ u (q * d) = φ u q) ∧ (∀ u, ∀ o ∈ O, ∀ q, φ u (o * q) = l o + φ u q) ∧ ∀ i, φ (v i) (f i) = w i := by
  choose j hj uj using R
  choose hv o ho d hd e using hj
  have l1 : l 1 = 0 := by have := ha 1 (one_mem _) 1 (one_mem _); simpa using this
  have key : ∀ q u i o', v i = u → o' ∈ O → ∀ d' ∈ D u, q = o' * f i * d' → l (o q u) + w (j q u) = l o' + w i := by
    intro q u i o' hi ho' d' hd' e'
    obtain rfl := uj q u i ⟨hi, o', ho', d', hd', e'⟩
    have e1 : o'⁻¹ * o q u = f (j q u) * (d' * (d q u)⁻¹) * (f (j q u))⁻¹ := by
      have := (e q u).symm.trans e'
      calc o'⁻¹ * o q u = o'⁻¹ * (o q u * f (j q u) * d q u) * (d q u)⁻¹ * (f (j q u))⁻¹ := by group
        _ = _ := by rw [this]; group
    have m1 : o'⁻¹ * o q u ∈ O := mul_mem (inv_mem ho') (ho q u)
    have := ha o' ho' _ m1
    rw [mul_inv_cancel_left, e1, h0 _ u _ (mul_mem hd' (inv_mem (hd q u))) ((conj_mem_subgroup_iff O _).1 (e1 ▸ m1)), add_zero] at this
    rw [this]
  have k2 : ∀ u, ∀ o' ∈ O, ∀ q, l (o (o' * q) u) + w (j (o' * q) u) = l o' + (l (o q u) + w (j q u)) := fun u o' ho' q => by
    rw [key (o' * q) u (j q u) (o' * o q u) (hv q u) (mul_mem ho' (ho q u)) _ (hd q u) (by rw [mul_assoc o', mul_assoc o', ← e q u]), ha _ ho' _ (ho q u), add_assoc]
  refine ⟨fun u q => l (o q u) + w (j q u), fun u => continuous_of_left_translation_additive O l _ hl (k2 u), fun u q d' hd' => ?_, k2, fun i => ?_⟩
  · exact key _ u (j q u) _ (hv q u) (ho q u) _ (mul_mem (hd q u) hd') (by rw [← mul_assoc, ← e q u])
  · beta_reduce
    rw [key _ _ i 1 rfl (one_mem _) 1 (one_mem _) (by simp), l1, zero_add]

def descendingCoboundaryFunctions {V E : Type} (D : V → Subgroup Q) (a b : E → V) (τ : E → Q) : Submodule C (V → Q → C) where
  carrier := {φ | (∀ u, Continuous (φ u)) ∧ (∀ u q, ∀ d ∈ D u, φ u (q * d) = φ u q) ∧ ∀ i, ∀ o ∈ O, ∀ q, φ (a i) (o * q * τ i) - φ (b i) (o * q) = φ (a i) (q * τ i) - φ (b i) q}
  zero_mem' := ⟨fun _ => continuous_const, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := fun {φ ψ} h k => ⟨fun u => (h.1 u).add (k.1 u), fun u q d hd => by simp only [Pi.add_apply, h.2.1 u q d hd, k.2.1 u q d hd], fun i o ho q => by
    simp only [Pi.add_apply]; linear_combination h.2.2 i o ho q + k.2.2 i o ho q⟩
  smul_mem' := fun c φ h => ⟨fun u => (h.1 u).const_smul c, fun u q d hd => by simp only [Pi.smul_apply, h.2.1 u q d hd], fun i o ho q => by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h.2.2 i o ho q⟩

theorem exists_submodule_vanishing_on_conjugates_finrank {V E I : Type} [Finite I] (v0 : V) (D : V → Subgroup Q) (Y : E → Subgroup Q) (a b : E → V) (τ : E → Q) (hY : ∀ i, ∀ y ∈ Y i, y ∈ D (b i) ∧ (τ i)⁻¹ * y * τ i ∈ D (a i))
    (h1 : ∀ φ : V → Q → C, (∀ u, Continuous (φ u)) → (∀ u q, ∀ d ∈ D u, φ u (q * d) = φ u q) → (∀ i q, φ (a i) (q * τ i) - φ (b i) q = 0) → ∀ u q, φ u q = φ v0 1)
    (h2 : ∀ σ : E → Q → C, (∀ i, Continuous (σ i)) → (∀ i q, ∀ y ∈ Y i, σ i (q * y) = σ i q) →
      ∃ φ : V → Q → C, (∀ u, Continuous (φ u)) ∧ (∀ u q, ∀ d ∈ D u, φ u (q * d) = φ u q) ∧ ∀ i q, φ (a i) (q * τ i) - φ (b i) q = σ i q)
    (x : I → Q) (hx : ∀ i, x i ∈ O) (H : (I → C) → Q → C) (hH : ∀ α, ContinuousOn (H α) O ∧ (∀ a ∈ O, ∀ b ∈ O, H α (a * b) = H α a + H α b) ∧ H α ∘ x = α)
    (hu : ∀ l : Q → C, ContinuousOn l O → (∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b) → ∀ a ∈ O, H (l ∘ x) a = l a)
    {n m : ℕ} (f : Fin n → Q) (v : Fin n → V) (R : ∀ q u, ∃! i, v i = u ∧ ∃ o ∈ O, ∃ d ∈ D u, q = o * f i * d)
    (f' : Fin m → Q) (e : Fin m → E) (R' : ∀ q u, ∃! i, e i = u ∧ ∃ o ∈ O, ∃ d ∈ Y u, q = o * f' i * d) :
    ∃ K : Submodule C (I → C), (∀ α, α ∈ K ↔ ∀ q u, ∀ d ∈ D u, d ∈ O → H α (q * d * q⁻¹) = 0) ∧ Module.finrank C K + n = m + 1 := by
  let F : Submodule C (V → Q → C) := descendingCoboundaryFunctions O D a b τ
  have c1 : ∀ φ ∈ F, ∀ o ∈ O, ∀ u q, φ u (o * q) = (φ v0 o - φ v0 1) + φ u q := fun φ h o ho u q => by
    have := h1 (fun u q => φ u (o * q) - φ u q) (fun u => by have := h.1 u; fun_prop) (fun u q d hd => by rw [← mul_assoc, h.2.1 u _ d hd, h.2.1 u _ d hd])
      (fun i q => by rw [← mul_assoc]; linear_combination h.2.2 i o ho q) u q
    simp only [mul_one] at this
    linear_combination this
  let ρ : F →ₗ[C] (I → C) := ⟨⟨fun φ i => φ.1 v0 (x i) - φ.1 v0 1, fun φ ψ => by ext i; simp; ring⟩, fun c φ => by ext i; simp; ring⟩
  have c2 : ∀ φ : F, ∀ o ∈ O, H (ρ φ) o = φ.1 v0 o - φ.1 v0 1 := fun φ =>
    hu (fun o => φ.1 v0 o - φ.1 v0 1) (by have := φ.2.1 v0; fun_prop) fun a ha b _ => by rw [c1 _ φ.2 a ha]; ring
  have c3 : ∀ α, (∀ q u, ∀ d ∈ D u, d ∈ O → H α (q * d * q⁻¹) = 0) → ∀ w : Fin n → C, ∃ φ : F, ρ φ = α ∧ ∀ i, φ.1 (v i) (f i) = w i := fun α h w => by
    obtain ⟨φ, a1, a2, a3, a4⟩ := exists_continuous_vertex_functions_with_values O D f v R (H α) (hH α).1 (hH α).2.1 h w
    refine ⟨⟨φ, a1, a2, fun i o ho q => by rw [mul_assoc, a3 _ o ho, a3 _ o ho]; ring⟩, funext fun i => ?_, a4⟩
    have := a3 v0 _ (hx i) 1
    rw [mul_one] at this
    change φ v0 (x i) - φ v0 1 = _
    rw [this, add_sub_cancel_right]; exact congrFun (hH α).2.2 i
  have c4 : ∀ α, α ∈ ρ.range ↔ ∀ q u, ∀ d ∈ D u, d ∈ O → H α (q * d * q⁻¹) = 0 := fun α => by
    refine ⟨?_, fun h => (c3 α h 0).imp fun _ h => h.1⟩
    rintro ⟨φ, rfl⟩ q u d hd ho
    have m1 := (conj_mem_subgroup_iff O q).2 ho
    have := c1 _ φ.2 _ m1 u q
    rw [inv_mul_cancel_right, φ.2.2.1 u q d hd] at this
    rw [c2 φ _ m1]; linear_combination -this
  let ε : F →ₗ[C] (Fin n → C) := ⟨⟨fun φ i => φ.1 (v i) (f i), fun φ ψ => rfl⟩, fun c φ => rfl⟩
  have b1 : Function.Bijective (ρ.rangeRestrict.prod ε) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ h => ?_, fun z => ?_⟩
    · have e1 : ρ φ = 0 := congrArg (fun z => z.1.1) h
      have e2 : ∀ i, φ.1 (v i) (f i) = 0 := fun i => congrArg (fun z => z.2 i) h
      ext u q
      obtain ⟨i, ⟨rfl, o, ho, d, hd, rfl⟩, -⟩ := R q u
      rw [φ.2.2.1 _ _ d hd, c1 _ φ.2 o ho, e2, ← c2 φ o ho, e1, add_zero]
      exact hu 0 continuousOn_const (by simp) o ho
    · obtain ⟨φ, a1, a2⟩ := c3 _ ((c4 _).1 z.1.2) z.2
      exact ⟨φ, Prod.ext (Subtype.ext a1) (funext a2)⟩
  let δ : F →ₗ[C] (Fin m → C) × C := ⟨⟨fun φ => (fun i => φ.1 (a (e i)) (f' i * τ (e i)) - φ.1 (b (e i)) (f' i), φ.1 v0 1), fun φ ψ => by ext <;> simp; ring⟩, fun c φ => by ext <;> simp; ring⟩
  have b2 : Function.Bijective δ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ h => ?_, fun z => ?_⟩
    · ext u q
      refine (h1 φ.1 φ.2.1 φ.2.2.1 (fun i q => ?_) u q).trans (congrArg Prod.snd h)
      obtain ⟨j, ⟨rfl, o, ho, y, hy, rfl⟩, -⟩ := R' q i
      rw [φ.2.2.1 _ _ y (hY _ y hy).1, show o * f' j * y * τ (e j) = o * f' j * τ (e j) * ((τ (e j))⁻¹ * y * τ (e j)) by group, φ.2.2.1 _ _ _ (hY _ y hy).2, φ.2.2.2 _ o ho]
      exact congrArg (fun z => z.1 j) h
    · obtain ⟨σ, a1, a2, a3, a4⟩ := exists_continuous_vertex_functions_with_values O Y f' e R' 0 continuousOn_const (by simp) (by simp) z.1
      obtain ⟨φ, d1, d2, d3⟩ := h2 σ a1 a2
      refine ⟨⟨fun u q => φ u q - φ v0 1 + z.2, fun u => by have := d1 u; fun_prop, fun u q d hd => by simp only [d2 u q d hd], fun i o ho q => ?_⟩, Prod.ext (funext fun i => ?_) ?_⟩
      · have := a3 i o ho q
        rw [Pi.zero_apply, zero_add, ← d3, ← d3] at this
        linear_combination this
      · change φ _ _ - _ + _ - (φ _ _ - _ + _) = _
        rw [← a4, ← d3]; ring
      · change φ _ _ - _ + _ = _
        ring
  refine ⟨ρ.range, c4, ?_⟩
  have := ((LinearEquiv.ofBijective _ b1).symm.trans (LinearEquiv.ofBijective _ b2)).finrank_eq
  simpa [Module.finrank_prod] using this
end

def vertexHom {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1)) : S.X.PointwiseFixingSubgroup (S.M v) →* Q :=
  MonoidHom.mk' (fun s => S.π v s) fun s s' => S.mul v _ s.2 _ s'.2

theorem mem_range_vertexHom {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1)) (d : Q) :
    d ∈ (vertexHom S v).range ↔ ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), S.π v s = d := ⟨fun ⟨s, h⟩ => ⟨s, s.2, h⟩, fun ⟨s, h, e⟩ => ⟨⟨s, h⟩, e⟩⟩

theorem norm_prime_nsmul_mul_prime (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) : ‖p • a‖ * p = ‖a‖ := by
  have h : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [nsmul_eq_mul, norm_mul, h]; field_simp

theorem zc_one_iff_continuousOn_additive {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} :
    NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ↔ ContinuousOn l O ∧ ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := by
  simp [NodalCurveWithGroup.IsCharacterCocyclePair, continuousOn_const, Pi.one_def]

theorem lp_kb' (mt : SurfaceActionWeightCriterion.BoundedCochainGluing) (iy : InertiaAtMarkedPoints) (hm : HomomorphismsWithGivenValues) : GraphClassSubspace := by
  intro p _ _ hp
  obtain ⟨_, iy⟩ := iy p hp
  obtain ⟨_, hm⟩ := hm p hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x hq hs hh n m f v f' e R R' => ?_⟩
  replace iy := iy Q g h S O x hq hs hh
  obtain ⟨m1, m2, -⟩ := hm Q g h S O x hq hs hh
  have mt := fun M hM σ hσ => mt p Q g S ℂ_[p] M hp hq (fun a => (norm_prime_nsmul_mul_prime p a).le) hM σ hσ _ fun _ => Iff.rfl
  have tr : ∀ (φ : Fin (S.r + 1) → Q → ℂ_[p]), (∀ u q, ∀ d ∈ (vertexHom S u).range, φ u (q * d) = φ u q) ↔ ∀ u q, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M u), φ u (q * S.π u s) = φ u q := fun φ =>
    ⟨fun k u q s hs => k u q _ ⟨⟨s, hs⟩, rfl⟩, fun k u q d ⟨s, hs⟩ => hs ▸ k u q s s.2⟩
  refine Exists.elim (exists_submodule_vanishing_on_conjugates_finrank (C := ℂ_[p]) O 0 (fun u => (vertexHom S u).range) (fun i => (S.y (i, true)).range) (fun i => S.vx (i, false)) (fun i => S.vx (i, true)) S.τ ?_ ?_ ?_
    (fun i => x i) (fun i => (x i).2) (NodalCurveWithGroup.hm O.toSubgroup fun i => x i) (fun α => ⟨(zc_one_iff_continuousOn_additive.1 (m1 α).1).1, (zc_one_iff_continuousOn_additive.1 (m1 α).1).2, (m1 α).2.1⟩)
    (fun l a b o ho => (m2 1 _ 1 l (m1 _).1 (zc_one_iff_continuousOn_additive.2 ⟨a, b⟩) rfl (m1 _).2.1 o ho).2) f v (fun q u => ?_) f' e (fun q u => ?_)) fun K ⟨k1, k2⟩ => ?_
  rotate_right
  · refine ⟨K, fun α => (k1 α).trans ⟨fun k q u s hs => k q u _ ⟨⟨s, hs.1⟩, rfl⟩ hs.2, ?_⟩, k2⟩
    rintro k q u _ ⟨s, rfl⟩ ho
    exact k q u s ⟨s.2, ho⟩
  · rintro i _ ⟨a, rfl⟩
    obtain ⟨s, a1, -, a2⟩ := (iy (i, true)).2.1 a
    obtain ⟨s', b1, -, b2⟩ := (iy (i, false)).2.1 a⁻¹
    refine ⟨⟨⟨s, a1⟩, a2⟩, ⟨⟨s', b1⟩, b2.trans ?_⟩⟩
    rw [eq_inv_of_mul_eq_one_right (S.edge i a), map_inv]; group
  · intro φ a b c u q
    have := (mt 0 le_rfl 0 (by simp)).1 φ ⟨a, (tr φ).1 b, c⟩ u 0 q 1
    simpa [sub_eq_zero] using this
  · intro σ a b
    obtain ⟨M, hM⟩ := (isCompact_univ.image (continuous_pi a)).isBounded.exists_norm_le
    obtain ⟨φ, c, d, e⟩ := (mt M ((norm_nonneg _).trans (hM _ ⟨1, trivial, rfl⟩)) σ fun i q => (norm_le_pi_norm (fun i => σ i q) i).trans (hM _ ⟨q, trivial, rfl⟩)).2 a fun i q y => b i q _ ⟨y, rfl⟩
    exact ⟨φ, c, (tr φ).2 d, e⟩
  · refine (existsUnique_congr fun i => and_congr_right' (exists_congr fun o => and_congr_right' ?_)).1 (R q u)
    exact ⟨fun ⟨s, h, k⟩ => ⟨_, ⟨⟨s, h⟩, rfl⟩, k⟩, fun ⟨_, ⟨s, h⟩, k⟩ => ⟨s, s.2, by rw [k, ← h]; rfl⟩⟩
  · refine (existsUnique_congr fun i => and_congr_right' (exists_congr fun o => and_congr_right' ?_)).1 (R' q u)
    exact ⟨fun ⟨s, k⟩ => ⟨_, ⟨s, rfl⟩, k⟩, fun ⟨_, ⟨s, h⟩, k⟩ => ⟨s, by rw [k, ← h]⟩⟩

theorem graphClassSubspace_of_inertiaAtMarkedPoints : W0 → SurfaceActionWeightCriterion.BoundedCochainGluing → InertiaAtMarkedPoints → HomomorphismsWithGivenValues → GraphClassSubspace := fun _ => lp_kb'
end ProPGrothendieck.PadicSimpsonCocycles
