import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicTree

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology

section
variable {G Δ A : Type} [Group G] [Group Δ] (ρ : G →* Δ)

theorem exists_equivariant (act : G → A → A) (one : ∀ x, act 1 x = x)
    (mul : ∀ γ δ x, act (γ * δ) x = act γ (act δ x)) (D : Subgroup Δ) (P : Δ → A → Prop)
    (hP : ∀ γ g x, ∀ d ∈ D, P g x → P (ρ γ * g * d) (act γ x))
    (h : ∀ g, ∃ x, P g x ∧ ∀ γ, g⁻¹ * ρ γ * g ∈ D → act γ x = x) :
    ∃ X : Δ → A, (∀ g, P g (X g)) ∧ (∀ g, ∀ d ∈ D, X (g * d) = X g) ∧
      ∀ γ g, X (ρ γ * g) = act γ (X g) := by
  choose x hx fixed using h
  obtain ⟨r, hr, rep⟩ : ∃ r : Δ → Δ, (∀ γ g, ∀ d ∈ D, r (ρ γ * g * d) = r g) ∧
      ∀ g, ∃ γ, ∃ d ∈ D, g = ρ γ * r g * d := by
    have eq (a b : Δ) := DoubleCoset.eq (H := ρ.range) (K := D) (a := a) (b := b)
    refine ⟨fun g => (DoubleCoset.mk ρ.range D g).out, fun γ g d hd =>
      congrArg Quotient.out ((eq g _).2 ⟨_, ⟨γ, rfl⟩, d, hd, rfl⟩).symm, fun g => ?_⟩
    obtain ⟨_, ⟨γ, rfl⟩, h⟩ := (eq _ g).1 (Quotient.out_eq _)
    exact ⟨γ, h⟩
  choose a b hb e using rep
  have key (γ g d) (hd : d ∈ D) :
      act (a (ρ γ * g * d)) (x (r (ρ γ * g * d))) = act γ (act (a g) (x (r g))) := by
    have e' := e (ρ γ * g * d)
    have hb' := hb (ρ γ * g * d)
    rw [hr γ g d hd] at e' ⊢
    generalize a (ρ γ * g * d) = a', b (ρ γ * g * d) = b' at *
    rw [← mul, ← mul_inv_cancel_left (γ * a g) a', mul, fixed]
    convert mul_mem (mul_mem (hb g) hd) (inv_mem hb') using 1
    rw [map_mul, map_inv, map_mul, eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq e'.symm),
      eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq (e g).symm)]
    group
  exact ⟨fun g => act (a g) (x (r g)), fun g => by simpa [← e] using hP (a g) _ _ _ (hb g) (hx (r g)),
    fun g d hd => by simpa [one] using key 1 g d hd, fun γ g => by simpa using key γ g 1 D.one_mem⟩

theorem exists_fixed_of_finiteIndex (C : Type) [Field C] [CharZero C] [AddCommGroup A] [Module C A]
    [DistribMulAction G A] [SMulCommClass G C A] {z : G → A}
    (hz : ∀ γ δ, z (γ * δ) = γ • z δ + z γ) (M : Subgroup G) [Finite (G ⧸ M)] {x : A}
    (hx : ∀ γ ∈ M, γ • x + z γ = x) : ∃ y : A, ∀ γ, γ • y + z γ = y := by
  have := Fintype.ofFinite (G ⧸ M)
  let f (q : G ⧸ M) := q.out • x + z q.out
  have hf (γ : G) : f γ = γ • x + z γ := by
    obtain ⟨m, e⟩ := QuotientGroup.mk_out_eq_mul M γ
    simp only [f, e, hz, mul_smul, ← add_assoc, ← smul_add, hx m m.2]
  have n : (Fintype.card (G ⧸ M) : C) ≠ 0 := by simp
  refine ⟨(Fintype.card (G ⧸ M) : C)⁻¹ • ∑ q, f q, fun γ => ?_⟩
  have (q : G ⧸ M) : f (γ • q) = γ • f q + z γ := QuotientGroup.induction_on q fun δ => by
    simp [hf, hz, mul_smul, add_assoc]
  conv_rhs => rw [← (MulAction.bijective γ).sum_comp f]
  simp only [this, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    smul_add, ← Nat.cast_smul_eq_nsmul C, inv_smul_smul₀ n, smul_comm γ]

variable [TopologicalSpace G]

theorem nhds_le_map [TopologicalSpace Δ] [IsTopologicalGroup Δ] (hρ : IsOpenMap ρ) (g : Δ) :
    𝓝 g ≤ map (fun γ => ρ γ * g) (𝓝 1) := by
  simpa [Function.comp_def] using ((isOpenMap_mul_right g).comp hρ).nhds_le 1

theorem continuous_orbit [IsTopologicalGroup G] [NormedAddCommGroup A] [MulAction G A]
    [IsIsometricSMul G A] {x : A} (h : ∀ ε > 0, ∃ y, ‖x - y‖ ≤ ε ∧ IsOpen {γ : G | γ • y = y}) :
    Continuous fun γ : G => γ • x := by
  refine Metric.continuous_iff'.2 fun γ ε hε => ?_
  obtain ⟨y, hy, h⟩ := h (ε / 3) (by positivity)
  filter_upwards [(h.preimage (continuous_const_mul γ⁻¹)).mem_nhds (x := γ) (by simp)] with δ hδ
  have e : δ • y = γ • y := inv_smul_eq_iff.1 ((mul_smul ..).symm.trans hδ)
  have := dist_triangle_right (δ • x) (γ • x) (δ • y)
  rw [dist_smul, e, dist_smul, dist_eq_norm x] at this
  linarith

end

variable {p : ℕ} [Fact p.Prime] {G Δ A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [TotallyDisconnectedSpace Δ] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [IsUltrametricDist A]
  [MulSemiringAction G A] [IsIsometricSMul G A] [SMulCommClass G ℂ_[p] A] {Γ : Cut Δ} {ρ : G →* Δ}
  {I : Set G} (hρ : IsOpenMap ρ)
  (graph : ∀ (M : Subgroup G) (ν : Γ.Vertex → Δ → ℤ_[p]), IsOpen (M : Set G) → I ⊆ M →
    IsVertexFunction Γ ν → (∀ e, IsLocallyConstant (difference Γ ν e)) →
    (∀ γ ∈ M, ∀ e g, difference Γ ν e (ρ γ * g) = difference Γ ν e g) →
    ∃ x : A, ∀ γ ∈ M, γ • x - x = algebraMap ℚ_[p] ℂ_[p] (ν Γ.root (ρ γ) - ν Γ.root 1 : ℤ_[p]) • 1)
include hρ graph

theorem exists_equivariant_primitive (Y : Γ.Edge → Δ → A)
    (smooth : ∀ e g, IsOpen {γ : G | γ • Y e g = Y e g} ∧ ∀ γ ∈ I, γ • Y e g = Y e g)
    (right : ∀ e g, Y e (g * Γ.loop (.inl (e, true))) = Y e g)
    (left : ∀ e γ g, Y e (ρ γ * g) = γ • Y e g) :
    ∃ X, IsVertexFunction Γ X ∧ difference Γ X = Y ∧ ∀ γ, X Γ.root (ρ γ) = γ • X Γ.root 1 := by
  classical
  have lc (e) : IsLocallyConstant (Y e) := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    nhds_le_map ρ hρ g (by simpa [left] using (smooth e g).1.mem_nhds (x := 1) (by simp))
  obtain ⟨T, hT⟩ : ∃ T : Finset A, ∀ y, y ∈ T ↔ ∃ e g, Y e g = y :=
    ⟨(Set.finite_iUnion fun e => (lc e).range_finite).toFinset, by simp⟩
  obtain ⟨M, hM, mem⟩ : ∃ M : Subgroup G, IsOpen (M : Set G) ∧ ∀ γ, γ ∈ M ↔ ∀ y ∈ T, γ • y = y := by
    refine ⟨⨅ y ∈ T, MulAction.stabilizer G y, ?_, by simp [Subgroup.mem_iInf]⟩
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun y hy => let ⟨e, g, h⟩ := (hT y).1 hy; h ▸ (smooth e g).1
  have lc' (y e) := (lc e).comp fun a => if a = y then (1 : ℤ_[p]) else 0
  choose ν hν hd using fun y => exists_vertexFunction Γ _ (lc' y) (by simp [right])
  choose x hx using fun y => graph M (ν y) hM
    (fun γ hγ => (mem γ).2 fun y hy => let ⟨e, g, h⟩ := (hT y).1 hy; h ▸ (smooth e g).2 γ hγ) (hν y)
    (hd y ▸ lc' y) fun γ hγ e g => by simp [hd, left, (mem γ).1 hγ _ ((hT _).2 ⟨e, g, rfl⟩)]
  let X (v g) := ∑ y ∈ T, algebraMap ℚ_[p] ℂ_[p] (ν y v g) • y
  have hX : IsVertexFunction Γ X := ⟨fun v => continuous_finsetSum _ fun y _ =>
    ((continuous_algebraMap ..).comp (continuous_subtype_val.comp ((hν y).1 v))).smul continuous_const,
    fun v g d hd => by simp only [X, (hν _).2 v g d hd]⟩
  have dX (e g) : difference Γ X e g = Y e g := calc
    _ = ∑ y ∈ T, algebraMap ℚ_[p] ℂ_[p] (difference Γ (ν y) e g : ℤ_[p]) • y := by
      simp only [difference, X, PadicInt.coe_sub, map_sub, sub_smul, Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem _ ((hT _).2 ⟨e, g, rfl⟩) fun y _ h => by simp [hd, h.symm]]
      simp [hd]
  have := M.quotient_finite_of_isOpen hM
  obtain ⟨y, hy⟩ := exists_fixed_of_finiteIndex ℂ_[p] (z := fun γ => X Γ.root (ρ γ) - γ • X Γ.root 1)
    (x := -∑ y ∈ T, x y * y) (fun γ δ => by
      have := (hX.translate (ρ γ)).sub_eq (ν' := fun v g => γ • X v g)
        ⟨fun v => (hX.1 v).const_smul γ, fun v g d hd => by rw [hX.2 _ _ _ hd]⟩
        (fun e g => by simpa only [← dX, difference, smul_sub, mul_assoc] using left e γ g)
        Γ.root Γ.root (ρ δ) 1
      simp only [map_mul, mul_smul, smul_sub, mul_one] at this ⊢
      linear_combination this) M fun γ hγ => by
      simp only [X, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have := hx y γ hγ
      rw [smul_comm γ (_ : ℂ_[p]), smul_neg, smul_mul', (mem γ).1 hγ y hy]
      simp only [Algebra.smul_def, PadicInt.coe_sub, map_sub] at this ⊢
      linear_combination -y * this
  exact ⟨fun v g => X v g - y, ⟨fun v => (hX.1 v).sub continuous_const, fun v g d hd => by
    rw [hX.2 _ _ _ hd]⟩, funext₂ fun e g => (sub_sub_sub_cancel_right ..).trans (dX e g),
    fun γ => by rw [smul_sub]; linear_combination hy γ⟩

theorem exists_almost_fixed (hI : ∀ γ δ, δ ∈ I → γ⁻¹ * δ * γ ∈ I)
    (ax : ∀ x : A, ∀ ε > 0, ∃ y, ‖x - y‖ ≤ ε ∧ IsOpen {γ : G | γ • y = y} ∧
      ∀ γ : G, γ • x = x → γ • y = y)
    {z : G → A} (hc : Continuous z) (hz : ∀ γ δ, z (γ * δ) = γ • z δ + z γ)
    (vertex : ∀ v g, ∃ x : A, (∀ γ ∈ I, γ • x + z γ = x) ∧
      ∀ γ, g⁻¹ * ρ γ * g ∈ Γ.group v → γ • x + z γ = x)
    {ε : ℝ} (hε : 0 < ε) : ∃ x : A, ∀ γ, ‖γ • x + z γ - x‖ ≤ ε := by
  have z1 : z 1 = 0 := by simpa using hz 1 1
  have mul (γ δ : G) (x : A) : (γ * δ) • x + z (γ * δ) = γ • (δ • x + z δ) + z γ := by
    rw [hz, mul_smul, smul_add, add_assoc]
  have conj (γ δ : G) : δ * γ = γ * (γ⁻¹ * δ * γ) := by group
  choose X fixed right left using fun v => exists_equivariant ρ (fun γ x => γ • x + z γ) (by simp [z1])
    mul (Γ.group v) (fun _ x => ∀ γ ∈ I, γ • x + z γ = x)
    (fun γ _ x _ _ h δ hδ => by rw [← mul, conj γ, mul, h _ (hI γ δ hδ)]) (vertex v)
  have hX : IsVertexFunction Γ X := by
    refine ⟨fun v => continuous_iff_continuousAt.2 fun g => Tendsto.mono_left ?_ (nhds_le_map ρ hρ g),
      right⟩
    simpa [tendsto_map'_iff, Function.comp_def, left, z1] using ((continuous_orbit fun ε hε =>
      (ax (X v g) ε hε).imp fun _ h => ⟨h.1, h.2.1⟩).fun_add hc).tendsto 1
  have dleft (e γ g) : difference Γ X e (ρ γ * g) = γ • difference Γ X e g := by
    simp [difference, mul_assoc, left, smul_sub]
  choose Y hY Yright Yleft using fun e => exists_equivariant ρ (fun (γ : G) (y : A) => γ • y)
    (one_smul G) mul_smul (procyclicClosure (Γ.loop (.inl (e, true))))
    (fun g y => ‖difference Γ X e g - y‖ ≤ ε ∧ IsOpen {γ : G | γ • y = y} ∧ ∀ γ ∈ I, γ • y = y)
    (fun γ g y d hd h => ⟨by
        simpa only [hX.difference_mul _ _ hd, dleft, ← dist_eq_norm, dist_smul] using h.1,
      by simpa [mul_smul, inv_smul_eq_iff] using h.2.1.preimage (f := (γ⁻¹ * · * γ)) (by fun_prop),
      fun δ hδ => by rw [← mul_smul, conj γ, mul_smul, h.2.2 _ (hI γ δ hδ)]⟩) fun g => by
      obtain ⟨y, near, smooth, h⟩ := ax (difference Γ X e g) ε hε
      refine ⟨y, ⟨near, smooth, fun γ hγ => h γ ?_⟩, fun γ hγ => h γ ?_⟩
      · rw [difference, smul_sub, ← add_sub_add_right_eq_sub _ _ (z γ), fixed _ _ _ hγ, fixed _ _ _ hγ]
      · simpa [mul_assoc, dleft] using hX.difference_mul e g hγ
  obtain ⟨X', hX', rfl, left'⟩ := exists_equivariant_primitive hρ graph Y (fun e g => (hY e g).2)
    (fun e g => Yright e g _ (mem_procyclicClosure_self _)) Yleft
  refine ⟨X Γ.root 1 - X' Γ.root 1, fun γ => ?_⟩
  have := hX.norm_le hX' hε (fun e g => (hY e g).1) Γ.root Γ.root (ρ γ * 1) 1
  rw [left, mul_one, left'] at this
  rwa [smul_sub, sub_add_eq_add_sub]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
