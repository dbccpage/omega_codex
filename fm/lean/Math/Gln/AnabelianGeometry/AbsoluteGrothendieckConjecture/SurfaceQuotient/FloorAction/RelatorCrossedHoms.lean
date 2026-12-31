import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.SurfaceRelator

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ac_cont_S {T : Type} [TopologicalSpace T] {h : ℕ} (f : T → padicIntMvPowerSeries p h)
    (hf : ∀ I, Continuous fun t => coeff I (f t)) : Continuous f :=
  continuous_pi fun I => hf I

theorem surfaceRelator_comp_hom {G G' : Type} [Group G] [Group G'] {g n : ℕ} (f : G →* G') (s : ProPSurfaceGroupDuality.Gen g n → G) :
    ProPSurfaceGroupDuality.surfaceRelator₄ (f ∘ s) = f (ProPSurfaceGroupDuality.surfaceRelator₄ s) := by
  unfold ProPSurfaceGroupDuality.surfaceRelator₄
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp [Function.comp_def]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}

structure FloorHypotheses (L : SurfaceTowerFloor p ρ W) : Prop where
  pro : ProP p F
  op : IsOpen (W : Set F)
  two : 2 ≤ L.h

variable {L : SurfaceTowerFloor p ρ W}

theorem ac_pres (L : SurfaceTowerFloor p ρ W) : ProPSurfaceGroupDuality.Pres p L.s := by
  have hS := L.sys
  have hr : ProPSurfaceGroupDuality.surfaceRelator₄ L.s = 1 := by
    have := hS.2.1
    simpa [ProPSurfaceGroupDuality.surfaceRelator₄] using this
  refine ⟨hr, fun P _ _ hP σ hσ => ?_⟩
  obtain ⟨t, ht, hu⟩ := hS.2.2 P hP (fun i => σ (ProPSurfaceGroupDuality.ga i)) (fun i => σ (ProPSurfaceGroupDuality.gb i))
    (by simpa [ProPSurfaceGroupDuality.surfaceRelator₄] using hσ)
  refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ProPSurfaceGroupDuality.ga i), fun i => ht'.2 (ProPSurfaceGroupDuality.gb i)⟩⟩
  rintro (i | i | c)
  · exact ht.2.1 i
  · exact ht.2.2 i
  · exact c.elim0

theorem floor_surfaceRelator_eq_one (L : SurfaceTowerFloor p ρ W) : ProPSurfaceGroupDuality.surfaceRelator₄ L.u = 1 := by
  show ProPSurfaceGroupDuality.surfaceRelator₄ (L.ψ ∘ L.s) = 1
  rw [surfaceRelator_comp_hom, (ac_pres L).1, map_one]

theorem ac_u (L : SurfaceTowerFloor p ρ W) (j : ProPSurfaceGroupDuality.Gen L.g 0) : (L.u j : padicIntMvPowerSeries p L.h) = th p (L.ab (L.s j)) := L.ψ_eq _

theorem ac_ab_mul (L : SurfaceTowerFloor p ρ W) (y y' : W) : L.ab ((y : F) * y') = L.ab y + L.ab y' :=
  funext fun i => (L.hom i).2 _ y.2 _ y'.2

theorem ac_ab_one (L : SurfaceTowerFloor p ρ W) : L.ab 1 = 0 := by
  have := ac_ab_mul L 1 1
  simp only [OneMemClass.coe_one, mul_one] at this
  simpa using this

theorem ac_ab_inv (L : SurfaceTowerFloor p ρ W) (y : W) : L.ab ((y : F)⁻¹) = -L.ab y := by
  have := ac_ab_mul L y y⁻¹
  simp only [Subgroup.coe_inv, mul_inv_cancel, ac_ab_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem ac_abc (L : SurfaceTowerFloor p ρ W) : Continuous fun y : W => L.ab y :=
  continuous_pi fun i => (L.hom i).1.domRestrict

theorem ac_th_cont {T : Type} [TopologicalSpace T] {h : ℕ} (z : T → Fin h → ℤ_[p]) (hz : Continuous z) :
    Continuous fun t => th p (z t) := by
  apply ac_cont_S
  intro I
  have key := ((substitutionJointContinuity_holds p T Set.univ 1 h).1 (fun t => fun _ : Fin 1 => z t) (fun _ => grp p ![1])
    (fun a b => ((continuous_apply b).comp hz).continuousOn) (fun _ => continuousOn_const) I)
  rw [← continuousOn_univ]
  refine key.congr fun t _ => ?_
  show coeff I (th p (z t)) = coeff I (push p (fun _ : Fin 1 => z t) (grp p ![1]))
  have e := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => z t)).2.1 ![1]
  have e2 : Matrix.vecMul ![(1 : ℤ_[p])] (fun _ : Fin 1 => z t) = z t := by
    funext j
    simp [Matrix.vecMul, dotProduct]
  rw [e2] at e
  exact congrArg (coeff I) e.symm

theorem ac_psi_cont (L : SurfaceTowerFloor p ρ W) : Continuous fun y : W => (L.ψ y : padicIntMvPowerSeries p L.h) := by
  have e : (fun y : W => (L.ψ y : padicIntMvPowerSeries p L.h)) = fun y : W => th p (L.ab y) := funext fun y => L.ψ_eq y
  rw [e]
  exact ac_th_cont _ (ac_abc L)

theorem ac_gen (hy : FloorHypotheses L) (H : Subgroup W) (hH : IsClosed (H : Set W)) (hs : ∀ j, L.s j ∈ H) (y : W) :
    y ∈ H := by
  have := ac_cpt hy.op
  exact ac_top (proP_of_isOpen_subgroup₃ hy.pro hy.op) (ac_pres L) H hH hs y

theorem ac_span (hy : FloorHypotheses L) (a : Fin L.h → ℤ_[p]) :
    ∃ c : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p], a = ∑ j, c j • L.ab (L.s j) := by
  classical
  let f : (ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]) → Fin L.h → ℤ_[p] := fun c => ∑ j, c j • L.ab (L.s j)
  have hf : Continuous f := continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  let H : Subgroup W :=
    { carrier := {y | L.ab y ∈ Set.range f}
      one_mem' := ⟨0, by simp [f, ac_ab_one]⟩
      mul_mem' := by
        rintro y y' ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c + c', ?_⟩
        rw [Subgroup.coe_mul, ac_ab_mul, ← hc, ← hc']
        simp only [f, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      inv_mem' := by
        rintro y ⟨c, hc⟩
        refine ⟨-c, ?_⟩
        rw [Subgroup.coe_inv, ac_ab_inv, ← hc]
        simp only [f, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib] }
  obtain ⟨v, hv, rfl⟩ := L.onto a
  obtain ⟨c, hc⟩ := ac_gen hy H ((isCompact_range hf).isClosed.preimage (ac_abc L))
    (fun j => ⟨Pi.single j 1, by simp [f, Pi.single_apply, -Fintype.sum_sum_type]⟩) ⟨v, hv⟩
  exact ⟨c, hc.symm⟩

theorem exists_sum_mul_relation_eq_X (hy : FloorHypotheses L) (k : Fin L.h) : ∃ c : L.P, ∑ j, c j * L.rel j = X k := by
  have h1 := ac_X_mem (fun j => L.ab (L.s j)) (ac_span hy) k
  have h2 : Ideal.span (Set.range fun j => th p (L.ab (L.s j)) - 1) ≤ Ideal.span (Set.range L.rel) := by
    rw [Ideal.span_le]
    rintro _ ⟨i | i | c, rfl⟩
    · exact Ideal.subset_span ⟨ProPSurfaceGroupDuality.gb i, (ac_rho_b L.u i).trans (by rw [ac_u])⟩
    · have : th p (L.ab (L.s (ProPSurfaceGroupDuality.gb i))) - 1 = -L.rel (ProPSurfaceGroupDuality.ga i) := by
        rw [show L.rel (ProPSurfaceGroupDuality.ga i) = _ from ac_rho_a L.u i, ac_u]; ring
      show th p (L.ab (L.s (ProPSurfaceGroupDuality.gb i))) - 1 ∈ Ideal.span (Set.range L.rel)
      rw [this]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)
    · exact c.elim0
  exact Ideal.mem_span_range_iff_exists_fun.1 (h2 h1)

theorem ac_kos (hy : FloorHypotheses L) (x : L.P) (hx : ∀ i j, L.rel i * x j = L.rel j * x i) :
    ∃ c : padicIntMvPowerSeries p L.h, x = c • L.rel :=
  exists_eq_smul_of_koszul_degree_one L.rel (a := ⟨0, by have := hy.two; omega⟩) (b := ⟨1, by have := hy.two; omega⟩)
    (by simp) (exists_sum_mul_relation_eq_X hy) x hx

theorem ac_rel_cc (L : SurfaceTowerFloor p ρ W) (j : ProPSurfaceGroupDuality.Gen L.g 0) : constantCoeff (L.rel j) = 0 := by
  have e : ∀ a : Fin L.h → ℤ_[p], constantCoeff (th p a) = 1 := fun a => ((w64_GR p L.h).2.2.1 a).1
  rcases j with i | i | c
  · rw [show L.rel (Sum.inl i) = _ from ac_rho_a L.u i, ac_u, map_sub, e, map_one, sub_self]
  · rw [show L.rel (Sum.inr (Sum.inl i)) = _ from ac_rho_b L.u i, ac_u, map_sub, e, map_one, sub_self]
  · exact c.elim0

theorem crossedHom_dotProduct_fox_relation_eq_zero (hy : FloorHypotheses L) (φ : W → padicIntMvPowerSeries p L.h) (hφ : ProPSurfaceGroupDuality.IsCoc L.ψ φ) : (φ ∘ L.s) ⬝ᵥ L.rel = 0 := by
  have := ac_cpt hy.op
  have h1 := (ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W L.g 0 L.s (proP_of_isOpen_subgroup₃ hy.pro hy.op) (ac_pres L) (padicIntMvPowerSeries p L.h)
    ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 L.h).1 L.ψ (ac_psi_cont L)).1 φ hφ
  exact ((ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ L.g 0 L.u (floor_surfaceRelator_eq_one L)).1 _).symm.trans h1

theorem ac_link (hy : FloorHypotheses L) (a : L.P) (ha : a ⬝ᵥ L.rel = 0) :
    ∃ φ : W → padicIntMvPowerSeries p L.h, ProPSurfaceGroupDuality.IsCoc L.ψ φ ∧ φ ∘ L.s = a := by
  have := ac_cpt hy.op
  exact ((ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W L.g 0 L.s (proP_of_isOpen_subgroup₃ hy.pro hy.op) (ac_pres L) (padicIntMvPowerSeries p L.h)
    ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 L.h).1 L.ψ (ac_psi_cont L)).2 a
    (((ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ L.g 0 L.u (floor_surfaceRelator_eq_one L)).1 _).trans ha)).exists
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
