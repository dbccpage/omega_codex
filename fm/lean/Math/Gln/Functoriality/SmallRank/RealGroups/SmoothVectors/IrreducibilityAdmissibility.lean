import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.FrechetSpace
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.PolynomialIdentity
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
  {L : LG G A} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ρ : G →* B →L[ℂ] B}
  {h : Iso ρ}
section alg
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (K : Subgroup G)
def FiniteDimensionalCoefficientSpan : Prop := ∀ (I : Type) [Fintype I] (t : I → K → ℂ), ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧
    ∀ f (u : I → V) (s : Set I), (∀ k : K, π k f = ∑ l, s.indicator t l k • u l) → f ∈ W
variable {π K}
theorem FiniteDimensionalCoefficientSpan.adm (H : FiniteDimensionalCoefficientSpan π K) (d : ℕ) (τ : Representation ℂ K (Fin d → ℂ)) : ∃ B : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] V),
    FiniteDimensional ℂ B ∧ ∀ T : (Fin d → ℂ) →ₗ[ℂ] V, (∀ k x, T (τ k x) = π k.1 (T x)) → T ∈ B := by
  classical
  obtain ⟨W, w1, w2⟩ := H _ fun (p : Fin d × Fin d) k => τ k (Pi.single p.1 1) p.2
  let e := (Pi.basisFun ℂ (Fin d)).constr ℂ (M' := V)
  have : FiniteDimensional ℂ (Submodule.pi univ fun _ : Fin d => W) := FiniteDimensional.of_injective
    (LinearMap.pi fun l => ((LinearMap.proj l).comp (Submodule.pi univ fun _ : Fin d => W).subtype).codRestrict W
      fun x => x.2 l trivial)
    fun a b e => Subtype.ext (funext fun l => congrArg Subtype.val (congrFun e l))
  refine ⟨(Submodule.pi univ fun _ => W).map e.toLinearMap, inferInstance, fun T hT =>
    ⟨e.symm T, fun l _ => w2 _ (fun p => T (Pi.single p.2 1)) {p | p.1 = l} fun k => ?_, e.apply_symm_apply T⟩⟩
  have : e.symm T l = T (Pi.single l 1) := by simp [e]
  rw [this, ← hT, Fintype.sum_prod_type, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp),
    LinearMap.pi_apply_eq_sum_univ T]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [indicator, mem_setOf_eq, if_true]
  congr 2; funext x; simp [Pi.single_apply, eq_comm]
theorem fd_comap {Z : Type} [AddCommGroup Z] [Module ℂ Z] (j : V →ₗ[ℂ] Z) (hj : Function.Injective j)
    (W : Submodule ℂ Z) [FiniteDimensional ℂ W] : FiniteDimensional ℂ (W.comap j) :=
  FiniteDimensional.of_injective (j.restrict (q := W) fun x hx => hx) fun a b e => Subtype.ext (hj (congrArg Subtype.val e))
theorem FiniteDimensionalCoefficientSpan.eig (H : FiniteDimensionalCoefficientSpan π K) {u : V} (h0 : u ≠ 0) {Z : Type} [AddCommGroup Z] [Module ℂ Z] (j : V →ₗ[ℂ] Z)
    (hj : Function.Injective j) (W0 : Submodule ℂ Z) [FiniteDimensional ℂ W0] (m : ∀ k : K, π k u ∈ W0.comap j)
    (z : V →ₗ[ℂ] V) (hz : ∀ g x, z (π g x) = π g (z x)) : ∃ (c : ℂ) (x : V), x ≠ 0 ∧ z x = c • x := by
  have := fd_comap j hj W0
  let b := Module.finBasis ℂ (W0.comap j)
  obtain ⟨W, w1, w2⟩ := H _ fun l k => b.repr ⟨_, m k⟩ l
  let Z : Submodule ℂ V :=
    { carrier := {f | ∃ v : _ → V, ∀ k : K, π k f = ∑ l, b.repr ⟨_, m k⟩ l • v l}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨v, p⟩ ⟨v', p'⟩ => ⟨v + v', fun k => by simp [p, p', Finset.sum_add_distrib]⟩
      smul_mem' := fun c _ ⟨v, p⟩ => ⟨c • v, fun k => by simp [p, Finset.smul_sum, smul_comm c]⟩ }
  have : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (S₂ := W) fun f ⟨v, p⟩ => w2 f v univ (by simpa using p)
  have uZ : u ∈ Z := ⟨fun l => b l, fun k => (congrArg Subtype.val (b.sum_repr ⟨_, m k⟩).symm).trans (by
    rw [Submodule.coe_sum]; rfl)⟩
  have : Nontrivial Z := ⟨⟨u, uZ⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (z.restrict (p := Z) (q := Z) fun f ⟨v, p⟩ =>
    ⟨fun l => z (v l), fun k => (hz k f).symm.trans (by simp [p])⟩)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  exact ⟨c, x.1, fun e => hx.2 (Subtype.ext e), congrArg Subtype.val hx.apply_eq_smul⟩
end alg
theorem mem_of_approx {S : Submodule ℂ (SmoothVectorJets L μ h)} (hS : IsClosed (S : Set (SmoothVectorJets L μ h))) {f}
    (e : ∀ (s : Finset (List (LieBasisIndex L))) (δ : ℝ), 0 < δ → ∃ y ∈ S, ∀ w ∈ s, ‖co w y - co w f‖ ≤ δ) : f ∈ S := by
  refine hS.closure_subset (mem_closure_iff_nhds.2 fun t ht => ?_)
  rw [nhds_subtype_eq_comap, mem_comap] at ht
  obtain ⟨t', h1, h2⟩ := ht
  rw [nhds_pi, Filter.mem_pi] at h1
  obtain ⟨s, s1, U, hU, s2⟩ := h1
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ s, Metric.closedBall (f.1 w) δ ⊆ U w := (eventually_all_finite s1).2 fun w _ =>
    (eventually_closedBall_subset (hU w)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, d1, d2⟩ := (this.and self_mem_nhdsWithin).exists
  obtain ⟨y, y1, y2⟩ := e s1.toFinset δ d2
  exact ⟨y, h2 (s2 fun w hw => d1 w hw (mem_closedBall_iff_norm.2 (y2 w (by simpa using hw)))), y1⟩
theorem orb (w) (f : SmoothVectorJets L μ h) : Continuous fun g => co w (piV L μ h g f) :=
  (co w).continuous.comp (pi_cont.comp (continuous_id.prodMk continuous_const))
theorem opV {a} (ha : L.Test a) (f : SmoothVectorJets L μ h) : ∃ I : SmoothVectorJets L μ h, (∀ w, co w I = ∫ g, a (L.r g) • co w (piV L μ h g f) ∂μ) ∧
    co [] I = op L μ ρ a (co [] f) ∧ ∀ S : Submodule ℂ (SmoothVectorJets L μ h), IsClosed (S : Set (SmoothVectorJets L μ h)) →
      (∀ g, piV L μ h g f ∈ S) → I ∈ S := by
  obtain ⟨I, hI⟩ := mkV (fun g => a (L.r g) • piV L μ h g f) (fun φ => ∫ g, φ g ∂μ) fun T w =>
    (T.integral_comp_comm (by simpa only [map_smul] using int_t μ ha (orb w f))).symm
  simp only [map_smul] at hI
  refine ⟨I, hI, by simp only [hI, co_pi, op], fun S hS e => mem_of_approx hS fun s δ hδ => ?_⟩
  let P : SmoothVectorJets L μ h →L[ℂ] (s → B) := ContinuousLinearMap.pi fun w => co w.1
  let C := (S.map P.toLinearMap).topologicalClosure
  have c : Continuous fun g => P (piV L μ h g f) := continuous_pi fun w => orb w.1 f
  have e1 : P I = ∫ g, a (L.r g) • P (piV L μ h g f) ∂μ := funext fun w => (hI w.1).trans
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : s => B) w).integral_comp_comm (int_t μ ha c))
  have : IsClosed (C : Set (s → B)) := Submodule.isClosed_topologicalClosure _
  have m : P I ∈ C := by
    let q : (s → B) →L[ℂ] (s → B) ⧸ C := ⟨C.mkQ, continuous_quot_mk⟩
    rw [← Submodule.Quotient.mk_eq_zero, e1]
    refine (q.integral_comp_comm (int_t μ ha c)).symm.trans (integral_eq_zero_of_ae (.of_forall fun g => ?_))
    exact (Submodule.Quotient.mk_eq_zero C).2 (C.smul_mem _ (Submodule.le_topologicalClosure _ ⟨_, e g, rfl⟩))
  obtain ⟨_, ⟨y, y1, rfl⟩, y2⟩ := Metric.mem_closure_iff.1 m δ hδ
  rw [dist_comm, dist_eq_norm] at y2
  exact ⟨y, y1, fun w hw => (norm_le_pi_norm (P y - P I) ⟨w, hw⟩).trans y2.le⟩
theorem step {S : Submodule ℂ (SmoothVectorJets L μ h)} (hS : IsClosed (S : Set (SmoothVectorJets L μ h))) {f}
    (e : ∀ a, L.Test a → ∀ I, co [] I = op L μ ρ a (co [] f) → I ∈ S) : f ∈ S := mem_of_approx hS fun s δ hδ => by
  obtain ⟨a, a1, a2⟩ := approx' L μ (f := fun (w : s) g => co w.1 (piV L μ h g f)) (fun w => orb w.1 f) hδ
  obtain ⟨I, i1, i2, -⟩ := opV a1 f
  exact ⟨I, e a a1 I i2, fun w hw => by simpa [i1] using a2 ⟨w, hw⟩⟩
variable {E : URep G}
theorem isoE (E : URep G) : Iso (HarishChandraAdmissibility.boundedOperatorHom E) := ⟨fun g x => (E.ρ g).norm_map x, E.cont⟩
variable (L μ ρ) in
structure Emb (E : URep G) (i : B →L[ℂ] E.E) : Prop where
  inj : Function.Injective i
  eqv : ∀ g x, i (ρ g x) = E.ρ g (i x)
  sm : ∀ a b c, L.Test a → L.Test b → L.Test c → ∀ y, ∃ x,
    i x = op L μ (HarishChandraAdmissibility.boundedOperatorHom E) a (op L μ (HarishChandraAdmissibility.boundedOperatorHom E) b (op L μ (HarishChandraAdmissibility.boundedOperatorHom E) c y))
variable {i : B →L[ℂ] E.E} (H : Emb L μ ρ E i)
include H
include h in
theorem Emb.i_op {a} (ha : L.Test a) (x) : i (op L μ ρ a x) = op L μ (HarishChandraAdmissibility.boundedOperatorHom E) a (i x) := by
  rw [op, ← i.integral_comp_comm (int_t μ ha (h.2 x))]; simp only [map_smul, H.eqv]; rfl
theorem Emb.exS {a b c} (ha : L.Test a) (hb : L.Test b) (hc : L.Test c) : ∃ S : E.E →L[ℂ] SmoothVectorJets L μ h,
    ∀ y, i (co [] (S y)) = op L μ (HarishChandraAdmissibility.boundedOperatorHom E) a (op L μ (HarishChandraAdmissibility.boundedOperatorHom E) b (op L μ (HarishChandraAdmissibility.boundedOperatorHom E) c y)) := by
  let Q := (opL μ (isoE E) hb).comp (opL μ (isoE E) hc)
  have : ∀ a (ha : L.Test a), ∃ T : E.E →L[ℂ] B, ∀ y, i (T y) = opL μ (isoE E) ha (Q y) := fun a ha => by
    choose T hT using H.sm a b c ha hb hc
    have hT' : ∀ y, i (T y) = opL μ (isoE E) ha (Q y) := hT
    let T' : E.E →ₗ[ℂ] B := ⟨⟨T, fun x y => H.inj (by simp [hT'])⟩, fun c x => H.inj (by simp [hT'])⟩
    refine ⟨⟨T', T'.continuous_of_isClosed_graph ?_⟩, hT'⟩
    have : (T'.graph : Set (E.E × B)) = {p | i p.2 = opL μ (isoE E) ha (Q p.1)} := Set.ext fun p =>
      ⟨fun e => (congrArg i e).trans (hT' _), fun e => H.inj (e.trans (hT' _).symm)⟩
    rw [this]; exact isClosed_eq (by fun_prop) (by fun_prop)
  choose T hT using this
  let α : List (LieBasisIndex L) → {a // L.Test a} := fun w => List.rec ⟨a, ha⟩ (fun i _ b => ⟨_, b.2.dv (-bs L i) 0⟩) w
  exact ⟨⟨(LinearMap.pi fun w => (T _ (α w).2).toLinearMap).codRestrict _ fun y j w e he => H.inj (by
      rw [H.i_op (h := h) he, H.i_op (h := h) (he.dv _ _)]
      exact (congrArg _ (hT _ _ y)).trans ((IsWeakLieDerivative.garding_weakDerivative μ (isoE E) (α w).2 (bs L j) (Q y) e he).trans
        (congrArg _ (hT _ _ y).symm))),
    cont_V fun w => (T _ (α w).2).continuous⟩, hT a ha⟩
theorem Emb.irr (S : Submodule ℂ (SmoothVectorJets L μ h)) (hS : IsClosed (S : Set (SmoothVectorJets L μ h)))
    (hi : ∀ g, ∀ x ∈ S, piV L μ h g x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  let j := i.comp (co (L := L) (μ := μ) (h := h) [])
  rcases E.irr (S.map j.toLinearMap).topologicalClosure (Submodule.isClosed_topologicalClosure _) (fun g =>
    Submodule.topologicalClosure_minimal (t := Submodule.comap (HarishChandraAdmissibility.boundedOperatorHom E g).toLinearMap
      (S.map j.toLinearMap).topologicalClosure) _ (by
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨_, hi g x hx, (congrArg i (co_pi g x)).trans (H.eqv _ _)⟩)
      ((Submodule.isClosed_topologicalClosure _).preimage (HarishChandraAdmissibility.boundedOperatorHom E g).continuous)) with e | e
  · refine .inl (eq_bot_iff.2 fun x hx => V_ext (H.inj ?_))
    have : j x ∈ (S.map j.toLinearMap).topologicalClosure := Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩
    rw [e] at this
    simpa [j] using this
  refine .inr (eq_top_iff.2 fun x _ => step hS fun c hc I1 e1 => step hS fun b hb I2 e2 => step hS fun a ha I3 e3 => ?_)
  obtain ⟨T, hT⟩ := H.exS (h := h) ha hb hc
  have k : ∀ {x I1 I2 I3 : SmoothVectorJets L μ h}, co [] I1 = op L μ ρ c (co [] x) → co [] I2 = op L μ ρ b (co [] I1) →
      co [] I3 = op L μ ρ a (co [] I2) → T (j x) = I3 := fun e1 e2 e3 => V_ext (H.inj (by
    rw [hT, e3, H.i_op (h := h) ha, e2, H.i_op (h := h) hb, e1, H.i_op (h := h) hc]; rfl))
  have : (S.map j.toLinearMap).topologicalClosure ≤ S.comap T.toLinearMap :=
    Submodule.topologicalClosure_minimal _ (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨J1, -, a1, b1⟩ := opV hc y
      obtain ⟨J2, -, a2, b2⟩ := opV hb J1
      obtain ⟨J3, -, a3, b3⟩ := opV ha J2
      show T (j y) ∈ S
      rw [k a1 a2 a3]
      exact b3 S hS fun g => hi g _ (b2 S hS fun g => hi g _ (b1 S hS fun g => hi g _ hy)))
      (hS.preimage T.continuous)
  exact k e1 e2 e3 ▸ this (e ▸ Submodule.mem_top)
variable {K : Subgroup G} (hA : ∀ T : Submodule ℂ (K → ℂ), FiniteDimensional ℂ T → ∃ W : Submodule ℂ E.E,
  FiniteDimensional ℂ W ∧ ∀ v, (∀ y, (fun k : K => E.co v y k) ∈ T) → v ∈ W)
include hA
theorem Emb.fin : FiniteDimensionalCoefficientSpan (piV L μ h) K := fun I _ t => by
  classical
  obtain ⟨W, w1, w2⟩ := hA (Submodule.span ℂ (range t)) (FiniteDimensional.span_of_finite ℂ (finite_range t))
  let j := (i.comp (co (L := L) (μ := μ) (h := h) [])).toLinearMap
  refine ⟨W.comap j, fd_comap j (fun a b e => V_ext (H.inj e)) W, fun f u s e => w2 _ fun y => ?_⟩
  have : (fun k : K => E.co (j f) y k) = ∑ l, inner ℂ y (j (u l)) • s.indicator t l := funext fun k => by
    have : E.ρ k (j f) = j (piV L μ h k f) := ((congrArg i (co_pi _ f)).trans (H.eqv _ _)).symm
    simp [URep.co, this, e, inner_sum, inner_smul_right, mul_comm]
  rw [this]
  refine sum_mem fun l _ => Submodule.smul_mem _ _ ?_
  by_cases o : l ∈ s
  · rw [indicator_of_mem o]; exact Submodule.subset_span ⟨l, rfl⟩
  · rw [indicator_of_notMem o]; exact zero_mem _
theorem Emb.scalar {u : SmoothVectorJets L μ h} (h0 : u ≠ 0) (hu : E.IsKFiniteVector K (i (co [] u))) (z : SmoothVectorJets L μ h →L[ℂ] SmoothVectorJets L μ h)
    (hz : ∀ g x, z (piV L μ h g x) = piV L μ h g (z x)) : ∃ c : ℂ, ∀ x, z x = c • x := by
  let j := (i.comp (co (L := L) (μ := μ) (h := h) [])).toLinearMap
  set W0 := Submodule.span ℂ ((fun k => E.ρ k (i (co [] u))) '' K)
  have : FiniteDimensional ℂ W0 := hu
  obtain ⟨c, x, x0, e1⟩ := (H.fin (h := h) hA).eig h0 j (fun a b e => V_ext (H.inj e)) W0 (fun k =>
    Submodule.subset_span ⟨k, k.2, ((congrArg i (co_pi _ u)).trans (H.eqv _ _)).symm⟩) z.toLinearMap hz
  rcases H.irr (z - c • ContinuousLinearMap.id ℂ _).ker (ContinuousLinearMap.isClosed_ker _) (fun g y hy => by
    have : z y = c • y := sub_eq_zero.1 hy
    exact sub_eq_zero.2 (by simp [hz, this])) with e | e
  · have : x ∈ (z - c • ContinuousLinearMap.id ℂ _).ker := sub_eq_zero.2 e1
    rw [e] at this
    exact absurd this x0
  · exact ⟨c, fun y => sub_eq_zero.1 (show y ∈ (z - c • ContinuousLinearMap.id ℂ _).ker from e ▸ Submodule.mem_top)⟩
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
