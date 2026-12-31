import Gln.AbelianVarieties.ThetaFunctions.Chow.FiniteOverAffine
import Gln.AbelianVarieties.ThetaFunctions.Chow.ConeOverImage
import Gln.AbelianVarieties.ThetaFunctions.Chow.Connectedness
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.Siegel

namespace AnalyticThetaSeries.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem w_gen (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ coneOverImage U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : FiniteOverAffineSpace I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ coneOverImage U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, d4⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.siegel (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [eval_aeval_mvPolynomial]
    exact hP u hu c
  have ZV : ∀ z ∈ coneOverImage U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, Q1, Q2, Q3, Q4⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := w_sep Q1 Q2
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ hu₀)
  obtain ⟨D₂, D2, zr⟩ := d4 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, hu₀, 1, (one_smul _ _).symm⟩)
  choose D₃ G D3 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have D0 : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => D3 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have aΨ : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => w_ev (y j) z).prod (w_ev g z)
  have aD : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (w_ev D _).comp analyticAt_fst
  have aΦ : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (w_q (G i) p).div (aD _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (mono_conn Q1 Q2 (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ coneOverImage U f} := by
    have ct : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (aΦ p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(w_closed h).preimage ct, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, z1, z2, z3⟩ := Q4 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext z2 z3
    obtain ⟨u, hu, c, rfl⟩ : z ∈ coneOverImage U f := inv z z1 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (zr _ z1 (by simp))
    have := w_open h hs hu c0 (aΨ _) (w_q Q _) (by
      rw [fderiv_eval_last_eq_derivative]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (aΦ _ p1).differentiableAt
      (fun z hz => Q3 z (ZV z hz)) (by
        filter_upwards [((aD D _).comp (aΨ _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (ZV z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, z1, z2⟩ := hp p.2.2
    show Φ p.1 ∈ coneOverImage U f
    rwa [← z2, inv z (ZV z z1) (z2 ▸ p.2.1)]
  refine ⟨D, D0, fun z hz e => ?_⟩
  have ne : ∃ z ∈ coneOverImage U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact D0 (d1 D ((hI _).2 fun z hz => (eval_aeval_mvPolynomial y z D).trans (c z hz)))
  obtain ⟨z₀, z1, z2⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, z2, Q3 z₀ (ZV z₀ z1)⟩, by
    show Φ (Ψ z₀) ∈ coneOverImage U f
    rwa [inv z₀ (ZV z₀ z1) z2]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, Q3 z hz⟩

open Filter Topology in
theorem Cone.chow (h : Cone U f) {v : ι → ℂ} (hv : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ coneOverImage U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ coneOverImage U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, w_mul h⟩
  clear_value I
  have vV : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have ZV : ∀ z ∈ coneOverImage U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := w_data I
  obtain ⟨D, D0, hD⟩ := w_gen h hI hU hy
  obtain ⟨η₀, hη⟩ : ∃ η₀, η₀ = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q Q1 _ Q3 Q4 using hy.2.1
  have cY : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (coneOverImage U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall η₀ 1}) := by
    choose C hC using fun i => w_bdd (Q1 (X i)) η₀
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((w_closed h).inter (Metric.isClosed_closedBall.preimage cY)) fun z hz i _ => ?_
    have := Q3 (X i) z (ZV z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ coneOverImage U f, (fun j => eval z (y j)) = η₀ ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (cY.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (η₀, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have ct : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) η₀ :=
          ((w_q (Q g) (η₀, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((frequently_mvPolynomial_eval_ne_zero D0 η₀).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 η₀, η ∈ Metric.ball η₀ (min ε 1) from Metric.ball_mem_nhds η₀ δ0) (ct.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, Q3 g v vV, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := w_near ((Q1 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (Q1 g).natDegree_map])
        obtain ⟨z, z1, rfl, rfl⟩ := Q4 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z z1 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm η₀, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ coneOverImage U f | (fun j => eval z (y j)) = η₀}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval η₀)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := Q3 (X i) z (ZV z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((Q1 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ coneOverImage U f)
  choose i hi using ne
  obtain ⟨z, z1, z2, z3⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨z1, z2⟩⟩)
    (by simp)] at z3
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) z3.symm

end AnalyticThetaSeries.K
