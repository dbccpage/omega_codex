import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.Main
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ThetaGeometricPoints.ExponentialDifferentials

open Five Filter Topology CategoryTheory AlgebraicGeometry ValuativeLift ComplexPointConvergence MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : Fld} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {A : AbVar F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure Hol (u : E → AdditiveValuedPoints A σ) : Prop where
  zero : u 0 = 0
  hol : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).mor ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).mor ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z => ev (u z).mor V s) 0

theorem hol_of {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ AdditiveValuedPoints A σ}
    (h : IsExp t u) : Hol u :=
  ⟨u.map_zero, fun W s hs => have := (h.hol W s).1.mem_nhds hs
    ⟨this, (h.hol W s).2.differentiableAt this⟩⟩

theorem Hol.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E → AdditiveValuedPoints A σ}
    (h : Hol u) (L : E' →L[ℂ] E) : Hol fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.hol W s hs).1,
      DifferentiableAt.comp (g := fun z => ev (u z).mor W s) 0 (L.map_zero ▸ (h.hol W s hs).2)
        L.differentiableAt⟩⟩

namespace Et

variable (C : Et A n)

noncomputable def t (l : Fin n) : C.S := algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def s (l : Fin n) : Γ(A.X.left, C.U) := (C.sec (C.t l)).choose

theorem ev_s {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    ev (sp w ≫ lf C.θ) C.U (C.s l) = w (C.t l) :=
  ((ev_comp C.le w).2 _).trans (congrArg w (C.sec (C.t l)).choose_spec)

theorem one_eq {R : Type} [CommRing R] [Algebra F R] :
    (1 : sO F R ⟶ A.X) = tr ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [tr_comp, Category.assoc, ← C.one, MonObj.comp_one]

theorem zero_mor (σ : F →+* ℂ) : (0 : AdditiveValuedPoints A σ).mor = sp (σ.comp C.o.toRingHom) ≫ lf C.θ :=
  letI := σ.toAlgebra
  congrArg lf C.one_eq

theorem origin : ⊤ ≤ (0 : AdditiveValuedPoints A σ).mor ⁻¹ᵁ V ↔ ⊤ ≤ (sp C.o.toRingHom ≫ lf C.θ) ⁻¹ᵁ V := by
  rw [C.zero_mor]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := ev_loc _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [sp_comp, Category.assoc] using (ev_comp h σ).1

theorem exists_Z {u : E → AdditiveValuedPoints A σ} (h : Hol u) : ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0, (u x).mor = sp (Z x) ≫ lf C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).mor ⁻¹ᵁ C.U → (u x).mor = sp w ≫ lf C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).mor ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ := exists_rep (lf C.θ) (u x).mor (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := exists_alg C.θ (P := (u x).hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).mor ⁻¹ᵁ C.U := h.zero ▸ C.zero_mor σ ▸ (ev_comp C.le _).1
  have h3 := (h.hol _ 0 h0).1.mono h2
  refine ⟨Z, rep_unique (lf C.θ) ((h2 0 h0).symm.trans (h.zero ▸ C.zero_mor σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.hol _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (ev_comp C.le _).2])

theorem jac {I : Type} [Fintype I] (h0 : ⊤ ≤ (sp C.o.toRingHom ≫ lf C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → AdditiveValuedPoints A σ), Hol u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => ev (u z).mor C.U (C.s l)) L 0 ∧
        HasFDerivAt (fun z i => ev (u z).mor V (t i)) M 0 ∧ ∀ v, M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => cot (fun a => comb_etale (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, z1, z2, z3⟩ := C.exists_Z h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((z2 (C.t l)).hasFDerivAt).congr_of_eventuallyEq
    (z3.mono fun x hx => by simp only [hx, ev_s]), hasFDerivAt_pi.2 fun i =>
    ((hol_loc _ z2 (by simpa only [z0, sp_comp, Category.assoc] using (ev_comp h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (z3.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 z1 z2, mulVec, dotProduct, Et.t]

theorem std (σ : F →+* ℂ) : ∃ u : (Fin n → ℂ) →+ AdditiveValuedPoints A σ, IsExp C.s u ∧ DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ AdditiveValuedPoints A σ)
      (L : E →L[ℂ] Fin n → ℂ), Hol w → HasFDerivAt (fun z l => ev (w z).mor C.U (C.s l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, eo⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = tr o ≫ C.θ := eo ▸ C.one_eq
  obtain ⟨e₀, a1, a2, a3⟩ := chart1 (n := n) o
  have b0 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← b0, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (sO F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (tr w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = tr (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (open_emb C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (open_emb C.θ), fun _ => rfl⟩
  have an : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : sO F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      tr (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (tr (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := loc C.θ h (congrArg lf (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZ (g (C.t l))).div ((hZ f).pow (k (C.t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.t l)))).congr ?_
    filter_upwards [(hZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart e := ⟨e1, by rw [ho, e2, b0], by
    simp only [e3, mul_tr]
    refine an _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mul_tr, Prod.fst_zero, Prod.snd_zero, b1, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := compact (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := ComplexPointConvergence.main A
  obtain ⟨u, u1, u2, u3, ⟨k, k1, k2, k3⟩, u4⟩ := exp_pack hc hd
  have dk : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2]; exact (a3 a).differentiableAt)
      k3.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ lf (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ lf (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (lf (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := exists_chart_at (u z).toMul
    have ev1 : ∀ᶠ x in 𝓝 0, lf (u (z + x)).toMul = sp (productMap w (e₀.symm (k x))).toRingHom ≫
        lf ((tr includeLeft ≫ κ) * (tr includeRight ≫ C.θ)) := k1.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, mul_tr]; rfl
    obtain ⟨q1, q2⟩ := hol_loc (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (dk b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev1.self_of_nhds, add_zero]; exact hz) s
    have tz : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tz.eventually (ev1.and q1)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ q2)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tz.eventually ev1).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, u2, u3,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : AdditiveValuedPoints A σ => ⊤ ≤ P.mor ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.zero_mor σ ▸ (ev_comp C.le _).1)
  · refine (k3.add_const fun l => o (C.t l)).congr_of_eventuallyEq ?_
    filter_upwards [k1, (k2 ▸ k3.continuousAt.tendsto :).eventually
      (b0 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [e3] at h1
    refine (congrArg (fun P => ev (lf P) C.U (C.s l)) h1).trans ((C.ev_s _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, z1, z2, z3⟩ := C.exists_Z hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, z1 x⟩
    have z4 : ∀ᶠ x in 𝓝 0, (w x).hom = tr (Z' x) ≫ C.θ :=
      z3.mono fun x hx => Over.OverMorphism.ext hx
    have z5 : Z' 0 = o := eo ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (z4.mono fun x hx => hx.symm) ?_
      rw [ho, ← z5]
      exact ((cont_tr C.θ).tendsto _).comp (tendsto_iff.2 fun a => (z2 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.t l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [z3, z4] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, ev_s]
      rfl

end Et

theorem unit_of {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem main {t : Fin (dim A) → Γ(A.X.left, V)} {u : (Fin (dim A) → ℂ) →+ AdditiveValuedPoints A σ}
    (h : IsExp t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dim A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dim A) → ℂ) →+ AdditiveValuedPoints A τ, IsExp t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ AdditiveValuedPoints A σ)
      (M : E →L[ℂ] Fin (dim A) → ℂ), Hol w → HasFDerivAt (fun z i => ev (w z).mor V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := et_dim A
  have h0 := C.origin.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.jac h0 t
  obtain ⟨L, M, l1, l2, l3⟩ := hc σ _ u (hol_of h)
  obtain rfl := h.deriv.unique l2
  obtain ⟨c1, c2⟩ := unit_of l3
  obtain ⟨u₀, -, k2, k3, k4⟩ := C.std σ
  have e := k4 _ u L (hol_of h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((l3 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (l3 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (k3.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (l3 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.std τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, m2, m3⟩ := hc τ _ _ ((hol_of v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l => ev (v z).mor C.U (C.s l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.hol W s).1.preimage N.continuous,
        (v1.hol W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.origin.2 h0, m2.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)⟩
    rw [m3, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, m2, m3⟩ := hc σ _ w hw
    rw [k4 E w L' hw m1, e, hM.unique m2, c2, m3, (inv σ _).1]

end ThetaGeometricPoints.ExponentialDifferentials
