import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Automorphisms
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Rigidity Filter Topology

theorem Rigidity.exists_ringEquiv_of_map_ker {R F : Type*} [CommRing R] [Field F] (π : R →+* F)
    (hπ : ∀ y, ∃ a b, y = π a / π b) (ρ : R ≃+* R) (h : RingHom.ker π = (RingHom.ker π).map ρ) :
    ∃ e : F ≃+* F, ∀ a, e (π a) = π (ρ a) := by
  let := π.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (R ⧸ RingHom.ker π) F).2 π.kerLift_injective
  have : IsFractionRing (R ⧸ RingHom.ker π) F :=
    .of_field _ _ fun y => Ideal.Quotient.mk_surjective.exists₂.2 (hπ y)
  let ρ' := Ideal.quotientEquiv (RingHom.ker π) (RingHom.ker π) ρ h
  exact ⟨_, fun a => IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := F) (L := F) ρ' a⟩

open MvPolynomial in
theorem Rigidity.exists_semilinear_fixing {F : Type} [Field F] [Algebra Qbar F]
    [Algebra.EssFiniteType Qbar F] (s : Finset F) :
    ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) →
      ∃ e : F ≃+* F, (∀ c, e (algebraMap Qbar F c) = algebraMap Qbar F (σ c)) ∧ ∀ y ∈ s, e y = y := by
  classical
  obtain ⟨s₀, hs₀⟩ := IntermediateField.fg_top Qbar F
  obtain ⟨S, h₀, hs⟩ := exists_ge_ge s₀ s
  let π : MvPolynomial S Qbar →+* F := eval₂Hom (algebraMap Qbar F) Subtype.val
  obtain ⟨G, hG⟩ := (RingHom.ker π).fg_of_isNoetherianRing
  refine ⟨G.biUnion coeffs, fun σ hσ => ?_⟩
  have hρ : Set.EqOn (mapEquiv S σ) id G := fun f hf => MvPolynomial.ext _ _ fun n => by
    rw [mapEquiv_apply, coeff_map]
    by_cases h : f.coeff n = 0
    · simp [h]
    · exact hσ _ (Finset.mem_biUnion.2 ⟨f, hf, coeff_mem_coeffs n h⟩)
  obtain ⟨e, he⟩ := exists_ringEquiv_of_map_ker π
    (fun y => (IntermediateField.mem_adjoin_iff Qbar y).1 <|
      IntermediateField.adjoin.mono Qbar (s₀ : Set F) S h₀ (hs₀.ge IntermediateField.mem_top))
    (mapEquiv S σ) (by rw [← hG, Ideal.map_span, hρ.image_eq_self])
  exact ⟨e, fun c => by simpa [π] using he (C c), fun y hy => by simpa [π] using he (X ⟨y, hs hy⟩)⟩

theorem Rigidity.mem_span_fixedPoints {K L V : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [AddCommGroup V] [Module L V] [DistribMulAction Gal(L/K) V]
    (h : ∀ (σ : Gal(L/K)) (c : L) (y : V), σ • c • y = σ c • σ • y) {y : V}
    (hy : ∀ᶠ σ : Gal(L/K) in 𝓝 1, σ • y = y) :
    y ∈ Submodule.span L (MulAction.fixedPoints Gal(L/K) V) := by
  obtain ⟨K', _, hK'⟩ := (krullTopology_mem_nhds_one_iff K L _).1 hy
  let Q := Gal(L/K) ⧸ K'.fixingSubgroup
  have := Subgroup.quotient_finite_of_isOpen _ K'.fixingSubgroup_isOpen
  have := Fintype.ofFinite Q
  have out (σ : Gal(L/K)) (c : K') : (σ : Q).out • (c : L) • y = σ • (c : L) • y := by
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_out_eq_mul K'.fixingSubgroup σ
    rw [hτ, mul_smul, h τ, hK' τ.2, show τ.1 c = c from τ.2 c]
  have trace (c : K') : ∑ q : Q, q.out • (c : L) • y ∈ MulAction.fixedPoints Gal(L/K) V := fun τ => by
    refine Finset.smul_sum.trans (Fintype.sum_equiv (MulAction.toPerm τ) _ _ fun q => ?_)
    rw [← mul_smul, ← out]
    exact congrArg (·.out • (c : L) • y) (MulAction.Quotient.mk_smul_out _ τ q)
  let χ (q : Q) : K' →* L := q.out.toAlgHom.comp K'.val
  have hχ : Function.Injective χ := fun q q' e => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 fun c => q.out.symm_apply_eq.2 (DFunLike.congr_fun e c).symm
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun f hf => ?_
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K' L).comp χ hχ)
    (fun q => f (q.out • y)) (funext fun c => by
      simpa [h, χ, mul_comm] using
        (Submodule.mem_dualAnnihilator f).1 hf _ (Submodule.subset_span (trace c))) (1 : Gal(L/K))
  simpa [this] using congrArg f (out 1 1).symm

theorem Rigidity.eventually_exists_small_conj {P : ProfiniteGrp} {I : Type*} (A B : I → P)
    (N₀ : OpenNormalSubgroup P) : ∀ᶠ N : OpenNormalSubgroup P in atBot, ∀ a b : P,
      (∀ i, (a * A i * a⁻¹)⁻¹ * (b * B i * b⁻¹) ∈ N) →
        ∃ δ ∈ N₀, ∀ i, a * A i * a⁻¹ * δ = δ * (b * B i * b⁻¹) := by
  have : Nonempty (OpenNormalSubgroup P) := ⟨N₀⟩
  let Z (N : OpenNormalSubgroup P) : Set (P × P) :=
    {z | ∀ i, (z.1 * A i * z.1⁻¹)⁻¹ * (z.2 * B i * z.2⁻¹) ∈ N}
  have mono : Monotone Z := fun _ _ h _ hz i => h (hz i)
  suffices ∃ N, Z N ⊆ {z | ∃ δ ∈ N₀, ∀ i, z.1 * A i * z.1⁻¹ * δ = δ * (z.2 * B i * z.2⁻¹)} from
    eventually_atBot.2 (this.imp fun _ h _ hN a b hab => h (a := (a, b)) (mono hN hab))
  refine exists_subset_nhds_of_compactSpace mono.directed_ge (fun N => ?_) ?_
  · simp only [Z, Set.ofPred_forall]
    exact isClosed_iInter fun i => N.isClosed.preimage (by fun_prop)
  simp only [mem_nhdsSet_iff_forall, Set.mem_iInter]
  intro ⟨a, b⟩ h
  have h (i) : a * A i * a⁻¹ = b * B i * b⁻¹ :=
    eq_of_forall_mk_eq fun N => QuotientGroup.eq.2 (h N i)
  have small : Tendsto (fun z : P × P => z.1 * a⁻¹ * b * z.2⁻¹) (𝓝 (a, b)) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [small N₀.mem_nhds_one] with z hz
  exact ⟨_, hz, fun i => by simpa [mul_assoc] using congrArg (z.1 * a⁻¹ * · * b * z.2⁻¹) (h i)⟩

variable [RiemannExistence] {p g : ℕ} {P : ProfiniteGrp.{0}}

namespace MarkedCurve

omit [RiemannExistence] in
theorem exists_stabilizer_le (X : MarkedCurve g P) (N : OpenSubgroup P) :
    ∃ y : X.E, ∀ γ : P, γ • y = y → γ ∈ N := by
  let b := Field.powerBasisOfFiniteOfSeparable X.F (X.cover N.toSubgroup)
  refine ⟨b.gen, fun γ h => X.mem_of_smul_eq N fun y hy => ?_⟩
  exact DFunLike.congr_fun (b.algHom_ext (g := IntermediateField.val _)
    (f := (MulSemiringAction.toAlgHom X.F X.E γ).comp (IntermediateField.val _)) h) ⟨y, hy⟩

theorem exists_lift_fixing (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) (s : Finset X.E) :
    ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) →
      ∃ (e : X.F ≃+* X.F) (ε : X.E ≃+* X.E), (∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c)) ∧
        (∀ y, ε (algebraMap X.F _ y) = algebraMap X.F _ (e y)) ∧ ∀ y ∈ s, ε y = y := by
  classical
  obtain ⟨L, _, hL⟩ : ∃ L : IntermediateField X.F X.E, FiniteDimensional X.F L ∧ ∀ y ∈ s, y ∈ L :=
    let ⟨N, h⟩ := X.exists_subset_cover s; ⟨X.cover N.toSubgroup, inferInstance, h⟩
  have := ((isFunctionField_iff Qbar X.F).1 inferInstance).1
  have := Algebra.EssFiniteType.comp Qbar X.F L
  obtain ⟨s₀, hs₀⟩ := IntermediateField.fg_top Qbar X.F
  obtain ⟨t, ht⟩ := exists_semilinear_fixing s₀
  obtain ⟨t', ht'⟩ := exists_semilinear_fixing (F := L) (s₀.image (algebraMap X.F L) ∪ s.subtype _)
  refine ⟨t ∪ t', fun σ hσ => ?_⟩
  rw [Finset.forall_mem_union] at hσ
  obtain ⟨e, hc, he⟩ := ht σ hσ.1
  obtain ⟨e', hc', he'⟩ := ht' σ hσ.2
  rw [Finset.forall_mem_union, Finset.forall_mem_image] at he'
  have comm (y : X.F) : e' (algebraMap X.F L y) = algebraMap X.F L (e y) := by
    refine RingHom.eqOn_field_closure (f := e'.toRingHom.comp (algebraMap X.F L))
      (g := (algebraMap X.F L).comp e.toRingHom) ?_ (hs₀.ge (IntermediateField.mem_top (x := y)))
    rintro y (⟨c, rfl⟩ | hy)
    · simp [hc, hc', ← IsScalarTower.algebraMap_apply]
    · simp [he y hy, he'.1 hy]
  obtain ⟨-, -, -, ε, hε, -⟩ := X.exists_induces hP X e
  let j : L →ₐ[X.F] X.E := ⟨ε.symm.toRingHom.comp ((algebraMap L X.E).comp e'.toRingHom),
    fun y => ε.symm_apply_eq.2 ((congrArg Subtype.val (comm y)).trans (hε y).symm)⟩
  refine ⟨e, (RingEquiv.ofBijective _ ((j.liftNormal X.E).normal_bijective ..)).trans ε, hc,
    fun y => by simpa using hε y, fun y hy => ?_⟩
  exact (ε.eq_symm_apply.1 (j.liftNormal_commutes X.E ⟨y, hL y hy⟩)).trans
    (congrArg Subtype.val (he'.2 _ (Finset.mem_subtype.2 hy)))

theorem exists_equivariant_fixing (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P)
    (N : OpenNormalSubgroup P) (s : Finset X.E) :
    ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) →
      ∃ (e : X.F ≃+* X.F) (α : P ≃ₜ* P) (ε : X.E ≃+* X.E), X.Induces X e α σ ∧
        (∀ y, ε (algebraMap X.F _ y) = algebraMap X.F _ (e y)) ∧
        (∀ (γ : P) y, ε (γ • y) = α γ • ε y) ∧ (∀ y ∈ s, ε y = y) ∧ ∀ γ, γ⁻¹ * α γ ∈ N := by
  classical
  obtain ⟨y, hy⟩ := X.exists_stabilizer_le N.toOpenSubgroup
  refine (X.exists_lift_fixing hP (s ∪ (X.finite_orbit y).toFinset)).imp fun t ht σ hσ => ?_
  obtain ⟨e, ε, hc, hε, hs⟩ := ht σ hσ
  obtain ⟨α, hα⟩ := exists_equivariant ε hε
  refine ⟨e, α, ε, ⟨hc, ε, hε, hα⟩, hε, hα, (Finset.forall_mem_union.1 hs).1, fun γ => hy _ ?_⟩
  rw [mul_smul, inv_smul_eq_iff, ← hs (γ • y) (by simp), hα, hs y (by simp)]

theorem exists_induces_fixing (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P)
    (N : OpenNormalSubgroup P) (s : Finset X.F) :
    ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) →
      ∃ e α, X.Induces X e α σ ∧ (∀ y ∈ s, e y = y) ∧ ∀ γ, γ⁻¹ * α γ ∈ N := by
  classical
  refine (X.exists_equivariant_fixing hP N (s.image (algebraMap X.F X.E))).imp fun t ht σ hσ => ?_
  obtain ⟨e, α, ε, h, hε, -, hs, hN⟩ := ht σ hσ
  exact ⟨e, α, h, by simpa [hε] using hs, hN⟩

theorem exists_outer_representatives (hP : IsProSurfaceGroup p g P) (X : MarkedCurve g P) :
    ∃ A : (X.F ≃ₐ[Qbar] X.F) → P ≃ₜ* P, ∀ {e e' α β σ}, X.Induces X e α σ → X.Induces X e' β σ →
      ∃ a δ, ∀ γ, β (α.symm γ) = δ * A a γ * δ⁻¹ := by
  choose A _ hA using X.exists_induces hP X
  refine ⟨fun a => A a.toRingEquiv, fun h h' => ?_⟩
  have h := h.symm.trans h'
  rw [RingEquiv.symm_trans_self] at h
  exact ⟨.ofRingEquiv h.1, ((hA _).induces_iff.1 h).2⟩

theorem Equivalent.exists_lifts (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) {X Y : MarkedCurve g P}
    (h : X.Equivalent Y) (s : Finset X.E) (s' : Finset Y.E) :
    ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) →
      ∃ (α : P ≃ₜ* P) (ε : X.E ≃+* X.E) (ε' : Y.E ≃+* Y.E),
        ((∀ c, ε (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c)) ∧
          (∀ (γ : P) y, ε (γ • y) = α γ • ε y) ∧ ∀ y ∈ s, ε y = y) ∧
        (∀ c, ε' (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c)) ∧
          (∀ (γ : P) y, ε' (γ • y) = α γ • ε' y) ∧ ∀ y ∈ s', ε' y = y := by
  classical
  obtain ⟨A, hA⟩ := X.exists_outer_representatives hP
  obtain ⟨B, hB⟩ := Y.exists_outer_representatives hP
  obtain ⟨N₀, hN₀⟩ := Y.exists_subset_cover s'
  have : Nonempty (OpenNormalSubgroup P) := ⟨N₀⟩
  have := Curve.finite_algEquiv hg
  obtain ⟨N, hN⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
    eventually_exists_small_conj (A a) (B b) N₀).exists
  obtain ⟨t₀, ht₀⟩ := h
  obtain ⟨t, ht⟩ := X.exists_equivariant_fixing hP N s
  obtain ⟨t', ht'⟩ := Y.exists_equivariant_fixing hP N s'
  refine ⟨t₀ ∪ (t ∪ t'), fun σ hσ => ?_⟩
  simp only [Finset.forall_mem_union] at hσ
  obtain ⟨β, _, _, hX, hY⟩ := ht₀ σ hσ.1
  obtain ⟨e, α, ε, he, hε, hα, hs, small⟩ := ht σ hσ.2.1
  obtain ⟨e', α', ε', he', hε', hα', hs', small'⟩ := ht' σ hσ.2.2
  obtain ⟨δ, hδ, conj⟩ : ∃ δ ∈ N₀, ∀ γ, α γ * δ = δ * α' γ := by
    obtain ⟨a, δ, ha⟩ := hA hX he
    obtain ⟨b, δ', hb⟩ := hB hY he'
    specialize hN a b δ δ'
    simp only [← ha, ← hb] at hN
    obtain ⟨δ, hδ, h⟩ := hN fun γ => by
      simpa [mul_assoc] using mul_mem (inv_mem (small (β.symm γ))) (small' (β.symm γ))
    exact ⟨δ, hδ, β.symm.surjective.forall.2 h⟩
  refine ⟨α, ε, ε'.trans (MulSemiringAction.toRingEquiv P Y.E δ), ⟨fun c => ?_, hα, hs⟩, fun c => ?_,
    by simp [hα', smul_smul, conj], fun y hy => by simpa [hs' y hy] using mem_cover.1 (hN₀ y hy) δ hδ⟩
  · simp only [IsScalarTower.algebraMap_apply Qbar X.F X.E, hε, he.1]
  · simp [IsScalarTower.algebraMap_apply Qbar Y.F Y.E, hε', he'.1]

end MarkedCurve

variable [Fact p.Prime]

theorem OuterAction.eventually_apply_eq (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) {K : Type} [Field K]
    [Algebra K Qbar] [Algebra.IsIntegral K Qbar] (Φ : OuterAction P K) {X : MarkedCurve g P}
    {e : Gal(Qbar/K) → X.F ≃+* X.F} (he : ∀ σ, X.Induces X (e σ) (Φ.toFun σ) σ.toRingEquiv) (y : X.F) :
    ∀ᶠ σ in 𝓝 1, e σ y = y := by
  obtain ⟨N, hN⟩ := MarkedCurve.exists_rigid_level hg hP
  obtain ⟨t, ht⟩ := X.exists_induces_fixing hP N {y}
  have fix (c : Qbar) : ∀ᶠ σ : Gal(Qbar/K) in 𝓝 1, σ c = c :=
    (stabilizer_isOpen_of_isIntegral c).mem_nhds (one_mem _)
  filter_upwards [Φ.continuous N, t.eventually_all.2 fun c _ => fix c] with σ ⟨δ, hδ⟩ hσ
  obtain ⟨e', α, he', hy, hα⟩ := ht σ.toRingEquiv hσ
  let κ : P ≃ₜ* P := ⟨MulAut.conj δ⁻¹, IsTopologicalGroup.continuous_conj _,
    (continuous_const_mul _).mul continuous_const⟩
  have h := he'.symm.trans (((he σ).induces_iff (β := (Φ.toFun σ).trans κ)).2 ⟨rfl, δ⁻¹, fun _ => rfl⟩)
  rw [RingEquiv.symm_trans_self] at h
  have h := hN X _ _ h <| α.surjective.forall.2 fun γ => by
    have : δ⁻¹ * _ * δ ∈ N := N.isNormal'.conj_mem' _ (hδ γ) δ
    simpa [κ, mul_assoc] using mul_mem (inv_mem (hα γ)) this
  simpa using (DFunLike.congr_fun h (e' y)).trans (hy y (by simp))

theorem OuterAction.isCurve_iff (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) {K : Type} [Field K]
    [NumberField K] [Algebra K Qbar] (Φ : OuterAction P K) :
    Φ.IsCurve g ↔ ∃ X : MarkedCurve g P, ∀ σ, ∃ e, X.Induces X e (Φ.toFun σ) σ.toRingEquiv := by
  refine exists_congr fun X => ⟨fun ⟨_, _, _, h⟩ σ => (h σ).imp fun _ => And.right, fun h => ?_⟩
  choose e he using h
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  have : IsGalois K Qbar := .tower_top_of_isGalois ℚ K Qbar
  let : MulSemiringAction Gal(Qbar/K) X.F := .compHom X.F <| MonoidHom.mk' (G := RingAut X.F) e fun σ τ =>
    (he (σ * τ)).unique hg hP (((he τ).trans (he σ)).induces_iff.2 ⟨rfl, Φ.mul σ τ⟩)
  have hc (σ : Gal(Qbar/K)) (c : Qbar) : σ • algebraMap Qbar X.F c = algebraMap Qbar X.F (σ c) :=
    (he σ).1 c
  refine ⟨FixedPoints.subfield Gal(Qbar/K) X.F, fun c => ?_, eq_top_iff.2 fun y _ => ?_,
    fun σ => ⟨e σ, fun y hy => hy σ, he σ⟩⟩
  · rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact forall_congr' fun σ => by rw [hc, (algebraMap Qbar X.F).injective.eq_iff]
  · exact IntermediateField.algebra_adjoin_le_adjoin _ _ <| Algebra.span_le_adjoin _ _ <|
      mem_span_fixedPoints (K := K) (fun σ c y => by simp only [Algebra.smul_def, smul_mul', hc])
        (Φ.eventually_apply_eq hg hP he y)

end MainClauses.AnabelianReciprocity.Forms
