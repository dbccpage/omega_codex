import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.TraceKilled
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PolynomialFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation IsInducedOperator)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem j1_fix (hO : IsOpen (O : Set X.Q)) {R : Type} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] (χ : O →* R) (c : Continuous χ) {y y' : O}
    (h : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = l y') : χ y = χ y' := by
  classical
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := X.Q, g := X.g, a := X.a, b := X.b, odd := X.odd, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out X.pro, sf := X.sf }
  obtain ⟨n, x, -, z, -, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).1 hO
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  choose f cf hf _ using fun i => AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p (F := O) (fun N hN _ => SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y O hO ⟨N, hN⟩) (z i)
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, l i (z k) = .ofAdd (if i = k then 1 else 0) := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  have e : ⇑χ = ⇑(∏ i, χ.comp ((f i).comp (l i))) := c.ext_on (PadicSimpsonCocycles.dense_closure_of_isProPSurfaceGroup z (SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y O hO) s)
    (Continuous.congr (continuous_finsetProd _ fun i _ => c.comp ((cf i).comp (cl i))) fun y => (MonoidHom.finsetProd_apply (fun i => χ.comp ((f i).comp (l i))) _ y).symm) (MonoidHom.eqOn_closure (by
      rintro _ ⟨k, rfl⟩
      rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [hl, n]) (by simp)]
      simp [hl, hf]))
  rw [e, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun t => χ (f i t)) (h _ (cl i))
theorem j1_lc {w ν} {T : X.F → X.F} (nt : IsNaturalTensorDerivation X.χ w ν) (op : IsInducedOperator ν T) (hO : IsOpen (O : Set X.Q)) {l g : X.F} (hl : IsZeroExtendedHom O l) (hg : IsLocallyConstant g) : T (g * l) = g * T l := by
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup X.Q, ∀ x ∈ N, x ∈ O ∧ ∀ y, g (x * y) = g y := by
    have : ∀ᶠ x in 𝓝 (1 : X.Q), ∀ y ∈ Set.univ, g (x * y) = g y := isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (((hg.comp_continuous continuous_mul).eventually_eq (1, y)).and ((hg.comp_continuous continuous_snd).eventually_eq (1, y))).mono fun t a => a.1.trans ((congrArg g (one_mul y)).trans a.2.symm)
    obtain ⟨S, a, b, c⟩ := mem_nhds_iff.1 (this.and (hO.mem_nhds O.one_mem))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
    exact ⟨N, fun x m => ⟨(a (hN m)).2, fun y => (a (hN m)).1 y trivial⟩⟩
  have a : SurfaceGroupOuterActions.IsKilledByAugmentationPower N.toSubgroup 2 l := ⟨hl.1, fun s e m => (OpenSubgroupCriterionFirstCase.polynomial_two_of_hom hl).2 s e fun x k => (hN x (m x k)).1⟩
  have k : ∀ l, SurfaceGroupOuterActions.IsKilledByAugmentationPower N.toSubgroup 2 l → SurfaceGroupOuterActions.IsKilledByAugmentationPower N.toSubgroup 2 (g * l) := fun l a => ⟨hg.continuous.mul a.1, fun s e m => by
    have := a.2 s e m
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
    funext z
    have t : l (y * (x * z)) - l (x * z) - (l (y * z) - l z) = 0 := congrFun this z
    change g _ * l (y * (x * z)) - g _ * l (x * z) - (g _ * l (y * z) - g _ * l z) = 0
    simp only [(hN x (m x (by simp))).2, (hN y (m y (by simp))).2]
    linear_combination g z * t⟩
  have b := k 1 ⟨continuous_const, fun s e _ => by
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
    funext z
    exact sub_self _⟩
  rw [mul_one] at b
  obtain ⟨T', o, h, -⟩ := SurfaceGroupOuterActions.inducedOperatorExists_holds p X w ν nt
  obtain ⟨_, ρ, φ, t, -, e, -⟩ := ((SurfaceGroupOuterActions.openImage_an_holds p X).2 _ 2 N.isOpen).2.2
  have q : ∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower N.toSubgroup 2 f → T f = T' f := fun f m => by
    obtain ⟨c, rfl⟩ := e f m
    rw [o _ _ _ t, op _ _ _ t]
  obtain ⟨-, h1, h2⟩ := h _ 2 g l N.isOpen b a
  rw [q _ (k l a), q l a, h1, h2 hg, zero_mul, zero_add]
theorem continuous_and_cocycle_of_mem_twistedCocycles {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {c} (h : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul r _ _ a => exact ⟨continuous_const.mul a.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩
theorem exists_tensorPower_div_det {Γ R : Type} [Group Γ] [CommRing R] [Algebra ℚ_[p] R] (σ : Γ →* (R ≃ₐ[ℚ_[p]] R)) {r : ℕ} (C : Γ → Matrix (Fin r) (Fin r) R) (c1 : C 1 = 1) (cm : ∀ e f, C (e * f) = C e * (C f).map (σ e))
    (D : Γ → Matrix (Fin r → Fin r) (Fin r → Fin r) R) (hD : ∀ e a b, D e a b = σ e (C e⁻¹).det * ∏ i, C e (a i) (b i)) : (∀ e f, D (e * f) = D e * (D f).map (σ e)) ∧
    ∀ e, (∀ s : R, C e = s • 1 → D e = 1) ∧ IsUnit (C e).det ∧ (D e).trace * (C e).det = (C e).trace ^ r := by
  have dm (e f) : (C (e * f)).det = (C e).det * σ e (C f).det := by rw [cm, det_mul, AlgEquiv.map_det]; rfl
  have d1 (e) : σ e (C e⁻¹).det * (C e).det = 1 := by rw [mul_comm, ← dm, mul_inv_cancel, c1, det_one]
  refine ⟨fun e f => ?_, fun e => ⟨fun s h => ?_, .of_mul_eq_one_right _ (d1 e), ?_⟩⟩
  · ext a b
    rw [hD, _root_.mul_inv_rev, dm, cm]
    simp only [mul_apply, map_apply, hD, map_mul, map_prod, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib, AlgEquiv.mul_apply, map_inv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show σ f ((σ f)⁻¹ (C e⁻¹).det) = _ from (σ f).apply_symm_apply _]; ring
  · have := d1 e
    ext a b
    rw [h, det_smul, det_one, mul_one] at this
    simp only [hD, h, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc, this, one_mul, one_apply, Finset.prod_ite_zero, funext_iff]
    simp
  · simp only [trace, diag, hD, ← Finset.mul_sum]
    rw [mul_right_comm, d1, one_mul, Finset.sum_pow', Fintype.piFinset_univ]
end ProPGrothendieck.IR
