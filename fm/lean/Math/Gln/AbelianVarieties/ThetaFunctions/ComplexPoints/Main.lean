import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.Compact
import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.EtaleChart
import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.LiftPoint

namespace Five.ComplexPointConvergence

open CategoryTheory AlgebraicGeometry MonObj ValuativeLift Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem exists_etale (A : AbVar F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : sO F S ⟶ A.X)
    (_ : IsOpenImmersion (lf θ)) (o : S →ₐ[F] ℂ), 1 = tr o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := exists_chart_at (1 : sO F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : lf θ ≫ A.X.hom = sp (algebraMap F R) := Over.w θ
  have h1 : Smooth (sp (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, tr (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (sp (algebraMap R (Localization.Away f)) ≫ lf θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← tr_comp]
  congr 2
  ext a
  simp

theorem main (A : AbVar F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (sO F ℂ ⟶ A.X) (Fin g → ℂ)),
    IsChart e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : sO F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (sO F ℂ ⟶ A.X) → (sO F ℂ ⟶ A.X), (∀ P, sp (starRingEnd ℂ) ≫ lf P = lf (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := exists_etale A
  obtain ⟨t, e₀, a1, a2, a3, a4⟩ := chart0 (n := n) o
  have b0 : e₀ o = 0 := funext fun l => by simp [a2]
  have b1 : e₀.symm 0 = o := by rw [← b0, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (sO F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (tr w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = tr (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (open_emb θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (open_emb θ), fun _ => rfl⟩
  have an : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : sO F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      tr (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (tr (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := loc θ h (congrArg lf (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZ (g (t l))).div ((hZ f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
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
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : sO F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨sp o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (lf θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (lf θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := exists_basic (h2.preimage (lf θ).continuous) h3
      refine h4 (a4 hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(cont_tr θ).continuousAt.preimage_mem_nhds (ho ▸ pow_nhds hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra h6
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit h6))
        ⟨lf Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => lf P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := lift_point φ.left (lf P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [e3, Category.assoc]
    exact (an _ _ a3 (by rw [b1, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : sO F ℂ ⟶ A.X, lf P ≫ A.X.hom = sp (algebraMap F ℂ) := fun P => Over.w P
    have h1 : sp ((starRingEnd ℂ).comp (algebraMap F ℂ)) = sp (algebraMap F ℂ) := by
      rw [sp_comp, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (specMap_inj₄ h1)⟩
    have h2 : ∀ P, c P = tr s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (open_emb θ).injective (by
      simp only [tr_comp, Category.assoc, ← ho, comp_one])
    constructor
    · refine cont_of fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← tr_comp]
      exact (cont_tr h).comp (emb.continuous_iff.2 (continuous_pi fun a => (cont_ev a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [b0 ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [e3, h2, ← Category.assoc, ← tr_comp, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end Five.ComplexPointConvergence
