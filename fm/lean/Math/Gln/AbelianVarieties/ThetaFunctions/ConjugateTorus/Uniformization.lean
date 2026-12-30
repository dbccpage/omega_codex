import Gln.AbelianVarieties.ThetaFunctions.Algebraization.GroupSubtraction
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Morphisms
import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.Part01
import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.Part02
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Law
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.Defs
import Gln.AbelianVarieties.ThetaFunctions.ConjugateTorus.UniformizationLemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.TorsionCount

namespace ConjugateThetaModels.J

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Fld}
  {e : Qb →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open CategoryTheory AlgebraicGeometry Limits ThetaGeometricPoints MonoidalCategory CartesianMonoidalCategory MonObj in
theorem exists_abelianVariety_points_addEquiv {F k G J : Type} [Field F] [Field k] [IsAlgClosed k] [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : PS x) (ρ : Five.Fix (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : Sub (RingHom.id k) x) :
    ∃ (A : AbVar F) (c : Coord A.X J) (Θ : ThetaGeometricPoints.AdditiveValuedPoints A i ≃+ G), ∀ P, c.IsCoordinateVector P.mor (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → Five.Fix (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have sm : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have iv : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := sm (f g.symm) a
    obtain ⟨v, -, hv⟩ := sm (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← hv]
    exact (g.apply_symm_apply _).symm.trans this
  have sv : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := sm (f g) (ρ (f g.symm) a)
      rwa [iv] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ := exists_point_iff_homogeneous_eval_eq_zero (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := isIntegral_and_locallyOfFiniteType_tensor X X
  obtain ⟨_, _⟩ := isIntegral_and_locallyOfFiniteType_tensor (X ⊗ X) X
  have mn : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      Many ((·.left) '' (Set.univ : Set (spec i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact many _ T
  have law' := laws_algebraMap_of_galois_stable (k := F) law fun g a => ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact sv g a.1
    · exact sv g a.2, by
    simpa only [← map_sub] using (sv g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := exists_hom c (mn (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_sections_sub h₁ ![fst X X, snd X X] law' P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := sm (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ := Coord.IsCoordinateVector.descend c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := exists_grpObj_lift_mul_eq_add θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => hom_ext (mn X) fun P _ => e P) fun f g e => hom_ext (mn _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem exists_abVar_uniformization_ker_eq {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : EmbeddedTorusOver (RingHom.id ℂ) Λ X) :
    ∃ (A : AbVar ℂ) (c : Coord A.X J) (u : E →+ ThetaGeometricPoints.AdditiveValuedPoints A (RingHom.id ℂ)), Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.IsCoordinateVector (u z).mor (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ := exists_abelianVariety_points_addEquiv (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.closed hy fun p d hp k => H p fun a c =>
        (bvar_smul hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, k1⟩, b, d, k2⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.irr ⟨_, c, k1⟩ ⟨_, d, k2⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, p3⟩ := h.laws (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := p3 fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.smul.2 ⟨Units.mk0 d d0, e⟩

theorem lat_of_period_lattice (h : InSiegelHalfSpace₂ Ω) (k : ∀ a, per Ω a ∈ Λ ↔ a ∈ StandardLattice₂ g) : Lat Λ := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := ThetaPolarisationLaw.mem_standardLattice_iff_eq_lat.1 ((k a).1 hz)
    have e' : ‖lat l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (ThetaPolarisationLaw.mem_standardLattice_iff_eq_lat.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [lat, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [lat, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_cg (h : InSiegelHalfSpace₂ Ω) (σ : RingAut ℂ) : ∃ Λ G, IsConjugateTorusGraph Ω σ Λ (StandardLattice₂ g) G := by
  obtain ⟨Λ, k, tk⟩ := exists_period_lattice_hvec_four h
  obtain ⟨A, c, u₀, u1, rfl, u3⟩ := exists_abVar_uniformization_ker_eq tk
  obtain ⟨P, hP⟩ := h.exists_equiv
  obtain ⟨n, ⟨C⟩⟩ := ThetaGeometricPoints.ExponentialDifferentials.exists_et A
  obtain ⟨u, hu, k1, k2, k3⟩ := ThetaGeometricPoints.ExponentialDifferentials.differentiableAt_ev_uniformization C (σ : ℂ →+* ℂ)
  let m := ThetaGeometricPoints.AdditiveValuedPoints.map A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := ThetaGeometricPoints.ptMap_injective A _ rfl
  have m2 : Function.Surjective m := fun Q =>
    ⟨ThetaGeometricPoints.AdditiveValuedPoints.map A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q, ThetaGeometricPoints.AdditiveValuedPoints.ext (by
      change ThetaGeometricPoints.specMap _ ≫ ThetaGeometricPoints.specMap _ ≫ Q.mor = Q.mor
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (ThetaGeometricPoints.TorsionCount₂.count_quot hu k1 k2 two_ne_zero).2
    have b := (ThetaGeometricPoints.TorsionCount₂.count_quot (u := m.comp u₀) (m2.comp u1) (km ▸ (lat_of_period_lattice h k).1)
      (km ▸ (lat_of_period_lattice h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : V (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨k1, k2⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((m2.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.exists_at (u x).mor
  refine ⟨fun z b => ThetaGeometricPoints.ev (u z).mor (c.U j) (c.t j b), ?_⟩
  filter_upwards [(k3 x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (k3 z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).mor = ThetaGeometricPoints.specMap (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).mor := congrArg ThetaGeometricPoints.AdditiveValuedPoints.mor e
  have := (e' ▸ (u3 (P a)).map c (σ : ℂ →+* ℂ)).chart c j
  rw [h.vec_eq, ← hP]
  generalize ex _ = t
  refine ⟨σ t * σ (hvec 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end ConjugateThetaModels.J
