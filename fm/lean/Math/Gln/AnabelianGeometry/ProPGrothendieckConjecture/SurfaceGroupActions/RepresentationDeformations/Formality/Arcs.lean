import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.RelationToEveryOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.ArcCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open PowerSeries Matrix
theorem finite_adjoin_nilpotent_mul {K C ι : Type} [Field K] [Ring C] [Algebra K C] [Finite ι] {t : C} (c : ∀ s, Commute t s) {D : ℕ} (h : t ^ D = 0) (y : ι → C) :
    Module.Finite K (Algebra.adjoin K (Set.range fun i => t * y i)) := by
  let P := Submodule.span K (Set.range fun i => t * y i)
  have a : ∀ j, ∀ a ∈ P ^ j, ∃ s, a = t ^ j * s := fun j a m => by
    induction m using Submodule.pow_induction_on_left' with
    | algebraMap r => simp
    | add u v i _ _ a b => obtain ⟨s, rfl⟩ := a; obtain ⟨r, rfl⟩ := b; exact ⟨_, (mul_add _ _ _).symm⟩
    | mem_mul m o i u _ a =>
      obtain ⟨s, rfl⟩ := a
      obtain ⟨r, rfl⟩ := (Submodule.span_le (p := LinearMap.range (LinearMap.mulLeft K t))).2 (by rintro _ ⟨i, rfl⟩; exact ⟨y i, rfl⟩) o
      exact ⟨r * s, by rw [LinearMap.mulLeft_apply, pow_succ', mul_assoc, mul_assoc, ((c _).pow_left i).left_comm]⟩
  have : Module.Finite K (⨆ j : Fin D, P ^ j.1 : Submodule K C) := .iff_fg.2 (Submodule.fg_iSup _ fun j => (Submodule.fg_span (Set.finite_range _)).pow _)
  refine Submodule.finiteDimensional_of_le (S₁ := (Algebra.adjoin K _).toSubmodule) (S₂ := ⨆ j : Fin D, P ^ j.1) ?_
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro u m
  obtain ⟨j, e⟩ : ∃ j, u ∈ P ^ j := by
    induction m using Submonoid.closure_induction with
    | mem x m => exact ⟨1, by rw [pow_one]; exact Submodule.subset_span m⟩
    | one => exact ⟨0, Submodule.one_le.1 (pow_zero P).ge⟩
    | mul x y _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨i + j, pow_add P i j ▸ Submodule.mul_mem_mul a b⟩
  by_cases l : j < D
  · exact Submodule.mem_iSup_of_mem ⟨j, l⟩ e
  · obtain ⟨s, rfl⟩ := a j u e
    rw [pow_eq_zero_of_le (not_lt.1 l) h, zero_mul]
    exact zero_mem _
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
theorem map_mu_ringHom {A B : Type} [Ring A] [Ring B] (f : A →+* B) {g : ℕ} (Y Z : Fin g ⊕ Fin g → A) : f (mu Y Z) = mu (f ∘ Y) (f ∘ Z) := by simp [mu]
theorem mu_iota_mem_hd_two : mu (FreeAlgebra.ι ℚ_[p]) (FreeAlgebra.ι ℚ_[p]) ∈ HomogeneousFreeAlgebraPart X 2 := by
  have : ∀ i j : X.I, FreeAlgebra.ι ℚ_[p] i * FreeAlgebra.ι ℚ_[p] j ∈ HomogeneousFreeAlgebraPart X 2 := fun i j => by
    rw [HomogeneousFreeAlgebraPart, sq]; exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  exact sum_mem fun _ _ => sub_mem (this _ _) (this _ _)
theorem exists_finite_algebra_detecting_relationIdeal (c : ℕ) : ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ_[p] A) (_ : Module.Finite ℚ_[p] A) (x : X.I → A) (ε : A) (D : ℕ), (∀ s, Commute ε s) ∧ ε ^ D = 0 ∧
    mu x x = 0 ∧ (∀ a b : A, a * b - b * a ∈ muSymmetrisedRange ℚ_[p] x) ∧ ∀ t ∈ HomogeneousFreeAlgebraPart X c, ε ^ c * FreeAlgebra.lift ℚ_[p] x t = 0 → t ∈ SurfaceRelationIdeal X := by
  let B := (SurfaceRelationIdeal X).ringCon.Quotient
  let J : TwoSidedIdeal B⟦X⟧ := .mk' ((powerSeriesOrderFiltration B).F (c + c + 1)) (zero_mem _) add_mem neg_mem ((powerSeriesOrderFiltration B).l _) ((powerSeriesOrderFiltration B).r _)
  have jm : ∀ a, J.ringCon.mkₐ ℚ_[p] a = 0 ↔ a ∈ (powerSeriesOrderFiltration B).F (c + c + 1) := fun a => (J.ringCon.eq (a := a) (b := 0)).trans (show a ∈ J ↔ _ from TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a)
  let π : GeneratorFreeAlgebra X →ₐ[ℚ_[p]] J.ringCon.Quotient := (J.ringCon.mkₐ ℚ_[p]).comp (AlgHom.comp ⟨C, fun _ => algebraMap_apply.symm⟩ ((SurfaceRelationIdeal X).ringCon.mkₐ ℚ_[p]))
  let t := J.ringCon.mkₐ ℚ_[p] PowerSeries.X
  have tc : ∀ s, Commute t s := fun s => by
    obtain ⟨s, rfl⟩ := J.ringCon.mkₐ_surjective (α := ℚ_[p]) s
    exact (commute_X s).symm.map _
  have t0 : t ^ (c + c + 1) = 0 := by rw [← map_pow, jm, X_pow_eq]; exact monomial_mem_powerSeriesOrderFiltration _ _
  let y : Option X.I → J.ringCon.Quotient := fun o => o.elim 1 fun k => π (.ι _ k)
  let A := Algebra.adjoin ℚ_[p] (Set.range fun i => t * y i)
  let z : Option X.I → A := fun o => ⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩
  have zc : ∀ s, Commute (z none) s := fun s => Subtype.ext ((tc s.1).mul_left (.one_left _))
  have lf : ∀ j, ∀ u ∈ HomogeneousFreeAlgebraPart X j, (FreeAlgebra.lift ℚ_[p] (z ∘ some) u).1 = t ^ j * π u := fun j u m => by
    rw [← (FreeAlgebra.lift ℚ_[p]).apply_symm_apply π, ← gc_hom tc _ m]
    exact AlgHom.congr_fun (show A.val.comp (FreeAlgebra.lift ℚ_[p] (z ∘ some)) = _ from FreeAlgebra.hom_ext (funext fun k => by simp [z, y])) u
  refine ⟨A, inferInstance, inferInstance, finite_adjoin_nilpotent_mul tc t0 y, z ∘ some, z none, c + c + 1, zc, Subtype.ext (by simp [z, y, t0]), ?_, fun ⟨a, m⟩ => ?_, fun u m e => ?_⟩
  · have := lf 2 _ (mu_iota_mem_hd_two X)
    rw [show π _ = 0 by
      simp only [π, AlgHom.comp_apply]
      rw [show (SurfaceRelationIdeal X).ringCon.mkₐ ℚ_[p] _ = 0 from (SurfaceRelationIdeal X).ringCon.eq.2 (TwoSidedIdeal.subset_span rfl : _ ∈ SurfaceRelationIdeal X), map_zero, map_zero], mul_zero] at this
    exact Subtype.ext (by simpa [mu] using this)
  · induction m using Algebra.adjoin_induction with
    | mem a m =>
      obtain ⟨_ | k, rfl⟩ := m
      · exact fun b => (sub_eq_zero.2 (zc b).eq).symm ▸ zero_mem _
      · exact commutator_mem_muSymmetrisedRange _ k
    | algebraMap r => exact fun b => (sub_eq_zero.2 (Algebra.commutes r b)).symm ▸ zero_mem _
    | add u v a b i j => exact fun w => show ((⟨u, a⟩ : A) + ⟨v, b⟩) * w - w * (⟨u, a⟩ + ⟨v, b⟩) ∈ _ by convert add_mem (i w) (j w) using 1; noncomm_ring
    | mul u v a b i j => exact fun w => show ((⟨u, a⟩ : A) * ⟨v, b⟩) * w - w * (⟨u, a⟩ * ⟨v, b⟩) ∈ _ by convert add_mem (i (⟨v, b⟩ * w)) (j (w * ⟨u, a⟩)) using 1; noncomm_ring
  · replace e := congrArg Subtype.val e
    rw [Subalgebra.coe_mul, lf c u m, Subalgebra.coe_pow, show (z none).1 = t from mul_one t, ← mul_assoc, ← pow_add, ← map_pow] at e
    have := (jm _).1 ((map_mul _ _ _).trans e) (c + c) (by omega)
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
    exact (SurfaceRelationIdeal X).ringCon.eq.1 ((coeff_zero_C _).symm.trans this)
def scaledSeriesToMatrix {A C n : Type} [Ring A] [CommRing C] [Fintype n] [DecidableEq n] (Λ : A →+* Matrix n n C) (η : A) (c : ∀ s, Commute η s) : A⟦X⟧ →* Matrix n n C⟦X⟧ where
  toFun f := of fun k l => mk fun j => Λ (η ^ j * coeff j f) k l
  map_one' := by
    ext k l j
    rw [of_apply, coeff_mk, coeff_one, one_apply]
    split_ifs <;> simp [*, coeff_one]
  map_mul' f h := by
    ext k l j
    simp only [of_apply, coeff_mk, mul_apply, map_sum, coeff_mul, Finset.mul_sum, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x m => ?_
    rw [← mul_apply, ← map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 m, pow_add, mul_assoc, mul_assoc, ((c _).pow_left x.2).left_comm]
theorem exists_arc_detecting_surfaceRelationIdeal (rp : FamiliesDerivationsFromGenerators) (X : Fr p) (c : ℕ) : ∃ (d : ℕ) (α : X.Q →* Matrix (Fin d) (Fin d) (PS p Unit)), IsIntegralResiduallyTrivial α ∧ (∀ q k l, (α q - 1) k l 0 = 0) ∧
    ∀ t ∈ HomogeneousFreeAlgebraPart X c, FreeAlgebra.lift ℚ_[p] (fun k => (of fun l m => α (X.z k) l m (.single () 1) : Matrix (Fin d) (Fin d) ℂ_[p])) t = 0 → t ∈ SurfaceRelationIdeal X := by
  obtain ⟨A, _, _, _, x, ε, D, ec, e0, m, w, k⟩ := exists_finite_algebra_detecting_relationIdeal X c
  obtain ⟨u, u1, u2⟩ := exists_units_rel_sub_one_mem_orderFiltration x m w D
  let Λ : A →ₐ[ℚ_[p]] Matrix _ _ ℂ_[p] := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ_[p] A))
  have Λi : Function.Injective Λ := (map_injective (algebraMap ℚ_[p] ℂ_[p]).injective).comp (Algebra.leftMulMatrix_injective _)
  obtain ⟨M, hM⟩ := (Set.finite_range fun a : X.I × Fin D × _ × _ => ‖Λ (ε ^ a.2.1.1 * coeff a.2.1.1 (u a.1).1) a.2.2.1 a.2.2.2‖).bddAbove
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt ℚ_[p] (show 0 < (max M 1)⁻¹ by positivity)
  have r2 : ‖r‖ * max M 1 ≤ 1 := (le_div_iff₀ (by positivity)).1 (one_div (max M 1) ▸ r1.le)
  have r3 : ‖r‖ ≤ 1 := (le_mul_of_one_le_right r0.le (le_max_right _ _)).trans r2
  have rc : ∀ s, Commute (r • ε) s := fun s => (ec s).smul_left r
  let Φ : A⟦X⟧ˣ →* GL _ (PS p Unit) := Units.map (scaledSeriesToMatrix Λ.toRingHom _ rc)
  have Φe : ∀ f k l j, (Φ f).1 k l (.single () j) = r ^ j • Λ (ε ^ j * coeff j f.1) k l := fun f k l j =>
    (coeff_mk j fun j => Λ ((r • ε) ^ j * coeff j f.1) k l).trans (by rw [smul_pow, smul_mul_assoc]; exact congrFun₂ (map_smul Λ _ _) k l)
  have ue : ∀ i, Sum.elim (Φ ∘ u ∘ .inl) (Φ ∘ u ∘ .inr) i = Φ (u i) := by rintro (_ | _) <;> rfl
  have c0 : ∀ i, coeff 0 (u i).1 = 1 ∧ coeff 1 (u i).1 = x i := fun i => by
    simpa only [map_sub, sub_eq_zero, coeff_one, coeff_monomial, zero_ne_one, one_ne_zero, if_true, if_false, sub_zero] using And.intro (u1 i 0 (by omega)) (u1 i 1 (by omega))
  have z0 : ∀ i, matrixConstantCoeff (Φ (u i)).1 = 1 := fun i => Matrix.ext fun k l => (gc_0 k l _).symm.trans ((Φe _ k l 0).trans (by simp only [c0, pow_zero, one_smul, mul_one, map_one]))
  have z1 : ∀ a : Matrix _ _ (PS p Unit), matrixConstantCoeff a = 1 → ∀ k l : Fin (Module.finrank ℚ_[p] A), (a - 1) k l 0 = 0 := fun a e k l =>
    show matrixConstantCoeff (a - 1) k l = 0 by rw [map_sub, e, map_one, sub_self]; rfl
  obtain ⟨α, ⟨f, v⟩, -⟩ := rp.1 p X Unit _ (Φ ∘ u ∘ .inl) (Φ ∘ u ∘ .inr) (by
    rw [← ProSigmaSurfaceGroups.map_surfaceRel, ← map_one Φ]
    refine Units.ext (Matrix.ext fun k l => PowerSeries.ext fun j => (Φe _ k l j).trans (.trans ?_ (Φe _ k l j).symm))
    by_cases l : j < D
    · rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (u2 j (by omega))), Units.val_one]
    · rw [pow_eq_zero_of_le (not_lt.1 l) e0, zero_mul, zero_mul]) fun i k l I => by
    rw [ue, z1 _ (z0 i), Finsupp.unique_single I, Φe, norm_zero]
    refine ⟨?_, one_pos⟩
    rcases I default with _ | j
    · simp only [c0, pow_zero, one_smul, mul_one, map_one, one_apply]
      split_ifs <;> simp
    by_cases h : j + 1 < D
    · rw [norm_smul, norm_pow, pow_succ ‖r‖, mul_assoc]
      exact mul_le_one₀ (pow_le_one₀ r0.le r3) (by positivity) ((mul_le_mul_of_nonneg_left ((hM ⟨(i, ⟨_, h⟩, k, l), rfl⟩).trans (le_max_left _ _)) r0.le).trans r2)
    · simp [pow_eq_zero_of_le (not_lt.1 h) e0]
  refine ⟨_, α, f, fun q => z1 _ (mem_of_isClosed_of_generators_mem₄ ((matrixConstantCoeff (p := p)).toRingHom.toMonoidHom.comp α).ker ?_ (fun i => show matrixConstantCoeff (α _) = 1 by rw [v, ue, z0]) q), fun t h e => k t h (Λi ?_)⟩
  · exact isClosed_eq (f := fun q => matrixConstantCoeff (α q)) (continuous_matrix fun k l => (f k l 0).1) continuous_const
  rw [show FreeAlgebra.lift ℚ_[p] _ = Λ.comp (FreeAlgebra.lift ℚ_[p] fun k => r • ε * x k) from FreeAlgebra.hom_ext (funext fun i => Matrix.ext fun k l => by
    simp [v, ue, Φe, c0]), AlgHom.comp_apply, gc_hom rc _ h, smul_pow, smul_mul_assoc, map_smul] at e
  rw [map_zero]
  exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero _ (norm_pos_iff.1 r0))
end ProPGrothendieck.SurfaceGroupOuterActions.A
