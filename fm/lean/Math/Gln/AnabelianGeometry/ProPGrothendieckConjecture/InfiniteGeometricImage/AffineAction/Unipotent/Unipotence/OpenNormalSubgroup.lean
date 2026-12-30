import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.VirtualUnipotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PowersInSubgroups

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR.J2 NormedSpace ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SO.F hiding additive_character_eq_zero_on_geometric_inertia character_eq_one_on_geometric_inertia exists_openNormalSubgroup_unipotent exists_layer_log_and_long_words_vanish inertiaLongWordsVanish_holds
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped commutatorElement Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : SurfaceActionWeightCriterion.Ac Y} {D₀ : Subgroup Z.E} {χ} (sw : IsClosedNormalCharacterKernelData D₀ χ)
include sw
theorem u_f {n} {μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (a : S.IsOuterHomologyQuotient D₀ μ) (h : ∀ᶠ e in 𝓝 1, μ e = 1) : n = 0 := by_contra fun o => by
  obtain ⟨s, φ, k⟩ := sw.2.2.2.2.2.2.1
  obtain ⟨N, n0, e⟩ := exists_pow_mem_nhds_one h s
  have kr : Z.κ.ker ≤ μ.ker := fun e m => a.2.elim fun P ⟨f, _, b, c⟩ => toLin'.injective (LinearMap.ext_on b (by
    rintro _ ⟨d, u, rfl⟩
    have := sw.2.1
    have := P.isNormal'
    have v := mul_mem ((inferInstance : (D₀ ⊓ P.toSubgroup).Normal).1 d u e) (inv_mem u)
    rw [toLin'_apply, ← (c d u).2.1, ← inv_mul_cancel_right (e * d * e⁻¹) d, (c _ v).1 d u, (c _ v).2.2 (by simp [show Z.κ e = 1 from m]), zero_add, toLin'_one]; rfl))
  have := k n μ a 0 (by rw [rt, baseChange_eq_padicComplexMatrixRep, (hasPrimePowerDerivative_padicComplexMatrixRep_pow a.1 kr (sw.2.2.2.2.2.1 s).1).fin n0 (by rw [← map_pow, ← baseChange_eq_padicComplexMatrixRep, e, ← map_one μ, baseChange_eq_padicComplexMatrixRep, map_one])]; simp [o])
  norm_num at this
theorem s_gm {n} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (P : OpenNormalSubgroup Z.E) (c : Continuous ρ) (kr : Z.κ.ker ≤ ρ.ker) {D} (hD : D = D₀ ⊓ P.toSubgroup) (un : ∀ e ∈ D, IsNilpotent (ρ e - 1)) :
    ∃ (m : ℕ) (μ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]) (π : ul ρ D →ₗ[ℂ_[p]] Fin m → ℂ_[p]), S.IsOuterHomologyQuotient D₀ μ ∧ Z.κ.ker ≤ μ.ker ∧ D ≤ μ.ker ∧ Function.Surjective π ∧
    (∀ e A B, B.1 * bc (ρ e) = bc (ρ e) * A.1 → π B = bc (μ e) *ᵥ π A) ∧ (∀ A B : ul ρ D, ⁅A.1, B.1⁆ ∈ ul ρ D) ∧ ∀ A, π A = 0 ↔ A.1 ∈ ul ρ Z.j.range ⊔ .span _ {C | ∃ A B : ul ρ D, C = ⁅A.1, B.1⁆} := by
  have := sw.2.1
  have := P.isNormal'
  have D3 : D.Normal := hD ▸ inferInstance
  obtain ⟨u1, u2, u3, u4, u5⟩ := gm_u c (D := D) (hD ▸ sw.1.inter P.isClosed)
  obtain ⟨t1, -, t3, t4, t5⟩ := gm_u c (D := Z.j.range) (isCompact_range Z.con.1).isClosed
  have np : ∀ e ∈ D, (ρ e - 1) ^ (n + 2) = 0 := fun e m => by
    have := aeval_self_charpoly (ρ e - 1)
    rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent (un e m)).eq_zero, Polynomial.aeval_X_pow, Fintype.card_fin] at this
    rw [pow_add, this, zero_mul]
  let l := fun e => ∑ i ∈ Finset.range (n + 2), ((-1) ^ i / (i + 1) : ℚ_[p]) • (ρ e - 1) ^ (i + 1)
  have l0 : Continuous l := by fun_prop
  have l1 : ∀ e ∈ D, isMatrixLogarithm ρ e (l e) := fun e m => t4_log (NeZero.ne p) Padic.norm_p_lt_one (np e m)
  have l2 : ∀ g e, l (g * e * g⁻¹) = ρ g * l e * ρ g⁻¹ := fun g e => by
    simp only [l, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (Eq.trans (congrArg (· ^ (i + 1)) (show _ = ρ g * (ρ e - 1) * ρ g⁻¹ by simp [mul_sub, sub_mul, ← map_mul])) (Units.conj_pow (ρ.toHomUnits g) (ρ e - 1) (i + 1)))
  let b := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (m := Fin n)
  have l3 : ∀ e, unipotentLog₂ p (n + 2) (b.toMonoidHom.comp ρ e) = b (l e) := fun e => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_pow, map_sub, map_one, ← algebraMap_smul ℂ_[p] (_ : ℚ_[p])]; simp
  clear_value l
  have lg : ∀ e ∈ D, ∃ A, isMatrixLogarithm ρ e A := fun e m => ⟨_, l1 e m⟩
  rw [u5 lg, t5 fun e _ => (k_lm c kr (sw.2.2.2.2.2.1 e).1).imp fun _ h => h.1]
  replace u3 := u3 D3
  replace t3 := t3 ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, (Z.inn g q).1⟩⟩
  generalize gmU ρ D = u at *
  generalize gmU ρ Z.j.range = t at *
  have cj : ∀ e A B, ρ e * (A * B - B * A) * ρ e⁻¹ = ρ e * A * ρ e⁻¹ * (ρ e * B * ρ e⁻¹) - ρ e * B * ρ e⁻¹ * (ρ e * A * ρ e⁻¹) := fun e A B => by simp only [← gm_ap (p := p), map_sub, gm_mu]
  let k := t ⊔ .span ℚ_[p] {C | ∃ A ∈ u, ∃ B ∈ u, C = A * B - B * A}
  have k1 : ∀ A ∈ u, ∀ B ∈ u, A * B - B * A ∈ k := fun A x B y => Submodule.mem_sup_right (Submodule.subset_span ⟨A, x, B, y, rfl⟩)
  have k2 : conjugationStable ρ k := fun e y m => gm_ap (p := p) ρ e y ▸ (sup_le (c := k.comap (conjugationRepresentation p ρ e)) (fun A x => show conjugationRepresentation p ρ e A ∈ k by rw [gm_ap]; exact Submodule.mem_sup_left (t3 e A x)) (Submodule.span_le.2 (by
    rintro _ ⟨A, x, B, y, rfl⟩; exact show conjugationRepresentation p ρ e _ ∈ k by rw [gm_ap, cj]; exact k1 _ (u3 e A x) _ (u3 e B y))) m :)
  have i1 : ∀ e ∈ D, ∀ y ∈ u, ρ e * y * ρ e⁻¹ - y ∈ k := fun e m y o => (lg e m).elim fun X h => (gm_i h (un e m) (un _ (inv_mem m)) k2 y).1 (k1 _ (u1 e m X h) y o)
  have i0 : ∀ e ∈ Z.κ.ker, ∀ y, ρ e * y * ρ e⁻¹ - y ∈ k := fun e m y => by rw [show ρ e = 1 from kr m, show ρ e⁻¹ = 1 from kr (inv_mem m), one_mul, mul_one, sub_self]; exact k.zero_mem
  obtain ⟨m, μ, φ, π, b1, b2, b3, b4, b5, b6⟩ := gm_ad (χ := χ) (w := 0) (Θ := fun _ _ _ _ => 0) ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩ c u k u3 k2
  have lu := fun e m => u1 e m _ (l1 e m)
  refine ⟨m, μ, π ∘ₗ (matrixScalarExtension u).subtype, ⟨b1, P, φ ∘ l, (φ.continuous_of_finiteDimensional.comp l0).continuousOn, hD ▸ eq_top_iff.2 fun y _ => ?_, hD ▸ fun d o => ⟨fun d' o' => ?_, fun e => (congrArg φ (l2 e d)).trans ((b2 _ (lu d o)).1 e),
      fun ⟨q, e⟩ => (b2 _ (lu d o)).2.2 (Submodule.mem_sup_left (t1 _ ⟨q, rfl⟩ _ ?_))⟩⟩, fun e o => b4 e fun y _ => i0 e o y, fun e o => b4 _ (i1 _ o), fun y => (b5 y).elim fun X h => ⟨⟨X, h.1⟩, h.2⟩,
    fun e A B h => ?_, fun A B => commutator_mem_matrixScalarExtension (u4 u u3) A.2 B.2, fun A => (b6 _ A.2).2.2.2.trans (SetLike.ext_iff.1 (le_antisymm (gm_le fun C h => ?_) (sup_le (a := matrixScalarExtension t) (fun _ h τ => Submodule.mem_sup_left (h τ)) (Submodule.span_le.2 ?_))) _)⟩
  · obtain ⟨A, x, rfl⟩ := b3 y
    obtain ⟨s, s0, e, g, h⟩ := u2 A x
    rw [← Submodule.smul_mem_iff _ s0, ← map_smul, tendsto_nhds_unique (X := SenTheoryCharts.Mx (Fin n) ℚ_[p]) h (l1 e g)]
    exact Submodule.subset_span ⟨e, g, rfl⟩
  · have x := sub_mem (lu _ (mul_mem o o')) (add_mem (lu d o) (lu d' o'))
    obtain ⟨τ, hτ⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
    have := (b6 _ (baseChange_mem_matrixScalarExtension x)).2.2.2.1 (funext fun i => by
      have := S.s_add (b.toMonoidHom.comp ρ) D (fun e m => by simpa using congrArg b (np e m)) o (.proj i ∘ₗ π) (LinearMap.continuous_of_finiteDimensional _) (fun y v => congrFun (by
        rw [l3]; exact ((b6 _ (baseChange_mem_matrixScalarExtension (lu d o))).2.2.1 y).trans (by rw [b4 _ (i1 _ v), bc, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]; rfl)) i) o'
      simp only [l3] at this
      show π (b _) i = 0
      rw [map_sub, map_add, map_sub, map_add]
      exact sub_eq_zero.2 this) τ
    rw [baseChange_map_dual, hτ, one_smul] at this
    exact sub_eq_zero.1 (by simpa using (b2 _ x).2.2 this)
  · rw [isMatrixLogarithm, show ρ (Z.j q) = ρ d by rw [← mul_inv_cancel_left d (Z.j q), map_mul, show ρ (d⁻¹ * _) = 1 from kr (by simp [k_j, e]), mul_one]]
    exact l1 d o
  · refine (congrArg π ?_).trans ((b6 _ A.2).2.2.1 e)
    rw [← h, mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one]; rfl
  · refine sup_le (c := (Submodule.restrictScalars ℚ_[p] (matrixScalarExtension t ⊔ .span ℂ_[p] {C | ∃ A B : matrixScalarExtension u, C = ⁅A.1, B.1⁆})).comap (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix.toLinearMap) (fun A x => ?_) (Submodule.span_le.2 ?_) h
    · exact Submodule.mem_sup_left (S := matrixScalarExtension t) (baseChange_mem_matrixScalarExtension x)
    rintro _ ⟨A, x, B, y, rfl⟩
    refine Submodule.mem_sup_right (S := matrixScalarExtension t) (Submodule.subset_span ⟨⟨_, baseChange_mem_matrixScalarExtension x⟩, ⟨_, baseChange_mem_matrixScalarExtension y⟩, ?_⟩)
    rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul]; rfl
  rintro _ ⟨A, B, rfl⟩
  exact commutator_mem_matrixScalarExtension k1 A.2 B.2
theorem s_inv (P : OpenNormalSubgroup Z.E) {f : Z.E → ℚ_[p]} (c : ContinuousOn f ↑(D₀ ⊓ P.toSubgroup)) (h : ∀ d ∈ D₀ ⊓ P.toSubgroup, (∀ d' ∈ D₀ ⊓ P.toSubgroup, f (d * d') = f d + f d') ∧ (∀ e ∈ P, f (e * d * e⁻¹) = f d) ∧ (Z.κ d ∈ In Y → f d = 0)) :
    ∀ d ∈ D₀ ⊓ P.toSubgroup, f d = 0 := by
  have := sw.2.1
  have nP := P.isNormal'
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  obtain ⟨D, hD⟩ : ∃ D, D = D₀ ⊓ P.toSubgroup := ⟨_, rfl⟩
  have nD : D.Normal := hD ▸ inferInstance
  rw [← hD] at c h ⊢
  let F := fun d g => f (g⁻¹ * d * g⁻¹⁻¹)
  let V := Submodule.span ℚ_[p] (F '' D)
  have e1 : ∀ e d, (F d <| e⁻¹ * ·) = F (e * d * e⁻¹) := fun e d => funext fun g => congrArg f (by group)
  let r : Z.E →* End ℚ_[p] V := ⟨⟨fun e => (LinearMap.funLeft _ _ (e⁻¹⁻¹⁻¹ * ·)).restrict fun v m => (Submodule.span_le (p := V.comap _)).2 (by
    rintro _ ⟨d, o, rfl⟩; exact Submodule.subset_span ⟨_, nD.1 d o e, (e1 e d).symm.trans (by rw [inv_inv]; rfl)⟩) m, by ext; simp [LinearMap.funLeft_apply]⟩, fun _ _ => by ext; simp [LinearMap.funLeft_apply, mul_assoc]⟩
  have iv : ∀ v ∈ V, ∀ e ∈ P, ∀ g, v (g * e) = v g := fun v m e u g => LinearMap.eqOn_span (R := ℚ_[p]) (f := (.proj (g * e) : (Z.E → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p])) (g := .proj g) (by
    rintro _ ⟨d, o, rfl⟩; exact (congrArg f (by group : (g * e)⁻¹ * d * (g * e)⁻¹⁻¹ = _)).trans ((h _ (nD.1 d o g⁻¹)).2.1 _ (inv_mem u))) m
  have : Module.Finite ℚ_[p] V := .of_injective (LinearMap.funLeft _ _ (Quotient.out : Z.E ⧸ P.toSubgroup → _) ∘ₗ V.subtype) ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (funext fun g =>
    (QuotientGroup.mk_out_eq_mul P.toSubgroup g).elim fun e q => (iv _ v.2 e e.2 g).symm.trans (q ▸ congrFun z (g : Z.E ⧸ P.toSubgroup))))
  let b := finBasis ℚ_[p] V
  let μ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp r
  have m1 : ∀ᶠ e in 𝓝 1, μ e = 1 := mem_of_superset (P.isOpen.mem_nhds P.one_mem) fun e u => (congrArg (LinearMap.toMatrixAlgEquiv b) (show r e = 1 from LinearMap.ext fun v => Subtype.ext (funext fun g =>
    (congrArg v.1 (by group : e⁻¹⁻¹⁻¹ * g = _)).trans (iv _ v.2 _ (nP.1 _ (inv_mem u) g⁻¹) g)))).trans (map_one _)
  obtain ⟨q, hq⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have q1 : ∀ d (o : d ∈ D), q (F d) = ⟨F d, Submodule.subset_span ⟨d, o, rfl⟩⟩ := fun d o => LinearMap.congr_fun hq ⟨_, _⟩
  have z := u_f sw (μ := μ) ⟨continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := μ x)).congr ((((continuous_const_mul x⁻¹).tendsto' x 1 (inv_mul_cancel x)).eventually m1).mono fun y o => by
      rw [← mul_inv_cancel_left x y, map_mul, o, mul_one]), P, fun d => b.equivFun (q (F d)), hD ▸ continuousOn_iff_continuous_domRestrict.2 (continuous_pi fun i => continuous_dual_apply_of_pointwise V (fun d : D => q (F d)) (fun g =>
      (c.comp_continuous (f := fun d : D => g⁻¹ * d * g⁻¹⁻¹) (by fun_prop) fun d => nD.1 _ d.2 _).congr fun d => by rw [q1 d d.2]; rfl) (b.coord i)), hD ▸ ?_, hD ▸ fun d o => ⟨fun d' o' => ?_, fun e => ?_, fun i => ?_⟩⟩ m1
  · have := finrank_zero_iff.1 z
    exact fun d o => by simpa [F] using congrFun (congrArg Subtype.val ((q1 d o).symm.trans (Subsingleton.elim _ 0))) 1
  · refine (congrArg _ (Set.image_image (b.equivFun.toLinearMap ∘ₗ q) F _).symm).trans ?_
    rw [Submodule.span_image, eq_top_iff]
    exact fun y _ => ⟨_, (b.equivFun.symm y).2, (congrArg b.equivFun (LinearMap.congr_fun hq _)).trans (b.equivFun.apply_symm_apply y)⟩
  · rw [← map_add, ← map_add]
    exact congrArg _ (congrArg q (funext fun g => (congrArg f (by group : g⁻¹ * (d * d') * g⁻¹⁻¹ = _)).trans ((h _ (nD.1 d o g⁻¹)).1 _ (nD.1 d' o' g⁻¹))))
  · beta_reduce
    rw [q1 d o, q1 _ (nD.1 d o e)]
    exact Eq.trans (congrArg b.equivFun (Subtype.ext ((e1 e d).symm.trans (funext fun g => by simp [r, LinearMap.funLeft_apply])))) (LinearMap.toMatrix_mulVec_repr b b (r e) _).symm
  · beta_reduce
    rw [show F d = 0 from funext fun g => (h _ (nD.1 d o g⁻¹)).2.2 (i.elim fun x e => ⟨Z.κ g⁻¹ x, by ext; simp [← e]⟩), map_zero, map_zero]
section
variable {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (rp : F.IsVirtuallyOuterModule ρ)
include rp
section
variable (P : OpenNormalSubgroup Z.E) (kp : Z.κ.ker ≤ P.toSubgroup) {f : Z.E → ℂ_[p]} (T : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] T] (t : ∀ e ∈ P, f e ∈ T) (c : ContinuousOn f P)
include kp t c
theorem additive_eq_zero_on_geometric_of_ker (a : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x + f y) (z : ∀ e ∈ P, ρ e = 1 → f e = 0) : ∀ e ∈ D₀, e ∈ P → f e = 0 := fun e u v => (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun τ => by
  refine s_inv sw P (f := τ ∘ f) (continuousOn_iff_continuous_domRestrict.2 ((τ ∘ₗ T.subtype).continuous_of_finiteDimensional.comp (f := fun d : ↥(D₀ ⊓ P.toSubgroup) => (⟨f d, t d d.2.2⟩ : T))
    ((c.comp_continuous continuous_subtype_val fun d => d.2.2).subtype_mk _))) (fun d o => ⟨fun d' o' => by simp [a d o.2 d' o'.2], fun g m => congrArg τ (add_right_cancel (b := f g) (by
      rw [← a _ (mul_mem (mul_mem m o.2) (inv_mem m)) g m, inv_mul_cancel_right, a g m d o.2, add_comm])), fun ⟨q, i⟩ => ?_⟩) e ⟨u, v⟩
  obtain ⟨N, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 rp.2.2)
  have := N.isNormal'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have pw : ∀ j : ℕ, f (d ^ j) = j * f d := fun j => by
    induction j with
    | zero => simpa using z 1 (one_mem _)
    | succ j h => rw [pow_succ, a _ (pow_mem o.2 j) _ o.2, h, Nat.cast_succ, add_one_mul]
  have := (pw _).symm.trans (z _ (pow_mem o.2 N.toSubgroup.index) (by
    rw [map_pow, show ρ d = ρ (Z.j q) by rw [← mul_inv_cancel_left d (Z.j q), map_mul, show ρ (d⁻¹ * _) = 1 from rp.2.1 (by simp [k_j, i]), mul_one], ← map_pow, ← map_pow]
    exact (interior_subset (w (N.toSubgroup.pow_index_mem q)) :)))
  simp [(mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)]
theorem character_eq_one_on_geometric_of_ker (a : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x * f y) (z : ∀ e, ρ e = 1 → f e = 1) (b : ∀ e ∈ P, ‖f e - 1‖ ≤ (p : ℝ)⁻¹) : ∀ e ∈ D₀, e ∈ P → f e = 1 := by
  have E := SenTheoryCharts.ex_holds₂ p ℂ_[p] Y.odd norm_one.le
  choose! v v0 v1 using fun e m => E.2 _ (b e m)
  have ij : ∀ {x y}, ‖x‖ ≤ (p : ℝ)⁻¹ → ‖y‖ ≤ (p : ℝ)⁻¹ → exp x = exp y → x = y := fun s u e => sub_eq_zero.1 (norm_eq_zero.1 (by rw [← (E.1 _ _ s u).2.1, e, sub_self, norm_zero]))
  intro e m w
  rw [← v1 e w, additive_eq_zero_on_geometric_of_ker sw rp P kp T (f := v) (fun e m => ?_) (fun x s => ?_) (fun x s y o => ij (v0 _ (mul_mem s o)) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (v0 x s) (v0 y o))) ?_)
    (fun e s o => ij (v0 e s) (by simp) (by rw [v1 e s, z e o, exp_zero])) e m w, exp_zero]
  · have pw : ∀ j : ℕ, f (e ^ j) = f e ^ j := fun j => by
      induction j with
      | zero => simpa using z 1 (map_one _)
      | succ j h => rw [pow_succ, a _ (pow_mem m j) _ m, h, pow_succ]
    refine T.closed_of_finiteDimensional.mem_of_tendsto (CurvesOverTowers.tendsto_exp_difference_quotient Y.odd (v e)) (.of_forall fun j => ?_)
    rw [← Nat.cast_pow, ← nsmul_eq_mul, ← CurvesOverTowers.padicComplex_exp_pow_eq_exp_nsmul Y.odd (v0 e m), v1 e m, ← pw, ← z 1 (map_one _), ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_inv₀, ← Algebra.smul_def]
    exact T.smul_mem _ (sub_mem (t _ (pow_mem m _)) (t _ (one_mem _)))
  · exact tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 (c x s)).congr' (eventually_mem_nhdsWithin.mono fun y o => by rw [← v1 y o, ← v1 x s]; exact (E.1 _ _ (v0 y o) (v0 x s)).2.1))
  · rw [(E.1 _ _ (v0 x s) (v0 y o)).2.2 (.all _ _), v1 _ (mul_mem s o), v1 x s, v1 y o, a x s y o]
end
theorem exists_openNormal_commutator_geometric_unipotent (D : ℕ → Subgroup Z.E) (i : (D 0).index ≠ 0) (cm : ∀ j, ⁅D j, D j⁆ ≤ D (j + 1)) {d} (h : D d ≤ ρ.ker) {B : Set (MulAut Y.Q)} (b : Z.κ ⁻¹' B ∈ 𝓝 1) (r : Z.E →* End ℂ_[p] (Fin n → ℂ_[p])) (hr : ∀ e x, r e x = bc (ρ e) *ᵥ x) :
    ∃ P : OpenNormalSubgroup Z.E, Z.κ.ker ≤ P.toSubgroup ∧ (∀ e ∈ P, Z.κ e ∈ B) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ (D₀ ⊓ P.toSubgroup), IsNilpotent (r e - 1) := by
  have : MeasureValuedCocycles.Pf Z.E := {}
  have : (D 0).FiniteIndex := ⟨i⟩
  have := Subgroup.finiteIndex_of_le (D 0).le_topologicalClosure
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (D 0).isClosed_topologicalClosure
  have : CompactSpace (D 0).topologicalClosure := isCompact_iff_compactSpace.1 (D 0).isClosed_topologicalClosure.isCompact
  have co : ∀ e x (τ : Dual ℂ_[p] _), τ (r e x) = ∑ i, ∑ j, ρ e i j • (x j * τ (Pi.single i 1)) := fun e x τ => by
    rw [hr, ← Finset.univ_sum_single (_ *ᵥ x), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one ((_ *ᵥ x) i), ← smul_eq_mul, Pi.single_smul, map_smul]
    simp [mulVec, dotProduct, Finset.sum_mul, Algebra.smul_def, mul_assoc]
  have c : ∀ x (τ : Dual ℂ_[p] _), Continuous fun e => τ (r e x) := fun x τ => by
    simp only [co]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (rp.1.matrix_elem i j).smul continuous_const
  have r1 : ∀ e, ρ e = 1 → r e = 1 := fun e u => LinearMap.ext fun x => by simp [hr, u]
  have ds : ∀ j, ∀ e ∈ derivedSeries (D 0).topologicalClosure j, e.1 ∈ (D j).topologicalClosure := fun j => by
    induction j with
    | zero => exact fun e _ => e.2
    | succ j ih => exact (Subgroup.commutator_le (H₃ := (D (j + 1)).topologicalClosure.subgroupOf _)).2 fun a x b y =>
        map_mem_closure₂ (f := fun a b : Z.E => a * b * a⁻¹ * b⁻¹) (by fun_prop) (ih a x) (ih b y) fun a x b y => cm j (Subgroup.commutator_mem_commutator x y)
  obtain ⟨K, S, f, a, u⟩ := exists_open_triangular_subgroup d n _ _ (r.comp (D 0).topologicalClosure.subtype) (by simp) (fun x τ => (c x τ).comp continuous_subtype_val) fun e m =>
    r1 _ (Subgroup.topologicalClosure_minimal _ h (isClosed_singleton.preimage rp.1) (ds d e (derivedSeries_antitone _ d.le_succ m)))
  obtain ⟨N, w⟩ := exists_openNormalSubgroup_subset_of_mem_nhds_one (inter_mem (inter_mem b ((o.isOpenMap_subtype_val _ K.isOpen).mem_nhds ⟨1, one_mem K, rfl⟩)) ((eventually_all_finite f).2 fun z m =>
    ((c z.1 z.2).sub continuous_const).norm.continuousAt.eventually_lt_const (show ‖z.2 (r 1 z.1) - 1‖ < (p : ℝ)⁻¹ by simpa [(a z m).1] using hp.out.pos)))
  have := N.isNormal'
  let P : OpenNormalSubgroup Z.E := ⟨⟨N.toSubgroup ⊔ Z.κ.ker, Subgroup.isOpen_mono le_sup_left N.isOpen⟩, inferInstanceAs (Subgroup.Normal (_ ⊔ _))⟩
  have q : ∀ e ∈ P, ∃ y ∈ K, y.1 ∈ N ∧ Z.κ e = Z.κ y ∧ r e = r y := fun e m => by
    obtain ⟨y, s, k, t, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    obtain ⟨y, v, rfl⟩ := (w s).1.2
    exact ⟨y, v, s, by rw [map_mul, t, mul_one], by rw [map_mul, r1 k (rp.2.1 t), mul_one]⟩
  have mu : ∀ z ∈ S, ∀ x ∈ P, ∀ y ∈ P, z.2 (r (x * y) z.1) = z.2 (r x z.1) * z.2 (r y z.1) := fun z m x s y t => by
    obtain ⟨x', s, -, -, e⟩ := q x s
    obtain ⟨y', t, -, -, e'⟩ := q y t
    rw [map_mul, e, e', ← map_mul]
    exact (a z m).2 _ s _ t
  have kp : Z.κ.ker ≤ P.toSubgroup := le_sup_right
  clear_value P
  have g : ∀ z ∈ S, ∀ e ∈ D₀, e ∈ P → z.2 (r e z.1) = 1 := fun z l => by
    have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range fun k : Fin n × Fin n => z.1 k.2 * z.2 (Pi.single k.1 1))
    refine character_eq_one_on_geometric_of_ker sw rp P kp (f := fun e => z.2 (r e z.1)) (.span ℚ_[p] (Set.range fun k : Fin n × Fin n => z.1 k.2 * z.2 (Pi.single k.1 1))) (fun e _ => ?_) (c _ _).continuousOn (mu z l)
      (fun e o => by simpa [r1 e o] using (a z l).1) fun e m => ?_
    · simp only [co]
      exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · obtain ⟨y, -, s, -, e⟩ := q e m
      rw [e]; exact ((w s).2 z l).le
  obtain ⟨χ, hχ⟩ : ∃ χ : S → P.toSubgroup →* ℂ_[p], ∀ z e, χ z e = z.1.2 (r e z.1.1) := ⟨fun z => ⟨⟨fun e => z.1.2 (r e z.1.1), by simpa using (a z z.2).1⟩, fun x y => mu z z.2 x x.2 y y.2⟩, fun _ _ => rfl⟩
  have le : ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ (D₀ ⊓ P.toSubgroup) ≤ (⨅ z, (χ z).ker).map P.toSubgroup.subtype := by
    refine sup_le (Subgroup.commutator_le.2 fun x s y t => ⟨⁅(⟨x, s⟩ : P.toSubgroup), (⟨y, t⟩ : P.toSubgroup)⁆, Subgroup.mem_iInf.2 fun z => ?_, rfl⟩) ?_
    · exact congrArg Units.val (Abelianization.commutator_subset_ker (χ z).toHomUnits (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    · exact fun e ⟨k, m⟩ => ⟨⟨e, m⟩, Subgroup.mem_iInf.2 fun z => (hχ z _).trans (g z z.2 e k m), rfl⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at u
  refine ⟨P, kp, fun e m => ?_, fun e m => ?_⟩
  · obtain ⟨y, -, s, t, -⟩ := q e m
    rw [t]; exact (w s).1.1
  obtain ⟨x, m, o⟩ := Subgroup.mem_map.1 (le m)
  obtain ⟨y, s, -, -, t⟩ := q x x.2
  rw [← o, Subgroup.coe_subtype, t]
  refine u y s fun z k => ?_
  rw [← t, ← hχ ⟨z, k⟩ x]
  exact Subgroup.mem_iInf.1 m ⟨z, k⟩
end
theorem exists_flag_and_long_log_words_vanish (so : IsVirtuallySolubleOnLayers Z.κ.range) {U} (cu : IsOpenCharacteristicSubgroup U) : ∃ P : OpenNormalSubgroup Z.E, (∀ e ∈ P, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p U (Z.κ e)) ∧ (∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ (D₀ ⊓ P.toSubgroup), ∃ N, IsUnipotentLogarithm U (Z.κ e) N) ∧ (∀ s, ∃ n ≠ 0, ∃ (r : ℕ) (W : ℕ → Submodule ℂ_[p] (Y.Q → ℂ_[p])), W 0 = ⊥ ∧ (∀ l, l ∈ W r ↔ IsZeroExtendedHom U l) ∧ ∀ i, W i ≤ W (i + 1) ∧ ∀ l ∈ W (i + 1),
    pb (Z.κ s ^ (n : ℕ)) l ∈ W (i + 1) ∧ (∀ k ∈ In Y, pb k l ∈ W (i + 1)) ∧ ∀ g ∈ D₀.map Z.κ, pb (g * Z.κ s ^ n * g⁻¹) l - pb (Z.κ s ^ n) l ∈ W i) ∧
    ∃ r, ∀ w : List (Z.κ '' D₀), w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → w.foldr (lg ·.1) l = 0 := by
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) cu
  obtain ⟨H, d, i, h⟩ := so U cu
  obtain ⟨_, _, _, pc⟩ := exists_p2c_of_isOpen cu.1
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨N, sm⟩ := HyperbolicCurves.exists_openSubgroup_trivialOnFrattini pc cu.1 fun k c u => ⟨fun m => by simpa using cu.2 k.symm (c.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)) _ m, cu.2 k c u⟩
  obtain ⟨r, hr⟩ : ∃ r : Z.E →* End ℂ_[p] (Fin n → ℂ_[p]), ∀ e, r e = toLin' (bc (ρ e)) := ⟨(toLinAlgEquiv'.toMonoidHom.comp (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom).comp ρ, fun _ => rfl⟩
  obtain ⟨P, kp, b, u⟩ := exists_openNormal_commutator_geometric_unipotent sw rp (fun j => ((derivedSeries H j).map H.subtype).comap Z.κ.rangeRestrict)
    (by rwa [Subgroup.index_comap_of_surjective _ Z.κ.rangeRestrict_surjective, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
    (fun j => Subgroup.commutator_le.2 fun x u y v => by rw [Subgroup.mem_comap, map_commutatorElement]; exact (Subgroup.map_commutator _ _ H.subtype).ge (Subgroup.commutator_mem_commutator u v)) (d := d)
    (fun e m => by
      obtain ⟨y, s, t⟩ := inv_mem m
      refine map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (toLin'.injective (LinearMap.ext fun x => sub_eq_zero.1 (eq_zero_of_scalarCombination_eq_zero φ li ?_)))
      have := (ac e⁻¹ x).1
      rw [inv_inv, ← show y.1.1 = Z.κ e⁻¹ from congrArg Subtype.val t] at this
      simp only [map_sub, toLin'_apply, Matrix.map_one _ (map_zero (algebraMap ℚ_[p] ℂ_[p])) (map_one _), one_mulVec, sub_eq_zero]
      exact this.trans (h y s _ ((ho _).2 ⟨x, rfl⟩)))
    (B := {k | ∀ u ∈ Set.univ, u⁻¹ * k u ∈ N}) (isCompact_univ.eventually_forall_of_forall_eventually (P := fun e u => u⁻¹ * Z.κ e u ∈ N) fun y _ =>
      (continuous_snd.inv.mul (k_con Z)).continuousAt.eventually_mem (N.isOpen.mem_nhds (by simp))) r fun e x => by rw [hr, toLin'_apply]
  refine ⟨P, fun e m => sm _ (ck e) fun y => b e m y trivial, fun e m => (u _ (inv_mem m)).elim fun j z => ⟨_, j, fun l o => ?_, rfl⟩, fun s => ?_, n, fun w e l o => ?_⟩
  · obtain ⟨x, rfl⟩ := (ho l).1 o
    rw [End.pow_apply, ← Function.Semiconj.iterate_right (f := lgF φ) (ga := (r e⁻¹ - 1 : End _ _)) (fun x => by rw [LinearMap.sub_apply, map_sub, hr, toLin'_apply, (ac e x).1]; rfl), ← End.pow_apply, z]
    simp
  · have := P.isNormal'
    have nD := sw.2.1
    have n2 : (D₀ ⊓ P.toSubgroup).Normal := inferInstance
    have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
    let N : ℕ → Submodule ℂ_[p] (Fin n → ℂ_[p]) := fun i => (fun T => ⨅ k : ↥(D₀ ⊓ P.toSubgroup), T.comap (r k - 1))^[i] ⊥
    have m : ∀ i x, x ∈ N (i + 1) ↔ ∀ k ∈ D₀ ⊓ P.toSubgroup, r k x - x ∈ N i := fun i x => by simp only [N, Function.iterate_succ_apply']; simp
    have st : ∀ i e, ∀ x ∈ N i, r e x ∈ N i := fun i => by
      induction i with
      | zero => exact fun e x (o : x = 0) => show _ = 0 by rw [o, map_zero]
      | succ i a => exact fun e x o => (m _ _).2 fun k c => by simpa [← End.mul_apply, ← map_mul, mul_assoc] using a e _ ((m _ _).1 o _ (n2.1 k c e⁻¹))
    have tp : ∀ i x, (∀ l : List ↥(D₀ ⊓ P.toSubgroup), l.length = i → l.foldr (fun (k : ↥(D₀ ⊓ P.toSubgroup)) b => r k b - b) x = 0) → x ∈ N i := fun i => by
      induction i with
      | zero => exact fun x o => o [] rfl
      | succ i a => exact fun x o => (m _ _).2 fun k c => a _ fun l e => by have := o (l ++ [⟨k, c⟩]) (by simp [e]); rwa [List.foldr_append] at this
    have f1 : ∀ e x, pb (Z.κ e) (lgF φ x) = lgF φ (r e⁻¹ x) := fun e x => by rw [hr]; exact (ac e x).1.symm
    have ik : ∀ i e, ∀ l ∈ (N i).map (lgF φ), pb (Z.κ e) l ∈ (N i).map (lgF φ) := by rintro i e _ ⟨x, o, rfl⟩; exact ⟨_, st i _ x o, (f1 e x).symm⟩
    refine ⟨_, P.toSubgroup.index_ne_zero_of_finite, n, fun i => (N i).map (lgF φ), Submodule.map_bot _, fun l => ⟨fun ⟨x, _, e⟩ => (ho l).2 ⟨x, e⟩, fun o => ((ho l).1 o).imp fun x e => ⟨tp n x fun l a =>
      SO.P.foldr_sub_eq_zero_of_unipotent l _ (r.comp (D₀ ⊓ P.toSubgroup).subtype) (fun k => u _ (Subgroup.mem_sup_right k.2)) (by simp [a]) x, e⟩⟩, fun i => ⟨Submodule.map_mono fun x o => (m _ _).2 fun k _ => sub_mem (st i k x o) o,
      fun l o => ⟨map_pow Z.κ s _ ▸ ik _ _ l o, by rintro _ ⟨q, rfl⟩; exact k_j Z q ▸ ik _ _ l o, ?_⟩⟩⟩
    rintro _ ⟨g, a, rfl⟩
    obtain ⟨x, o, rfl⟩ := o
    have b := P.toSubgroup.pow_index_mem s
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, f1, f1, ← map_sub]
    generalize s ^ _ = t at b
    exact ⟨_, (m _ _).1 (st _ t⁻¹ x o) (g * t⁻¹ * g⁻¹ * t) ⟨by simpa [mul_assoc] using mul_mem a (nD.1 _ (inv_mem a) t⁻¹), mul_mem (P.isNormal'.1 _ (inv_mem b) g) b⟩, by simp [← End.mul_apply, ← map_mul, mul_assoc]⟩
  obtain ⟨x, rfl⟩ := (ho l).1 o
  have z := span_sub_one_pow_finrank_eq_bot (r.comp (D₀ ⊓ P.toSubgroup).subtype) fun k => u _ (Subgroup.mem_sup_right k.2)
  generalize hJ : Submodule.span ℂ_[p] (Set.range fun k => (r.comp (D₀ ⊓ P.toSubgroup).subtype) k - 1) = J at z
  suffices ∃ A ∈ J ^ w.length, ∀ x, w.foldr (lg ·.1) (lgF φ x) = lgF φ (A x) by
    obtain ⟨A, s, t⟩ := this
    rw [finrank_fin_fun] at z
    rw [e, z] at s
    rw [t, s]; simp
  clear e
  induction w with
  | nil => exact ⟨1, Submodule.one_le.1 (pow_zero J).ge, fun _ => rfl⟩
  | cons k w ih =>
    obtain ⟨A, s, t⟩ := ih
    obtain ⟨_, e, m, rfl⟩ := k
    have v := (sw.2.2.2.2.2.1 e⁻¹).1
    refine ⟨toLin' (lm p (bc (ρ e⁻¹))) * A, (pow_succ' J _).ge (Submodule.mul_mem_mul ?_ s), fun x => (congrArg _ (t x)).trans ((ac e _).2 v).symm⟩
    obtain ⟨_, -, a, c⟩ := k_lm rp.1 rp.2.1 v
    refine (J.comap toLin'.toLinearMap).closed_of_finiteDimensional.mem_of_frequently_of_tendsto ((frequently_pow_prime_pow_mem P kp v).mono fun j o => Submodule.smul_mem _ _ (hJ.le (Submodule.subset_span
      ⟨⟨e⁻¹ ^ p ^ j, pow_mem (inv_mem m) _, o⟩, ?_⟩))) (a ▸ c)
    show r (e⁻¹ ^ p ^ j) - 1 = toLin' (bc (ρ e⁻¹) ^ p ^ j - 1)
    rw [map_pow, map_sub, toLin'_one, toLin'_pow, hr]; rfl
omit sw in
theorem longWordsVanishAndFlags_holds : LongWordsVanishAndFlags := fun _ _ _ _ _ _ sw so _ => ⟨fun _ c => (exists_flag_and_long_log_words_vanish sw so c).elim fun _ h => h.2.2.2, fun s _ c => (exists_flag_and_long_log_words_vanish sw so c).elim fun _ h => h.2.2.1 s, fun _ c => (exists_flag_and_long_log_words_vanish sw so c).imp fun _ h e m => h.2.1 e (Subgroup.mem_sup_left m)⟩
end ProPGrothendieck.SO.A.U
