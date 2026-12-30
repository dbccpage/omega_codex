import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.Rational
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.FormsOnLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Module Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F TrivSqZeroExt
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime]
theorem s_add {A G : Type} [Ring A] [Algebra ℂ_[p] A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℂ_[p] A] [T2Space A] [Group G] (r : G →* A) (D : Subgroup G) {n : ℕ} (h : ∀ d ∈ D, (r d - 1) ^ (n + 2) = 0) {a : G} (m : a ∈ D)
    (f : A →ₗ[ℂ_[p]] ℂ_[p]) (c : Continuous f) (k : ∀ y ∈ D, f (r y * unipotentLog₂ p (n + 2) (r a) * r y⁻¹) = f (unipotentLog₂ p (n + 2) (r a))) {b : G} (o : b ∈ D) : f (unipotentLog₂ p (n + 2) (r (a * b))) = f (unipotentLog₂ p (n + 2) (r a)) + f (unipotentLog₂ p (n + 2) (r b)) := by
  let t : Multiplicative ℂ_[p] →* DualNumber ℂ_[p] := ⟨⟨fun z => 1 + inr z.toAdd, by simp⟩, fun _ _ => by ext <;> simp [add_comm]⟩
  have z : ∀ (x : ℂ_[p]) i, (inr x : DualNumber ℂ_[p]) ^ (i + 2) = 0 := fun x i => by rw [pow_add, sq, inr_mul_inr, mul_zero]
  have w : ∀ g x, unipotentLog₂ p (n + 2) (r.prodMap t (g, x)) = (unipotentLog₂ p (n + 2) (r g), inr x.toAdd) := fun g x => Prod.ext (by simp [unipotentLog₂, Prod.fst_sum]) (by
    rw [unipotentLog₂, Prod.snd_sum, Finset.sum_range_succ']; simp [t, add_assoc, z, -DualNumber.inr_eq_smul_eps])
  have := form_unipotentLog_mul_eq (r.prodMap t) (D.prod ⊤) (n := n + 2) (fun d u => Prod.ext (h _ u.1) (by simp [t, z, -DualNumber.inr_eq_smul_eps])) (a := (a, .ofAdd (f (unipotentLog₂ p (n + 2) (r a))))) ⟨m, trivial⟩ (f ∘ₗ .fst _ _ _ - sndHom _ _ ∘ₗ .snd _ _ _)
    ((c.comp _root_.continuous_fst).sub (TrivSqZeroExt.continuous_snd.comp _root_.continuous_snd)) (fun y u => by rw [w]; simp [t, k _ u.1]) (b := (b, 1)) ⟨o, trivial⟩
  rw [Prod.mk_mul_mk, w, w] at this
  exact eq_add_of_sub_eq' (by simpa using this)
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D₀ : Subgroup Z.E} {χ} (sw : IsCyclotomicWeightSubgroup D₀ χ)
include sw
theorem s_gm {n} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (P : OpenNormalSubgroup Z.E) (c : Continuous ρ) (kr : Z.κ.ker ≤ ρ.ker) {D} (hD : D = D₀ ⊓ P.toSubgroup) (un : ∀ e ∈ D, IsNilpotent (ρ e - 1)) :
    ∃ (m : ℕ) (μ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]) (π : ul ρ D →ₗ[ℂ_[p]] Fin m → ℂ_[p]), IsOuterHomologyQuotient D₀ μ ∧ Z.κ.ker ≤ μ.ker ∧ D ≤ μ.ker ∧ Function.Surjective π ∧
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
      have := s_add (b.toMonoidHom.comp ρ) D (fun e m => by simpa using congrArg b (np e m)) o (.proj i ∘ₗ π) (LinearMap.continuous_of_finiteDimensional _) (fun y v => congrFun (by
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
  have z := (sw.2.2.2.2.2.2.1 _ μ ⟨continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := μ x)).congr ((((continuous_const_mul x⁻¹).tendsto' x 1 (inv_mul_cancel x)).eventually m1).mono fun y o => by
      rw [← mul_inv_cancel_left x y, map_mul, o, mul_one]), P, fun d => b.equivFun (q (F d)), hD ▸ continuousOn_iff_continuous_domRestrict.2 (continuous_pi fun i => continuous_dual_apply_of_pointwise V (fun d : D => q (F d)) (fun g =>
      (c.comp_continuous (f := fun d : D => g⁻¹ * d * g⁻¹⁻¹) (by fun_prop) fun d => nD.1 _ d.2 _).congr fun d => by rw [q1 d d.2]; rfl) (b.coord i)), hD ▸ ?_, hD ▸ fun d o => ⟨fun d' o' => ?_, fun e => ?_, fun i => ?_⟩⟩).1 m1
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
end ProPGrothendieck.SO.S
