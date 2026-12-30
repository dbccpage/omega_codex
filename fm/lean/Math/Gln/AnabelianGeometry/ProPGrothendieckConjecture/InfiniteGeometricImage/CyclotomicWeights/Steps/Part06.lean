import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.FixedFieldFinite

noncomputable section
namespace ProPGrothendieck.SO.S
open Matrix Polynomial
variable {F : Type} [Field F] [CharZero F] {n : ℕ}
theorem nn_idem {e : Matrix (Fin n) (Fin n) F} (h : e * e = e) (t : e.trace = 0) : e = 0 := by
  have q : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) := ⟨fun x => ⟨x, rfl⟩, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  have := q.trace
  rw [trace_toLin'_eq, t, eq_comm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at this
  exact toLin'.map_eq_zero_iff.1 this
section
variable {I : Submodule F (Matrix (Fin n) (Fin n) F)} (m : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I) (t : ∀ a ∈ I, a.trace = 0)
include m t
theorem nn_nil {c} (h : c ∈ I) : IsNilpotent c := by
  have pw : ∀ k : ℕ, c ^ k * c ∈ I := fun k => by
    induction k with
    | zero => simpa using h
    | succ k i => rw [pow_succ]; exact m _ i _ h
  have ae : ∀ q : F[X], aeval c (q * X) ∈ I := fun q => by
    rw [map_mul, aeval_X]
    induction q using Polynomial.induction_on' with
    | add a b i j => rw [map_add, add_mul]; exact I.add_mem i j
    | monomial k a => rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]; exact I.smul_mem _ (pw k)
  obtain ⟨r, e, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd c.charpoly c.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 c.charpoly = a at e
  rw [C_0, sub_zero] at e nd
  obtain ⟨u, w, b⟩ : IsCoprime (X ^ (a + 1)) r := (irreducible_X.coprime_iff_not_dvd.2 nd).pow_left
  have z : ∀ q : F[X], aeval c (q * (X ^ a * r)) = 0 := fun q => by rw [map_mul, ← e, aeval_self_charpoly, mul_zero]
  have k : aeval c (u * X ^ a * X) = 0 := nn_idem (by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, ← z (-(u * w * X))]
    congr 1
    linear_combination u * X ^ (a + 1) * b) (t _ (ae _))
  refine ⟨a, ?_⟩
  have : (X ^ a : F[X]) = X ^ a * (u * X ^ a * X) + w * (X ^ a * r) := by linear_combination -X ^ a * b
  rw [← aeval_X_pow (R := F), this, map_add, z, map_mul, k, mul_zero, add_zero]
theorem nn_min (Q : Matrix (Fin n) (Fin n) F → Prop) (z : ¬ Q 0) (o : Q 1) : ∃ y, Q y ∧ ∀ b ∈ I, ¬ Q (y * b) := by
  obtain ⟨y, q, l⟩ := exists_minimalFor_of_wellFoundedLT Q (fun y => Module.finrank F (I.map (LinearMap.mulLeft F y))) ⟨1, o⟩
  refine ⟨y, q, fun b h q' => z ?_⟩
  have le : I.map (LinearMap.mulLeft F (y * b)) ≤ I.map (LinearMap.mulLeft F y) := by
    rintro _ ⟨a, x, rfl⟩
    exact ⟨b * a, m _ h _ x, (mul_assoc ..).symm⟩
  obtain ⟨c, x, e⟩ := (Submodule.eq_of_le_of_finrank_le le (l q' (Submodule.finrank_mono le))).ge ⟨b, h, rfl⟩
  replace e : y * b * c = y * b := e
  obtain ⟨k, u⟩ := nn_nil m t x
  have : ∀ j : ℕ, y * b * c ^ j = y * b := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ, ← mul_assoc, i, e]
  rwa [← this k, u, mul_zero] at q'
end
theorem nn_uni {G : Type} [Group G] (r : G →* Matrix (Fin n) (Fin n) F) (u : ∀ g, IsNilpotent (r g - 1)) (Q : Matrix (Fin n) (Fin n) F → Prop) (z : ¬ Q 0) (o : Q 1) :
    ∃ y, Q y ∧ ∀ g, ¬ Q (y * (r g - 1)) := by
  have s : ∀ g, r g - 1 ∈ Submodule.span F (Set.range fun g => r g - 1) := fun g => Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨y, q, h⟩ := nn_min (I := Submodule.span F (Set.range fun g => r g - 1)) (fun a x b w => by
    refine SetLike.le_def.1 ?_ (Submodule.mul_mem_mul x w)
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    have : (r g - 1) * (r k - 1) = r (g * k) - 1 - (r g - 1) - (r k - 1) := by rw [map_mul]; noncomm_ring
    exact Set.mem_of_eq_of_mem this (sub_mem (sub_mem (s _) (s _)) (s _))) (fun a x => (Submodule.span_le (p := LinearMap.ker (traceLinearMap (Fin n) F F))).2 (by
      rintro _ ⟨g, rfl⟩
      exact (isNilpotent_trace_of_isNilpotent (u g)).eq_zero) x) Q z o
  exact ⟨y, q, fun g => h _ (s g)⟩
omit [CharZero F] in
theorem nn_sc {a b : F} (h : IsNilpotent (a • (1 : Matrix (Fin n) (Fin n) F) - b • 1)) : a • (1 : Matrix (Fin n) (Fin n) F) = b • 1 := by
  obtain ⟨k, e⟩ := h
  rw [← sub_smul, _root_.smul_pow, one_pow] at e
  rcases smul_eq_zero.1 e with z | z
  · rw [sub_eq_zero.1 (pow_eq_zero_iff'.1 z).1]
  · rw [z, smul_zero, smul_zero]
end ProPGrothendieck.SO.S
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions (bc cH se_holds₂)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
theorem nn_cc : Continuous ((cyclotomicScalarMatrix p n).comp ((padicInertiaSubgroup p).subtype.comp H.subtype)) := continuous_cyclotomicScalarMatrix.comp (continuous_subtype_val.comp continuous_subtype_val)
theorem cyclotomicScalarMatrix_inertia_weight_one : SurfaceGroupOuterActions.IsSenOperator ((cyclotomicScalarMatrix p n).comp ((padicInertiaSubgroup p).subtype.comp H.subtype)) 1 := ⟨1, .of_forall fun y l _ b => by
  rw [exp_smul_one_matrix_eq, b, Units.val_one, Matrix.map_one (fun x : ℂ_[p] => y.1 • x) (smul_zero _) (smul_one _)]
  exact congrArg (· * 1) (bc_cyclotomicScalarMatrix _)⟩
theorem nn_sl (s : padicInertiaSubgroup p) (B : Matrix (Fin n) (Fin n) ℚ_[p]) (x : Fin n → ℂ_[p]) : (fun i => s • (bc B *ᵥ x) i) = bc B *ᵥ fun i => s • x i := funext fun i =>
  (map_sum (MulSemiringAction.toRingHom _ ℂ_[p] s.1) (fun j => algebraMap ℚ_[p] ℂ_[p] (B i j) * x j) Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => (smul_mul' s.1 _ (x j)).trans (congrArg (· * s.1 • x j) (padicAbsGalois_smul_algebraMap s.1 (B i j))))
theorem nn_one (hp : p ≠ 2) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (ν : H →* Matrix (Fin n) (Fin n) ℚ_[p]) (c : Continuous ν) {Θ} (sn : SurfaceGroupOuterActions.IsSenOperator ν Θ) (d : Θ * Θ = Θ)
    {G : Type} [Group G] (r : G →* Matrix (Fin n) (Fin n) ℚ_[p]) (u : ∀ g, IsNilpotent (r g - 1)) (h : ∀ᶠ s : H in 𝓝 1, ∃ g, ν s = cyclotomicScalarMatrix p n s.1.1 * r g) : Θ = 1 := by
  obtain ⟨T, -, se⟩ := se_holds₂ p H hp o
  obtain ⟨U, hU⟩ := (se _ ν c).2
  rw [← ((se _ ν c).1 _).1 sn] at hU
  have key : ∀ w : Fin n → ℂ_[p], (∀ s ∈ U, bc (ν s) *ᵥ (fun i => s.1 • w i) = zC p (cH s) ^ (0 : ℤ) • w) → w = 0 := fun w k => by
    by_contra w0
    obtain ⟨y, q, z⟩ := nn_uni r u (fun y => bc y *ᵥ w ≠ 0) (by simp) (by simpa using w0)
    have := SurfaceGroupOuterActions.C.senEigenvectors_of_senTheoryOnInertia se_holds₂ p H _ _ 1 0 (bc y *ᵥ w) hp o nn_cc cyclotomicScalarMatrix_inertia_weight_one (by
      filter_upwards [h, U.isOpen.mem_nhds U.one_mem] with s ⟨g, e⟩ m
      have a := nn_sl s.1 (y * (r g - 1)) w
      rw [not_not.1 (z g), show bc (y * (r g - 1)) = bc y * bc (r g) - bc y from by
        rw [mul_sub, mul_one]; exact (map_sub (algebraMap ℚ_[p] ℂ_[p]).mapMatrix ..).trans (congrArg (· - bc y) Matrix.map_mul), sub_mulVec,
        show (fun i => s.1 • (0 : Fin n → ℂ_[p]) i) = 0 from funext fun _ => smul_zero s.1, eq_comm, sub_eq_zero] at a
      have b := k s m
      rw [e, show bc (cyclotomicScalarMatrix p n s.1.1 * r g) = bc (cyclotomicScalarMatrix p n s.1.1) * bc (r g) from Matrix.map_mul, bc_cyclotomicScalarMatrix, zpow_zero, one_smul, smul_mul_assoc, one_mul, smul_mulVec] at b
      rw [nn_sl, zpow_zero, one_smul, ← a]
      conv_rhs => rw [← b]
      rw [mulVec_smul, mulVec_mulVec _ (bc y)]
      exact (congrArg (· *ᵥ _) (bc_cyclotomicScalarMatrix s.1.1)).trans (by rw [smul_mulVec, one_mulVec]))
    exact q (by simpa using this)
  rw [eq_comm, ← sub_eq_zero]
  refine ext_of_mulVec_single fun i => ?_
  rw [zero_mulVec]
  exact (Submodule.span_le (p := ⊥)).2 (fun w k => key w k) (hU 0 _ (by rw [mulVec_mulVec, mul_sub, d, mul_one, sub_self, zero_mulVec, Int.cast_zero, zero_smul]))
end ProPGrothendieck.SO.S
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SO.F
theorem nn_ker {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {A : Finset Ω} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {D : Subgroup E}
    (ov : HasOpenGeometricImage A ϖ D) {n} {μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]} (bm : IsCoverHomologyQuotient A ϖ D μ) {e} (m : ϖ e ∈ Ge _) : ∃ N ≠ 0, μ (e ^ N) = 1 := by
  obtain ⟨-, P, f, -, sp, b⟩ := bm
  obtain ⟨-, -, -, nD, -, ix⟩ := ov
  have := P.isNormal'
  have nM : (D ⊓ P.toSubgroup).Normal := inferInstance
  have one : ∀ e, (∀ d ∈ D ⊓ P.toSubgroup, f (e * d * e⁻¹) = f d) → μ e = 1 := fun e h => by
    have := (Submodule.span_le (s := f '' ↑(D ⊓ P.toSubgroup)) (p := LinearMap.ker (toLin' (μ e - 1)))).2 (by
      rintro _ ⟨d, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, toLin'_apply, sub_mulVec, one_mulVec, ← (b d x).2.1, h d x, sub_self])
    rw [sp, top_le_iff, LinearMap.ker_eq_top] at this
    exact sub_eq_zero.1 (toLin'.map_eq_zero_iff.1 this)
  obtain ⟨N, N0, -, ⟨d, x, y⟩, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ix m
  have := Subgroup.quotient_finite_of_isOpen P.toSubgroup P.isOpen
  obtain ⟨M, M0, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := P.toSubgroup) Subgroup.index_ne_zero_of_finite d
  have k : μ (e ^ N * d⁻¹) = 1 := by
    have z : ϖ (e ^ N * d⁻¹) = 1 := by rw [map_mul, map_inv, map_pow, y, mul_inv_cancel]
    generalize e ^ N * d⁻¹ = g at z
    refine one g fun t u => ?_
    have v := mul_mem (nM.conj_mem t u g) (inv_mem u)
    have := (b _ v).1 t u
    rwa [inv_mul_cancel_right, (b _ v).2.2 (by
      obtain ⟨m, o⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
      refine ⟨m, o, fun y z' l => ?_⟩
      rw [show ϖ (g * t * g⁻¹ * t⁻¹) = 1 by simp [z]] at l
      rw [Subtype.ext l, sub_self]
      exact zero_mem _), zero_add] at this
  refine ⟨N * M, mul_ne_zero N0.ne' M0.ne', ?_⟩
  rw [pow_mul, map_pow, ← inv_mul_cancel_right (e ^ N) d, map_mul, k, one_mul, ← map_pow]
  have v : d ^ M ∈ D ⊓ P.toSubgroup := ⟨pow_mem x M, w⟩
  refine one _ fun t u => ?_
  have := (b _ (nM.conj_mem t u (d ^ M))).1 _ v
  rw [inv_mul_cancel_right, (b _ v).1 t u, add_comm] at this
  exact (add_right_cancel this).symm
theorem nn_of (pf : IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure) (hp : IR.SingleIrreducibleLayer.RamifiedPlaceExists) (ht : HodgeTateWeightsZeroOne₂) (sf : G.SPf) : NN := by
  intro p _ K Ω E _ _ _ _ _ A _ _ _ _ ϖ D h2 pt td ov n μ bm nil
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨x, cx, hx⟩ : ∃ x : E →* ℚ_[p], Continuous x ∧ ∀ e, x e = ((cy p A ϖ e : ℤ_[p]) : ℚ_[p]) :=
    ⟨PadicInt.Coe.ringHom.toMonoidHom.comp ((Units.coeHom _).comp (((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ Ω)).comp ϖ)),
      continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp ((cyclotomicCharacter.continuous p _ Ω).comp ov.1)), fun _ => rfl⟩
  simp only [← hx] at nil ⊢
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 nil)
  replace k : ∀ e ∈ U.toSubgroup, IsNilpotent (μ e - x e • 1) := fun e o => interior_subset (s := {e | IsNilpotent (μ e - x e • 1)}) (k o)
  have oU : IsOpen (U.toSubgroup : Set E) := U.isOpen
  generalize U.toSubgroup = U at k oU
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have xi : ∀ e, x e⁻¹ * x e = 1 := fun e => by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨r, cr, hr⟩ : ∃ r : U →* Matrix (Fin n) (Fin n) ℚ_[p], Continuous r ∧ ∀ e, r e = x e.1⁻¹ • μ e :=
    ⟨⟨⟨fun e => x e.1⁻¹ • μ e, by simp⟩, fun a b => by
      show x (a.1 * b.1)⁻¹ • μ (a.1 * b.1) = x a.1⁻¹ • μ a * x b.1⁻¹ • μ b
      rw [_root_.mul_inv_rev, map_mul, map_mul, smul_mul_smul_comm, mul_comm (x _)]⟩,
      (cx.comp continuous_subtype_val.inv).smul (bm.1.comp continuous_subtype_val), fun _ => rfl⟩
  have mr : ∀ e : U, μ e = x e • r e := fun e => by rw [hr, smul_smul, mul_comm, xi, one_smul]
  have u : ∀ e, IsNilpotent (r e - 1) := fun e => by
    have := (k e e.2).smul (x e.1⁻¹)
    rwa [smul_sub, smul_smul, xi, one_smul, ← hr] at this
  have sc : ∀ (e : U) (a : ℚ_[p]), μ e = a • 1 → r e = 1 := fun e a h => by
    rw [hr, h, nn_sc (h ▸ k e e.2), smul_smul, xi, one_smul]
  suffices h : ∀ e, r e = 1 by
    filter_upwards [oU.mem_nhds U.one_mem] with e m
    rw [mr ⟨e, m⟩, h]
  by_contra! ne
  obtain ⟨y, ⟨g, q⟩, z⟩ := nn_uni r u (fun y => ∃ g, y * (r g - 1) ≠ 0) (by simp) (ne.imp fun g h => by rwa [one_mul, sub_ne_zero])
  obtain ⟨i, j, q⟩ : ∃ i j, (y * (r g - 1)) i j ≠ 0 := by
    by_contra! w
    exact q (Matrix.ext w)
  have ad : ∀ a b, (y * (r (a * b) - 1)) i j = (y * (r a - 1)) i j + (y * (r b - 1)) i j := fun a b => by
    rw [← Matrix.add_apply, ← add_zero (y * _ + _), ← not_not.1 (not_exists.1 (z a) b), map_mul]
    refine congrFun (congrFun (?_ : (_ : Matrix (Fin n) (Fin n) ℚ_[p]) = _) i) j
    noncomm_ring
  have fi : ∀ a, ∀ N ≠ 0, r (a ^ N) = 1 → (y * (r a - 1)) i j = 0 := fun a N N0 h => by
    have : ∀ t : ℕ, (y * (r (a ^ t) - 1)) i j = t * (y * (r a - 1)) i j := fun t => by
      induction t with
      | zero => simp
      | succ t w => rw [pow_succ, ad, w, Nat.cast_succ, add_one_mul]
    have := this N
    rw [h, sub_self, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 N0)
  obtain ⟨ρ, c, rs, fd⟩ := IR.SingleIrreducibleLayer.exists_restriction_algebraicClosure_open_image (adjoin K (A : Set Ω)) ⟨A, rfl⟩
  obtain ⟨ι, e, fι, ine, le⟩ := nn_desc pf hp h2 pt ((ρ.comp ϖ).comp U.subtype) ((c.comp ov.1).comp continuous_subtype_val) (nn_fd ρ c fd ϖ ov.1 ov.2.1 U oU)
    (fun a => (y * (r a - 1)) i j) ((continuous_const.mul (cr.sub continuous_const)).matrix_elem i j) ad (fun a h => by
      obtain ⟨N, N0, w⟩ := nn_ker ov bm (e := a.1) ((_root_.mem_fixingSubgroup_iff _).2 fun t m =>
        (rs (ϖ a) ⟨t, mem_algebraicClosure_iff.2 m⟩).symm.trans (congrArg Subtype.val (DFunLike.congr_fun h _)))
      exact fi a N N0 (sc _ 1 (w.trans (one_smul _ _).symm))) g q
  obtain ⟨H, ν, Θ, V, o, cν, sn, d, cm⟩ := ht p K Ω E A ϖ D h2 pt td ov n μ ι bm fι
  replace cm : ∀ a ∈ V, ∀ s : H, (∀ t, ι (ρ (ϖ a) t) = s.1.1 (ι t)) → μ a = ν s := fun a m s h => cm a m s fun t w l => by
    rw [← h, show w = ρ (ϖ a) t from Subtype.ext (l.trans (rs _ _).symm)]
  obtain rfl : Θ = 1 := by
    have oW : IsOpen ((U ⊓ V.toSubgroup : Subgroup E) : Set E) := oU.inter V.isOpen
    have : CompactSpace (U ⊓ V.toSubgroup : Subgroup E) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oW).isCompact
    refine nn_one h2 o ν cν sn d r u ?_
    filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) (1 : padicAbsGaloisGroup p) rfl
      (nn_lift _ ((c.comp ov.1).comp continuous_subtype_val) (nn_fd ρ c fd ϖ ov.1 ov.2.1 _ oW) ι fι)] with s ⟨a, h⟩
    refine ⟨⟨a.1, a.2.1⟩, ?_⟩
    have ch : cy p A ϖ a.1 = padicCyclotomicChar s.1.1 := (CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) (ρ (ϖ a.1)).toRingEquiv (ϖ a.1).toRingEquiv (rs (ϖ a.1))).trans
      (CurvesBelowTowersStatements.chi_eq p ι (ρ (ϖ a.1)).toRingEquiv s.1.1.toRingEquiv h).symm
    rw [← cm a.1 a.2.2 s h, mr ⟨a.1, a.2.1⟩, hx, ch, Algebra.smul_def]
    rfl
  obtain ⟨σ, mσ, hσ⟩ := IR.J2.exists_padicInertia_extending_inertial_embedding ι (ι.comp (ρ (ϖ e.1)).toRingEquiv.toRingHom) ine
  have pw : ∀ (N : ℕ) t, ι (ρ (ϖ (e.1 ^ N)) t) = (σ ^ N) (ι t) := fun N => by
    induction N with
    | zero => simp
    | succ N w => intro t; rw [pow_succ, pow_succ, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, w, hσ]; rfl
  have := Subgroup.quotient_finite_of_isOpen H o
  have := Subgroup.quotient_finite_of_isOpen V.toSubgroup V.isOpen
  obtain ⟨a, a0, -, ma⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H) Subgroup.index_ne_zero_of_finite ⟨σ, mσ⟩
  obtain ⟨b, b0, -, mb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := V.toSubgroup) Subgroup.index_ne_zero_of_finite e.1
  let s : H := ⟨⟨σ, mσ⟩ ^ (a * b), by rw [pow_mul]; exact pow_mem ma b⟩
  obtain ⟨N, N0, w⟩ := G.exists_pow_eq_of_senOperator_eq sf h2 o ν _ cν nn_cc sn cyclotomicScalarMatrix_inertia_weight_one s
  rw [← cm (e.1 ^ (a * b)) (by rw [pow_mul']; exact pow_mem mb a) s (pw _), ← map_pow, ← map_pow, ← pow_mul] at w
  exact le (fi e (a * b * N) (mul_ne_zero (mul_ne_zero a0.ne' b0.ne') N0) (sc _ _ (w.trans (Algebra.algebraMap_eq_smul_one (A := Matrix (Fin n) (Fin n) ℚ_[p]) ((padicCyclotomicChar (s ^ N).1.1 : ℤ_[p]) : ℚ_[p])))))
end ProPGrothendieck.SO.S
