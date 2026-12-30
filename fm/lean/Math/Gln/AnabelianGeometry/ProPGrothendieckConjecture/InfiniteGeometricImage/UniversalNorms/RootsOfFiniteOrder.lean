import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.MonicFamily
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Multiplicative Filter Matrix Module
open Polynomial hiding funext
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
section
variable {F Z I : Type} [Field F] [AddCommGroup Z] [Module F Z] [Fintype I] [DecidableEq I] {K : End F Z} (a : F)
theorem charpoly_eval_eq_sub_mul_det {J : Matrix I I F} {r : I → F} {δ : F} (r0 : r ≠ 0) (h : r ᵥ* J = δ • r) (e : Z →ₗ[F] I → F) (i : Function.Injective e) (g : ∀ w, r ⬝ᵥ w = 0 ↔ w ∈ LinearMap.range e) (k : ∀ z, e (K z) = J *ᵥ e z) :
    J.charpoly.eval a = (a - δ) * LinearMap.det (a • 1 - K) := by
  have v : ∀ w, toLin' (scalar I a - J) w = a • w - J *ᵥ w := fun w => by ext; simp
  have q : finrank F ((I → F) ⧸ LinearMap.range e) = 1 := by
    rw [show LinearMap.range e = LinearMap.ker (dotProductBilin F F r) from Submodule.ext fun w => (g w).symm, (LinearMap.quotKerEquivOfSurjective _
      (LinearMap.surjective (fun z => r0 (dotProduct_eq_zero _ (DFunLike.congr_fun z))))).finrank_eq, finrank_self]
  have t : LinearMap.range e ≤ (LinearMap.range e).comap (toLin' (scalar I a - J)) := by rintro _ ⟨z, rfl⟩; exact ⟨a • z - K z, by rw [v, map_sub, map_smul, k]⟩
  rw [eval_charpoly, ← LinearMap.det_toLin', LinearMap.det_eq_det_mul_det _ _ t, mul_comm, ← LinearMap.det_conj _ (.ofInjective e i), show Submodule.mapQ _ _ _ t = (a - δ) • 1 from Submodule.linearMap_qext _ (LinearMap.ext fun w =>
    (Submodule.Quotient.eq _ (y := (a - δ) • w)).2 ((g _).1 (by rw [v]; simp only [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]; ring))), LinearMap.det_smul, q, map_one, mul_one, pow_one]
  refine congrArg _ (congrArg _ (LinearMap.ext ((LinearEquiv.ofInjective e i).surjective.forall.2 fun z => Subtype.ext ((v _).trans ?_))))
  simp [k]
theorem det_smul_sub_eq_sub_one_mul_det_quotient [Module.Finite F Z] {b : Z} (b0 : b ≠ 0) (h : K b = b) {W : Submodule F Z} (e : W = F ∙ b) {A : End F (Z ⧸ W)} (k : ∀ z, A (Submodule.Quotient.mk z) = Submodule.Quotient.mk (K z)) :
    LinearMap.det (a • 1 - K) = (a - 1) * LinearMap.det (a • 1 - A) := by
  subst e
  have v : ∀ w ∈ F ∙ b, (a • 1 - K) w = (a - 1) • w := fun w m => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m; simp [h, sub_smul, smul_sub, smul_comm a c]
  have t : F ∙ b ≤ (F ∙ b).comap (a • 1 - K) := fun w m => by rw [Submodule.mem_comap, v w m]; exact Submodule.smul_mem _ _ m
  rw [LinearMap.det_eq_det_mul_det _ _ t, show (a • 1 - K).restrict (p := F ∙ b) (q := F ∙ b) t = (a - 1) • 1 from LinearMap.ext fun w => Subtype.ext (v _ w.2),
    LinearMap.det_smul, finrank_span_singleton b0, map_one, mul_one, pow_one]
  exact congrArg _ (congrArg _ (Submodule.linearMap_qext _ (LinearMap.ext fun z => by simp [k])))
theorem exists_left_eigenvalue_dvd_charpoly {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (J : Matrix I I R) (r : I → R) {i} (i0 : r i ≠ 0) (cr : ∀ j, (r ᵥ* J) j * r i = (r ᵥ* J) i * r j) : ∃ δ, r ᵥ* J = δ • r ∧ X - C δ ∣ J.charpoly := by
  have ch : ∀ {R : Type} [CommRing R] [IsDomain R] (J : Matrix _ _ R) (r : I → R) δ, r i ≠ 0 → r ᵥ* J = δ • r → J.charpoly.IsRoot δ := fun J r δ a b => (eval_charpoly _ _).trans
    (exists_vecMul_eq_zero_iff.1 ⟨r, fun z => a (congrFun z i), by ext; simp [vecMul_sub, b]⟩)
  obtain ⟨δ, hδ⟩ : ∃ δ, r ᵥ* J = δ • r := by
    let ι := algebraMap R (FractionRing R)
    have ij : Function.Injective ι := IsFractionRing.injective _ _
    have i1 := (map_ne_zero_iff _ ij).2 i0
    have q : ∀ j, ι ((r ᵥ* J) j) = ι ((r ᵥ* J) i) / ι (r i) * ι (r j) := fun j => by rw [div_mul_eq_mul_div, ← map_mul, ← cr, map_mul, mul_div_cancel_right₀ _ i1]
    obtain ⟨δ, a⟩ := (IsIntegrallyClosed.isIntegral_iff (x := ι ((r ᵥ* J) i) / ι (r i))).1 ⟨_, J.charpoly_monic, by
      rw [← eval_map, ← charpoly_map]; exact ch _ (ι ∘ r) _ i1 (funext fun j => (RingHom.map_vecMul ι _ _ j).symm.trans (q j))⟩
    exact ⟨δ, funext fun j => ij ((q j).trans (by rw [← a]; exact (map_mul ι _ _).symm))⟩
  exact ⟨δ, hδ, dvd_iff_isRoot.2 (ch J r δ i0 hδ)⟩
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem proP_surfaceGroup₂ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
theorem u_as {T} (H : IR.ForallSurfaceGroupAutomorphisms T) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : T p Y.Q (In Y) := H p _ _ _ _ _ Y.odd proP_surfaceGroup₂ Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩)
theorem eigenvalue_pow_eq_one {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) {k : MulAut Y.Q} (ko : ∀ y, k y ∈ O ↔ y ∈ O) {n N} (g : IsUnipotentLogarithm O (k ^ (n : ℕ)) N) {c : O → ℂ_[p]} (cc : Continuous c) (ad : ∀ u v, c (u * v) = c u + c v) {a}
    (e : ∀ y : O, c ⟨_, (ko y).2 y.2⟩ = a * c y) {y} (c0 : c y ≠ 0) : a ^ n = 1 := by
  obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ o cc ad
  have e1 : ∀ y, l (k y) = a * l y := fun y => (em (y ∈ O)).elim (fun m => (l2 ⟨_, _⟩).trans ((e ⟨y, m⟩).trans (by rw [← l2]))) fun m => by rw [l1.2.1 _ m, l1.2.1 _ (mt (ko y).1 m), mul_zero]
  have e2 : ∀ n y, l ((k ^ n) y) = a ^ n * l y := fun n y => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', MulAut.mul_apply, e1, i, pow_succ', mul_assoc]
  obtain ⟨m, g, -⟩ := g
  have l0 : l ≠ 0 := fun z => c0 ((l2 y).symm.trans (congrFun z _))
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((smul_eq_zero.1 ((End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 (funext fun y => by simp [e2, sub_mul]), l0⟩ m).symm.trans (g l l1))).resolve_right l0))
theorem exists_character_for_roots (bf : BoundedFunctionRingProperties) (n : ℕ) : ∃ χ, IsUniversalCharacterBasis (p := p) (fun i : Unit × Fin n => (Pi.mulSingle i.2 (ofAdd 1) : Fin n → Multiplicative ℤ_[p])) χ ∧ ocK p (Fin n → Multiplicative ℤ_[p]) ∧
    ∀ (Ψ : ContinuousCharacterPoint p (Fin n → Multiplicative ℤ_[p])) (N : ℕ), ∃ Φ : ContinuousCharacterPoint p _, Φ.1 ^ p ^ N = Ψ.1 := by
  obtain ⟨f, uz⟩ := monicFamily_exists_ub (p := p)
  obtain ⟨χ, u⟩ := exists_isUniversalCharacterBasis_pi uz (Fin n)
  have := u.1
  have := u.2.1
  refine ⟨χ, by convert u; skip, ⟨fv_holds₂ u, fun y z ψ _ => by rw [show y = 1 from funext fun i => z (Pi.evalMonoidHom _ i) (continuous_apply i), map_one], (bf p _ _ _ χ u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2).2.1, fun y z => ?_⟩, fun Ψ N => ?_⟩
  · obtain ⟨j, a⟩ := Function.ne_iff.1 (show y ≠ 1 from fun e => z fun l _ => e ▸ map_one l)
    have : Nonempty (Fin n) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖((y i).toAdd : ℚ_[p])‖
    have c0 : ((y i).toAdd : ℚ_[p]) ≠ 0 := fun z => a (by simpa [z] using hi j)
    let t : Fin n → ℤ_[p] := fun j => ⟨((y j).toAdd : ℚ_[p]) / ((y i).toAdd : ℚ_[p]), by rw [norm_div]; exact div_le_one_of_le₀ (hi j) (norm_nonneg _)⟩
    refine ⟨t, Pi.evalMonoidHom _ i, (y i).toAdd, continuous_apply i, Subtype.ext (div_self c0), fun z => c0 (congrArg _ z), fun m c => .trans (congrArg m (funext fun j => Subtype.ext ?_))
      (map_ofAdd_mul_eq_of_eq (f := m.comp (.pi fun j => (AddMonoidHom.mulRight (t j)).toMultiplicative)) (g := .id _) (c.comp (continuous_pi fun j => (continuous_id.mul continuous_const : Continuous fun z : ℤ_[p] => z * t j)))
        continuous_id (a := 1) (congrArg m (funext fun j => one_mul (t j))) _)⟩
    rw [mul_one]; exact (mul_div_cancel₀ _ c0).symm
  obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter u
  choose η hη using fun i : Unit × Fin n => IsAlgClosed.exists_pow_nat_eq (E Ψ.1 (1 + MvPowerSeries.X i)) (pow_pos (Fact.out : p.Prime).pos N)
  obtain ⟨e, c, he⟩ := exists_continuous_eval_X_eq (zC p) SurfaceActionWeightCriterion.continuous_zC (fun z => (SenTheoryCharts.norm_zC₂ z).trans_le z.norm_le_one) (fun i => η i - 1) fun i => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := N) (by
    simpa [hη] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := E Ψ.1) (hE _ Ψ.2).1 (MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i))))
  replace c := c.comp u.2.2.2.1
  exact ⟨⟨e.toMonoidHom.comp χ, c⟩, MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ u (MonoidHom.eqLocus _ _) (isClosed_eq ((c.pow _).congr fun y => (MonoidHom.pow_apply (e.toMonoidHom.comp χ) _ _).symm) Ψ.2) fun i =>
    (MonoidHom.pow_apply ..).trans (.trans (by simp [u.2.2.2.2.1 i, he, hη]) ((hE _ Ψ.2).2 _)))⟩
set_option maxHeartbeats 800000 in
theorem rootsOfFiniteOrder_of (kz : SectionsFoxVectorsFibres) (bf : BoundedFunctionRingProperties) : UnipotentRoots := by
  intro p _ Y U B k N o st ⟨ck, kb⟩ lg vp
  classical
  obtain ⟨h, x, χ, u⟩ := u_as universalStatement_holds Y U o
  have ub := ub_of_uv proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨L, l1, l2, -, -, l5⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ ub.2.2.1 u.2.1
  rw [Sum.elim_comp_inl_inr] at l1
  have l4 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y : U, l y = ∑ i, zC p (L i y).toAdd * l (x i) := fun l a => mem_closed_subgroup_of_generators_mem₄ ub (MonoidHom.eqLocus (.mk' (fun y => ofAdd (l y)) fun u v => a.2.2 _ u.2 _ v.2)
    (.mk' (fun y => ofAdd (∑ i, zC p (L i y).toAdd * l (x i))) fun u v => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type, -ofAdd_sum])) (isClosed_eq (X := ℂ_[p]) (g := fun y => ∑ i, zC p (L i y).toAdd * l (x i)) (a.1.comp continuous_subtype_val)
      (continuous_finsetSum _ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (l1 i).1).mul continuous_const)) fun i => congrArg ofAdd (by simp [(l1 _).2, apply_ite (zC p), -Fintype.sum_sum_type])
  let S : Submodule ℤ_[p] (Fin h ⊕ Fin h → ℤ_[p]) := ⟨⟨⟨{v | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → ∑ i, zC p (v i) * l (x i) = 0}, fun a b l c d => by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a l c d, b l c d, add_zero]⟩, by simp⟩, fun c v a l d e => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a l d e, mul_zero]⟩
  have : Module.IsTorsionFree ℤ_[p] (_ ⧸ S) := .of_smul_eq_zero fun c => (Submodule.mkQ_surjective S).forall.2 fun v z => or_iff_not_imp_left.2 fun c0 => (Submodule.Quotient.mk_eq_zero _).2 fun l d e => by
    have := (Submodule.Quotient.mk_eq_zero S).1 z l d e
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (by rwa [← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero])
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := _ ⧸ S)
  obtain ⟨π, cπ, sπ, kπ⟩ : ∃ π : U →* Fin n → Multiplicative ℤ_[p], Continuous π ∧ Function.Surjective π ∧ B.subgroupOf U = π.ker := ⟨.mk' (fun y => (b.equivFun.toLinearMap ∘ₗ S.mkQ) fun i => (L i y).toAdd)
    fun u v => (congrArg _ (funext fun i => map_mul (L i) u v)).trans (map_add (b.equivFun.toLinearMap ∘ₗ S.mkQ) (fun i => (L i u).toAdd) fun i => (L i v).toAdd), (b.equivFun.toLinearMap ∘ₗ S.mkQ).continuous_on_pi.comp (continuous_pi fun i => continuous_toAdd.comp (l1 i).1),
    (b.equivFun.surjective.comp (Submodule.mkQ_surjective S)).comp (f := fun y i => (L i y).toAdd) fun v => (l2 v).imp fun _ => funext, Subgroup.ext fun y => (st y).trans ((and_iff_right y.2).trans
      (.trans (.trans (forall₂_congr fun l a => by rw [l4 l a]) (Submodule.Quotient.mk_eq_zero S).symm) b.equivFun.map_eq_zero_iff.symm))⟩
  rcases n with _ | n
  · exact ⟨0, (·.elim0), fun _ ψ _ _ _ _ a b => (a (MonoidHom.ext fun y => b (kπ.ge (Subsingleton.elim _ _)))).elim⟩
  obtain ⟨χ', uv, ok, rt⟩ := exists_character_for_roots (p := p) bf (n + 1)
  obtain ⟨-, ⟨_, _⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ ok.1
  obtain ⟨-, z2, z3⟩ := u_as kz Y U h x χ _ u ok.1 ((uc p _).comp π) ⟨π, 1, cπ, .const 1, fun _ _ => (mul_one _).symm⟩
  choose α _ hα using z2
  replace z3 := fun Ψ => (z3 Ψ (Ψ.1.comp π) rfl).2.2
  let κ : U →* U := (k.toMonoidHom.comp U.subtype).codRestrict U fun y => (kb y).1.2 y.2
  have kz : ∀ (Ψ : ContinuousCharacterPoint p _), (∀ y, Ψ.1.comp π (κ y) = Ψ.1.comp π y) ∧ ∀ c ∈ ContinuousTwistedCocycles (Ψ.1.comp π), c ∘ κ ∈ ContinuousTwistedCocycles (Ψ.1.comp π) := fun Ψ =>
    have a := fun y : U => congrArg Ψ.1 (show π (κ y) = π y by simpa [mul_inv_eq_one] using kπ.le (show κ y * y⁻¹ ∈ _ from (kb y).2 y.2))
    ⟨a, fun _ => comp_mem_continuousTwistedCocycles₂ ((ck.comp continuous_subtype_val).subtype_mk _) (map_mul κ) a⟩
  let J := of fun i => α (κ (x i))
  let r := symplecticRow (((uc p _).comp π) ∘ x - 1)
  have vr : ∀ Ψ : ContinuousCharacterPoint p _, vl Ψ ∘ r = symplecticRow (Ψ.1.comp π ∘ x - 1) := fun Ψ => funext (by rintro (i | i) <;> rfl)
  have r0 : ∀ Ψ : ContinuousCharacterPoint p _, Ψ.1 ≠ 1 → vl Ψ ∘ r ≠ 0 := fun Ψ a z => a (MonoidHom.ext (sπ.forall.2 (mem_closed_subgroup_of_generators_mem₄ ub (Ψ.1.comp π).ker (isClosed_eq (Ψ.2.comp cπ) continuous_const) (by
    rintro (i | i)
    exacts [sub_eq_zero.1 (congrFun z (.inr i)), sub_eq_zero.1 (neg_eq_zero.1 (congrFun z (.inl i)))]))))
  let e := fun Ψ : ContinuousCharacterPoint p _ => LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles (Ψ.1.comp π)).subtype
  let K := fun Ψ : ContinuousCharacterPoint p _ => (LinearMap.funLeft ℂ_[p] ℂ_[p] κ).restrict (kz Ψ).2
  have e1 : ∀ Ψ, Function.Injective (e Ψ) := fun Ψ => (injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (funext fun y => (hα y Ψ c c.2).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun z i)))
  have e2 : ∀ Ψ w, vl Ψ ∘ r ⬝ᵥ w = 0 ↔ w ∈ LinearMap.range (e Ψ) := fun Ψ w => by rw [vr, ← mu_eq_symplecticRow_dotProduct, z3]; exact ⟨fun ⟨c, a, b⟩ => ⟨⟨c, a⟩, b⟩, fun ⟨c, a⟩ => ⟨c, c.2, a⟩⟩
  have e3 : ∀ Ψ c, e Ψ (K Ψ c) = J.map (vl Ψ) *ᵥ e Ψ c := fun Ψ c => funext fun i => hα _ Ψ c c.2
  have fi := fun Ψ => Module.Finite.of_injective _ (e1 Ψ)
  have n0 : ¬ killedByPadicCharacters p (Pi.mulSingle 0 (ofAdd 1) : Fin (n + 1) → Multiplicative ℤ_[p]) := fun z => by simpa using z (Pi.evalMonoidHom _ 0) (continuous_apply _)
  have := uv.1
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ FiniteOrderCharacters₂ p _, s _ ≠ 1 := by simpa using mt killedByPadicCharacters_of_finiteOrderCharacters n0
  obtain ⟨i, i0⟩ := Function.ne_iff.1 (show r ≠ 0 from fun z => r0 ⟨s, s1.continuous⟩ (fun z => s2 (DFunLike.congr_fun z _)) (by rw [z]; exact funext fun _ => map_zero _))
  have cr : ∀ j, (r ᵥ* J) j * r i = (r ᵥ* J) i * r j := fun j => VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => by
    obtain ⟨c, a⟩ := (e2 Ψ (Pi.single j (vl Ψ (r i)) - Pi.single i (vl Ψ (r j)))).1 (by simp [mul_comm])
    have := (e2 Ψ _).2 ⟨_, e3 Ψ c⟩
    rw [a, dotProduct_mulVec] at this
    simpa [RingHom.map_vecMul, sub_eq_zero] using this
  obtain ⟨δ, hδ, P, hP⟩ := exists_left_eigenvalue_dvd_charpoly J r i0 cr
  have pv : ∀ Ψ : ContinuousCharacterPoint p _, Ψ.1 ≠ 1 → ∀ a, (P.map (vl Ψ)).eval a = LinearMap.det (a • 1 - K Ψ) := fun Ψ z a => by
    rw [show P.map (vl Ψ) = (K Ψ).charpoly from mul_left_cancel₀ (X_sub_C_ne_zero (vl Ψ δ)) (Polynomial.funext fun a => ?_), LinearMap.eval_charpoly]
    · rfl
    have := charpoly_eval_eq_sub_mul_det a (r0 Ψ z) (δ := vl Ψ δ) (funext fun j => (RingHom.map_vecMul _ _ _ j).symm.trans (by simp [hδ])) _ (e1 Ψ) (e2 Ψ) (e3 Ψ)
    rw [charpoly_map, hP] at this
    simpa [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, -mul_eq_mul_left_iff] using this
  obtain ⟨M, hM⟩ := monic_family_roots_isOfFinOrder bf uv ok n0 (fun t N a => by
    choose s hs using fun i => a (Pi.evalMonoidHom _ i) (continuous_apply i)
    exact ⟨s, funext fun i => .trans (show (p ^ N) • s i = _ by simp) (hs i).symm⟩) rt ((monic_X_sub_C δ).of_mul_monic_left (by rw [← hP]; exact J.charpoly_monic)) (fun a z => by
      obtain ⟨w, w0, v⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ _).symm.trans (z.dvd ((Polynomial.map_dvd _ (Dvd.intro_left _ hP.symm)).trans (charpoly_map J _).symm.dvd)))
      obtain ⟨c, rfl⟩ := (e2 ⟨1, continuous_const⟩ w).1 (by rw [vr]; simp [← mu_eq_symplecticRow_dotProduct, SurfaceGroupOuterActions.mu])
      obtain ⟨j, w0⟩ := Function.ne_iff.1 w0
      have := e1 _ (a₂ := a • c) ((e3 _ c).trans (funext fun i => .symm (by simpa [sub_mulVec, sub_eq_zero] using congrFun v i)))
      simpa using eigenvalue_pow_eq_one o (fun y => (kb y).1) (n := 1) (by rwa [pow_one]) (mem_Zc_iff_continuous_cocycle.1 c.2).1 (by simpa using (mem_Zc_iff_continuous_cocycle.1 c.2).2) (congrFun (congrArg Subtype.val this)) w0) fun Ψ q z a v => by
    obtain ⟨⟨c, m⟩, v, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.1 ((pv Ψ z a).symm.trans v))
    replace v : ∀ y, c (κ y) = a * c y := congrFun (congrArg Subtype.val (sub_eq_zero.1 v)).symm
    obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 m
    obtain ⟨O, le, cr⟩ := exists_cr_le_of_sf proP_surfaceGroup₂ Y.sf (O := (Ψ.1.comp π).ker.map U.subtype) (o.isOpenMap_subtype_val _ ((q.comp_continuous cπ).isOpen_fiber 1))
    obtain ⟨j, N, g⟩ := vp O cr
    have le' := le.trans (Subgroup.map_subtype_le _)
    refine ⟨j, by_contra fun na => ?_⟩
    have z1 : ∀ y : O, c (Subgroup.inclusion le' y) = 0 := fun y => by_contra fun w => na (eigenvalue_pow_eq_one cr.1 (fun y => ⟨fun m => by
      simpa using cr.2 k⁻¹ (ck.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)) _ m, cr.2 k ck y⟩) g (c := c ∘ Subgroup.inclusion le') (c1.comp (continuous_inclusion le')) (fun u v => by
        rw [Function.comp_apply, map_mul, c2, show Ψ.1.comp π _ = 1 from (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (le u.2), one_mul]; rfl) (fun y => v (Subgroup.inclusion le' y)) w)
    have : O.Normal := ⟨fun y m q => cr.2 (MulAut.conj q) (show Continuous fun y => q * y * q⁻¹ by fun_prop) y m⟩
    have := O.quotient_finite_of_isOpen cr.1
    have z2 : ∀ y, Ψ.1.comp π y = 1 → c y = 0 := fun y w => by
      have : ∀ n : ℕ, c (y ^ n) = n * c y := fun n => by
        induction n with
        | zero => simpa using twistedCocycle_one c2
        | succ n i => rw [pow_succ', c2, w, i]; push_cast; ring
      exact (mul_eq_zero.1 ((this _).symm.trans (z1 ⟨_, O.pow_index_mem y.1⟩))).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)
    obtain ⟨y, w⟩ := Function.ne_iff.1 (mt Subtype.ext c0)
    have t : Ψ.1.comp π (κ y * y⁻¹) = 1 := by rw [map_mul, (kz Ψ).1, ← map_mul, mul_inv_cancel, map_one]
    have := c2 (κ y * y⁻¹) y
    rw [inv_mul_cancel_right, z2 _ t, t, zero_add, v] at this
    exact na (by rw [mul_right_cancel₀ w this, one_pow])
  have d2 := fun (Ψ : ContinuousCharacterPoint p _) (z : Ψ.1 ≠ 1) a A => det_smul_sub_eq_sub_one_mul_det_quotient (K := K Ψ) (A := A) a (b := ⟨_, character_sub_one_mem_Zc (Ψ.2.comp cπ)⟩) (fun w => z (MonoidHom.ext (sπ.forall.2 fun y => sub_eq_zero.1 (congrFun (congrArg Subtype.val w) y))))
    (Subtype.ext (funext fun y => congrArg (· - 1) ((kz Ψ).1 y))) (W := (TwistedCoboundaries (Ψ.1.comp π)).submoduleOf _) (Submodule.ext fun c => (Submodule.mem_span_singleton.trans ((exists_congr fun _ => Subtype.ext_iff).trans Submodule.mem_span_singleton.symm)).symm)
  have ev : ∀ (M : Multiset _) (Ψ : ContinuousCharacterPoint p (Fin (n + 1) → Multiplicative ℤ_[p])) a, (M.map fun t => X - C (Ψ.1 t)).prod.eval a = (M.map (a - Ψ.1 ·)).prod := fun M Ψ a => by simp [eval_multiset_prod]
  obtain ⟨t, m, t1⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (show r i * (M.map (1 - uc p _ ·)).prod = 0 from VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left, map_multiset_prod, Multiset.map_map]
    intro w
    have z : Ψ.1 ≠ 1 := fun z => w ((congrFun (vr Ψ) i).trans (by cases i <;> simp [symplecticRow, z]))
    refine (ev M Ψ 1).symm.trans ?_
    rw [← hM, pv Ψ z, d2 Ψ z 1 (Submodule.mapQ _ _ (K Ψ) fun c => by
      refine fun m => let ⟨s, e⟩ := Submodule.mem_span_singleton.1 m; Submodule.mem_span_singleton.2 ⟨s, funext fun y => .trans ?_ (congrFun e (κ y))⟩
      simp only [Pi.smul_apply, (kz Ψ).1]) fun _ => rfl, sub_self, zero_mul])).resolve_left i0))
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem m
  simp only [Multiset.map_cons, Multiset.prod_cons] at hM
  obtain ⟨M⟩ := M
  refine ⟨_, fun j => Function.surjInv sπ (M.get j), fun k' ψ A a hk c z kψ on => ?_⟩
  obtain rfl : k' = κ := funext fun y => Subtype.ext (hk y)
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Pt p _, ψ = Φ.comp π := ⟨(QuotientGroup.lift _ ψ (kπ.ge.trans kψ)).comp (QuotientGroup.quotientKerEquivOfSurjective π sπ).symm.toMonoidHom,
    MonoidHom.ext fun y => congrArg (QuotientGroup.lift _ ψ (kπ.ge.trans kψ)) ((QuotientGroup.quotientKerEquivOfSurjective π sπ).symm_apply_apply y).symm⟩
  let Ψ : ContinuousCharacterPoint p _ := ⟨Φ, (cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff.2 c⟩
  replace z : Ψ.1 ≠ 1 := fun w => z (congrArg (·.comp π) w)
  have := fi Ψ
  have : Module.Free ℂ_[p] (IR.TwistedFirstCohomology (Φ.comp π)) := .of_divisionRing _ _
  refine ((LinearMap.eval_charpoly A a).symm.trans (congrArg _ (mul_left_cancel₀ (X_sub_C_ne_zero 1) (Polynomial.funext fun a => ?_)))).trans ((ev M Ψ a).trans (by simpa [Function.surjInv_eq, Ψ] using (Fin.prod_univ_fun_getElem M (a - Φ ·)).symm))
  have := (pv Ψ z a).trans (d2 Ψ z a A fun c => let ⟨_, u, v⟩ := on c; v.trans (congrArg _ (Subtype.ext u)))
  rw [hM, show Ψ.1 t = 1 from congrArg (vl Ψ) (sub_eq_zero.1 t1).symm] at this
  exact .trans (by rw [eval_mul, LinearMap.eval_charpoly, eval_sub, eval_X, eval_C]; rfl) this.symm
end ProPGrothendieck.SO.U
