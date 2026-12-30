import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.CharacterClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Module
open scoped Classical
section
variable {F K : Type} [Field F] [CharZero F] [Group K]
theorem exists_equiv_of_prod_sub_eq {r r' : ℕ} {u : Fin r → F} {v : Fin r' → F} (h : ∀ a, ∏ i, (a - u i) = ∏ j, (a - v j)) : ∃ e : Fin r ≃ Fin r', ∀ i, v (e i) = u i := by
  have : (Finset.univ.val.map u) = Finset.univ.val.map v := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Multiset.map u _), ← Polynomial.roots_multiset_prod_X_sub_C (Multiset.map v _)]
    exact congrArg _ (Polynomial.funext fun a => by simpa [Polynomial.eval_prod, -Fin.univ_val_map] using h a)
  exact ⟨_, Equiv.ofFiberEquiv_map fun z => Fintype.equivOfCardEq (by
    have := congrArg (Multiset.count z) this
    rw [Multiset.count_map, Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := z)]; exact this)⟩
theorem isNilpotent_quotient_rep_sub_one {V : Type} [AddCommGroup V] [Module F V] {ρ : K →* End F V} {W} (s) {c} (n : IsNilpotent (ρ c - 1)) : IsNilpotent (Representation.quotient ρ W s c - 1) :=
  isNilpotent_sub_one_of_pair_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ W) (fun _ _ => rfl) n
variable [IsAlgClosed F]
theorem triangular_characters_and_derivedSeries_le_ker (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : K →* End F V), finrank F V = n → ((∀ c ∈ commutator K, IsNilpotent (ρ c - 1)) → ∃ χ : Fin n → K →* F, ∀ k a, (a • 1 - ρ k).det = ∏ i, (a - χ i k)) ∧
    ((∀ c, IsNilpotent (ρ c - 1)) → derivedSeries K n ≤ ρ.ker) := by
  induction n with
  | zero => exact fun V _ _ _ ρ e => have := finrank_zero_iff.1 e; ⟨fun _ => ⟨![], by simp [LinearMap.det_eq_one_of_subsingleton]⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro V _ _ _ ρ e
    have := nontrivial_of_finrank_eq_succ e
    have d : ∀ x : V, x ≠ 0 → finrank F (V ⧸ F ∙ x) = n := fun x o => by have := (F ∙ x).finrank_quotient_add_finrank; rw [finrank_span_singleton o] at this; omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, o, m⟩ := exists_common_eigenvector_of_commutator_unipotent h
      choose μ m using m
      have s : ∀ k, F ∙ x ≤ (F ∙ x).comap (ρ k) := fun k => (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_singleton.2 ⟨_, (m k).symm⟩)
      obtain ⟨χ, q⟩ := (ih _ (Representation.quotient ρ _ s) (d x o)).1 fun c u => isNilpotent_quotient_rep_sub_one s (h c u)
      refine ⟨Fin.cons ⟨⟨μ, smul_left_injective F o (by simp [← m])⟩, fun a b => smul_left_injective F o (by simp only [← m, map_mul, End.mul_apply]; rw [m b, map_smul, m, smul_smul, mul_comm])⟩ χ, fun k a => ?_⟩
      rw [LinearMap.det_eq_det_mul_det (F ∙ x) (a • 1 - ρ k) fun v u => sub_mem (Submodule.smul_mem _ a u) (s k u), Fin.prod_univ_succ]
      refine congrArg₂ _ (.trans (congrArg LinearMap.det (a₂ := (a - μ k) • .id) (LinearMap.ext fun ⟨_, u⟩ => Subtype.ext ?_)) (by simp [finrank_span_singleton o])) (.trans (congrArg LinearMap.det (by exact Submodule.linearMap_qext _ rfl)) (q k a))
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 u
      simp [m, sub_smul, smul_comm t, smul_sub]
    obtain ⟨x, o, m⟩ := exists_fixed_vector_of_unipotent₂ h
    replace m : ∀ k, ∀ v ∈ F ∙ x, ρ k v = v := fun k v u => (Submodule.mem_span_singleton.1 u).elim fun t e => by rw [← e, map_smul, m]
    have q := (ih _ (Representation.quotient ρ _ fun k v u => show ρ k v ∈ _ from (m k v u).symm ▸ u) (d x o)).2 fun c => isNilpotent_quotient_rep_sub_one _ (h c)
    replace q : ∀ a, ∀ b ∈ derivedSeries K n, ∀ v, ρ a (ρ b v) = ρ b v - v + ρ a v := fun a b u v => by
      rw [← m a _ ((Submodule.Quotient.eq _).1 (DFunLike.congr_fun (q u) (Submodule.Quotient.mk v))), map_sub, sub_add_cancel]
    exact Subgroup.commutator_le.2 fun a u b w => show ρ _ = 1 by
      rw [commutatorElement_def, map_mul, map_mul, map_mul, show ρ a * ρ b = ρ b * ρ a from LinearMap.ext fun v => (q a b w v).trans (.trans (by abel) (q b a u v).symm)]; simp [← map_mul]
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem isNilpotent_sub_one_of_pow_prime_pow_congr_sq {I : Type} [Fintype I] [DecidableEq I] (j : ℕ) : ∀ M : Matrix I I ℤ_[p], (PadicInt.toZModPow 2).mapMatrix M = 1 → IsNilpotent (M ^ p ^ j - 1) → IsNilpotent (M - 1) := j.rec (by simp) fun j ih M e n => by
  obtain ⟨r, n⟩ := ih (M ^ p) (by rw [map_pow, e, one_pow]) (by rwa [← pow_mul, ← pow_succ'])
  have : (PadicInt.toZModPow 2).mapMatrix (∑ i ∈ Finset.range p, M ^ i - (p : Matrix I I ℤ_[p])) = 0 := by simp only [map_sub, map_sum, map_pow, e]; simp
  choose c q using fun a b => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow 2).le (congrFun (congrFun this a) b))
  have d : (∑ i ∈ Finset.range p, M ^ i).det ≠ 0 := by
    rw [show ∑ i ∈ Finset.range p, M ^ i = (p : ℤ_[p]) • (1 + (p : ℤ_[p]) • .of c) from Matrix.ext fun a b => (eq_add_of_sub_eq' (q a b)).trans (by simp [Matrix.natCast_apply, Matrix.one_apply, mul_add, sq, mul_assoc]), Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) fun z => by
      have := (PadicInt.toZMod.map_det _).symm.trans ((congrArg _ z).trans (map_zero _))
      rw [Nat.cast_smul_eq_nsmul, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)] at this; simp at this
  rw [← geom_sum_mul, Commute.mul_pow ((geom_sum_mul ..).trans (mul_geom_sum ..).symm)] at n
  exact ⟨r, ((Matrix.isRegular_of_isLeftRegular_det (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero d)).pow r).1 (n.trans (mul_zero _).symm)⟩
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U B : Subgroup Y.Q}
theorem Eo_pb_sub_one_pow_of_matrix {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x} (b : C.IsDualBasisOfForms U l x) {k : MulAut Y.Q} (c : Continuous k) (e : C.IsOpenInvariant k U) {m} (h : (C.mx l x k - 1) ^ m = 0) : EqOnHomology U ((pb k - 1) ^ m) 0 := by
  have := (C.Eo_aeval_pb_iff_aeval_matrix b c e ((Polynomial.X - 1) ^ m)).2 (by rw [map_pow, map_sub, Polynomial.aeval_X, map_one, ← map_one (zC p).mapMatrix, ← map_sub, ← map_pow, h, map_zero])
  rwa [map_pow, map_sub, Polynomial.aeval_X, map_one] at this
theorem isVirtuallySolubleOnLayers_of_forall_mem {G : Subgroup (MulAut Y.Q)} (c : ∀ k ∈ G, Continuous k) (v : ∀ k ∈ G, SO.U.PrimePowerUnipotentOnLayers k) : IsVirtuallySolubleOnLayers G := fun O o => by
  obtain ⟨h, x, l, -, b⟩ := C.exists_surface_generators_dual_basis Y o.1
  have e := fun k : G => C.Ke_of_Cr o (c k k.2)
  let M : G →* Matrix _ _ ℤ_[p] := ⟨⟨fun k => C.mx l _ k.1, b.one⟩, fun s t => b.mul (c _ s.2) (e s) _⟩
  let P := ((PadicInt.toZModPow 2).mapMatrix.toMonoidHom.comp M).toHomUnits.ker
  let φ := (Matrix.toLinAlgEquiv' (R := ℂ_[p]) (n := Fin h ⊕ Fin h)).toRingEquiv.toRingHom.comp (zC p).mapMatrix
  refine ⟨P, _, Subgroup.FiniteIndex.index_ne_zero, fun k m f u => sub_eq_zero.1 (by
    simpa using Eo_pb_sub_one_pow_of_matrix b (c _ k.1.2) (e k) (m := 1) (by
      rw [pow_one, sub_eq_zero]
      exact Matrix.map_injective C.zC_injective (Matrix.toLinAlgEquiv'.injective (((triangular_characters_and_derivedSeries_le_ker _ _ ((φ.toMonoidHom.comp M).comp P.subtype) rfl).2 (fun k => by
        obtain ⟨j, N, g⟩ := v _ k.1.2 O o
        simpa using (isNilpotent_sub_one_of_pow_prime_pow_congr_sq j (M k) (congrArg Units.val k.2) ⟨_, by rw [← map_pow]; exact F.t0_nil b (c _ (k.1 ^ _).2) (e _) g⟩).map φ) m).trans (map_one φ).symm))) f u)⟩
theorem exists_continuous_character_ker_eq (st : SO.U.IsSaturatedLatticePreimage U B) (o : IsOpen (U : Set Y.Q)) : ∃ ψ : U →* ℂ_[p], Continuous ψ ∧ ∀ y, ψ y = 1 ↔ y.1 ∈ B := by
  obtain ⟨h, x, χ, u⟩ := SO.U.u_as universalStatement_holds Y U o
  obtain ⟨n, π, c, -, k⟩ := F.t0_pi st u
  obtain ⟨w, w1, w2⟩ := HyperbolicCurves.exists_norm_le_one_linearIndependent_padicComplex (p := p) n
  let L (y : U) : ℂ_[p] := p * ∑ i, ((π y i).toAdd : ℚ_[p]) • w i
  have b : ∀ y, ‖L y‖ ≤ (p : ℝ)⁻¹ := fun y => by
    rw [norm_mul, norm_prime_padicComplex]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (norm_smul_le ..).trans (mul_le_one₀ (π y i).toAdd.2 (norm_nonneg _) ((norm_le_pi_norm w i).trans w1)))
  have E := fun y z => ((SenTheoryCharts.ex_holds₂ p ℂ_[p] Y.odd norm_one.le).1 _ _ (b y) (b z)).2
  have cL : Continuous L := continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp ((continuous_apply i).comp c)).smul continuous_const)
  have L1 : L 1 = 0 := by simp [L]
  refine ⟨⟨⟨fun y => NormedSpace.exp (L y), by simp [L1]⟩, fun y z => .trans (by simp [L, add_smul, Finset.sum_add_distrib, mul_add]) ((E y z).2 (.all _ _))⟩, continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2
    ((tendsto_iff_norm_sub_tendsto_zero.1 (cL.tendsto z)).congr fun y => (E y z).1.symm), fun y => ?_⟩
  have := (E y 1).1
  rw [L1, NormedSpace.exp_zero, sub_zero] at this
  refine sub_eq_zero.symm.trans (norm_eq_zero.symm.trans (.trans ((congrArg (· = 0) this).to_iff.trans norm_eq_zero) (⟨fun z => k.ge (funext fun i => Subtype.ext
    (Fintype.linearIndependent_iff.1 w2 _ ((mul_eq_zero.1 z).resolve_left (NeZero.ne _)) i)), fun m => by simp [L, show π y = 1 from k.le m]⟩ : L y = 0 ↔ _)))
end ProPGrothendieck.SO.A.U
