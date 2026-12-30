import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Module Polynomial ProPGrothendieck.IR ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem w2_tr {K V W : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (j : W →ₗ[K] V) (i : Function.Injective j) (s : End K V)
    (m : ∀ w, s (j w) ∈ j.range) (Q : K[X]) {b : K} (u : ∀ w, aeval s Q (j w) = b • j w) (h : ∀ v β, v ∉ j.range → s v - β • v ∈ j.range → Q.eval β = 0) :
    LinearMap.trace K V (aeval s Q) = b * finrank K W := by
  have := FiniteDimensional.of_injective j i
  obtain ⟨g, e⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have st : j.range ≤ j.range.comap s := by rintro _ ⟨w, rfl⟩; exact m w
  have q : ∀ (R : K[X]) v, j.range.mkQ (aeval s R v) = aeval (j.range.mapQ _ s st) R (j.range.mkQ v) := fun R v => by
    induction R using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | monomial n c =>
      simp only [aeval_monomial, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply, map_smul]
      rw [← Submodule.mapQ_pow]; rfl
  have z : LinearMap.trace K V (aeval s Q * (1 - j ∘ₗ g)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K (finBasis K V), Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
    refine Multiset.sum_eq_zero fun μ o => by_contra fun n => ?_
    obtain ⟨v, e1, e2⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots o)).exists_hasEigenvector
    rw [End.mem_eigenspace_iff] at e1
    have nv : j.range.mkQ v ≠ 0 := fun o => by
      obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 o
      exact e2 ((smul_eq_zero_iff_right n).1 (by simpa [show g (j w) = w from LinearMap.congr_fun e w] using e1.symm))
    have : Nontrivial (V ⧸ j.range) := nontrivial_of_ne _ _ nv
    have := End.hasEigenvalue_iff_mem_spectrum.1 (End.hasEigenvalue_of_hasEigenvector (f := aeval (j.range.mapQ _ s st) Q) (μ := μ) (x := j.range.mkQ v) ⟨End.mem_eigenspace_iff.2 (by
      rw [← q, ← map_smul, ← e1]
      exact (Submodule.Quotient.eq _).2 ⟨b • g v, by simp [u, mul_sub]⟩), nv⟩)
    rw [spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K _)] at this
    obtain ⟨β, b1, c⟩ := this
    obtain ⟨w, w1, w2⟩ := (End.hasEigenvalue_iff_mem_spectrum.2 b1).exists_hasEigenvector
    obtain ⟨w, rfl⟩ := j.range.mkQ_surjective w
    exact n (c.symm.trans (h w β (mt (Submodule.Quotient.mk_eq_zero _).2 w2) ((Submodule.Quotient.eq _).1 (End.mem_eigenspace_iff.1 w1))))
  rw [mul_sub, mul_one, show aeval s Q * (j ∘ₗ g) = b • (j ∘ₗ g) from LinearMap.ext fun v => by simp [u], map_sub, map_smul, LinearMap.trace_comp_comm', e, LinearMap.trace_id, sub_eq_zero] at z
  exact z
variable {F I : Type} [Group F] {O : Subgroup F} [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] {x : I → F} (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (fr : HyperbolicCurves.njF p x)
include hF fr
theorem w2_key [Fintype I] (cr : IsOpenCharacteristicSubgroup O) {s : MulAut F} (cs : Continuous s) {N : ℕ} (t : ∀ y, y⁻¹ * (s ^ N) y ∈ O) {P : ℂ_[p][X]} (a1 : ∀ i, ‖P.coeff i‖ ≤ 1)
    (h : ∀ (l : F → ℂ_[p]) β, IsZeroExtendedHom O l → l ≠ 0 → l ∘ s = β • l → P.eval (β ^ N) = 0) : ‖P.eval 1‖ ≤ ‖(O.index : ℂ_[p])‖ := by
  have := normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have := Fintype.ofFinite (F ⧸ O)
  have := QuotientGroup.discreteTopology cr.1
  have ke := (Ke_of_Cr cr cs).2
  let A : Submodule ℂ_[p] (F → ℂ_[p]) := ⟨⟨⟨{φ | Continuous φ ∧ ∀ o ∈ O, ∀ y, φ (o * y) + φ 1 = φ o + φ y}, fun a b => ⟨a.1.add b.1, fun o m y => by simp only [Pi.add_apply]; linear_combination a.2 o m y + b.2 o m y⟩⟩,
    continuous_const, by simp⟩, fun c _ a => ⟨a.1.const_smul c, fun o m y => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * a.2 o m y⟩⟩
  have mk o (m : o ∈ O) (y : F) : ((o * y : F) : F ⧸ O) = y := by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff o).2 m, one_mul]
  have ou (y : F) : ∃ o ∈ O, (y : F ⧸ O).out = o * y := ⟨_, Subgroup.Normal.mem_comm ‹_› (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), (inv_mul_cancel_right _ _).symm⟩
  let S : End ℂ_[p] A := (LinearMap.funLeft _ _ s).restrict fun φ m => ⟨m.1.comp cs, fun o n y => by simpa using m.2 _ ((ke o).2 n) (s y)⟩
  have Sp n φ : ((S ^ n) φ).1 = φ.1 ∘ ⇑(s ^ n) := n.rec rfl fun n q => by rw [pow_succ', pow_succ]; exact congrArg (· ∘ s) q
  let j : (F ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] A := (LinearMap.funLeft _ _ QuotientGroup.mk).codRestrict A fun ψ => ⟨(continuous_of_discreteTopology (f := ψ)).comp QuotientGroup.continuous_mk, fun o m y => by
    simp [mk o m, (QuotientGroup.eq_one_iff o).2 m, add_comm]⟩
  have jr (φ : A) (e : ∀ o ∈ O, φ.1 o = φ.1 1) : φ ∈ j.range := ⟨φ.1 ∘ Quotient.out, Subtype.ext (funext fun y => by
    obtain ⟨o, m, q⟩ := ou y
    exact (congrArg φ.1 q).trans (by linear_combination φ.2.2 o m y + e o m))⟩
  let ι : A →ₗ[ℂ_[p]] I × (F ⧸ O) → ℂ_[p] := (LinearMap.funLeft _ _ (fun z => z.2.out * x z.1) - LinearMap.funLeft _ _ fun z => z.2.out) ∘ₗ A.subtype
  have hι (φ : A) i (y : F) : ι φ (i, ↑y) = φ.1 (y * x i) - φ.1 y := by
    obtain ⟨o, m, q⟩ := ou y
    change φ.1 ((y : F ⧸ O).out * x i) - φ.1 (y : F ⧸ O).out = _
    rw [q, mul_assoc]; linear_combination φ.2.2 o m (y * x i) - φ.2.2 o m y
  choose d d1 d2 d3 using fun i => w1_ex hF fr cr.1 fun k γ => if (k, γ) = (i, 1) then 1 else 0
  have d0 i γ : d i 1 γ = 0 := by simpa using d2 i 1 1 γ
  let c (z : I × (F ⧸ O)) : A := ⟨fun y => zC p (d z.1 y z.2⁻¹), SurfaceActionWeightCriterion.continuous_zC.comp ((continuous_apply _).comp (d1 _)), fun o m y => by simp [d2, d0, (QuotientGroup.eq_one_iff o).2 m]⟩
  let e : A := ⟨1, continuous_const, by simp⟩
  have dc (φ : A) : ∑ z, ι φ z • c z = φ - φ.1 1 • e := Subtype.ext (funext fun y => by
    have := w1_c hF fr (φ - ∑ z, ι φ z • c z).2.1 (fun y i => by
      simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, c, d2, d3, map_add, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (i, ↑y) (f := fun z => ι φ z * zC p (ite _ _ _)) (fun z _ n => by rw [if_neg, map_zero, mul_zero]; exact fun o => n (Prod.ext (Prod.mk.inj o).1.symm (inv_mul_eq_one.1 (Prod.mk.inj o).2))) (by simp), hι]
      simp; ring) y
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, c, e, d0, map_zero, mul_zero, Finset.sum_const_zero, Pi.one_apply] at this ⊢
    linear_combination -this)
  let v : A →ₗ[ℂ_[p]] ℂ_[p] := LinearMap.proj 1 ∘ₗ A.subtype
  have := FiniteDimensional.of_injective (ι.prod v) ((injective_iff_map_eq_zero _).2 fun φ o => by simpa [show ι φ = 0 from congrArg Prod.fst o, show φ.1 1 = 0 from congrArg Prod.snd o] using (dc φ).symm)
  have tr n (t : ∀ y, y⁻¹ * (s ^ n) y ∈ O) : ∃ b, LinearMap.trace _ _ (S ^ n) = 1 + O.index * zC p b := by
    have := VirtuallySolubleAction.trace_matrix_eq_trace_sum_smulRight_mul ι c (S ^ n)
    rw [show ∑ z, (LinearMap.proj z ∘ₗ ι).smulRight (c z) = 1 - v.smulRight e from LinearMap.ext fun φ => by simpa [v] using dc φ, sub_mul, one_mul, map_sub,
      show v.smulRight e * S ^ n = v.smulRight e from LinearMap.ext fun φ => by simp [v, Sp], LinearMap.trace_smulRight] at this
    refine ⟨∑ i, d i ((s ^ n) (x i)) 1, (eq_add_of_sub_eq' this.symm).trans (congrArg _ ?_)⟩
    rw [Matrix.trace, Fintype.sum_prod_type, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun γ _ => ?_).trans ((Finset.sum_const (zC p (d i ((s ^ n) (x i)) 1))).trans (by simp [Subgroup.index])) 
    change ((S ^ n) _).1 _ - ((S ^ n) _).1 _ = _
    simp only [Sp, Function.comp, c, map_mul, d2, map_add, add_sub_cancel_left]
    rw [← QuotientGroup.eq.2 (t _), QuotientGroup.out_eq', inv_mul_cancel]
  have tN : ∀ k y, y⁻¹ * (s ^ (N * k)) y ∈ O := fun k => k.rec (by simp) fun k q y => by
    have := O.mul_mem (t y) (q ((s ^ N) y))
    rwa [mul_assoc, mul_inv_cancel_left, ← MulAut.mul_apply, ← pow_add, ← Nat.mul_succ] at this
  choose b hb using fun k => tr (N * k) (tN k)
  have fx (ψ : F ⧸ O → ℂ_[p]) : (S ^ N) (j ψ) = j ψ := Subtype.ext ((Sp _ _).trans (funext fun y => congrArg ψ (QuotientGroup.eq.2 (t y)).symm))
  have ev (R : ℂ_[p][X]) (ψ : F ⧸ O → ℂ_[p]) : aeval (S ^ N) R (j ψ) = R.eval 1 • j ψ := by
    induction R using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, eval_add, add_smul]
    | monomial n c =>
      have : ∀ n : ℕ, ((S ^ N) ^ n) (j ψ) = j ψ := fun n => n.rec rfl fun n q => by rw [pow_succ, Module.End.mul_apply, fx, q]
      simp only [aeval_monomial, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply, this, eval_monomial, one_pow, mul_one]
  have := w2_tr j (fun _ _ o => funext fun γ => γ.induction_on (congrFun (congrArg Subtype.val o))) S (fun ψ => jr _ fun o m => congrArg ψ ((QuotientGroup.eq_one_iff _).2 ((ke o).2 m) |>.trans (by simp)))
    (P.comp (X ^ N)) (b := P.eval 1) (fun ψ => by rw [aeval_comp, map_pow, aeval_X, ev]) fun φ β n ⟨ψ, q⟩ => by
    rw [eval_comp, eval_pow, eval_X]
    refine h (Set.indicator O (φ.1 · - φ.1 1)) β ⟨(IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen cr.1, cr.1⟩ (φ.2.1.sub continuous_const)), fun y m => Set.indicator_of_notMem m _, fun y a z b => ?_⟩
      (fun o => n (jr φ fun y m => sub_eq_zero.1 ((Set.indicator_of_mem m _).symm.trans (congrFun o y)))) (funext fun y => ?_)
    · rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (O.mul_mem a b)]; linear_combination φ.2.2 y a z
    by_cases m : y ∈ O
    · have r (y : F) : ψ ↑y = φ.1 (s y) - β * φ.1 y := congrFun (congrArg Subtype.val q) y
      have := r 1
      rw [← mul_one (1 : F), ← mk y m, mul_one, mul_one, r, map_one] at this
      rw [Function.comp, Pi.smul_apply, Set.indicator_of_mem m, Set.indicator_of_mem ((ke y).2 m), smul_eq_mul]; linear_combination this
    · rw [Function.comp, Pi.smul_apply, Set.indicator_of_notMem m, Set.indicator_of_notMem (mt (ke y).1 m), smul_zero]
  rw [aeval_comp, map_pow, aeval_X, aeval_eq_sum_range, map_sum, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Subgroup.index] at this
  simp only [map_smul, ← pow_mul, hb, smul_eq_mul] at this
  have e1 : P.eval 1 = O.index * ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * zC p (1 - b k) := by
    have e2 : P.eval 1 = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k := by simp [eval_eq_sum_range]
    simp only [map_sub, map_one, mul_sub, mul_one, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← e2] at this ⊢
    have e3 : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (O.index * zC p (b k)) = O.index * ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * zC p (b k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e3] at this
    linear_combination this
  rw [e1, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_)
  rw [norm_mul, norm_zC]
  exact mul_le_one₀ (a1 k) (norm_nonneg _) (PadicInt.norm_le_one _)
end ProPGrothendieck.SO.A.B
