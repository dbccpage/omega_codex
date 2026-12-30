import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.WeightEigenfunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.TransformationFormula

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Classical

theorem exists_isZeroExtendedHom_restrict {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [AddGroup A] [TopologicalSpace A] (N O : Subgroup Q)
    (hN : IsOpen (N : Set Q)) (le : N ≤ O) (ψ : O → A) (hc : Continuous ψ) (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) :
    ∃ F : Q → A, IsZeroExtendedHom N F ∧ ∀ x : O, (x : Q) ∈ N → F x = ψ x := by
  refine ⟨fun x => if h : x ∈ N then ψ ⟨x, le h⟩ else 0, ⟨?_, fun x hx => dif_neg hx, fun x hx y hy => ?_⟩, fun x hx => dif_pos hx⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ N
    · refine ContinuousOn.continuousAt ?_ (hN.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun y : N => ψ ⟨y, le y.2⟩ := hc.comp (continuous_subtype_val.subtype_mk _)
      refine this.congr fun y => ?_
      change _ = dite ((y : Q) ∈ N) _ _
      rw [dif_pos y.2]
    · refine (continuousAt_const (y := (0 : A))).congr ?_
      filter_upwards [(N.isClosed_of_isOpen hN).isOpen_compl.mem_nhds hx] with y hy
      rw [dif_neg (show y ∉ N from hy)]
  · simp only [dif_pos hx, dif_pos hy, dif_pos (N.mul_mem hx hy)]
    exact ha ⟨x, le hx⟩ ⟨y, le hy⟩

theorem exists_gl_columns_mem_of_span_top {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (S : Set (ι → K)) (hS : ⊤ ≤ Submodule.span K S) :
    ∃ P : GL ι K, ∀ i, (fun k => P.1 k i) ∈ S := by
  let b0 := Module.Basis.ofSpan hS
  let b := b0.reindex (b0.indexEquiv (Pi.basisFun K ι))
  have := (Pi.basisFun K ι).invertibleToMatrix b
  refine ⟨unitOfInvertible ((Pi.basisFun K ι).toMatrix b), fun i => ?_⟩
  have : (fun k => (Pi.basisFun K ι).toMatrix b k i) = b i := by
    funext k; simp [Module.Basis.toMatrix_apply]
  change (fun k => (Pi.basisFun K ι).toMatrix b k i) ∈ S
  rw [this]
  apply Module.Basis.ofSpan_subset hS
  exact ⟨_, (Module.Basis.reindex_apply _ _ _).symm⟩

theorem galois_smul_eq_galoisExtendCompletion {p : ℕ} [Fact p.Prime] (σ : padicAbsGaloisGroup p) (x : ℂ_[p]) : σ • x = galoisExtendCompletion σ x := rfl

theorem cb_galois_smul {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] (φ : ι → X.Q → ℚ_[p]) (σ : padicAbsGaloisGroup p) (c : ι → ℂ_[p]) (q : X.Q) :
    cb φ (fun i => σ • c i) q = σ • cb φ c q := by
  have : ∀ a, galoisExtendCompletion σ (algebraMap ℚ_[p] ℂ_[p] a) = algebraMap ℚ_[p] ℂ_[p] a := padicAbsGalois_smul_algebraMap σ
  simp only [cb, galois_smul_eq_galoisExtendCompletion, map_sum, Algebra.smul_def, map_mul, this]

theorem exists_diagonalization_weights_zero_neg_one (hA : LayerCohomology) (hE : SenEigenvectors) {p : ℕ} [Fact p.Prime] {X : Fr p} {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} {Θ : Fam p X.E}
    (hP : IsInertiaSectionWithSenOperators s Θ) (h1 : FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s)) (h2 : CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p (X.κ.comp s)) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {O : Subgroup X.Q} (hT : TransformsBy ρ φ) (hH : IsHomBasisExtendedByZero O φ) :
    ∃ (w : ι → ℤ) (P : GL ι ℂ_[p]), (∀ i, w i = 0 ∨ w i = -1) ∧ Θ ι ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) := by
  obtain ⟨-, -, -, -, -, inj, hb, -⟩ := hA.2 p X ι ρ φ O hT hH
  obtain ⟨H', o', l', kp, h1⟩ := h1 O hH.1
  obtain ⟨P, hP'⟩ := exists_gl_columns_mem_of_span_top {u : ι → ℂ_[p] | ∃ k : ℤ, (k = 0 ∨ k = -1) ∧ Θ ι ρ *ᵥ u = (k : ℂ_[p]) • u} (by
    intro c _
    have hc := (hb _).mp ⟨c, rfl⟩
    obtain ⟨n, a, ψ, k, he, e⟩ := h1 (fun u => cb φ c u) ⟨hc.1.comp continuous_subtype_val, fun u v => hc.2.2 _ u.2 _ v.2⟩
    choose F hF eF using fun i => exists_isZeroExtendedHom_restrict O O hH.1 le_rfl (ψ i) (he i).1.1 (he i).1.2
    choose u hu using fun i => (hb _).mpr (hF i)
    have ec : c = ∑ i, a i • u i := by
      apply inj
      change _ = ntL φ _
      rw [map_sum]
      funext q
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change _ = ∑ i, a i * cb φ (u i) q
      simp only [← hu]
      by_cases hq : q ∈ O
      · refine (congrFun e ⟨q, hq⟩).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [← eF i ⟨q, hq⟩ hq]
      · simp only [hc.2.1 q hq, (hF _).2.1 q hq, mul_zero, Finset.sum_const_zero]
    rw [ec]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have eψ : ψ i = fun v : O => F i v := funext fun v => (eF i v v.2).symm
    by_cases h0 : u i = 0
    · rw [h0]; exact zero_mem _
    have hk := h2 O H' (k i) (ψ i) hH.1 o' l' (fun h => h0 (inj (by
      funext q
      rw [← hu, show cb φ 0 = ntL φ 0 from rfl, map_zero]
      by_cases hq : q ∈ O
      · exact (eF i ⟨q, hq⟩ hq).trans (congrFun h _)
      · exact (hF i).2.1 q hq))) (he i)
    refine Submodule.subset_span ⟨-k i, by omega, hE p H ι (ρ.comp s) _ _ _ X.odd hP.1 (hT.1.comp hP.2.1) (hP.2.2.2.2 ι ρ hT.1) ?_⟩
    have g := (weight_eigenfunction_eq_character_zpow_smul s O H' (k i) (F i) (hF i) kp).mp (eψ ▸ he i)
    filter_upwards [(o'.preimage continuous_subtype_val).mem_nhds (H'.one_mem)] with t ht
    apply inj
    change _ = ntL φ _
    rw [map_smul]
    change _ = _ • cb φ (u i)
    rw [← hu, ← g t ht, hu]
    funext q
    exact (combination_mulVec_of_transformsBy hT _ _ q).trans (cb_galois_smul φ t.1.1 (u i) _))
  choose w hw e using hP'
  refine ⟨w, P, hw, ?_⟩
  ext k i
  rw [mul_diagonal, mul_comm]
  exact congrFun (e i) k

section
variable {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [NormedField A] {N O : Subgroup Q}

omit [IsTopologicalGroup Q] in
theorem ho_conj_eq_of_inv_mul_mem {f : Q → A} (hf : IsZeroExtendedHom N f) {y z : Q} (h : y⁻¹ * z ∈ N) (x : Q) : f (z⁻¹ * x * z) = f (y⁻¹ * x * y) := by
  have e : z⁻¹ * x * z = (y⁻¹ * z)⁻¹ * (y⁻¹ * x * y) * (y⁻¹ * z) := by group
  by_cases hx : y⁻¹ * x * y ∈ N
  · have h1 := hf.2.2 _ (N.inv_mem h) _ h
    rw [inv_mul_cancel, map_one_eq_zero_of_additive_on_subgroup N f hf.2.2] at h1
    rw [e, hf.2.2 _ (N.mul_mem (N.inv_mem h) hx) _ h, hf.2.2 _ (N.inv_mem h) _ hx]
    linear_combination -h1
  · rw [hf.2.1 _ hx, hf.2.1]
    rw [e, N.mul_mem_cancel_right h, N.mul_mem_cancel_left (N.inv_mem h)]
    exact hx

def conjugateSum (N O : Subgroup Q) [Fintype (O ⧸ N.subgroupOf O)] (f : Q → A) (x : Q) : A :=
  ∑ c : O ⧸ N.subgroupOf O, f ((c.out : Q)⁻¹ * x * c.out)

theorem ho_conjugateSum_and_conj_invariant [hn : N.Normal] [Fintype (O ⧸ N.subgroupOf O)] {f : Q → A} (hf : IsZeroExtendedHom N f) :
    IsZeroExtendedHom N (conjugateSum N O f) ∧ ∀ y ∈ O, ∀ x, conjugateSum N O f (y * x * y⁻¹) = conjugateSum N O f x := by
  unfold conjugateSum
  refine ⟨⟨continuous_finsetSum _ fun c _ => hf.1.comp (by fun_prop), fun x hx => Finset.sum_eq_zero fun c _ => hf.2.1 _ fun h => hx ?_,
    fun x hx y hy => ?_⟩, fun y hy x => ?_⟩
  · have := hn.conj_mem _ h (c.out : Q)
    simpa [mul_assoc] using this
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hf.2.2 _ (hn.conj_mem' _ hx _) _ (hn.conj_mem' _ hy _)]
    congr 1; group
  · refine (Fintype.sum_equiv (MulAction.toPerm (⟨y, hy⟩ : O)⁻¹) _ _ fun c => ?_)
    have : ((⟨y, hy⟩ : O)⁻¹ • c).out⁻¹ * ((⟨y, hy⟩ : O)⁻¹ * c.out) ∈ N.subgroupOf O := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [MulAction.toPerm_apply, ← ho_conj_eq_of_inv_mul_mem hf (Subgroup.mem_subgroupOf.mp this)]
    congr 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
end

theorem mem_span_cyclotomic_eigenhoms (hA : LayerCohomology) {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {O' : Subgroup X.Q} (hT : TransformsBy ρ φ) (hH : IsHomBasisExtendedByZero O' φ) (O : OpenSubgroup X.Q) (hO : O' ≤ O.toSubgroup)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (a : Γ →* X.E) (ha : Continuous a) (B : Set Γ) (r : Γ → padicAbsGaloisGroup p) (w : ι → ℤ) (hw : ∀ i, w i = 0 ∨ w i = -1)
    (hN : EventuallyMatrixRelation B r (fun e => ρ (a e)) fun c P P' => P' = P * diagonal fun i => c ^ w i) (f : O →* Multiplicative ℂ_[p]) (hf : Continuous f) :
    (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
      ∀ᶠ e in nhds (1 : Γ), e ∈ B → ∀ u v : O, (v : X.Q) = X.κ (a e) u → ψ v = zC p (padicCyclotomicChar (r e)) ^ m * r e • ψ u} := by
  obtain ⟨st, -, -, -, -, -, hb, -⟩ := hA.2 p X ι ρ φ O' hT hH
  have hn : O'.Normal := ((hA.1 p X O').2 st).1
  have : Finite (X.Q ⧸ O') := Subgroup.quotient_finite_of_isOpen O' hH.1
  have : O'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup)
  have n0 : (O'.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have m0 : (Fintype.card (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨P, hP⟩ := hN
  let ψ : ι → X.F := fun i => cb φ fun k => P.1 k i
  have hψ : ∀ i, IsZeroExtendedHom O' (ψ i) := fun i => (hb _).mp ⟨_, rfl⟩
  choose h hh eh using fun i => (invariantHomomorphismsExtend_holds X.Q ℂ_[p] O' O.toSubgroup _ hH.1 hn hO (ho_conjugateSum_and_conj_invariant (hψ i)).1 (ho_conjugateSum_and_conj_invariant (hψ i)).2).exists
  have pw : ∀ i (u : X.Q), u ∈ O → (O'.index : ℂ_[p]) * h i u = conjugateSum O' O.toSubgroup (ψ i) (u ^ O'.index) := by
    intro i u hu
    rw [← eh i _ (Subgroup.pow_index_mem O' u), map_pow_eq_nsmul_of_additive_on_subgroup _ _ (hh i).2.2 hu, nsmul_eq_mul]
  obtain ⟨F, hF, eF⟩ := exists_isZeroExtendedHom_restrict O' O.toSubgroup hH.1 hO (fun u => (f u).toAdd) hf (fun u v => by simp)
  obtain ⟨c, hc⟩ := (hb _).mpr hF
  have eF' : ∀ q, F q = ∑ i, (P⁻¹.1 *ᵥ c) i * ψ i q := by
    intro q
    have : c = ∑ i, (P⁻¹.1 *ᵥ c) i • fun k => P.1 k i := by
      funext k
      have : (P.1 *ᵥ (P⁻¹.1 *ᵥ c)) k = c k := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [← this, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hc]
    conv_lhs => rw [this]
    change ntL φ _ q = _
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul]
    rfl
  have e : (fun u : O => (f u).toAdd) = ∑ i, ((Fintype.card (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) : ℂ_[p])⁻¹ * (P⁻¹.1 *ᵥ c) i) • fun u : O => h i u := by
    funext u
    apply mul_left_cancel₀ n0
    apply mul_left_cancel₀ m0
    have e1 : conjugateSum O' O.toSubgroup F (u ^ O'.index) = Fintype.card (O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup) * (O'.index * (f u).toAdd) := by
      unfold conjugateSum
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine (eF (y.out⁻¹ * (show O.toSubgroup from u) ^ O'.index * y.out) (hn.conj_mem' _ (Subgroup.pow_index_mem O' (u : X.Q)) _)).trans ?_
      change (f ((show O from y.out)⁻¹ * u ^ O'.index * (show O from y.out))).toAdd = _
      simp
    rw [← e1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    unfold conjugateSum
    simp only [eF']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := pw i u u.2
    unfold conjugateSum at this
    rw [← Finset.mul_sum, ← this]
    field_simp
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(hh i).1.comp continuous_subtype_val, fun u v => (hh i).2.2 _ u.2 _ v.2, (-w i).toNat, by have := hw i; omega, ?_⟩)
  have ev : ∀ᶠ e in nhds (1 : Γ), ∀ y : O.toSubgroup ⧸ O'.subgroupOf O.toSubgroup, (y.out : X.Q)⁻¹ * X.κ (a e) y.out ∈ O' := by
    refine eventually_all.mpr fun y => ?_
    have : Continuous fun e : Γ => (y.out : X.Q)⁻¹ * X.κ (a e) y.out :=
      continuous_const.mul (X.con.2.2.comp (ha.prodMk continuous_const))
    exact this.continuousAt.preimage_mem_nhds (hH.1.mem_nhds (by simp))
  filter_upwards [hP, ev] with e hP ev hB u v huv
  have c0 : zC p (padicCyclotomicChar (r e) : ℤ_[p]) ≠ 0 := ((padicCyclotomicChar (r e)).isUnit.map (zC p)).ne_zero
  have rule : ∀ q, ψ i (X.κ (a e) q) = zC p (padicCyclotomicChar (r e)) ^ (-w i).toNat * r e • ψ i q := by
    intro q
    have h1 := combination_mulVec_of_transformsBy hT (a e) (fun k => r e • P.1 k i) (X.κ (a e) q)
    have h2 : (bc (ρ (a e)) *ᵥ fun k => r e • P.1 k i) = zC p (padicCyclotomicChar (r e)) ^ w i • fun k => P.1 k i := by
      funext k
      have := congrFun (congrFun (hP hB) k) i
      rw [mul_diagonal, mul_comm] at this
      exact this
    rw [h2, action_inv_apply_action₃, cb_galois_smul, show cb φ = ntL φ from rfl, map_smul] at h1
    have h3 : zC p (padicCyclotomicChar (r e)) ^ w i * ψ i (X.κ (a e) q) = r e • ψ i q := h1
    rw [← h3, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ c0, show (((-w i).toNat : ℕ) : ℤ) + w i = 0 by have := hw i; omega, zpow_zero, one_mul]
  apply mul_left_cancel₀ n0
  have h4 : (O'.index : ℂ_[p]) * r e • h i u = r e • ((O'.index : ℂ_[p]) * h i u) := by
    rw [galois_smul_eq_galoisExtendCompletion, galois_smul_eq_galoisExtendCompletion, map_mul, map_natCast]
  rw [mul_left_comm, h4, pw i u u.2, pw i v v.2, huv, ← map_pow]
  unfold conjugateSum
  rw [galois_smul_eq_galoisExtendCompletion, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← galois_smul_eq_galoisExtendCompletion, ← rule, ← ho_conj_eq_of_inv_mul_mem (hψ i) (ev y), map_mul, map_mul, map_inv]

end ProPGrothendieck.SurfaceGroupOuterActions.C
