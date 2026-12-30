import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.CocycleLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom exists_polynomial_isFunctionalCalculus matrix_ext_of_generalizedEigenvectors generalizedEigenvector_iff_mem_maxGenEigenspace trace_eq_natCast_of_idempotent)
open scoped Classical
private theorem two {G K : Type} [Fintype G] [Field K] [CharZero K] (r : G → K) (a : K) (o : G) (h0 : ∑ g, r g = 0) (ho : r o = a) (h : ∀ g, r g = 0 ∨ r g = a) : a = 0 := by
  by_contra n
  have : ∀ g, r g = if r g = a then a else 0 := fun g => by
    split_ifs with e
    exacts [e, (h g).resolve_right e]
  rw [Finset.sum_congr rfl fun g _ => this g, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h0
  exact Finset.notMem_empty o (h0.resolve_right n ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
private theorem transformsBy_aux_of_isFibreMap {i} (fu : IsFibreMap X i) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ φ N ρ' φ' O Θ} (t : TransformsBy₂ (n := ι) ρ φ) (m : IsHomomorphismBasis N φ) (t' : TransformsBy₂ (n := κ) ρ' φ') (m' : IsHomomorphismBasis O φ')
    (le : N ≤ O) (nt : IsNaturalTensorDerivation X.χ 1 Θ) [Fintype (O ⧸ N.subgroupOf O)] (q) (f : ℂ_[p][X]) :
    (N.relIndex O : ℂ_[p]) * (bc (ρ' (X.j (i q))) * aeval (Θ κ ρ') f).trace = ∑ x : O ⧸ N.subgroupOf O, (bc (ρ (X.j (i (q * x.out)))) * aeval (Θ ι ρ) f).trace := by
  have a := unipotent_av_holds p _ i fu ι κ ρ φ N ρ' φ' O 1 Θ t m t' m' le nt q
  simp only [finsum_eq_sum_of_fintype] at a
  simp only [aeval_eq_sum_range, trace_sum, Finset.mul_sum, trace_smul, mul_smul_comm, a, Finset.smul_sum]
  exact Finset.sum_comm
private theorem transformsBy_aux_of_naturalDerivation (cw : MarksHaveWeightOne) (N : FrameMarks X) {Θ} (nt : IsNaturalTensorDerivation X.χ 1 Θ) (rc : N.CappedWeightsZeroOne Θ) (c) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O} (t : TransformsBy₂ (n := ι) ρ φ) (m : IsHomomorphismBasis O φ) (k : CapKernel N.x c ≤ O) :
    aeval (Θ ι ρ) (Polynomial.X * (Polynomial.X + 1) ^ 2 : ℂ_[p][X]) = 0 := by
  obtain ⟨s, inj, su, -⟩ := unipotent_ha_holds.2 p _ ι ρ φ O t m
  obtain ⟨T, oT, -⟩ := unipotent_op_holds p _ 1 Θ nt
  refine toLin'.injective (LinearMap.ext fun v => inj ?_)
  have ho := (su _).1 ⟨(Θ ι ρ + 1) *ᵥ v, rfl⟩
  have e : cb φ ((Θ ι ρ + 1) *ᵥ v) = T (cb φ v) + cb φ v := by
    rw [add_mulVec, one_mulVec, oT _ ρ φ t]
    exact (ntL φ).map_add _ _
  have h1 : cb φ ((Θ ι ρ + 1) *ᵥ v) 1 = 0 := by simpa using ho.2.2 1 O.one_mem 1 O.one_mem
  let W : Subgroup X.Q := ⟨⟨⟨{y | y ∈ O ∧ cb φ ((Θ ι ρ + 1) *ᵥ v) y = 0}, fun {x y} a b => ⟨O.mul_mem a.1 b.1, by rw [ho.2.2 x a.1 y b.1, a.2, b.2, add_zero]⟩⟩, O.one_mem, h1⟩,
    fun {x} a => ⟨O.inv_mem a.1, by
      have := ho.2.2 x⁻¹ (O.inv_mem a.1) x a.1
      rwa [inv_mul_cancel, h1, a.2, add_zero, eq_comm] at this⟩⟩
  have kW : CapKernel N.x c ≤ W := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun y u => ⟨k (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure u)), by
      obtain ⟨_, ⟨d, -, rfl⟩, z⟩ := Group.mem_conjugatesOfSet_iff.1 u
      obtain ⟨q, rfl⟩ := isConj_iff.1 z
      rw [e, Pi.add_apply, cw p X N Θ T O _ d _ q nt oT s ((su _).1 ⟨v, rfl⟩), neg_add_cancel]⟩)
    ((O.isClosed_of_isOpen s.1).inter (isClosed_eq ho.1 continuous_const))
  have := rc c T O _ oT s k ho fun y u => (kW u).2
  rw [oT _ ρ φ t, oT _ ρ φ t, ← add_eq_zero_iff_eq_neg] at this
  rw [map_zero, LinearMap.zero_apply]
  refine Eq.trans ?_ (this.trans ((ntL φ).map_zero).symm)
  refine Eq.trans (congrArg _ ?_) ((ntL φ).map_add _ _)
  simp only [toLin'_apply, mulVec_mulVec, ← add_mulVec, map_mul, map_pow, map_add, aeval_X, map_one]
  congr 1
  noncomm_ring
private theorem spl (v : Multiplicative ℤ_[p] →* X.Q) (k : ℕ) (w) : ∃ l : ℕ, ∃ y, v w = v (.ofAdd 1) ^ l * y ^ p ^ k := by
  obtain ⟨w', e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k w.toAdd)
  generalize w.toAdd.appr k = l at e
  exact ⟨l, v (.ofAdd w'), by rw [← map_pow v, ← map_pow v, ← map_mul v]; exact congrArg v (Multiplicative.toAdd.injective (by simp [← e]))⟩
private theorem tr0 (he : LevelsWithCentralMark) (cw : MarksHaveWeightOne) (N : FrameMarks X) (g : 1 ≤ N.g) {Θ} (nt : IsNaturalTensorDerivation X.χ 1 Θ) (uu : TracesVanishOutsideClasses N.i N.S Θ) (rc : N.CappedWeightsZeroOne Θ) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ φ O}
    (t : TransformsBy₂ (n := ι) ρ φ) (m : IsHomomorphismBasis O φ) (h : ℂ_[p][X]) : (aeval (Θ ι ρ) (Polynomial.X * (Polynomial.X + 1) ^ 2 * h)).trace = 0 := by
  obtain ⟨s, -, -, n⟩ := unipotent_ha_holds.2 p _ ι ρ φ O t m
  have n := (n _ N.fu).1
  obtain ⟨k, e⟩ := X.pro O s.1 n
  choose P ps pk pc pd using fun c => he p X N g c k
  have sn : IsOpenStableSubgroup₂ (O ⊓ ⨅ c, P c) := ⟨by rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact s.1.inter (isOpen_iInter_of_finite fun c => (ps c).1),
    fun a q u => ⟨s.2 a q u.1, Subgroup.mem_iInf.2 fun c => (ps c).2 a q (Subgroup.mem_iInf.1 u.2 c)⟩⟩
  have pw : ∀ y, y ^ p ^ k ∈ O ⊓ ⨅ c, P c := fun y => ⟨e ▸ O.pow_index_mem y, Subgroup.mem_iInf.2 fun c => (pc c y).1⟩
  have lo : O ⊓ ⨅ c, P c ≤ O := inf_le_left
  have lp : ∀ c, O ⊓ ⨅ c, P c ≤ P c := fun c => inf_le_right.trans (iInf_le _ c)
  generalize O ⊓ ⨅ c, P c = L at sn pw lo lp
  obtain ⟨d, ρ', φ', t', m'⟩ := unipotent_ha_holds.1 p _ L sn
  obtain ⟨nl, -, i1, cm⟩ := (unipotent_ha_holds.2 p _ _ ρ' φ' L t' m').2.2.2 _ N.fu
  have : Finite (X.Q ⧸ L) := L.quotient_finite_of_isOpen sn.1
  have : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := fun U : Subgroup X.Q => Fintype.ofFinite (U ⧸ L.subgroupOf U)
  obtain ⟨f, hf⟩ : ∃ f, f = Polynomial.X * (Polynomial.X + 1) ^ 2 * h := ⟨_, rfl⟩
  let R : X.Q →* Matrix (Fin d) (Fin d) ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp (ρ'.comp (X.j.comp N.i))
  have hR : ∀ q, bc (ρ' (X.j (N.i q))) = R q := fun _ => rfl
  clear_value R
  obtain ⟨r, hr⟩ : ∃ r : X.Q → ℂ_[p], ∀ q, (R q * aeval (Θ _ ρ') f).trace = r q := ⟨_, fun _ => rfl⟩
  have cl : ∀ x y q, x⁻¹ * (y * q * y⁻¹) ∈ L → r q = r x := fun x y q u => by
    have a : R (x⁻¹ * (y * q * y⁻¹)) = 1 := by rw [← hR, i1 _ u]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have b : Commute (R y) (aeval (Θ _ ρ') f) := by
      rw [aeval_eq_sum_range]
      exact Commute.sum_right _ _ _ fun j _ => ((hR y ▸ cm 1 Θ nt (N.i y)).pow_right j).smul_right _
    rw [← hr, ← hr, ← mul_one (R x), ← a, ← map_mul, mul_inv_cancel_left, map_mul, map_mul, mul_assoc, mul_assoc, trace_mul_comm (R y), mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (R y⁻¹), ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have of : ∀ q, r q = 0 ∨ ∃ y c w, (N.v c w)⁻¹ * (y * q * y⁻¹) ∈ L := fun q => or_iff_not_imp_right.2 fun o => by
    rw [← hr, aeval_eq_sum_range, Finset.mul_sum, trace_sum, ← hR]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_smul_comm, trace_smul]
    rcases j with _ | j
    · simp [coeff_zero_eq_eval_zero, hf]
    · rw [uu _ ρ' φ' L t' m' q (fun y x u z => o ⟨y, by
        obtain ⟨c, w, rfl⟩ := Set.mem_iUnion.1 u
        exact ⟨c, w, z⟩⟩) _ (by omega), smul_zero]
  have key : ∀ c, (P c).Normal ∧ ∀ x, (∀ u ∈ P c, r (x * u) = 0 ∨ r (x * u) = r x) → r x = 0 := fun c => by
    obtain ⟨_, ρc, φc, tc, mc⟩ := unipotent_ha_holds.1 p _ _ (ps c)
    refine ⟨((unipotent_ha_holds.2 p _ _ ρc φc _ tc mc).2.2.2 _ N.fu).1, fun x a => ?_⟩
    have b := transformsBy_aux_of_isFibreMap N.fu t' m' tc mc (lp c) nt x f
    simp only [hR, hr] at b
    rw [hf, map_mul (aeval _), transformsBy_aux_of_naturalDerivation cw N nt rc c tc mc (pk c), zero_mul, mul_zero, trace_zero, mul_zero] at b
    refine two _ _ (QuotientGroup.mk 1) b.symm (cl _ 1 _ ?_) fun y => a _ y.out.2
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (L.subgroupOf (P c)) 1
    beta_reduce
    rw [hu]
    simpa using Subgroup.mem_subgroupOf.1 u.2
  have vl : ∀ c w, N.v c w ∈ P c → N.v c w ∈ L := fun c w u => by
    obtain ⟨a, z⟩ := pd c w.toAdd u
    rw [show w = .ofAdd a ^ p ^ k from Multiplicative.toAdd.injective (by simp [z, mul_comm]), map_pow]
    exact pw _
  have r0 : ∀ q ∉ L, r q = 0 := fun q nq => by
    refine (of q).elim id fun ⟨y, c, w, u⟩ => (cl _ _ _ u).trans ((key c).2 _ fun a ha => (of _).imp_right fun ⟨y', c', w', u'⟩ => (cl _ _ _ u').trans (cl _ 1 _ ?_))
    have := (key c).1
    have sp : ∀ c' w, ∃ l : ℕ, (N.v c' w : X.Q ⧸ P c) = (N.x c' : X.Q ⧸ P c) ^ l := fun c' w => by
      obtain ⟨l, y, z⟩ := spl (N.v c') k w
      exact ⟨l, by rw [z, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (pc c y).1, mul_one, QuotientGroup.mk_pow]⟩
    have z := QuotientGroup.eq.2 (lp c u')
    obtain ⟨l, hl⟩ := sp c w
    have cy : Commute (y' : X.Q ⧸ P c) (N.x c) := commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 (pc c y').2)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 ha, mul_one, hl, (cy.pow_right l).eq, QuotientGroup.mk_inv, mul_inv_cancel_right, ← hl] at z
    obtain rfl | ne := eq_or_ne c' c
    · have := QuotientGroup.eq.1 z.symm
      rw [← map_inv, ← map_mul] at this
      simpa using vl _ _ this
    obtain ⟨l', hl'⟩ := sp c' w'
    rw [hl', (QuotientGroup.eq_one_iff _).2 (pk c (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨c', ne, rfl⟩))), one_pow] at z
    have := L.mul_mem (vl c w ((QuotientGroup.eq_one_iff _).1 z.symm)) u
    exact (nq (by simpa [mul_assoc] using nl.conj_mem _ this y⁻¹)).elim
  have r1 : ∀ q, r q = 0 ∨ r q = r 1 := fun q => (em (q ∈ L)).symm.imp (r0 q) fun u => cl _ 1 _ (by simpa using u)
  have r2 : ∀ q, r q = 0 := fun q => (r1 q).elim id fun u => u.trans ((key 0).2 1 fun _ _ => r1 _)
  have b := transformsBy_aux_of_isFibreMap N.fu t' m' t m lo nt 1 f
  simp only [hR, hr, r2, Finset.sum_const_zero, map_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul] at b
  exact hf ▸ (mul_eq_zero.1 b).resolve_left (Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := L.subgroupOf O)))
theorem frameDerivationClaim_of_lemmas (fb : FramedMarkedGroupExists) (z0 : Z0) (he : LevelsWithCentralMark) (cw : MarksHaveWeightOne) : TraceVanishingTensorDerivation := fun p _ X N Θ nt uu rc ι _ _ ρ φ O t m z hz => by
  obtain g | g := N.g.eq_zero_or_pos
  · obtain ⟨Y, M, e⟩ := fb p X N
    cases e
    obtain ⟨Z, e⟩ := z0 p Y M g
    let P : (Σ B : Fr p, (B.Q →* Y.Q) × (B.Q →* B.J) × Set B.Q) → Prop := fun s => ∀ Θ, IsNaturalTensorDerivation s.1.χ 1 Θ → TracesVanishOutsideClasses s.2.2.1 s.2.2.2 Θ → ∀ ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → (Θ ι ρ).charpoly.IsRoot z → z = 0 ∨ z = -1
    have : P ⟨Z.B, Z.f, Z.i, Z.S⟩ := fun Θ a b ρ φ O c d => RZ_of_OP_DC_HA_AV_CL unipotent_op_holds unipotent_dc_holds unipotent_ha_holds unipotent_av_holds (CL_of_HA unipotent_ha_holds) p Y Z Θ a b ι ρ φ O c d z
    rw [e] at this
    exact this Θ nt uu ρ φ O t m hz
  by_contra! nz
  obtain ⟨f, r, w⟩ := exists_polynomial_isFunctionalCalculus (fun y => if y = z then (1 : ℂ_[p]) else 0) (q := (Θ ι ρ).charpoly * (Polynomial.X * (Polynomial.X - C (-1))))
    (mul_ne_zero (charpoly_monic _).ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)))
  replace w := w ι (Θ ι ρ) (by simp only [map_mul, aeval_self_charpoly, zero_mul])
  have id : aeval (Θ ι ρ) f * aeval (Θ ι ρ) f = aeval (Θ ι ρ) f := matrix_ext_of_generalizedEigenvectors _ fun y v g => by
    rw [← mulVec_mulVec, w y v g, mulVec_smul, w y v g]; beta_reduce; split_ifs <;> simp
  obtain ⟨a, ha⟩ := dvd_iff_isRoot.2 ((r 0 (by simp)).trans (if_neg nz.1.symm))
  obtain ⟨b, hb⟩ := dvd_iff_isRoot.2 ((r (-1) (by simp)).trans (if_neg nz.2.symm))
  have tr := tr0 he cw N g nt uu (rc g) t m (a * b * b)
  rw [show Polynomial.X * (Polynomial.X + 1) ^ 2 * (a * b * b) = (Polynomial.X - C 0) * a * ((Polynomial.X - C (-1)) * b) * ((Polynomial.X - C (-1)) * b) by simp only [map_neg, map_one, map_zero]; ring,
    ← ha, ← hb, map_mul, map_mul, id, id] at tr
  obtain ⟨k, k1, k2⟩ := trace_eq_natCast_of_idempotent id
  have e2 := k2 (by exact_mod_cast k1.symm.trans tr)
  obtain ⟨v, g⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := toLin' (Θ ι ρ)) (μ := z) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rwa [charpoly_toLin']))
  exact g.2 (by simpa [e2] using (w z v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 (Module.End.eigenspace_le_maxGenEigenspace g.1))).symm)
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
