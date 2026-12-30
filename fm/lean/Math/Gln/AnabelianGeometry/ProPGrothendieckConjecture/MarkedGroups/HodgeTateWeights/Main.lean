import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightSpan

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
open scoped Kronecker
theorem ht_alg {A : Type} [Ring A] {T S K J : A} (i : K * J = 1) (h : T * K + K * S = -K) (a : T * (T * T + T) = 0) (b : S * (S * S + S) = 0) : T * T = -T := by
  have e : K * S = (-1 - T) * K := by rw [eq_sub_of_add_eq' h]; noncomm_ring
  have g : ∀ X, K * (S * X) = (-1 - T) * (K * X) := fun X => by rw [← mul_assoc, e, mul_assoc]
  have f : K * (S * (S * S + S)) = (-(T * T + T) - T * (T * T + T)) * K := by
    rw [g, mul_add, g, e]
    noncomm_ring
  rw [a, b, mul_zero, sub_zero] at f
  have := congrArg (· * J) f
  simp only [mul_assoc, i, mul_one, zero_mul] at this
  exact eq_neg_of_add_eq_zero_left (neg_eq_zero.1 this.symm)
theorem ht_ker {F C ι κ I : Type} [Field F] [Field C] [Algebra F C] [Fintype ι] (A : I → Matrix κ ι F) (T : Matrix ι ι C)
    (h : ∀ v : ι → F, (∀ k, A k *ᵥ v = 0) → T *ᵥ (fun i => algebraMap F C (v i)) = 0) (y : ι → C) (hy : ∀ k, (A k).map (algebraMap F C) *ᵥ y = 0) : T *ᵥ y = 0 := by
  classical
  let e := Module.Basis.ofVectorSpace F C
  have : y = ∑ j ∈ Finset.univ.biUnion fun i => (e.repr (y i)).support, e j • fun i => algebraMap F C (e.repr (y i) j) := funext fun i => by
    rw [Finset.sum_apply]
    conv_lhs => rw [← e.linearCombination_repr (y i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (e.repr (y i)).support) (Finset.mem_univ i)) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  rw [this, mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mulVec_smul, h, smul_zero]
  intro k
  funext i
  have k : ∑ a, A k i a • y a = 0 := by simpa [mulVec, dotProduct, Algebra.smul_def] using congrFun (hy k) i
  simpa [map_sum, mulVec, dotProduct] using congrArg (fun z => e.repr z j) k
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {r : E →* padicAbsGaloisGroup p} (c : Continuous r)
include c
theorem isOpenQuotientMap_rangeRestrict : IsOpenQuotientMap r.rangeRestrict :=
  have k : Continuous r.rangeRestrict := c.subtype_mk _
  have := r.rangeRestrict_surjective.compactSpace k
  ⟨r.rangeRestrict_surjective, k, r.rangeRestrict.isOpenMap_of_sigmaCompact r.rangeRestrict_surjective k⟩
theorem ht_open (o : IsOpen (r.range : Set (padicAbsGaloisGroup p))) : IsOpenMap r := o.isOpenMap_subtype_val.comp (isOpenQuotientMap_rangeRestrict c).isOpenMap
theorem ht_desc {H : Subgroup (padicInertiaSubgroup p)} (sj : ∀ t : H, t.1.1 ∈ r.range) {M : Type} [Monoid M] [TopologicalSpace M] (ρ : E →* M) (cρ : Continuous ρ) (h : ∀ e, r e = 1 → ρ e = 1) :
    ∃ σ : H →* M, Continuous σ ∧ ∀ e t, r e = t.1.1 → σ t = ρ e := by
  have w : ∀ a b, r a = r b → ρ a = ρ b := fun a b e => by
    simpa [← map_mul] using (congrArg (ρ a * ·) (h (a⁻¹ * b) (by simp [e]))).symm
  choose s hs using r.rangeRestrict_surjective
  have hs' : ∀ t, r (s t) = t := fun t => congrArg Subtype.val (hs t)
  have cs : Continuous (ρ ∘ s) := (isOpenQuotientMap_rangeRestrict c).continuous_comp_iff.1 (cρ.congr fun e => w _ _ (hs' (r.rangeRestrict e)).symm)
  refine ⟨⟨⟨fun t => ρ (s ⟨t.1.1, sj t⟩), h _ (hs' _)⟩, fun a b => ?_⟩, cs.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun e t m => w _ _ ((hs' _).trans m.symm)⟩
  rw [← map_mul]
  exact w _ _ (by rw [map_mul, hs', hs', hs']; rfl)
theorem ht_ev (o : IsOpen (r.range : Set (padicAbsGaloisGroup p))) (H : Subgroup (padicInertiaSubgroup p)) {P : E → Prop} (h : ∀ᶠ e in 𝓝 1, P e) : ∀ᶠ t : H in 𝓝 1, ∃ e, P e ∧ r e = t.1.1 := by
  have := (ht_open c o).image_mem_nhds h
  rw [map_one] at this
  exact (continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl this
theorem ht_sen (p0 : P0) (hp : p ≠ 2) (o : IsOpen (r.range : Set (padicAbsGaloisGroup p))) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : E →* Matrix ι ι ℚ_[p]) (cρ : Continuous ρ) (h : ∀ e, r e = 1 → ρ e = 1) :
    ∃ Θ, EventuallyMatrixRelation Set.univ r ρ (SenExponentialRelation Θ) ∧ (Θ * Θ = -Θ → HasHodgeTateWeightsZeroOne₂ r ρ) := by
  let S : Subring (Matrix ι ι ℚ_[p]) := (PadicInt.subring p).matrix
  let U : Subgroup E := ⟨⟨⟨{e | ρ e ∈ S ∧ ρ e⁻¹ ∈ S}, fun a b => ⟨by rw [map_mul]; exact mul_mem a.1 b.1, by rw [_root_.mul_inv_rev, map_mul]; exact mul_mem b.2 a.2⟩⟩,
    by simp [one_mem]⟩, fun a => ⟨a.2, by rw [inv_inv]; exact a.1⟩⟩
  have oS : IsOpen (S : Set (Matrix ι ι ℚ_[p])) := by
    convert isOpen_iInter_of_finite fun i : ι => isOpen_iInter_of_finite fun j : ι =>
      (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage (continuous_id.matrix_elem i j)
    ext A; simp [S]; rfl
  have oU : IsOpen (U : Set E) := (oS.preimage cρ).inter (oS.preimage (cρ.comp continuous_inv))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oU).isCompact
  obtain ⟨Θ, a, b, -⟩ := (p0 p hp).fp U ι (r.comp U.subtype) (ρ.comp U.subtype) (c.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact ht_open c o _ oU) (cρ.comp continuous_subtype_val) (fun e i j => e.2.1 i j) fun e m => h e m
  refine ⟨Θ, (nv_preimage_coe_iff U oU _ _ _ _).1 a, fun q v => ?_⟩
  obtain ⟨w, P, hw, hP⟩ := K.exists_diagonal_of_mul_self_eq_neg Θ q
  obtain ⟨Q, hQ⟩ := (nv_preimage_coe_iff U oU Set.univ r ρ _).1 (b w P hP)
  rw [show v = Q.1 *ᵥ (Q⁻¹.1 *ᵥ v) by rw [mulVec_mulVec, Units.mul_inv, one_mulVec], mulVec_eq_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [op_smul_eq_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(-w i).toNat, by have := hw i; omega, hQ.mono fun e m => funext fun k => ?_⟩)
  have c0 : zC p (padicCyclotomicChar (r e) : ℤ_[p]) ≠ 0 := ((padicCyclotomicChar (r e)).isUnit.map (zC p)).ne_zero
  have := congrFun (congrFun (m trivial) k) i
  rw [mul_diagonal] at this
  refine (congrArg (_ * ·) this).trans ?_
  rcases hw i with e | e <;> simp [e, mul_left_comm, c0]
end
theorem ht_of (p0 : P0) : SelfDualExtensionByTrivialPart := by
  intro p _ E ι ι' I _ _ _ _ _ _ _ _ r ρ ρ' A J hp c o cρ cρ' h1 hA hv hJ hd ht
  obtain ⟨Θ, ⟨P, a⟩, b⟩ := ht_sen c p0 hp o ρ cρ fun e m => (h1 e m).1
  obtain ⟨H, oH, sj⟩ : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ t : H, t.1.1 ∈ r.range := ⟨r.range.comap (padicInertiaSubgroup p).subtype, o.preimage continuous_subtype_val, fun t => t.2⟩
  obtain ⟨σ, cσ, hσ⟩ := ht_desc c sj ρ cρ fun e m => (h1 e m).1
  obtain ⟨σ', cσ', hσ'⟩ := ht_desc c sj ρ' cρ' fun e m => (h1 e m).2
  obtain ⟨ν, nt, se⟩ := se_holds₂ p H hp oH
  have eg := fun (κ : Type) [Fintype κ] [DecidableEq κ] (τ : H →* Matrix κ κ ℚ_[p]) k u (cτ : Continuous τ) => senEigenvectors_of_senTheoryOnInertia se_holds₂ p H κ τ _ k u hp oH cτ (((se κ τ cτ).1 _).2 rfl)
  have fx : ∀ (s : H) x, s.1 • algebraMap ℚ_[p] ℂ_[p] x = algebraMap ℚ_[p] ℂ_[p] x := fun s => padicAbsGalois_smul_algebraMap s.1.1
  have c0 : ∀ t : H, zC p (cH t : ℤ_[p]) ≠ 0 := fun t => ((cH t).isUnit.map (zC p)).ne_zero
  obtain rfl : Θ = ν ι σ := ((se ι σ cσ).1 _).1 ⟨P, (ht_ev c o H a).mono fun t ⟨e, u, m⟩ => by
    have := u trivial
    rw [← hσ e t m, m] at this
    exact this⟩
  have r' : ∀ v, (ν ι' σ' * ν ι' σ' + ν ι' σ') *ᵥ v = 0 := fun v => by
    refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ (ht v)
    rintro w ⟨k, k1, hk⟩
    have := eg ι' σ' (-(k : ℤ)) w cσ' ((ht_ev c o H hk).mono fun t ⟨e, u, m⟩ => by
      rw [← hσ' e t m, m] at u
      rw [_root_.zpow_neg, zpow_natCast, eq_inv_smul_iff₀ (pow_ne_zero _ (c0 _))]
      exact u)
    change _ *ᵥ w = 0
    rw [add_mulVec, ← mulVec_mulVec, this, mulVec_smul, this]
    interval_cases k <;> simp
  have z : ν ι σ * (ν ι σ * ν ι σ + ν ι σ) = 0 := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, zero_mulVec]
    refine ht_ker A _ (fun v m => ?_) _ fun k => ?_
    · simpa using eg ι σ 0 (fun i => algebraMap _ _ (v i)) cσ (.of_forall fun t => funext fun i => by
        obtain ⟨e, u⟩ := sj t
        simp only [fx, zpow_zero, one_smul]
        rw [hσ e t u, ← congrFun (hv v m e) i]
        exact (RingHom.map_mulVec _ _ _ _).symm)
    · have := (nt.2 ι ι' σ σ' cσ cσ').1 (A k) (.of_forall fun t => by
        obtain ⟨e, u⟩ := sj t
        rw [hσ e t u, hσ' e t u, hA])
      change bc (A k) *ᵥ _ = 0
      rw [mulVec_mulVec, Matrix.mul_add, ← Matrix.mul_assoc, this, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← Matrix.add_mul, ← mulVec_mulVec, r']
  have i1 : J⁻¹ * J = 1 := nonsing_inv_mul _ hJ.isUnit
  have i2 : J * J⁻¹ = 1 := mul_nonsing_inv _ hJ.isUnit
  let τ : H →* Matrix (ι × ι) (ι × ι) ℚ_[p] := ⟨⟨fun t => σ t ⊗ₖ σ t, by simp⟩, fun s t => by simp only [map_mul, mul_kronecker_mul]⟩
  have kr : ∀ X Y Z : Matrix ι ι ℂ_[p], (X ⊗ₖ Y) *ᵥ (fun x => Z x.1 x.2) = fun x => (X * Z * Yᵀ) x.1 x.2 := fun X Y Z => funext fun x => by
    simp only [mulVec, dotProduct, mul_apply, transpose_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have d := eg _ τ (-1) (fun x => bc J⁻¹ x.1 x.2) (continuous_matrix fun i j => (cσ.matrix_elem _ _).mul (cσ.matrix_elem _ _)) (.of_forall fun t => by
    obtain ⟨e, u⟩ := sj t
    have q : ((padicCyclotomicChar (r e) : ℤ_[p]) : ℚ_[p]) • (ρ e * J⁻¹ * (ρ e)ᵀ) = J⁻¹ := by
      have := congrArg (fun X => ρ e * J⁻¹ * X * ρ e⁻¹ * J⁻¹) (hd e)
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc] at this ⊢
      simpa only [← mul_assoc (ρ e) (ρ e⁻¹), ← map_mul, mul_inv_cancel, map_one, one_mul, i2, mul_one, ← mul_assoc J⁻¹ J, i1] using this
    have q := congrArg bc q
    rw [_root_.zpow_neg, zpow_one, eq_inv_smul_iff₀ (c0 _), show bc (τ t) = bc (ρ e) ⊗ₖ bc (ρ e) from hσ e t u ▸ Matrix.ext fun _ _ => map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _,
      show (fun x : ι × ι => t.1 • bc J⁻¹ x.1 x.2) = fun x => bc J⁻¹ x.1 x.2 from funext fun x => fx _ _, kr]
    funext x
    refine Eq.trans ?_ (congrFun (congrFun q x.1) x.2)
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, u]
    exact (map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _).symm)
  rw [(nt.2 ι ι σ σ cσ cσ).2 τ fun _ => rfl, add_mulVec, kr, kr] at d
  refine b (ht_alg (S := (ν ι σ)ᵀ) (K := bc J⁻¹) (J := bc J) (by simp [bc, ← Matrix.map_mul, i1]) (Matrix.ext fun i j => by simpa using congrFun d (i, j)) z ?_)
  simpa [mul_add, add_mul, mul_assoc] using congrArg transpose z
end ProPGrothendieck.MarkedSurfaceGroups
