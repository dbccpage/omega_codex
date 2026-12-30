import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
section

open scoped NumberField Pointwise Matrix IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j j' : Qb →+* Qp p} {n : ℕ}

theorem Ind.max (h : Ind j P) : P.IsMaximal := by
  let f : Zb →+* Ol p := (j.comp (algebraMap Zb Qb)).codRestrict _ fun x => mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_j j x)
  have hQ : Ind j ((IsLocalRing.maximalIdeal (Ol p)).comap f) := fun x => by
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
    exact_mod_cast Iff.rfl
  have e : P = (IsLocalRing.maximalIdeal (Ol p)).comap f := Ideal.ext fun x => (h x).trans (hQ x).symm
  have : Ring.DimensionLEOne Zb := Ring.DimensionLEOne.of_isIntegral ℤ Zb
  refine Ring.DimensionLEOne.maximalOfPrime
    (fun e => (Fact.out : p.Prime).ne_zero (by simpa [e] using Ind.mem h)) ?_
  rw [e]; infer_instance

theorem exists_P (j : Qb →+* Qp p) : ∃ P, Ind j P := by
  let f : Zb →+* Ol p := (j.comp (algebraMap Zb Qb)).codRestrict _ fun x => mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_j j x)
  refine ⟨(IsLocalRing.maximalIdeal (Ol p)).comap f, fun x => ?_⟩
  rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
  exact_mod_cast Iff.rfl

theorem loc_image (h : Ind j P) (k : Fld) : (loc k P : Set G) = res j '' localGaloisComap j k P := by
  ext g
  refine ⟨fun a => ?_, by rintro ⟨γ, a, rfl⟩; exact a⟩
  obtain ⟨γ, rfl⟩ := res_surj h.max h a.1
  exact ⟨γ, a, rfl⟩

theorem exact_fld (h : Ind j P) (k : Fld) [FiniteDimensional ℚ k] (U : Subgroup (Γ p))
    (hU : IsOpen (U : Set (Γ p))) :
    ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap j k' P = localGaloisComap j k P ⊓ U := by
  obtain ⟨e, fd⟩ := open_fix hU
  obtain ⟨y, hy⟩ := cofinal j (IntermediateField.fixedField U)
  have := fd_adjoin y
  refine ⟨k ⊔ ℚ⟮y⟯, le_sup_left, inferInstance, Subgroup.ext fun γ => ?_⟩
  rw [Subgroup.mem_inf, mem_localGaloisSubgroup_iff h, mem_localGaloisSubgroup_iff h, mem_Gal_sup, mem_Gal_adjoin, ← e, hy,
    ← j.injective.eq_iff, res_spec]
  refine and_congr_right fun _ => ⟨fun a => ?_,
    fun a => a ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩⟩
  have hle : ℚ_[p]⟮j y⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨n, rfl⟩
    exact MulAction.fixedBy_subset_fixedBy_zpow _ γ n a
  exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers γ)

theorem generalLinearGroup_map_injective₃ : Function.Injective
    (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (Ol p) (Ql p))) := fun _ _ e =>
  Units.ext (Matrix.map_injective Subtype.val_injective (congrArg Units.val e))

theorem isRep_of (h : Ind j P) {k : Fld} {ρ : Rep n (Ol p)}
    (hρ : IsRepL (localGaloisComap j k P) (localPullbackRep j ρ)) : IsRep (loc k P) ρ := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · obtain ⟨α, rfl⟩ := res_surj h.max h ha.1
    obtain ⟨β, rfl⟩ := res_surj h.max h hb.1
    refine generalLinearGroup_map_injective₃ ?_
    rw [map_mul, ← map_mul (res j)]
    exact hρ.2.1 α ha β hb
  · rw [loc_image h,
      ((res_cont j).isClosedEmbedding (res_inj j)).isInducing.continuousOn_image_iff]
    exact hρ.2.2

theorem IsRepL.one {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) : ρ 1 = 1 := by
  simpa using h.2.1 1 H.one_mem 1 H.one_mem
theorem IsRepL.inv {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) {g} (hg : g ∈ H) :
    ρ g⁻¹ = (ρ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.2.1 _ (inv_mem hg) _ hg, inv_mul_cancel, h.one])

theorem exists_integral_lift_of_norm_le_one (u : GL (Fin n) (Qp p)) (h : ∀ a b, ‖u.val a b‖ ≤ 1) (h' : ∀ a b, ‖u⁻¹.val a b‖ ≤ 1) :
    ∃ v : GL (Fin n) (Ol p), Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) v = u := by
  let A : Matrix (Fin n) (Fin n) (Ol p) := fun a b => ⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h a b)⟩
  let B : Matrix (Fin n) (Fin n) (Ol p) := fun a b => ⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h' a b)⟩
  have inj : Function.Injective ((algebraMap (Ol p) (Ql p)).mapMatrix (m := Fin n)) :=
    Matrix.map_injective Subtype.val_injective
  have eA : (algebraMap (Ol p) (Ql p)).mapMatrix A = u.val := rfl
  have eB : (algebraMap (Ol p) (Ql p)).mapMatrix B = u⁻¹.val := rfl
  refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext eA⟩
  · rw [map_mul, eA, eB, Units.mul_inv, map_one]
  · rw [map_mul, eA, eB, Units.inv_mul, map_one]

theorem lift_rep {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (hi : IsIntegralRepOn H ρ) (g : Γ p) :
    ∃ v : GL (Fin n) (Ol p), g ∈ H →
      Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) v = ρ g := by
  by_cases hg : g ∈ H
  · exact (exists_integral_lift_of_norm_le_one (ρ g) (hi g hg) (h.inv hg ▸ hi _ (inv_mem hg))).imp fun _ a _ => a
  · exact ⟨1, fun a => (hg a).elim⟩

theorem push_ex (j : Qb →+* Qp p) {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ)
    (hi : IsIntegralRepOn H ρ) : ∃ σ : Rep n (Ol p), ∀ g ∈ H, localPullbackRep j σ g = ρ g := by
  choose v hv using lift_rep h hi
  refine ⟨fun g => v (Function.invFun (res j) g), fun g hg => ?_⟩
  rw [localPullbackRep, gen, Function.leftInverse_invFun (res_inj j) g, hv g hg]

theorem eps_res (j : Qb →+* Qp p) (g : Γ p) : eps p (res j g) = epsL g := by
  have : cyclotomicCharacter Qb p (res j g).toRingEquiv = cyclotomicCharacter (Qp p) p g.toRingEquiv := by
    refine Units.ext (PadicInt.ext_of_toZModPow.1 fun k => ?_)
    rw [cyclotomicCharacter.toZModPow (L := Qb)]
    refine (modularCyclotomicCharacter.unique _ _ _ fun t ht => j.injective ?_).symm
    have h1 : (j t) ^ p ^ k = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht]; simp
    rw [map_pow, ← cyclotomicCharacter.spec p g.toRingEquiv _ h1]
    exact res_spec j g t
  rw [eps, this, epsL]; rfl

theorem res_mem_inertia_iff_degree_zero (h : Ind j P) (g : Γ p) : res j g ∈ Ine P ↔ Deg g 0 0 := by
  refine ⟨fun a x hx => by simpa using norm_sub_lt_one_of_res_mem_inertia h.max h a x hx, fun a => mem_Ine.2 fun x => ?_⟩
  rw [h, show ((res j g • x - x : Zb) : Qb) = res j g x - x from map_sub (algebraMap Zb Qb) _ _,
    map_sub, res_spec]
  simpa using a _ (norm_j j x)

theorem exists_lat {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) :
    ∃ X : GL (Fin n) (Qp p), IsIntegralRepOn H fun g => X * ρ g * X⁻¹ := by
  classical
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen h.1).isCompact
  have hc : Continuous fun g : H => (ρ g).val := h.2.2.domRestrict
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : H => (fun g => x⁻¹ * g) ⁻¹' {g : H | ∀ a b, ‖((ρ g).val - 1) a b‖ < 1})
    (fun x => by
      refine IsOpen.preimage (by fun_prop) ?_
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        isOpen_lt ((hc.sub continuous_const).matrix_elem a b).norm continuous_const)
    (fun g _ => Set.mem_iUnion.2 ⟨g, by simp [h.one]⟩)
  let L : Submodule (Ol p) (Fin n → Qp p) :=
    Submodule.span _ (Set.range fun c : T × Fin n => (ρ c.1).val.col c.2)
  have hL : ∀ g ∈ H, ∀ b, (ρ g).val.col b ∈ L := fun g hg b => by
    obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
    have e : ρ g = ρ x * ρ (x⁻¹ * ⟨g, hg⟩ : H) := by
      rw [← h.2.1 _ x.2 _ (Subtype.prop _)]; simp
    have i : ∀ c, (ρ (x⁻¹ * ⟨g, hg⟩ : H)).val c b ∈ Ol p := fun c => by
      have h2 := IsUltrametricDist.norm_add_le_max
        (((ρ (x⁻¹ * ⟨g, hg⟩ : H)).val - 1) c b) ((1 : Matrix (Fin n) (Fin n) (Qp p)) c b)
      rw [Matrix.sub_apply, sub_add_cancel] at h2
      refine mem_padicClosureIntegers_iff_norm_le_one₂.2 (h2.trans (max_le (h1 c b).le ?_))
      rw [Matrix.one_apply]; split_ifs <;> simp
    have e2 : (ρ g).val.col b = ∑ c, (⟨_, i c⟩ : Ol p) • (ρ x).val.col c := by
      ext a
      rw [e, Units.val_mul, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [e2]
    exact sum_mem fun c _ => L.smul_mem _ (Submodule.subset_span ⟨(⟨x, hx⟩, c), rfl⟩)
  have st : ∀ g ∈ H, ∀ v ∈ L, (ρ g).val *ᵥ v ∈ L := fun g hg v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, rfl⟩ := hv
      have := hL _ (mul_mem hg c.1.1.2) c.2
      rwa [h.2.1 _ hg _ c.1.1.2] at this
    | zero => simp
    | add x y _ _ a b => rw [Matrix.mulVec_add]; exact add_mem a b
    | smul c x _ a => rw [Matrix.mulVec_smul]; exact L.smul_mem _ a
  have : Module.Finite (Ol p) L := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol p) L := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free (Ol p) L := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (Ol p) L
  have li : LinearIndependent (Qp p) fun i => (b i : Fin n → Qp p) :=
    (LinearIndependent.iff_fractionRing (Ol p) (Qp p)).1 (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sp : ∀ v (hv : v ∈ L), v = ∑ i, (b.repr ⟨v, hv⟩ i : Qp p) • (b i : Fin n → Qp p) := fun v hv => by
    have := congrArg L.subtype (b.sum_repr ⟨v, hv⟩)
    rw [map_sum] at this
    exact this.symm
  let B₀ := Module.Basis.mk li (by
    rw [← (Pi.basisFun (Qp p) (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have := hL 1 H.one_mem c
    rw [h.one] at this
    have e : Pi.basisFun (Qp p) (Fin n) c = (1 : GL (Fin n) (Qp p)).val.col c := by
      ext a; simp [Matrix.one_apply, Pi.single_apply]
    rw [e, sp _ this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let e := B₀.indexEquiv (Pi.basisFun (Qp p) (Fin n))
  let B := B₀.reindex e
  have hB : ∀ i, B i = b (e.symm i) := fun i => by simp [B, B₀]
  refine ⟨⟨B.toMatrix (Pi.basisFun _ _), (Pi.basisFun _ _).toMatrix B, by simp, by simp⟩,
    fun g hg a c => ?_⟩
  have h1 := sp _ (st g hg _ (b (e.symm c)).2)
  have h2 : (ρ g).val * (Pi.basisFun _ _).toMatrix B = (Pi.basisFun _ _).toMatrix B *
      Matrix.of fun a c => (b.repr ⟨_, st g hg _ (b (e.symm c)).2⟩ (e.symm a) : Qp p) := by
    ext a c
    have h1 := congrFun (sp _ (st g hg _ (b (e.symm c)).2)) a
    rw [Finset.sum_apply, ← e.symm.sum_comp] at h1
    simp only [Matrix.mul_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, hB, Matrix.of_apply]
    exact h1.trans (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  simp only [Units.val_mul, Units.inv_mk, mul_assoc, h2]
  rw [← mul_assoc, Module.Basis.toMatrix_mul_toMatrix_flip, one_mul]
  exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)

theorem trans (p : ℕ) [Fact p.Prime] : T.Trans p where
  ex _ := exists_ind
  ind j := (exists_P j).imp fun _ h => ⟨h.max, Ind.mem h, h⟩
  conj _ _ _ h h' := (exists_gal h.max h h').imp fun _ a x => (a x).symm
  inj j := ⟨res_inj j, res_cont j, Metric.denseRange_iff.2 fun x ε e =>
    (dense j x e).imp fun _ a => by rw [dist_eq_norm]; exact a.1⟩
  range P j h := Subgroup.ext fun g => ⟨by rintro ⟨γ, rfl⟩; exact res_dec h γ, res_surj h.max h⟩
  op P j k h _ := ⟨isOpen_localGaloisSubgroup h k, Subgroup.ext fun _ => mem_localGaloisSubgroup_iff h, fun U hU =>
    (exact_fld h k U hU).imp fun _ a => ⟨a.1, a.2.1, a.2.2.le.trans inf_le_right⟩⟩
  exact P j k h _ U hle hU :=
    (exact_fld h k U hU).imp fun _ a => ⟨a.1, a.2.1, a.2.2.trans (inf_eq_right.2 hle)⟩
  rep n P j k ρ h _ := ⟨isRepL h, isRep_of h⟩
  push n P j H ρ _ := push_ex j
  eps := eps_res
  ine _ _ g h := res_mem_inertia_iff_degree_zero h g
  fixed H h := ⟨_, (open_fix h).2, (open_fix h).1⟩
  fld n H ρ h hi E₀ _ := by
    obtain ⟨E, fd, hE⟩ := def_fld (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Qp p)).toRingHom h
    choose v hv using lift_rep h hi
    have : ∀ g, ∃ w : GL (Fin n) (OE (E₀ ⊔ E)), g ∈ H →
        Matrix.GeneralLinearGroup.map (OE (E₀ ⊔ E)).val.toRingHom w = ρ g := fun g => by
      by_cases hg : g ∈ H
      · refine (lift_GL (E₀ ⊔ E) (v g) (fun a b => (le_sup_right : E ≤ _) ?_)
          fun a b => (le_sup_right : E ≤ _) ?_).imp fun _ a _ => a.trans (hv g hg)
        · have := hE g hg a b
          rwa [← hv g hg] at this
        · have := hE _ (inv_mem hg) a b
          rwa [h.inv hg, ← hv g hg, ← map_inv] at this
      · exact ⟨1, fun a => (hg a).elim⟩
    choose w hw using this
    exact ⟨E₀ ⊔ E, w, le_sup_left, inferInstance, hw⟩
  lat _ _ _ := exists_lat

end PadicHodge
end
section

open scoped TensorProduct Classical Matrix Kronecker
open Matrix

namespace PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}
section
variable {T T' : Type} [CommRing T] [CommRing T']
def kr (X : Matrix (Fin n) (Fin n) T) (Y : Matrix (Fin n') (Fin n') T) :
    Matrix (Fin (n * n')) (Fin (n * n')) T := reindex finProdFinEquiv finProdFinEquiv (X ⊗ₖ Y)
theorem finKronecker_mul₃ (X X' : Matrix (Fin n) (Fin n) T) (Y Y' : Matrix (Fin n') (Fin n') T) :
    kr X Y * kr X' Y' = kr (X * X') (Y * Y') := by simp [kr, mul_kronecker_mul]
theorem finKronecker_map {F : Type} [FunLike F T T'] [MulHomClass F T T'] (f : F) (X : Matrix (Fin n) (Fin n) T)
    (Y : Matrix (Fin n') (Fin n') T) : (kr X Y).map f = kr (X.map f) (Y.map f) := by
  ext; simp [kr]
theorem finKronecker_diagonal (a : Fin n → T) (b : Fin n' → T) : kr (diagonal a) (diagonal b) =
    diagonal fun k => a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2 := by
  rw [kr, diagonal_kronecker_diagonal, reindex_apply, submatrix_diagonal_equiv]; rfl
theorem finKronecker_one₃ : kr (1 : Matrix (Fin n) (Fin n) T) (1 : Matrix (Fin n') (Fin n') T) = 1 := by simp [kr]
def krG (X : GL (Fin n) T) (Y : GL (Fin n') T) : GL (Fin (n * n')) T :=
  ⟨kr X.val Y.val, kr X⁻¹.val Y⁻¹.val, by simp [finKronecker_mul₃, finKronecker_one₃], by simp [finKronecker_mul₃, finKronecker_one₃]⟩
def inverseTransposeGL (X : GL (Fin n) T) : GL (Fin n) T :=
  ⟨X⁻¹.valᵀ, X.valᵀ, by simp [← transpose_mul], by simp [← transpose_mul]⟩
theorem dual_eq {F : Type} [FunLike F T T] [RingHomClass F T T] (τ : F)
    {R R' W V : Matrix (Fin n) (Fin n) T} {d d' : Fin n → T} (h1 : R * R' = 1)
    (h2 : W * V = 1) (h3 : diagonal d * diagonal d' = 1) (h : R * W.map τ * diagonal d = W) :
    R'ᵀ * Vᵀ.map τ * diagonal d' = Vᵀ := by
  have a : V * R * W.map τ * diagonal d = 1 := by
    rw [Matrix.mul_assoc V, Matrix.mul_assoc V, h, mul_eq_one_comm.1 h2]
  have b : W.map τ * V.map τ = 1 := by rw [← Matrix.map_mul, h2]; simp
  have c : diagonal d * (V * R) = V.map τ := by
    rw [← mul_one (diagonal d * _), ← b, ← mul_assoc, mul_assoc (diagonal d), mul_eq_one_comm.1 a, one_mul]
  rw [transpose_map, ← c, ← diagonal_transpose d', ← transpose_mul, ← transpose_mul, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 h3, one_mul, mul_assoc, h1, mul_one]
theorem map_inv_mul {F : Type} [FunLike F T T'] [RingHomClass F T T'] (f : F) (X : GL (Fin n) T) :
    X.val.map f * X⁻¹.val.map f = 1 := by rw [← Matrix.map_mul]; simp
end

variable {H H' : Subgroup (Γ p)} {ρ τ ρ₁ : LRep p n} {ρ' : LRep p n'}
theorem rep_tens {τ : LRep p (n * n')} (e : ∀ g ∈ H, (τ g).val = kr (ρ g).val (ρ' g).val)
    (h : IsRepL H ρ) (h' : IsRepL H ρ') : IsRepL H τ := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ContinuousOn.congr ?_ e⟩
  · simp [e _ (mul_mem ha hb), e a ha, e b hb, finKronecker_mul₃, h.2.1 a ha b hb, h'.2.1 a ha b hb]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact (continuousOn_pi.1 (continuousOn_pi.1 h.2.2 _) _).mul
      (continuousOn_pi.1 (continuousOn_pi.1 h'.2.2 _) _)
theorem rep_dual (e : ∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) (h : IsRepL H ρ) : IsRepL H τ := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ContinuousOn.congr (f := fun g => (ρ g⁻¹).valᵀ) ?_
    fun g hg => by simp only [e g hg, h.inv hg]⟩
  · rw [Units.val_mul, e _ (mul_mem ha hb), e a ha, e b hb, h.2.1 a ha b hb, _root_.mul_inv_rev,
      Units.val_mul, transpose_mul]
  · exact (continuous_id.matrix_transpose).comp_continuousOn
      (h.2.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg)
theorem cont_eps (c : ℤ) : Continuous fun g : Γ p => ((epsL g ^ c : (Qp p)ˣ) : Qp p) := by
  have h1 : Continuous fun g : Γ p => ((cyclotomicCharacter (Qp p) p g.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp ((cyclotomicCharacter.continuous p ℚ_[p] (Qp p)).zpow c)
  have h2 : Continuous (algebraMap ℤ_[p] (Qp p)) :=
    (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap_padicInt₆).continuous
  refine (h2.comp h1).congr fun g => ?_
  rw [epsL, ← map_zpow]; rfl
theorem rep_twist {c : ℤ} (e : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val)
    (h : IsRepL H ρ) : IsRepL H τ := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ContinuousOn.congr ((cont_eps c).continuousOn.smul h.2.2) e⟩
  rw [Units.val_mul, e _ (mul_mem ha hb), e a ha, e b hb, h.2.1 a ha b hb, cyclotomicCharacter_map_mul, mul_zpow]
  simp [smul_smul, mul_comm]
theorem rep_res {X : GL (Fin n) (Qp p)} {s : Γ p} (ho : IsOpen (H' : Set (Γ p)))
    (h1 : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', τ g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (h : IsRepL H ρ) : IsRepL H' τ := by
  refine ⟨ho, fun a ha b hb => ?_, ContinuousOn.congr
    (f := fun g => X.val * (ρ (s⁻¹ * g * s)).val * X⁻¹.val) ?_ fun g hg => by simp only [e g hg]; rfl⟩
  · rw [e _ (mul_mem ha hb), e a ha, e b hb, show s⁻¹ * (a * b) * s = s⁻¹ * a * s * (s⁻¹ * b * s) by group,
      h.2.1 _ (h1 a ha) _ (h1 b hb)]; group
  · exact (continuousOn_const.mul (h.2.2.comp (by fun_prop) h1)).mul continuousOn_const
theorem rep_one (ho : IsOpen (H : Set (Γ p))) : IsRepL H (1 : LRep p n) :=
  ⟨ho, by simp, continuousOn_const⟩
theorem rep_diag {χ : Fin n → Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p))) :
    IsRepL H (dgL χ) ↔ ∀ l, IsRepL H (dgL fun _ : Fin 1 => χ l) := by
  have : ∀ {m} (χ : Fin m → Γ p → (Qp p)ˣ), IsRepL H (dgL χ) ↔ ∀ l,
      (∀ a ∈ H, ∀ b ∈ H, (χ l (a * b) : Qp p) = χ l a * χ l b) ∧
        ContinuousOn (fun g => (χ l g : Qp p)) H := fun χ =>
    ⟨fun h l => ⟨fun a ha b hb => by
      simpa [dgL] using congrArg (fun x => x.val l l) (h.2.1 a ha b hb),
      by simpa [dgL] using continuousOn_pi.1 (continuousOn_pi.1 h.2.2 l) l⟩,
    fun h => ⟨ho, fun a ha b hb => Units.ext (by simp [dgL, fun l => (h l).1 a ha b hb]),
      continuous_id.matrix_diagonal.comp_continuousOn (continuousOn_pi.2 fun l => (h l).2)⟩⟩
  simp [this]

variable {T T' : Type} [CommRing T] [CommRing T'] [Algebra (Qp p) T] [Algebra (Qp p) T']
  {σ : Γ p → T →ₐ[Qp p] T} {σ' : Γ p → T' →ₐ[Qp p] T'}
def acT (σ : Γ p → T →ₐ[Qp p] T) (ρ : LRep p n) (g : Γ p) (W : Matrix (Fin n) (Fin n) T) :
    Matrix (Fin n) (Fin n) T := (ρ g).val.map (algebraMap _ _) * W.map (σ g)
def IsAdmissibleOver (σ : Γ p → T →ₐ[Qp p] T) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ W : GL (Fin n) T, ∀ g ∈ H, acT σ ρ g W.val = W.val
theorem IsAdmissibleOver.map (F : T →ₐ[Qp p] T') (hF : ∀ g x, F (σ g x) = σ' g (F x)) (h : IsAdmissibleOver σ H ρ) : IsAdmissibleOver σ' H ρ := by
  obtain ⟨W, h⟩ := h
  refine ⟨GeneralLinearGroup.map F.toRingHom W, fun g hg => ?_⟩
  have := congrArg (·.map F) (h g hg)
  simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, hF, AlgHom.commutes] at this
  exact this
theorem IsAdmissibleOver.tens {τ : LRep p (n * n')} (e : ∀ g ∈ H, (τ g).val = kr (ρ g).val (ρ' g).val)
    (h : IsAdmissibleOver σ H ρ) (h' : IsAdmissibleOver σ H ρ') : IsAdmissibleOver σ H τ := by
  obtain ⟨W, h⟩ := h
  obtain ⟨W', h'⟩ := h'
  refine ⟨krG W W', fun g hg => ?_⟩
  rw [acT, e g hg, krG, finKronecker_map, finKronecker_map, finKronecker_mul₃]
  exact congrArg₂ kr (h g hg) (h' g hg)
theorem IsAdmissibleOver.dual (e : ∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) (h : IsAdmissibleOver σ H ρ) : IsAdmissibleOver σ H τ := by
  obtain ⟨W, h⟩ := h
  refine ⟨inverseTransposeGL W, fun g hg => ?_⟩
  have := dual_eq (σ g) (d := 1) (d' := 1) (map_inv_mul (algebraMap _ T) (ρ g)) W.mul_inv (by simp)
    (by simpa [acT] using h g hg)
  rw [acT, e g hg, transpose_map]
  simpa [inverseTransposeGL] using this
theorem IsAdmissibleOver.twist {c : ℤ} (e : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val)
    (u : Tˣ) (hu : ∀ g, σ g u = algebraMap (Qp p) T (epsL g) * u) (h : IsAdmissibleOver σ H ρ) : IsAdmissibleOver σ H τ := by
  obtain ⟨W, h⟩ := h
  refine ⟨Units.map (algebraMap T (Matrix _ _ T)).toMonoidHom (u ^ (-c)) * W, fun g hg => ?_⟩
  have h1 : Units.map (σ g).toMonoidHom u = Units.map (algebraMap (Qp p) T).toMonoidHom (epsL g) * u :=
    Units.ext (hu g)
  have h2 : algebraMap (Qp p) T (epsL g ^ c : _ˣ) * σ g (u ^ (-c) : Tˣ) = (u ^ (-c) : Tˣ) := by
    have : Units.map (algebraMap (Qp p) T).toMonoidHom (epsL g ^ c) *
        Units.map (σ g).toMonoidHom (u ^ (-c)) = u ^ (-c) := by
      rw [map_zpow, map_zpow, h1, mul_zpow, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
    exact congrArg Units.val this
  have h3 : (Units.map (algebraMap T (Matrix _ _ T)).toMonoidHom (u ^ (-c)) * W).val =
    (u ^ (-c)).val • W.val := (Algebra.smul_def _ _).symm
  rw [h3, acT, e g hg, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _),
    smul_mul_smul_comm, h2]
  exact congrArg _ (h g hg)
theorem semilinearAction_conj {X : GL (Fin n) (Qp p)} {s g : Γ p} (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x))
    (e : τ g = X * ρ (s⁻¹ * g * s) * X⁻¹) (W) : acT σ τ g (X.val.map (algebraMap _ _) * W.map (σ s)) =
      X.val.map (algebraMap _ _) * (acT σ ρ (s⁻¹ * g * s) W).map (σ s) := by
  simp only [acT, e, Units.val_mul, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes,
    ← hσ, mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc (X⁻¹.val.map _), ← Matrix.map_mul]; simp
theorem IsAdmissibleOver.res {X : GL (Fin n) (Qp p)} {s : Γ p} (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x))
    (h1 : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', τ g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (h : IsAdmissibleOver σ H ρ) : IsAdmissibleOver σ H' τ := by
  obtain ⟨W, h⟩ := h
  exact ⟨GeneralLinearGroup.map (algebraMap _ _) X * GeneralLinearGroup.map (σ s).toRingHom W,
    fun g hg => (semilinearAction_conj hσ (e g hg) _).trans (by rw [h _ (h1 g hg)]; rfl)⟩
theorem IsAdmissibleOver.one : IsAdmissibleOver σ H (1 : LRep p n) := ⟨1, fun g _ => by simp [acT]⟩
theorem IsAdmissibleOver.diag {χ : Fin n → Γ p → (Qp p)ˣ} (h : ∀ l, IsAdmissibleOver σ H (dgL fun _ : Fin 1 => χ l)) :
    IsAdmissibleOver σ H (dgL χ) := by
  choose W h using h
  refine ⟨⟨diagonal fun l => (W l).val 0 0, diagonal fun l => (W l)⁻¹.val 0 0, ?_, ?_⟩, fun g hg => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext l
    simpa [Matrix.mul_apply] using congrFun (congrFun (W l).mul_inv 0) 0
  · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext l
    simpa [Matrix.mul_apply] using congrFun (congrFun (W l).inv_mul 0) 0
  · simp only [acT, dgL, diagonal_map (map_zero _), diagonal_mul_diagonal]; congr 1; funext l
    simpa [acT, dgL, Matrix.mul_apply] using congrFun (congrFun (h l g hg) 0) 0

theorem unit_comb {k : Type} [Field k] [Infinite k] [Algebra k T] (a b : Fin n → T)
    (h : ∑ j, a j * b j = 1) (hi : ∀ i j, IsIntegral k (a i * b j)) :
    ∃ c : Fin n → k, IsUnit (∑ i, c i • a i) := by
  let F := Algebra.adjoin k (Set.range fun z : Fin n × Fin n => a z.1 * b z.2)
  have : Module.Finite k F := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    (by rintro _ ⟨z, rfl⟩; exact hi _ _)
  have : IsArtinianRing F := IsArtinianRing.of_finite k F
  let x : Fin n → Fin n → F := fun i j => ⟨a i * b j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (K := k)
    (fun m : MaximalSpectrum F => ⨅ j, (m.asIdeal.restrictScalars k).comap
      (Fintype.linearCombination k fun i => x i j)) fun m hm => by
    refine m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [show (1 : F) = ∑ j, x j j from Subtype.ext (by simpa [x] using h.symm)]
    refine sum_mem fun j _ => ?_
    simpa using (Submodule.mem_iInf _).1 (hm.ge (x := Pi.single j 1) trivial) j
  have h1 : Ideal.span (Set.range fun j => ∑ i, c i • x i j) = ⊤ := by
    by_contra h1
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ h1
    exact hc ⟨m, hm⟩ ((Submodule.mem_iInf _).2 fun j => le (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨f, hf⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 h1)
  refine ⟨c, IsUnit.of_mul_eq_one (∑ j, (f j).1 * b j) ?_⟩
  have := congrArg Subtype.val hf
  simp only [x, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SetLike.val_smul, OneMemClass.coe_one] at this
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Algebra.smul_def]; ring
theorem IsAdmissibleOver.diag' {χ : Fin n → Γ p → (Qp p)ˣ} (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x)
    (h : IsAdmissibleOver σ H (dgL χ)) (l) : IsAdmissibleOver σ H (dgL fun _ : Fin 1 => χ l) := by
  obtain ⟨V, hV⟩ := id h
  have h1 : ∀ g ∈ H, ∀ j, algebraMap _ T (χ l g : Qp p) * σ g (V.val l j) = V.val l j := fun g hg j => by
    simpa [acT, dgL, diagonal_map] using congrFun (congrFun (hV g hg) l) j
  have h2 : ∀ g ∈ H, ∀ j, algebraMap _ T ((χ l g)⁻¹ : _ˣ).val * σ g (V⁻¹.val j l) = V⁻¹.val j l :=
    fun g hg j => by
    have := dual_eq (σ g) (d := 1) (d' := 1) (map_inv_mul (algebraMap _ T) (dgL χ g)) V.mul_inv (by simp)
      (by simpa [acT] using hV g hg)
    simpa [dgL, diagonal_map, -coe_units_inv] using congrFun (congrFun this l) j
  obtain ⟨c, u, hu⟩ := unit_comb (k := Qp p) (fun j => V.val l j) (fun j => V⁻¹.val j l)
    (by simpa [Matrix.mul_apply] using congrFun (congrFun V.mul_inv l) l) fun i j => hi _ fun g hg => by
      conv_rhs => rw [← h1 g hg, ← h2 g hg, mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, one_mul,
        ← map_mul]
  refine ⟨Units.map (algebraMap T (Matrix _ _ T)).toMonoidHom u, fun g hg => ?_⟩
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  have : algebraMap _ T (χ l g : Qp p) * σ g u = u := by simp [hu, Finset.mul_sum, h1 g hg]
  simpa [acT, dgL, Matrix.mul_apply, algebraMap_matrix_apply] using this

theorem semilinearAction_mul (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x)) {g h} (e : ρ (g * h) = ρ g * ρ h) (W) :
    acT σ ρ (g * h) W = acT σ ρ g (acT σ ρ h W) := by
  simp only [acT, e, Units.val_mul, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes,
    ← hσ, mul_assoc]
theorem IsAdmissibleOver.desc (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x)) (Z : Subgroup (Γ p)) [Z.Normal]
    [Fintype (Γ p ⧸ Z)] (e : Γ p ⧸ Z → T) (he : CompleteOrthogonalIdempotents e)
    (hs : ∀ g q, σ g (e q) = e (g * q)) (hρ : IsRepL H ρ) (h : IsAdmissibleOver σ (H ⊓ Z) ρ) : IsAdmissibleOver σ H ρ := by
  obtain ⟨W, h⟩ := h
  let K := H.map (QuotientGroup.mk' Z)
  let r : Γ p ⧸ Z → Γ p ⧸ Z := fun q => (Quotient.mk (QuotientGroup.rightRel K) q).out
  choose k k1 k2 using fun q => show q * (r q)⁻¹ ∈ K from
    QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq _))
  replace k1 : ∀ q, k q ∈ H := k1
  have h1 : ∀ g ∈ H, ∀ q, acT σ ρ g (acT σ ρ (k q) W.val) = acT σ ρ (k (g * q)) W.val := fun g hg q => by
    have a : r (g * q) = r q := congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2
      (Subgroup.mem_map.2 ⟨g⁻¹, inv_mem hg, by simp⟩)))
    have b : (k (g * q))⁻¹ * (g * k q) ∈ H ⊓ Z := Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _)) (mul_mem hg (k1 _)), by
      rw [← QuotientGroup.eq]
      change QuotientGroup.mk' Z _ = QuotientGroup.mk' Z _
      rw [map_mul, k2, k2, a, mul_assoc]; rfl⟩
    conv_rhs => rw [← h _ b, ← semilinearAction_mul hσ (hρ.2.1 _ (k1 _) _ b.1), mul_inv_cancel_left,
      semilinearAction_mul hσ (hρ.2.1 _ hg _ (k1 _))]
  let U : Γ p ⧸ Z → GL (Fin n) T := fun q => GeneralLinearGroup.map (algebraMap _ _) (ρ (k q)) *
    GeneralLinearGroup.map (σ (k q)).toRingHom W
  have h2 : (∑ q, e q • (U q).val) * (∑ q, e q • (U q)⁻¹.val) = 1 := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_eq_single q
      (fun q' _ hq => by rw [he.ortho hq, zero_smul]) (by simp)]
    simp [(he.idem _).eq, ← Finset.sum_smul, he.complete]
  refine ⟨⟨_, _, h2, mul_eq_one_comm.1 h2⟩, fun g hg => ?_⟩
  change acT σ ρ g (∑ q, e q • acT σ ρ (k q) W.val) = ∑ q, e q • acT σ ρ (k q) W.val
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (g : Γ p ⧸ Z)) fun q => e q • acT σ ρ (k q) W.val)
  simp only [Equiv.coe_mulLeft, ← h1 g hg, ← hs]
  rw [acT, show ∀ X : Matrix (Fin n) (Fin n) T, X.map (σ g) = (σ g).mapMatrix X from fun _ => rfl, map_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [AlgHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul]; rfl
end
end PadicHodge.W
end
