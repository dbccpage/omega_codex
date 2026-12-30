import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
noncomputable section
open scoped Pointwise
namespace ArtinAllFields.Cx.BruhatCochains.BruhatPeriod
open Kron (IsTest kuhn)
open Matrix Adic Filter Topology NumberField
variable (p f : ℕ) [hp : Fact p.Prime]

def ball : OpenAddSubgroup (Fin f → ℚ_[p]) := IsUltrametricDist.closedBall_openAddSubgroup _ one_pos
theorem co_ball : IsCompactOpenAddSubgroup (ball p f).toAddSubgroup := ⟨isCompact_closedBall _ _, (ball p f).isOpen⟩

def dm : GL (Fin f) ℚ_[p] →* ℚ_[p] := (Units.coeHom _).comp GeneralLinearGroup.det * (Rat.castHom ℚ_[p]).toMonoidHom.comp
  ((co_ball p f).char (fun A : GL (Fin f) ℚ_[p] => A.val.mulVecLin.toAddMonoidHom) (fun A => A.val.mulVecLin.continuous_on_pi) (by simp) (by simp))

def DeterminantNormKernel : Subgroup (GL (Fin f) ℚ_[p]) := (normHom.toMonoidHom.comp (dm p f)).ker

def orientationCharacter : DeterminantNormKernel p f →* ℤ_[p] where
  toFun A := ⟨dm p f A⁻¹.1, le_of_eq A⁻¹.2⟩
  map_one' := PadicInt.ext (map_one (dm p f))
  map_mul' A B := PadicInt.ext (((dm p f).map_mul B⁻¹.1 A⁻¹.1).trans (mul_comm _ _))

instance : ContinuousSMul (DeterminantNormKernel p f) (Fin f → ℚ_[p]) := ⟨(Units.continuous_val.comp continuous_fst.subtype_val).matrix_mulVec continuous_snd⟩

variable {p f}

theorem smul_eq (A : DeterminantNormKernel p f) (x : Fin f → ℚ_[p]) : A • x = A.1.1 *ᵥ x := rfl

theorem ori_mul_dm_eq_one (A : DeterminantNormKernel p f) : orientationCharacter p f A * dm p f A = 1 := ((dm p f).map_mul _ _).symm.trans (by simp)

theorem mul_det_mul_relIndex_eq_iff_mul_dm_eq_one {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] {e : Q →+ Fin f → ℚ_[p]} (he : IsHomeomorph e) {L : AddSubgroup Q} (c : IsCompactOpenAddSubgroup L)
    {h : Q →+ Q} {A : GL (Fin f) ℚ_[p]} (k : ∀ x, e (h x) = A.1 *ᵥ e x) {u : ℚ_[p]} :
    u * A.1.det * L.relIndex (L.map h) = (L.map h).relIndex L ↔ u * dm p f A = 1 := by
  have c' : IsCompactOpenAddSubgroup (L.map e) := ⟨c.1.image he.continuous, he.isOpenMap _ c.2⟩
  have m : (L.map e).map A.val.mulVecLin.toAddMonoidHom = (L.map h).map e := by
    rw [AddSubgroup.map_map, AddSubgroup.map_map]; congr 1; exact AddMonoidHom.ext fun x => (k x).symm
  have n := c'.ne (N := (L.map e).map A.val.mulVecLin.toAddMonoidHom)
    (A.val.mulVecLin.isOpenMap_of_finiteDimensional (mulVec_surjective_iff_isUnit.2 A.isUnit) _ c'.2)
  have d : dm p f A = A.1.det * md (ball p f).toAddSubgroup A.val.mulVecLin.toAddMonoidHom := rfl
  rw [m, AddSubgroup.relIndex_map_map_of_injective _ _ he.injective] at n
  rw [d, modulus_eq_of_co_of_isHomeomorph (h := A.val.mulVecLin.toAddMonoidHom) (co_ball p f) c' (A.val.toLinearEquiv' A.invertible).toContinuousLinearEquiv.toHomeomorph.isHomeomorph,
    md, m, idx_map he.injective, idx, ← div_eq_one_iff_eq (by simpa using n)]
  simp only [Rat.cast_div, Rat.cast_natCast, mul_div_assoc, mul_assoc]

theorem tendsto_of_tendsto_smul_unitBall {α : Type} {l : Filter α} {A : α → DeterminantNormKernel p f} {B : DeterminantNormKernel p f}
    (h : ∀ x : Fin f → ℚ_[p], ‖x‖ ≤ 1 → Tendsto (A · • x) l (𝓝 (B • x))) : Tendsto A l (𝓝 B) := by
  have e := Units.isEmbedding_val_mk' (M := Matrix (Fin f) (Fin f) ℚ_[p]) (fun A u => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 u).ne_zero)).continuousWithinAt) (by simp)
  refine tendsto_subtype_rng.2 (e.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_))
  exact (by simpa [smul_eq] using (h (Pi.single j 1) (by simp [Pi.norm_single])).apply_nhds i : Tendsto (fun a => (A a).1.1 i j) l (𝓝 (B.1.1 i j)))

variable (p f) in
theorem exists_std : ∃ (tr : _) (t : Fin f → Fin f → ℚ_[p]), IsAffTrace f (orientationCharacter p f) tr ∧ (∀ i, ‖t i‖ ≤ 1) ∧ ∃ r : ℕ,
    ∀ w : Finset (Fin f) → (Fin f → ℚ_[p]) × DeterminantNormKernel p f, (∀ T, ‖(w T).1 - ∑ i ∈ T, t i‖ ≤ ‖(p : ℚ_[p]) ^ (r + 1)‖) →
      (∀ T (x : Fin f → ℚ_[p]), ‖x‖ ≤ 1 → ‖(w T).2 • x - x‖ ≤ ‖(p : ℚ_[p]) ^ (r + 1)‖) → PadicInt.toZMod (kuhn (tr · {x | ‖x‖ ≤ 1}) w) = 1 := by
  have h : IsAdic p (.id (Fin f → ℚ_[p])) := ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa only [Nat.cast_smul_eq_nsmul] using isHomeomorph_smul₀ (α := Fin f → ℚ_[p]) (NeZero.ne (p : ℚ_[p])), .id,
    fun L x (e : x = 0) => ⟨1, hp.out.not_dvd_one, by simp [e]⟩⟩
  obtain ⟨C⟩ := AffTr.nonempty_chart h.quot h.tame
  obtain ⟨tr, co, ct, un, -⟩ := AffTr.main C (orientationCharacter p f) (fun A => ⟨A.1.1, C.L, fun _ => rfl, C.test,
      (mul_det_mul_relIndex_eq_iff_mul_dm_eq_one (e := .id _) .id ⟨C.test.1, C.test.2⟩ fun _ => rfl).2 (ori_mul_dm_eq_one A)⟩) fun m c hc => by
    let _ := (PadicInt.toZModPow (p := p) m).toAlgebra
    obtain ⟨r, P⟩ := h.exists_period (R := ZMod (p ^ m)) (τ := Multiplicative.toAdd) ⟨m, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
      ⟨h.homeo.bijective, fun _ _ => rfl, Multiplicative.toAdd.surjective.denseRange⟩ (MulAction.toPermHom _ (Fin f → ℚ_[p])) (c := c) hc C.L C.test C.std
    refine ⟨r, fun L t a b => (P L (fun j => .ofAdd (t j)) a b).imp fun z k => ⟨k.1, fun x => .trans ?_ (k.2 0 x)⟩⟩
    exact congrArg (kuhn _) (funext fun T => by rw [Finset.prod_map_toList]; exact (add_zero _).symm)
  have e := (Set.image_id _).symm.trans C.std
  refine ⟨tr, C.t, ⟨co, fun U _ => ct U, C.t, C.L, C.test, fun _ => vadd_coe_set (C.mem _), un⟩, fun i => e.le (C.mem _), ?_⟩
  rw [← e]
  by_contra! H
  choose w a b n using H
  have z : Tendsto (fun r => ‖(p : ℚ_[p]) ^ (r + 1)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).comp (tendsto_add_atTop_nat 1))
  have l (T) : Tendsto (w · T) atTop (𝓝 (∑ i ∈ T, C.t i, 1)) := (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (a · T) z)).prodMk_nhds
    (tendsto_of_tendsto_smul_unitBall fun x m => by rw [one_smul]; exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (b · T x m) z))
  have c : Continuous (kuhn (n := f) (tr · C.L)) := continuous_finsetSum _ fun _ _ => ((ct _).comp (continuous_pi fun _ => continuous_apply _)).zsmul _
  obtain ⟨r, k⟩ := (Metric.tendsto_nhds.1 ((c.tendsto' _ _ un).comp (tendsto_pi_nhds.2 l)) 1 one_pos).exists
  rw [dist_eq_norm, PadicInt.norm_lt_one_iff_dvd] at k
  exact n r (by simpa [sub_eq_zero] using map_dvd PadicInt.toZMod k)

theorem exists_basis {L : AddSubgroup (Fin f → ℚ_[p])} (c : IsCompactOpenAddSubgroup L) : ∃ B : GL (Fin f) ℚ_[p], ∀ x, B.1 *ᵥ x ∈ L ↔ ‖x‖ ≤ 1 := by
  obtain ⟨M, m, max⟩ := IsCompact.exists_isMaxOn (s := {M : Matrix (Fin f) (Fin f) ℚ_[p] | ∀ i, M i ∈ L}) (isCompact_pi_infinite fun _ => c.1)
    ⟨0, fun _ => L.zero_mem⟩ continuous_id.matrix_det.norm.continuousOn
  have ev : ∀ᶠ a : ℚ_[p] in 𝓝[≠] 0, ∀ i, a • (1 : Matrix (Fin f) (Fin f) ℚ_[p]) i ∈ L := eventually_all.2 fun i => nhdsWithin_le_nhds
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul _ _) (c.2.mem_nhds L.zero_mem))
  obtain ⟨a, ha, (a0 : a ≠ 0)⟩ := (ev.and self_mem_nhdsWithin).exists
  have pos : 0 < ‖M.det‖ := (norm_pos_iff.2 (by simp [a0])).trans_le (max (a := a • 1) ha)
  refine ⟨.mkOfDetNeZero Mᵀ (by simpa using pos), fun x => show Mᵀ *ᵥ x ∈ L ↔ _ from ?_⟩
  rw [mulVec_transpose, vecMul_eq_sum, pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun h i => (mul_le_iff_le_one_left pos).1 ?_, fun h => sum_mem fun i _ => ?_⟩
  · simpa [det_updateRow_sum] using max (a := M.updateRow i (∑ k, x k • M k)) fun j => by by_cases e : j = i <;> simp [e, h, m j]
  · exact PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => (a : ℚ_[p]) • M i ∈ L) ⟨x i, h i⟩
      ((L.isClosed_of_isOpen c.2).preimage (continuous_subtype_val.smul continuous_const)) fun n => by
        rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (m i) n

theorem exists_factor {R F : Type} [CommRing R] [CommRing F] [TopologicalSpace R] [TopologicalSpace F] {q : R →+* F} {s : F → R} {t : R}
    (cq : Continuous q) (cs : Continuous s) (qs : ∀ y, q (s y) = y) (sq : ∀ x, s (q x) = t * x) :
    ∃ (Q : Submodule R (Unit → R)) (j : Q ≃ₜ+ F), (∀ x, x ∈ Q ↔ ∀ j, t * x j = x j) ∧ ∀ (a : R) x, j (a • x) = q a * j x := by
  obtain ⟨Q, h⟩ : ∃ Q : Submodule R (Unit → R), ∀ x, x ∈ Q ↔ ∀ j, t * x j = x j := ⟨LinearMap.eqLocus (LinearMap.lsmul R _ t) .id, fun _ => funext_iff⟩
  have m (y) : (fun _ => s y) ∈ Q := (h _).2 fun _ => by rw [← sq, qs]
  exact ⟨Q, ⟨⟨⟨fun x => q (x.1 ()), fun y => ⟨_, m y⟩, fun x => Subtype.ext (funext fun j => (sq _).trans ((h _).1 x.2 j)), qs⟩, fun _ _ => q.map_add _ _⟩,
    cq.comp ((continuous_apply ()).comp continuous_subtype_val), (continuous_pi fun _ => cs).subtype_mk m⟩, h, fun _ _ => q.map_mul _ _⟩

variable {K : Type} [Field K] [NumberField K] {v : Pl K}
open ArtinSoluble.Z.K.Ad

variable (v) in
theorem exists_single : ∃ s : v.adicCompletion K → Af K, Continuous s ∧ (∀ y, ev v (s y) = y) ∧ ∀ x, s (ev v x) = idem {v} * x := by
  classical
  obtain ⟨s, e⟩ : ∃ s : v.adicCompletion K → Af K, ∀ y w, ev w (s y) = Pi.single (M := fun w : Pl K => w.adicCompletion K) v y w :=
    ⟨RestrictedProduct.single (fun v : Pl K => v.adicCompletionIntegers K) v, fun _ _ => rfl⟩
  refine ⟨s, continuous_iff_continuousAt.2 fun y => tendsto_fin (Set.finite_singleton v) (fun w (n : w ≠ v) => by simp [e, n]) ?_, by simp [e],
    fun x => ev_ext fun w => ?_⟩
  · rintro w rfl; simp only [e, Pi.single_eq_same]; exact tendsto_id
  · rcases eq_or_ne w v with rfl | n <;> simp [ev_idem, *]

theorem exists_idele (y : (v.adicCompletion K)ˣ) : ∃ x : (Af K)ˣ, ev v x.1 = y := by
  classical
  let A := fun v : Pl K => v.adicCompletionIntegers K
  let s : v.adicCompletion K →* Af K := ⟨⟨RestrictedProduct.mulSingle A v, RestrictedProduct.mulSingle_one A v⟩, RestrictedProduct.mulSingle_mul A v⟩
  exact ⟨Units.map s y, RestrictedProduct.mulSingle_eq_same A v y.1⟩

theorem exists_coords [IsTotallyComplex K] (w : v ∈ wild p K) (d : locDeg p v = f) : ∃ e : v.adicCompletion K ≃ₜ+ (Fin f → ℚ_[p]), ∀ x : (Af K)ˣ,
    ∃ A : GL (Fin f) ℚ_[p], (∀ y, e (ev v x.1 * y) = A.1 *ᵥ e y) ∧ (eps p {v} ℤ_[p] x⁻¹).1 * dm p f A = 1 := by
  obtain ⟨s, cs, qs, sq⟩ := exists_single v
  obtain ⟨Q, j, hQ, hj⟩ := exists_factor (continuous_ev v) cs qs sq
  obtain ⟨e, ad, ker, H⟩ := Adic.main (p := p) (g := f) (fun _ => {v}) Q hQ (by rw [Fintype.sum_unique, finsum_mem_singleton, d])
  have he : IsHomeomorph e := ⟨ad.quot.continuous, ad.quot.isOpenMap, (injective_iff_map_eq_zero e).2 fun x z =>
    (j.injective (by rw [hj, ev_idem, if_pos w, one_mul] : j x = j _)).trans ((ker x).1 z), ad.quot.surjective⟩
  obtain ⟨e', k⟩ : ∃ e' : v.adicCompletion K ≃ₜ+ (Fin f → ℚ_[p]), ∀ x, e' (j x) = e x :=
    ⟨j.symm.trans (.mk' he.homeomorph e.map_add), fun x => congrArg e (j.symm_apply_apply x)⟩
  refine ⟨e', fun x => ?_⟩
  obtain ⟨B, b⟩ : ∃ B : GL Unit (Af K), B.1 = diagonal fun _ => (part {v} x).1 := ⟨Units.map (scalar Unit).toMonoidHom (part {v} x), rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Q →+ Q, ∀ y, h y = (part {v} x).1 • y := ⟨smulAddHom (Af K) Q _, fun _ => rfl⟩
  obtain ⟨A, L, a, t, o⟩ := H B h (fun y => (hQ _).2 fun i => ev_ext fun u => by
    rw [Pi.sub_apply, b, mulVec_diagonal]; by_cases m : u = v <;> simp [ev_idem, Lc.ev_part, m]) fun y => funext fun i => by rw [hh, b, mulVec_diagonal]; rfl
  obtain ⟨A, rfl⟩ : IsUnit A := mulVec_surjective_iff_isUnit.1 (he.surjective.forall.2 fun y =>
    ⟨e ((part {v} x)⁻¹.1 • y), by rw [← a, hh, smul_smul, Units.mul_inv, one_smul]⟩)
  refine ⟨A, (EquivLike.surjective j).forall.2 fun y => by rw [k, ← a, ← k, hh, hj, Lc.ev_part, if_pos (Set.mem_singleton v)], ?_⟩
  rw [← (mul_det_mul_relIndex_eq_iff_mul_dm_eq_one he ⟨t.1, t.2⟩ a).1 o, show B.det = part {v} x from Units.ext (by simp [b]), ← (part {v}).map_inv x]
  simp only [eps, MonoidHom.comp_apply, Lc.part_univ]

theorem exists_rep {F G : Type} [NormedField F] [IsUltrametricDist F] (c : IsCompact {x : F | ‖x‖ ≤ 1}) {q : G → F} (su : ∀ y : Fˣ, ∃ x, q x = y)
    {u : G → ℤ_[p]ˣ} (e : F ≃ₜ+ (Fin f → ℚ_[p])) (h : ∀ x, ∃ A : GL (Fin f) ℚ_[p], (∀ y, e (q x * y) = A.1 *ᵥ e y) ∧ (u x).1 * dm p f A = 1) :
    ∃ (e : F ≃ₜ+ (Fin f → ℚ_[p])) (ρ : Fˣ →* DeterminantNormKernel p f), (∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ Continuous ρ ∧ (∀ a x, ρ a • e x = e (a * x)) ∧
      ∀ x (y : Fˣ), q x = y → orientationCharacter p f (ρ y) = u x := by
  let O := IsUltrametricDist.closedBall_openAddSubgroup F one_pos
  have o : {x : F | ‖x‖ ≤ 1} = O := Set.ext fun _ => mem_closedBall_zero_iff.symm
  obtain ⟨B, b⟩ := exists_basis (L := O.toAddSubgroup.comap e.symm.toAddMonoidHom)
    ⟨e.symm.toHomeomorph.isCompact_preimage.2 (o ▸ c : IsCompact (O : Set F)), O.isOpen.preimage e.symm.continuous⟩
  obtain ⟨e', k⟩ : ∃ e' : F ≃ₜ+ (Fin f → ℚ_[p]), ∀ x, e' x = B⁻¹.1 *ᵥ e x :=
    ⟨e.trans (B⁻¹.1.toLinearEquiv' B⁻¹.invertible).toContinuousLinearEquiv.toContinuousAddEquiv, fun _ => rfl⟩
  have H (x) : ∃ A : DeterminantNormKernel p f, (∀ y, A • e' y = e' (q x * y)) ∧ orientationCharacter p f A = u x := by
    obtain ⟨A, a, d⟩ := h x
    rw [show dm p f A = dm p f (B⁻¹ * A * B) by rw [map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]] at d
    have m : ‖dm p f (B⁻¹ * A * B)‖ = 1 := by simpa only [norm_mul, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units, one_mul, norm_one] using congrArg norm d
    exact ⟨⟨_, m⟩, fun y => by simp [smul_eq, k, a, -coe_units_inv],
      PadicInt.ext ((eq_inv_of_mul_eq_one_left (ori_mul_dm_eq_one _)).trans (eq_inv_of_mul_eq_one_left d).symm)⟩
  have ext {A B : DeterminantNormKernel p f} (h : ∀ y, A • e' y = B • e' y) : A = B := Subtype.ext (Units.ext (ext_iff_mulVec.2 (e'.surjective.forall.2 h)))
  choose A a d using H
  choose s hs using su
  refine ⟨e', .mk' (fun y => A (s y)) fun _ _ => ext (by simp [mul_smul, a, hs, mul_assoc]), fun x => ?_,
    continuous_iff_continuousAt.2 fun y => tendsto_of_tendsto_smul_unitBall ((EquivLike.surjective e').forall.2 fun x _ => ?_), by simp [a, hs],
    fun x y l => (congrArg _ (ext (by simp [a, hs, l]))).trans (d x)⟩
  · rw [← b, k, mulVec_mulVec, B.mul_inv, one_mulVec]
    exact (mem_closedBall_zero_iff (a := e.symm (e x))).trans (by rw [e.symm_apply_apply])
  · simp only [MonoidHom.mk'_apply, a, hs]; exact (e'.continuous.comp (Units.continuous_val.mul continuous_const)).tendsto y

end ArtinAllFields.Cx.BruhatCochains.BruhatPeriod
