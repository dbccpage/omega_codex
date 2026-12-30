import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Dichotomy
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Eigenvalues
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Plane

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T] (F : TraceFamily ρ T)

namespace Irreducibility

theorem exists_conj_toPlane {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) :
    ∃ (γ : G) (f : PlaneGroup p →ₜ* T), ∀ x, χ (F.act γ x) = χ (f (F.toPlane x)) := by
  have := F.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have hp : p.Prime := Fact.out
  let e (i : Index (n + 1)) : T := F.equiv.symm (.ofAdd (Pi.single i 1))
  obtain ⟨N, hN⟩ := Iwasawa.exists_character_pow_eq_one hχ
  choose k _ hk using fun i => (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (hN (e i)))
  obtain ⟨j, hj⟩ := Finite.exists_max k
  have power (i) : ∃ c : ℕ, χ (e j) ^ c = χ (e i) ∧ (i = j → c = 1) := by
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    obtain ⟨c, -, hc⟩ := (hk j ▸ IsPrimitiveRoot.orderOf (χ (e j))).eq_pow_of_pow_eq_one
      (orderOf_dvd_iff_pow_eq_one.1 (hk i ▸ pow_dvd_pow p (hj i)))
    exact ⟨c, hc, fun h' => (h h').elim⟩
  choose c hc hc₁ using power
  have cont : Continuous χ :=
    ((Iwasawa.continuous_eval_character hχ).comp Iwasawa.continuous_of).congr (Iwasawa.eval_of χ hχ)
  have key (x : T) :
      χ x = χ (IsFree.powerMap ((fun i => (c i : ℤ_[p])) ⬝ᵥ (F.equiv x).toAdd) (e j)) := by
    refine (IsBasis.of_equiv F.equiv).induction_on
      (P := fun x => χ x = χ (IsFree.powerMap ((fun i => (c i : ℤ_[p])) ⬝ᵥ (F.equiv x).toAdd) (e j))) x
      (isClosed_eq cont (cont.comp (IsFree.continuous_powerMap
        (continuous_const.dotProduct (continuous_toAdd.comp F.equiv.continuous)) continuous_const)))
      (by simp [IsFree.powerMap_zero]) (fun i => ?_) fun s t hs ht => ?_
    · simp only [F.equiv.apply_symm_apply, toAdd_ofAdd, dotProduct_single, mul_one,
        IsFree.powerMap_natCast, map_pow]
      exact (hc i).symm
    · simp only [map_mul, toAdd_mul, dotProduct_add, IsFree.powerMap_add, ← hs, ← ht]
  obtain ⟨A, hA, hAc⟩ := Symplectic.exists_mulVec_eq (v := fun i => (c i : ℤ_[p]))
    (w := Pi.single (.inl 0) 1) ⟨j, by simp [hc₁]⟩ ⟨.inl 0, by simp⟩
  obtain ⟨γ, hγ⟩ := ρ.full _ (SymplecticGroup.transpose_mem hA)
  refine ⟨γ, ⟨.mk' (fun s => IsFree.powerMap (s.toAdd 0) (e j)) fun _ _ => IsFree.powerMap_add ..,
    IsFree.continuous_powerMap ((continuous_apply 0).comp continuous_toAdd) continuous_const⟩,
    fun x => ?_⟩
  rw [key, F.equiv_act, hγ, dotProduct_mulVec, vecMul_transpose, hAc, single_dotProduct, one_mul]
  rfl

theorem exists_level {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) :
    ∃ N : ℕ, ∀ γ v, ρ.hom γ = Symplectic.transvection v ((p : ℤ_[p]) ^ N) → γ ∈ F.stabilizer χ := by
  have := F.isFree
  obtain ⟨N, hN⟩ := Iwasawa.exists_character_pow_eq_one hχ
  refine ⟨N, fun γ v h x => ?_⟩
  have : F.act γ x = x * F.equiv.symm (.ofAdd (Symplectic.form v (F.equiv x).toAdd • v)) ^ p ^ N :=
    F.ext_equiv <| by
      rw [F.equiv_act, h, Symplectic.transvection_mulVec, map_mul, map_pow, F.equiv.apply_symm_apply,
        toAdd_mul, toAdd_pow, toAdd_ofAdd, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [this, map_mul, map_pow, hN, mul_one]

variable {F} (P : F.PlaneRepresentation) {A : Matrix (Index n) (Index n) ℤ_[p]}

theorem exists_over (hA : A ∈ symplecticGroup (Fin n) ℤ_[p]) : ∃ γ : P.domain, ρ.hom γ = block 1 A :=
  let ⟨γ, hγ⟩ := ρ.full _ (block_mem det_one hA)
  ⟨⟨γ, (P.mem_domain γ).2 ⟨A, hA, hγ⟩⟩, hγ⟩

theorem span_rep : Submodule.span (Iwasawa p (PlaneGroup p)) (Set.range P.rep) = ⊤ := by
  let π := (Iwasawa.augmentation p (PlaneGroup p)).toRingHom
  have : IsLocalHom π := ⟨fun a => isUnit_of_map_unit (Iwasawa.augmentation p _) a⟩
  rw [← Burnside.span_map_eq_top_iff π]
  exact span_eq_top_of_symplectic (π.mapMatrix.toMonoidHom.comp P.rep) fun A hA =>
    (exists_over P hA).imp fun _ => P.map_augmentation

variable {χ : PlaneGroup p →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set (PlaneGroup p)))

def fibre : P.domain →* Matrix (Index n) (Index n) (PadicAlgCl p) :=
  (Iwasawa.eval p χ hχ).toRingHom.mapMatrix.toMonoidHom.comp P.rep

theorem trace_fibre (γ : P.domain) :
    (fibre P hχ γ).trace = Iwasawa.eval p _ (Iwasawa.isOpen_ker_comp hχ F.toPlane) (F.trace γ) := by
  rw [← Iwasawa.eval_map χ hχ, ← P.trace_rep]
  exact (AddMonoidHom.map_trace (Iwasawa.eval p χ hχ) _).symm

variable (χ) in
theorem domain_le : P.domain ≤ F.stabilizer (χ.comp F.toPlane.toMonoidHom) :=
  fun γ h x => congrArg χ (F.toPlane_act_of_block_one (P.block_augmentation ⟨γ, h⟩).symm x)

theorem eval_ne_zero {a : Iwasawa p (PlaneGroup p)} (h : IsUnit (Iwasawa.augmentation p _ a)) :
    Iwasawa.eval p χ hχ a ≠ 0 :=
  ((isUnit_of_map_unit _ a h).map _).ne_zero

variable {P hχ} (hne : χ.comp F.toPlane.toMonoidHom ≠ 1)

include hne

theorem fibre_eq_one {γ : P.domain} (h : ρ.hom γ = block 1 A) (i : Index n) (hi : A i i = 1)
    (hc : ∃ c : PadicAlgCl p, fibre P hχ γ = c • 1) : fibre P hχ γ = 1 := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨A', hA', h'⟩ := (P.mem_domain γ).1 γ.2
  have hdet := F.det_eq _ hne (domain_le P χ) _ (trace_fibre P hχ) γ
  rw [multiplier_eq_one_of_mem (h' ▸ block_mem det_one hA'), hc, det_smul, det_one, mul_one, map_one,
    one_pow, ← sub_eq_zero, ← geom_sum_mul] at hdet
  have e : Iwasawa.eval p χ hχ (P.rep γ i i) = c := (congrFun₂ hc i i).trans (by simp)
  have e' : Iwasawa.augmentation p _ (P.rep γ i i) = 1 := (congrFun₂ (P.map_augmentation h) i i).trans hi
  have := eval_ne_zero hχ (a := ∑ k ∈ .range (Fintype.card (Index n)), P.rep γ i i ^ k)
    (by simpa [e'] using F.isUnit_card)
  simp only [map_sum, map_pow, e] at this
  rw [hc, sub_eq_zero.1 ((mul_eq_zero.1 hdet).resolve_left this), one_smul]

theorem exists_scalar_transvection {δ : P.domain} (hδ : ρ.hom δ = block 1 (-1))
    (hc : fibre P hχ δ = -1) (w : Index n → ℤ_[p]) :
    ∃ (k : ℕ) (γ : P.domain), ρ.hom γ = block 1 (Symplectic.transvection w ((p ^ k : ℕ) * 8)) ∧
      ∃ c : PadicAlgCl p, fibre P hχ γ = c • 1 := by
  have hopen := Iwasawa.isOpen_ker_comp hχ F.toPlane
  obtain ⟨r, hr⟩ := F.member _ hopen (F.stabilizer (χ.comp F.toPlane.toMonoidHom)) hne fun _ h => h
  obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq (fibre P hχ)
    (r.toMonoidHom.comp (Subgroup.inclusion (domain_le P χ)))
    (Burnside.span_map_eq_top (Iwasawa.eval p χ hχ).toRingHom (span_rep P))
    fun γ => (hr _).1.trans (trace_fibre P hχ γ).symm
  obtain ⟨N, hN⟩ := exists_level F hopen
  let Z : Submonoid G :=
    { carrier := {γ | ∃ (h : _) (c : PadicAlgCl p), r ⟨γ, h⟩ = c • 1}
      one_mem' := ⟨one_mem _, 1, (map_one r).trans (one_smul ..).symm⟩
      mul_mem' := fun ⟨h, c, e⟩ ⟨h', c', e'⟩ => ⟨mul_mem h h', c' * c,
        (map_mul r ⟨_, h⟩ ⟨_, h'⟩).trans ((congrArg₂ (· * ·) e e').trans (by simp [mul_smul]))⟩ }
  obtain ⟨z, ⟨_, c, e⟩, hz⟩ := exists_mem_eq_block_transvection ρ Z ((p : ℤ_[p]) ^ N)
    (fun γ v hγ z ⟨h, c, e⟩ => ⟨mul_mem (mul_mem (hN γ v hγ) h) (inv_mem (hN γ v hγ)), c, by
      change r (⟨γ, hN γ v hγ⟩ * ⟨z, h⟩ * ⟨γ, hN γ v hγ⟩⁻¹) = _
      rw [map_mul, map_mul, e, Matrix.mul_smul, mul_one, Matrix.smul_mul, ← map_mul, mul_inv_cancel,
        map_one]⟩)
    ⟨δ, ⟨domain_le P χ δ.2, -1, (hu δ).trans (by
      rw [hc, mul_neg_one, neg_mul, Units.mul_inv, neg_one_smul])⟩, hδ⟩ w
  have hmem : z ∈ P.domain := (P.mem_domain z).2 ⟨_, Symplectic.transvection_mem .., hz⟩
  refine ⟨N * 3, ⟨z, hmem⟩, by rw [hz, Nat.cast_pow, pow_mul, mul_comm], c, ?_⟩
  rw [← u.mul_right_inj, (Units.mul_inv_eq_iff_eq_mul u).1 ((hu ⟨z, hmem⟩).symm.trans e)]
  simp

theorem not_scalar
    (h : ∀ ν : kernel ρ, ∃ c : PadicAlgCl p, fibre P hχ (Subgroup.inclusion P.kernel_le ν) = c • 1) :
    False := by
  let i : Fin n := ⟨0, F.genus⟩
  have : Nonempty (Index n) := ⟨.inl i⟩
  have congr {γ δ : P.domain} (e : ρ.hom γ = ρ.hom δ) : fibre P hχ γ = fibre P hχ δ := by
    have : ρ.hom (γ.1⁻¹ * δ) = 1 := by rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]
    rw [← mul_inv_cancel_left γ δ, map_mul, fibre_eq_one hne (γ := γ⁻¹ * δ)
      (this.trans block_one.symm) (.inl i) (one_apply_eq _) (h ⟨_, this⟩), mul_one]
  obtain ⟨δ, hδ⟩ := exists_over P (SymplecticGroup.neg_mem (one_mem _))
  have hneg : fibre P hχ δ = -1 := by
    have sq : fibre P hχ δ * fibre P hχ δ = 1 := by
      rw [← map_mul, congr (δ := 1) (by simp [hδ, block_mul]), map_one]
    have unit : IsUnit (1 - P.rep δ) := by
      rw [isUnit_iff_isUnit_det]
      refine isUnit_of_map_unit (Iwasawa.augmentation p _) _ ?_
      rw [AlgHom.map_det, map_sub, map_one, AlgHom.mapMatrix_apply, P.map_augmentation hδ,
        sub_neg_eq_add, ← two_smul ℤ_[p], det_smul, det_one, mul_one]
      exact F.isUnit_two.pow _
    replace unit := unit.map (Iwasawa.eval p χ hχ).toRingHom.mapMatrix
    rw [map_sub, map_one] at unit
    refine IsUnit.mul_left_cancel (a := 1 - fibre P hχ δ) unit ?_
    rw [sub_mul, sq, one_mul, mul_neg_one, neg_sub]
  let w : Index n → ℤ_[p] := Pi.single (.inl i) 1
  obtain ⟨γ, hγ⟩ := exists_over P (Symplectic.transvection_mem w 8)
  have hpow (m : ℕ) : ρ.hom (γ ^ m : P.domain) = block 1 (Symplectic.transvection w (m * 8)) := by
    induction m with
    | zero => simp [Symplectic.transvection]
    | succ m ih =>
      rw [pow_succ, Subgroup.coe_mul, map_mul, ih, hγ, block_mul, Symplectic.transvection_mul, one_mul,
        Nat.cast_succ, add_one_mul]
  obtain ⟨k, z, hz, hc⟩ := exists_scalar_transvection hne hδ hneg w
  have card : Fintype.card (Index n) = n + n := by simp
  have one : fibre P hχ γ = 1 := by
    refine eq_one_of_spectrum_pow_sq (p := p) (k := k) Fact.out (by have := F.prime; omega) ?_
      fun a ha => ?_
    · rw [← map_pow, congr ((hpow _).trans hz.symm)]
      exact fibre_eq_one hne hz (.inr i) (by simp [Symplectic.transvection, vecMulVec_apply, w]) hc
    rw [Finset.mem_Icc] at ha
    obtain ⟨A, hA, hAw⟩ := Symplectic.exists_mulVec_eq (v := w) (w := (a : ℤ_[p]) • w)
      ⟨.inl i, by simp [w]⟩ ⟨.inl i, by simpa [w] using F.isUnit_natCast ha.1 (by omega)⟩
    obtain ⟨η, hη⟩ := exists_over P hA
    have e : fibre P hχ (γ ^ a ^ 2 * η) = fibre P hχ (η * γ) := by
      refine congr ?_
      rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hpow, hη, hγ, block_mul, block_mul]
      refine congrArg _ (Matrix.mulVec_injective (funext fun x => ?_))
      rw [← mulVec_mulVec, ← mulVec_mulVec, Symplectic.transvection_mulVec,
        Symplectic.transvection_mulVec, mulVec_add, mulVec_smul, ← Symplectic.form_mulVec hA w x, hAw,
        Symplectic.form_smul_left, smul_smul, Nat.cast_pow]
      congr 2
      ring
    rw [map_mul, map_mul, map_pow] at e
    rw [← spectrum.units_conjugate (a := fibre P hχ γ) (u := (fibre P hχ).toHomUnits η)]
    exact congrArg _ ((Units.eq_mul_inv_iff_mul_eq _).2 e)
  refine eval_ne_zero hχ (a := P.rep γ (.inl i) (.inr i)) ?_ ((congrFun₂ one _ _).trans (by simp))
  convert (F.isUnit_two.pow 3).neg
  refine (congrFun₂ (P.map_augmentation hγ) _ _).trans ?_
  norm_num [Symplectic.transvection, vecMulVec_apply, w, J]

variable (P hχ) in
theorem span_fibre : Submodule.span (PadicAlgCl p)
    (Set.range ((fibre P hχ).comp (Subgroup.inclusion P.kernel_le))) = ⊤ := by
  refine (Dichotomy.scalar_or_span_eq_top (Iwasawa.augmentation p (PlaneGroup p)).toRingHom
    (Iwasawa.eval p χ hχ).toRingHom ?_ (P.rep.comp (Subgroup.inclusion P.kernel_le))
    fun v => ?_).resolve_left (not_scalar (P := P) (hχ := hχ) hne)
  · simpa only [map_ofNat] using F.isUnit_two.map (algebraMap _ (Iwasawa p (PlaneGroup p)))
  obtain ⟨γ, hγ⟩ := exists_over P (Symplectic.transvection_mem v 1)
  refine ⟨P.rep γ, P.map_augmentation hγ, fun ν => ⟨MulAut.conjNormal γ.1 ν, ?_⟩⟩
  simp only [MonoidHom.comp_apply, ← map_mul]
  exact congrArg _ (Subtype.ext (by simp))

end Irreducibility

open Irreducibility in
theorem TraceFamily.isIrreducible : F.IsIrreducible := by
  intro χ hχ hne r hr
  obtain ⟨P⟩ := F.nonempty_planeRepresentation
  obtain ⟨γ, f, e⟩ := exists_conj_toPlane F hχ
  have := Burnside.span_eq_top_of_trace_eq _ (r.comp (MulAut.conjNormal γ).toMonoidHom)
    (span_fibre P (Iwasawa.isOpen_ker_comp hχ f) fun h => hne <| MonoidHom.ext fun x =>
      (congrArg χ (F.act_act_inv γ x)).symm.trans ((e _).trans (DFunLike.congr_fun h _)))
    fun ν => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hr, trace_fibre, MulEquiv.coe_toMonoidHom,
        F.trace_conjNormal]
      exact Iwasawa.eval_map_of_eq _ _ e _
  exact top_unique (this ▸ Submodule.span_mono (Set.range_comp_subset_range _ r))

end MainClauses.AnabelianReciprocity.Tower.Metabelian
