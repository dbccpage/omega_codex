import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Basic
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Parameters

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

open MvPowerSeries Parameters

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T] (F : TraceFamily ρ T)

namespace Coordinates

private theorem continuous_blockVector :
    Continuous fun z : (Fin 2 → ℤ_[p]) × (Index n → ℤ_[p]) => blockVector z.1 z.2 :=
  continuous_pi fun i => by
    simp only [blockVector, Function.comp_apply]
    cases splitIndex n i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

def ofPlane : PlaneGroup p →ₜ* T where
  toMonoidHom := .mk' (fun x => F.equiv.symm (.ofAdd (blockVector x.toAdd 0))) fun x y =>
    F.ext_equiv (by simp [blockVector_add])
  continuous_toFun := F.equiv.symm.continuous.comp <| continuous_ofAdd.comp <|
    continuous_blockVector.comp (continuous_toAdd.prodMk continuous_const)

def ofTransverse : Multiplicative (Index n → ℤ_[p]) →ₜ* T where
  toMonoidHom := .mk' (fun x => F.equiv.symm (.ofAdd (blockVector 0 x.toAdd))) fun x y =>
    F.ext_equiv (by simp [blockVector_add])
  continuous_toFun := F.equiv.symm.continuous.comp <| continuous_ofAdd.comp <|
    continuous_blockVector.comp (continuous_const.prodMk continuous_toAdd)

theorem equiv_ofPlane (x) : (F.equiv (ofPlane F x)).toAdd = blockVector x.toAdd 0 :=
  congrArg Multiplicative.toAdd (F.equiv.apply_symm_apply _)

theorem equiv_ofTransverse (x) : (F.equiv (ofTransverse F x)).toAdd = blockVector 0 x.toAdd :=
  congrArg Multiplicative.toAdd (F.equiv.apply_symm_apply _)

theorem toPlane_ofPlane (x) : F.toPlane (ofPlane F x) = x := F.toPlane_eq (equiv_ofPlane F x)

theorem toPlane_ofTransverse (x) : F.toPlane (ofTransverse F x) = 1 :=
  F.toPlane_eq (equiv_ofTransverse F x)

theorem planeMap_apply (B : Matrix (Fin 2) (Fin 2) ℤ_[p]) (x) : planeMap B x = .ofAdd (B *ᵥ x.toAdd) :=
  rfl

section

variable {γ : G} {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} {A : Matrix (Index n) (Index n) ℤ_[p]}

theorem act_ofPlane (h : ρ.hom γ = block B A) (x) : F.act γ (ofPlane F x) = ofPlane F (planeMap B x) :=
  F.ext_equiv (by rw [F.equiv_act, h, equiv_ofPlane, equiv_ofPlane, block_mulVec, mulVec_zero]; rfl)

theorem act_ofTransverse (h : ρ.hom γ = block B A) (x) :
    F.act γ (ofTransverse F x) = ofTransverse F (.ofAdd (A *ᵥ x.toAdd)) :=
  F.ext_equiv (by
    rw [F.equiv_act, h, equiv_ofTransverse, equiv_ofTransverse, block_mulVec, mulVec_zero]; rfl)

end

def basis : Fin 2 ⊕ Index n → T :=
  Sum.elim (fun k => ofPlane F (standard p k)) fun j => ofTransverse F (standard p j)

theorem basis_eq (i) : basis F i = F.equiv.symm (.ofAdd (Pi.single ((splitIndex n).symm i) 1)) := by
  refine F.ext_equiv (funext ((splitIndex n).symm.surjective.forall.2 fun j => ?_))
  cases i <;> cases j <;>
    simp [basis, equiv_ofPlane, equiv_ofTransverse, blockVector, standard, Pi.single_apply]

theorem isBasis : IsBasis p (basis F) := by
  rw [funext (basis_eq F)]
  exact (IsBasis.of_equiv F.equiv).reindex (splitIndex n).symm

def parameter : Fin 2 ⊕ Index n → Iwasawa p T :=
  Sum.elim (fun k => odd p (ofPlane F (standard p k)))
    fun j => Iwasawa.of p (ofTransverse F (standard p j)) - 1

include F in
theorem two_lt : 2 < p := by have := F.prime; omega

theorem span_parameter : Ideal.span (Set.range (parameter F)) = Iwasawa.augmentationIdeal p T :=
  have := F.isFree
  span_eq_of_associated (isBasis F) (Sum.forall.2 ⟨fun _ => associated_odd (two_lt F) _, fun _ => .rfl⟩)

include F in
theorem span_odd : Ideal.span (Set.range fun k : Fin 2 => odd p (standard p k)) =
    Iwasawa.augmentationIdeal p (PlaneGroup p) :=
  span_eq_of_associated isBasis_standard fun _ => associated_odd (two_lt F) _

end Coordinates

open Coordinates

structure Coordinates where
  total : Iwasawa p T ≃ₐ[ℤ_[p]] Total p n
  plane : Iwasawa p (PlaneGroup p) ≃ₐ[ℤ_[p]] Plane p
  transverse : Iwasawa p (Multiplicative (Index n → ℤ_[p])) ≃ₐ[ℤ_[p]] Transverse p n
  total_inl : ∀ k, total (parameter F (.inl k)) = C (X k)
  total_inr : ∀ j, total (parameter F (.inr j)) = X j
  plane_odd : ∀ k, plane (odd p (standard p k)) = X k
  transverse_of : ∀ j, transverse (Iwasawa.of p (standard p j) - 1) = X j

namespace Coordinates

theorem nonempty : Nonempty (Coordinates F) := by
  obtain ⟨e, he⟩ := exists_equiv (isBasis F) (span_parameter F)
  obtain ⟨e₀, he₀⟩ := exists_equiv isBasis_standard (span_odd F)
  obtain ⟨e₁, he₁⟩ := exists_equiv (p := p) (ι := Index n) isBasis_standard
    isBasis_standard.span_of_sub_one
  exact ⟨e.trans (curry _ _ _), e₀, e₁, fun k => by rw [AlgEquiv.trans_apply, he, curry_X_inl],
    fun j => by rw [AlgEquiv.trans_apply, he, curry_X_inr], he₀, he₁⟩

variable {F} (c : Coordinates F)

theorem total_coordinate (k : Fin 2) : c.total (F.coordinate k) = C (X k) := by
  rw [← c.total_inl, TraceFamily.coordinate, ← basis_eq]
  rfl

theorem constantCoeff_plane (a) : constantCoeff (c.plane a) = Iwasawa.augmentation p _ a :=
  constantCoeff_apply (span_odd F) c.plane_odd a

theorem total_ofPlane (a) : c.total (Iwasawa.map p (ofPlane F) a) = C (c.plane a) := by
  refine (algHom_ext (span_odd F) ((IsScalarTower.toAlgHom ℤ_[p] (Plane p) (Total p n)).comp
    c.plane.toAlgHom) (c.total.toAlgHom.comp (Iwasawa.map p (ofPlane F))) (fun k => ?_)
    (fun k => ?_) a).symm.trans ?_
  · simp [c.plane_odd, MvPowerSeries.algebraMap_apply, isUnit_iff_constantCoeff]
  · simpa [c.plane_odd, map_odd, MvPowerSeries.algebraMap_apply, parameter] using (c.total_inl k).symm
  · simp [MvPowerSeries.algebraMap_apply]

theorem total_ofTransverse (a) :
    c.total (Iwasawa.map p (ofTransverse F) a) = (c.transverse a).map (algebraMap ℤ_[p] (Plane p)) := by
  have h (j) : ((mapAlgHom (Algebra.ofId ℤ_[p] (Plane p))).comp c.transverse.toAlgHom)
      (Iwasawa.of p (standard p j) - 1) = X j :=
    (congrArg (MvPowerSeries.map (algebraMap ℤ_[p] (Plane p))) (c.transverse_of j)).trans (map_X _ j)
  refine (algHom_ext isBasis_standard.span_of_sub_one
    ((mapAlgHom (Algebra.ofId ℤ_[p] (Plane p))).comp c.transverse.toAlgHom)
    (c.total.toAlgHom.comp (Iwasawa.map p (ofTransverse F))) (fun j => ?_) (fun j => ?_) a).symm
  · rw [h]
    simp [isUnit_iff_constantCoeff]
  · rw [h]
    simpa [parameter, Iwasawa.map_of] using (c.total_inr j).symm

theorem constantCoeff_total (a) : constantCoeff (c.total a) = c.plane (Iwasawa.map p F.toPlane a) := by
  let f : Total p n →ₐ[ℤ_[p]] Plane p := ⟨constantCoeff, fun _ => by simp [MvPowerSeries.algebraMap_apply]⟩
  refine algHom_ext (span_parameter F) (f.comp c.total.toAlgHom)
    (c.plane.toAlgHom.comp (Iwasawa.map p F.toPlane)) (fun i => ?_) (fun i => ?_) a
  · change ¬IsUnit (constantCoeff (c.total _))
    cases i <;> simp [c.total_inl, c.total_inr, isUnit_iff_constantCoeff]
  · change constantCoeff (c.total _) = c.plane (Iwasawa.map p F.toPlane _)
    cases i
    · rw [c.total_inl]
      simp [parameter, map_odd, toPlane_ofPlane, c.plane_odd]
    · rw [c.total_inr]
      simp [parameter, Iwasawa.map_of, toPlane_ofTransverse]

theorem constantCoeff_constantCoeff (a) :
    constantCoeff (constantCoeff (c.total a)) = Iwasawa.augmentation p T a := by
  rw [c.constantCoeff_total, c.constantCoeff_plane, Iwasawa.augmentation_map]

variable {O : Type} [Monoid O] (o : F.Order O)

def rep : O →* Matrix (Index n) (Index n) (Plane p) :=
  (c.plane : _ →+* Plane p).mapMatrix.toMonoidHom.comp o.rep

theorem rep_apply (z : O) : c.rep o z = (o.rep z).map c.plane := rfl

def image (A : Matrix (Index n) (Index n) ℤ_[p]) (j : Index n) : Transverse p n :=
  c.transverse (Iwasawa.of p (Multiplicative.ofAdd (A *ᵥ Pi.single j 1)) - 1)

theorem isSymmetry {γ : G} {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} {A : Matrix (Index n) (Index n) ℤ_[p]}
    (hB : B.det = 1) (hA : A ∈ symplecticGroup (Fin n) ℤ_[p]) (h : ρ.hom γ = block B A)
    (α : Total p n →ₐ[ℤ_[p]] Total p n) (α₀ : Plane p → Plane p)
    (h₀ : ∀ a, α₀ (c.plane a) = c.plane (Iwasawa.map p (planeMap B) a)) (hC : ∀ a, α (C a) = C (α₀ a))
    (hX : ∀ j, α (X j) = (c.image A j).map (algebraMap ℤ_[p] (Plane p))) :
    IsSymmetry (fun z => c.total (o.trace z)) (c.rep o) (o.act γ) α α₀ A := by
  obtain ⟨u, hu, hz⟩ := o.symmetry γ B A hB hA h
  refine ⟨fun z => ?_, u.map c.plane, ?_, fun z => ?_⟩
  · simp only [o.trace_act]
    refine algHom_ext (span_parameter F) (c.total.toAlgHom.comp (Iwasawa.map p (F.act γ)))
      (α.comp c.total.toAlgHom) (fun i => ?_) (fun i => ?_) _
    · change ¬IsUnit (c.total (Iwasawa.map p (F.act γ) _))
      rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff, c.constantCoeff_constantCoeff,
        Iwasawa.augmentation_map,
        Iwasawa.mem_augmentationIdeal.1 ((span_parameter F).le (Ideal.subset_span ⟨i, rfl⟩))]
      exact not_isUnit_zero
    · change c.total (Iwasawa.map p (F.act γ) _) = α (c.total _)
      cases i
      · rw [c.total_inl, hC, ← c.plane_odd, h₀, ← c.total_ofPlane]
        simp only [parameter, Sum.elim_inl, map_odd, act_ofPlane F h]
      · rw [c.total_inr, hX, image, ← c.total_ofTransverse]
        simp only [parameter, Sum.elim_inr, map_sub, map_one, Iwasawa.map_of, act_ofTransverse F h,
          standard, toAdd_ofAdd]
  · rw [← hu]
    exact Matrix.ext fun _ _ => c.constantCoeff_plane _
  · have := congrArg (c.plane : _ →+* Plane p).mapMatrix (hz z)
    rw [_root_.map_mul, _root_.map_mul] at this
    exact this.trans (congrArg _ (Matrix.ext fun _ _ => (h₀ _).symm))

theorem isSymmetry_plane {γ : G} {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} (hB : B.det = 1)
    (h : ρ.hom γ = block B 1) (α : Plane p →ₐ[ℤ_[p]] Plane p)
    (hα : ∀ a, α (c.plane a) = c.plane (Iwasawa.map p (planeMap B) a)) :
    IsSymmetry (fun z => c.total (o.trace z)) (c.rep o) (o.act γ)
      (MvPowerSeries.map (α : Plane p →+* Plane p)) α 1 :=
  c.isSymmetry o hB (one_mem _) h (mapAlgHom α) α hα (map_C _) fun j => by
    rw [image, one_mulVec, ← standard, c.transverse_of, mapAlgHom_apply, map_X, map_X]

theorem exists_pow_smul_mem (f : Plane p) (hf : constantCoeff f = 0) :
    ∃ k : ℕ, ∀ B : Matrix (Index n) (Index n) (Plane p),
      f ^ k • B ∈ Submodule.span (Plane p) (Set.range (c.rep o)) := by
  obtain ⟨k, hk⟩ := o.discriminant (x := c.total.symm (C f)) (by
    rw [Iwasawa.mem_augmentationIdeal, ← c.constantCoeff_constantCoeff]
    simpa using hf)
  refine ⟨k, fun B => ?_⟩
  let φ : Iwasawa p T →+* Plane p := constantCoeff.comp (c.total : _ →+* Total p n)
  suffices h : φ (c.total.symm (C f) ^ k) • B ∈ Submodule.span (Plane p) (Set.range (c.rep o)) by
    simpa [φ] using h
  refine (Ideal.span_le (I := Ideal.comap φ ((Submodule.span (Plane p) (Set.range (c.rep o))).comap
    (LinearMap.toSpanSingleton _ _ B)))).2 ?_ hk
  rintro _ ⟨z, rfl⟩
  have : φ (Matrix.of fun i j => o.trace (z i * z j)).det = Burnside.discriminant (c.rep o ∘ z) := by
    rw [φ.map_det, Burnside.discriminant]
    refine congrArg det (Matrix.ext fun i j => (c.constantCoeff_total _).trans ?_)
    simp only [of_apply, Function.comp_apply]
    rw [← o.trace_rep, ← _root_.map_mul, rep_apply]
    exact AddMonoidHom.map_trace c.plane _
  change φ _ • B ∈ Submodule.span (Plane p) (Set.range (c.rep o))
  rw [this]
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)
    (Burnside.discriminant_smul_mem_span (by simp [sq]) _ B)

theorem isDatum : IsDatum (fun z => c.total (o.trace z)) (c.rep o) where
  genus := F.genus
  prime := F.prime
  isTrace := by
    obtain ⟨Ω, _, i, r, hi, hr⟩ := o.isTrace
    exact ⟨Ω, _, i.comp (c.total.symm : Total p n →+* _), r, hi.comp c.total.symm.injective,
      fun z => (hr z).trans (congrArg i (c.total.symm_apply_apply _).symm)⟩
  trace_eq z := by
    rw [c.constantCoeff_total, ← o.trace_rep]
    exact (AddMonoidHom.map_trace c.plane _).symm
  spans := c.exists_pow_smul_mem o
  transverse A hA := by
    obtain ⟨γ, hγ⟩ := ρ.full _ (block_mem det_one hA)
    have hl : HasLinearPart (c.image A) A :=
      hasLinearPart (fun t => Iwasawa.of p t - 1) 1 Iwasawa.of_sub_one_mem
        (fun t => by simp [Iwasawa.cotangent_of, Iwasawa.cotangent_one]) c.transverse_of
        (constantCoeff_apply isBasis_standard.span_of_sub_one c.transverse_of) A
    have hs : HasSubst fun j => (c.image A j).map (algebraMap ℤ_[p] (Plane p)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_map, (hl j).1, _root_.map_zero]
    refine ⟨o.act γ, _, hl, ?_⟩
    rw [← coe_substAlgHom hs]
    refine c.isSymmetry o det_one hA hγ ((substAlgHom (R := Plane p) hs).restrictScalars ℤ_[p]) id
      (fun a => ?_) (fun a => (substAlgHom_apply hs _).trans (subst_C a)) (substAlgHom_X hs)
    rw [Iwasawa.map_eq_self fun x => by rw [planeMap_apply, one_mulVec, ofAdd_toAdd], id]
  plane B hB := by
    obtain ⟨γ, hγ⟩ := ρ.full _ (block_mem hB (one_mem _))
    have inv {B B' : Matrix (Fin 2) (Fin 2) ℤ_[p]} (h : B * B' = 1) :=
      Iwasawa.map_leftInverse (p := p) (g := planeMap B) (f := planeMap B') fun x => by
        rw [planeMap_apply, planeMap_apply, toAdd_ofAdd, mulVec_mulVec, h, one_mulVec, ofAdd_toAdd]
    have hu : IsUnit B.det := hB ▸ isUnit_one
    obtain ⟨α, hα⟩ : ∃ α : Plane p ≃ₐ[ℤ_[p]] Plane p,
        ∀ a, α (c.plane a) = c.plane (Iwasawa.map p (planeMap B) a) :=
      ⟨(c.plane.symm.trans (.ofBijective (Iwasawa.map p (planeMap B))
        ⟨(inv (B.nonsing_inv_mul hu)).injective, (inv (B.mul_nonsing_inv hu)).surjective⟩)).trans c.plane,
        fun a => congrArg (fun b => c.plane (Iwasawa.map p (planeMap B) b)) (c.plane.symm_apply_apply a)⟩
    have hX (j) : α (X j) = c.plane (odd p (Multiplicative.ofAdd (B *ᵥ Pi.single j 1))) := by
      rw [← c.plane_odd, hα, map_odd]
      rfl
    refine ⟨o.act γ, α, ?_, fun j hj => ?_, c.isSymmetry_plane o hB hγ α.toAlgHom hα⟩
    · simp only [hX]
      exact hasLinearPart (odd p) 2 augmentation_odd cotangent_odd c.plane_odd c.constantCoeff_plane B
    have hcol : B *ᵥ Pi.single j 1 = B j j • Pi.single j 1 := funext fun i => by
      by_cases h : i = j <;> simp [h, hj]
    have hunit : IsUnit (B j j) := by
      have := congr((B⁻¹ *ᵥ $hcol) j)
      rw [mulVec_mulVec, B.nonsing_inv_mul hu, one_mulVec, mulVec_smul, Pi.single_eq_same] at this
      exact .of_mul_eq_one _ this.symm
    have hpow : IsFree.powerMap (B j j) (standard p j) = .ofAdd (B j j • Pi.single j 1) :=
      IsFree.toAdd_map_powerMap (.id (PlaneGroup p)) (B j j) (standard p j)
    rw [hX, hcol, ← hpow, ← c.plane_odd]
    exact (associated_odd_powerMap (two_lt F) hunit _).map c.plane
  involution := by
    obtain ⟨γ, hγ, h⟩ := o.involution
    let α : Plane p →ₐ[ℤ_[p]] Plane p :=
      ⟨rescale (-1), fun a => (rescaleAlgHom_apply _ _).symm.trans (AlgHom.commutes _ a)⟩
    have hX (k) : (α.comp c.plane.toAlgHom) (odd p (standard p k)) = -X k := by
      change rescale (-1) (c.plane _) = _
      rw [c.plane_odd, rescale_eq_subst, subst_X (HasSubst.smul_X _)]
      simp
    refine ⟨o.act γ, fun z z' => congrArg _ (h z z'), c.isSymmetry_plane o (by simp [det_neg]) hγ α ?_⟩
    refine algHom_ext (span_odd F) (α.comp c.plane.toAlgHom)
      (c.plane.toAlgHom.comp (Iwasawa.map p (planeMap (-1)))) (fun k => ?_) fun k => ?_
    · rw [hX]
      simp [isUnit_iff_constantCoeff]
    · rw [hX, AlgHom.comp_apply, map_odd, planeMap_apply, neg_mulVec, one_mulVec, ofAdd_neg, ofAdd_toAdd,
        odd_inv, _root_.map_neg, ← c.plane_odd]
      rfl

end Coordinates

end MainClauses.AnabelianReciprocity.Tower.Metabelian
