import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Coordinates
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.FixedSpace
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Module
import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Growth
import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Reduction

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module IsLocalRing Filter Characters Matrix

theorem act_eq_self_of_invariant {p : ℕ} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {U : Subgroup E} [U.Normal] {c : E} (hc : ∀ (χ : Characters p U) x, χ (MulAut.conjNormal c x) = χ x)
    {η : Characters p (derived U 1)} (hη : ∀ x : U, act x.1 η = η) : act c η = η := by
  let b (x y : U) : derived U 1 := ⟨_, commutator_mem_derived x.2 y.2⟩
  have hleft (x y : U) : η (b (MulAut.conjNormal c x) y) = η (b x y) := by
    refine hc (.mk (fun x => η (b x y)) (η.continuous.comp (by fun_prop)) fun x x' => ?_) x
    rw [add_comm, ← (act_eq_self_iff η).1 (hη x) (b x' y), ← η.map_mul]
    exact congrArg η (Subtype.ext (by simp [b, mul_assoc]))
  have hswap (x y : U) : η (b x y) = -η (b y x) := by
    rw [← η.map_inv]
    exact congrArg η (Subtype.ext (by simp [b, mul_assoc]))
  have hker : derived U 1 ≤ (act c⁻¹ η - η).ker := by
    refine (derived_one_le_iff ((isOpenIn_ker _).isClosed (Subgroup.isClosed_topologicalClosure _))).2
      fun x hx y hy => (Characters.mem_ker _ (x := b ⟨x, hx⟩ ⟨y, hy⟩)).2 ?_
    rw [Characters.sub_apply, act_inv_apply, sub_eq_zero, hswap, ← hleft, ← hswap, ← hleft]
    exact congrArg η (Subtype.ext (by simp [b, mul_assoc]))
  refine (act_eq_self_iff η).2 fun x => ?_
  rw [← act_inv_apply]
  exact sub_eq_zero.1 ((Characters.mem_ker _).1 (hker x.2))

variable {p g : ℕ} {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

def preimage (K : Subgroup (Layer Φ.kernel)) : Subgroup Φ.group :=
  (K.comap (Layer.mk _).toMonoidHom).map Φ.kernel.subtype

section Preimage

variable (K : Subgroup (Layer Φ.kernel))

theorem preimage_subgroupOf : (preimage K).subgroupOf Φ.kernel = K.comap (Layer.mk _).toMonoidHom :=
  Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _

theorem derived_le_preimage : derived Φ.kernel 1 ≤ preimage K := fun x hx =>
  ⟨⟨x, derived_kernel_le Φ 1 hx⟩, (bot_le : ⊥ ≤ K) (Layer.mk_eq_one_iff.2 hx), rfl⟩

theorem relIndex_preimage : (preimage K).relIndex Φ.kernel = K.index := by
  rw [Subgroup.relIndex, preimage_subgroupOf]
  exact K.index_comap_of_surjective (Layer.mk_surjective _)

variable {K}

theorem isOpenIn_preimage (h : IsOpen (K : Set (Layer Φ.kernel))) : IsOpenIn (preimage K) Φ.kernel :=
  ⟨Subgroup.map_subtype_le _, preimage_subgroupOf K ▸ h.preimage (Layer.mk _).continuous⟩

theorem mem_fixedSpace_preimage [Fact p.Prime] {η : DualModule Φ} :
    η ∈ fixedSpace Φ (preimage K) ↔ ∀ x ∈ K, translation Φ x η = η := by
  rw [mem_fixedSpace, (Layer.mk_surjective _).forall]
  simp only [translation_mk]
  exact Set.forall_mem_image

end Preimage

variable [hp : Fact p.Prime] {ρ : FullRepresentation p g G} {η : DualModule Φ} {e : Φ.group}

instance instModuleReductionLayerCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupKernelDualModule : Module (Reduction p (Layer Φ.kernel)) (DualModule Φ) :=
  IsTorsionBy.module (r := (p : Iwasawa p (Layer Φ.kernel))) DualModule.p_smul

theorem mk_smul (a : Iwasawa p (Layer Φ.kernel)) (η : DualModule Φ) : Reduction.mk p a • η = a • η := rfl

instance instIsScalarTowerZModReductionLayerCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupKernelDualModule : IsScalarTower (ZMod p) (Reduction p (Layer Φ.kernel)) (DualModule Φ) :=
  .of_algebraMap_smul fun c η => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

theorem of_sub_one_smul (x : Layer Φ.kernel) (η : DualModule Φ) :
    (Reduction.of p x - 1) • η = translation Φ x⁻¹ η - η := by
  rw [sub_smul, one_smul, ← Reduction.mk_of, mk_smul, DualModule.of_smul]

variable (Φ) in
def conj : Φ.group →* RingAut (Reduction p (Layer Φ.kernel)) :=
  .mk' (fun e => { Reduction.map p (layerAction Φ e) with
    invFun := Reduction.map p (layerAction Φ e⁻¹)
    left_inv := (Reduction.mk_surjective p).forall.2 fun a => by
      simp [Iwasawa.map_map, ← layerAction_mul]
    right_inv := (Reduction.mk_surjective p).forall.2 fun a => by
      simp [Iwasawa.map_map, ← layerAction_mul] })
    fun e e' => RingEquiv.ext <| (Reduction.mk_surjective p).forall.2 fun a => by
      simp [Iwasawa.map_map, ← layerAction_mul]

theorem conj_of (e : Φ.group) (x : Layer Φ.kernel) :
    conj Φ e (Reduction.of p x) = Reduction.of p (layerAction Φ e x) :=
  congrArg (Reduction.mk p) (Iwasawa.map_of _ x)

theorem act_smul (e : Φ.group) : ∀ (a : Reduction p (Layer Φ.kernel)) (η : DualModule Φ),
    act e (a • η) = conj Φ e a • act e η :=
  (Reduction.mk_surjective p).forall.2 (DualModule.act_smul e)

variable (Φ) in
abbrev classes (n : ℕ) : Submodule (ZMod p) (DualModule Φ) :=
  socle (ZMod p) (Reduction p (Layer Φ.kernel)) (DualModule Φ) n

theorem mem_classes {n : ℕ} : η ∈ classes Φ n ↔ η ∈ DualModule.filtration Φ n := by
  rw [mem_socle_iff_le, ← Reduction.map_maximalIdeal, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
    DualModule.mem_filtration]
  rfl

theorem translation_pow_eq {j : ℕ} (h : η ∈ classes Φ (p ^ j)) (x : Layer Φ.kernel) :
    translation Φ (x ^ p ^ j) η = η := by
  have := mem_socle.1 h _ (Ideal.pow_mem_pow (Reduction.of_sub_one_mem x⁻¹) _)
  rwa [Reduction.of_sub_one_pow, of_sub_one_smul, inv_pow, inv_inv, sub_eq_zero] at this

instance instFiniteDimensionalZModSubtypeDualModuleMemSubmoduleClasses (n : ℕ) : FiniteDimensional (ZMod p) (classes Φ n) := by
  have := finite_fixedSpace (derived_le_preimage _) (isOpenIn_preimage (isOpen_range_pow p (Layer Φ.kernel) n))
  refine Submodule.finiteDimensional_of_le fun η hη =>
    (mem_fixedSpace_preimage (K := (powMonoidHom (p ^ n)).range)).2 ?_
  rintro _ ⟨x, rfl⟩
  exact translation_pow_eq (socle_mono (Nat.lt_pow_self hp.1.one_lt).le hη) x

theorem fixedSpace_le_classes (hg : 2 * g < p) (j : ℕ) :
    fixedSpace Φ (preimage (powMonoidHom (p ^ j)).range) ≤ classes Φ (p ^ (j + 1)) := by
  refine fun η hη => mem_socle_iff_le.2 fun a ha => ?_
  obtain ⟨s, c, hs, rfl⟩ := exists_form (Reduction.span_eq (IsFree.isBasis p _)) ha
  refine sum_mem fun α hα => Ideal.mul_mem_left _ _ ?_
  obtain ⟨i, hi, hlt⟩ := Finset.exists_lt_of_sum_lt (s := .univ) (f := fun _ => p ^ j) (g := α) <| by
    rw [hs α hα, Fin.sum_const, rank_layer_kernel, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hg (pow_pos hp.1.pos j)
  refine Ideal.prod_mem _ hi (Ideal.pow_mem_of_pow_mem _ ?_ hlt.le)
  rw [Ideal.mem_torsionOf_iff, Reduction.of_sub_one_pow, of_sub_one_smul, sub_eq_zero]
  exact mem_fixedSpace_preimage.1 hη _ (inv_mem ⟨_, rfl⟩)

theorem le_finrank_classes (h : Setting ρ Φ) (j : ℕ) (hj : j ≠ 0) :
    (p ^ j) ^ (2 * g) ≤ finrank (ZMod p) (classes Φ (p ^ (j + 1))) := by
  have := h.genus
  have := h.prime
  have h₁ := Submodule.finrank_mono (fixedSpace_le_classes (Φ := Φ) (by omega) j)
  have h₂ := le_finrank_fixedSpace (derived_le_preimage _)
    (isOpenIn_preimage (isOpen_range_pow p (Layer Φ.kernel) j)) (by omega)
  rw [relIndex_preimage, index_range_pow, rank_layer_kernel] at h₂
  have : p ≤ (p ^ j) ^ (2 * g) := (Nat.le_self_pow hj p).trans (Nat.le_self_pow (by omega) _)
  have := Nat.mul_le_mul_right ((p ^ j) ^ (2 * g)) (show 2 ≤ 2 * g - 2 by omega)
  omega

theorem act_eq_self_of_conj (h : ∀ a, conj Φ e a - a ∈ maximalIdeal _ ^ 2) (hη : η ∈ classes Φ 1) :
    act e η = η := by
  refine act_eq_self_of_invariant (fun χ x => ?_) fun x => by
    simpa using translation_pow_eq (j := 0) hη (Layer.mk _ x)
  obtain ⟨z, hz⟩ := Reduction.exists_pow_eq_div (conj_of e (Layer.mk _ x) ▸ h _)
  exact sub_eq_zero.1 (by simpa using congrArg (fun y => (Layer.lift χ.toHom y).toAdd) hz.symm)

theorem isAperiodic_conj (h : Φ.LiesOver ρ) (he : IsGeneral ρ (Φ.proj e)) : IsAperiodic (conj Φ e) := by
  intro P hP hm l
  obtain ⟨x, hx⟩ := Reduction.exists_forall_notMem hP hm (ι := Fin l × Fin l)
    (fun i => ((layerAction Φ (e ^ (i.2.1 + 1))).toMonoidHom / .id _).comp (layerAction Φ (e ^ i.1.1)))
    fun i => by
      let A := ρ.hom (Φ.proj e) ^ (i.2.1 + 1) - 1
      refine ⟨A.det, (he _ i.2.1.succ_pos).1, fun x => ⟨layerAction Φ (e ^ i.1.1)⁻¹
        ((layerEquiv h).symm (.ofAdd (A.adjugate *ᵥ (layerEquiv h x).toAdd))), ?_⟩⟩
      refine (layerEquiv h).injective (Multiplicative.toAdd.injective ?_)
      refine .trans (b := A *ᵥ A.adjugate *ᵥ (layerEquiv h x).toAdd) ?_ ?_
      · rw [sub_mulVec]
        simp [layerEquiv_layerAction]
      · rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
        exact (IsFree.toAdd_map_powerMap (.toContinuousMonoidHom (layerEquiv h)) _ x).symm
  refine ⟨Reduction.of p x, fun i j hij hmem => hx (i, ⟨j - i - 1, by omega⟩) ?_⟩
  rw [← map_pow, ← map_pow, conj_of, conj_of] at hmem
  have := P.mul_mem_right (Reduction.of p (layerAction Φ (e ^ i.1) x)⁻¹) hmem
  rwa [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, ← div_eq_mul_inv,
    show j.1 = j - i - 1 + 1 + i by omega, pow_add, ← layerAction_layerAction] at this

theorem frequently_exists_fixed (h : Setting ρ Φ) (he : IsGeneral ρ (Φ.proj e)) (δ : ℕ) :
    ∃ᶠ n in atTop, ∃ B ≤ classes Φ n, finrank (ZMod p) B = n ∧ ∀ η ∈ B, act e η = η ∧
      (η ≠ 0 → ∀ a : Iwasawa p (Layer Φ.kernel), a • η = 0 → ∀ s ∈ classes Φ δ, a • s = 0) := by
  have hg := h.genus
  have hd : 2 * g - 2 + 2 = 2 * g := by omega
  have hX := Reduction.span_eq ((IsFree.isBasis p _).reindex (finCongr (hd.trans (rank_layer_kernel Φ).symm)))
  obtain ⟨c, hc⟩ := exists_growth (act_smul e) p hX
    (fun j hj η hη => by rw [← map_pow] at hj ⊢; exact act_eq_self_of_conj hj hη)
    (by rw [hd]; exact le_finrank_classes h)
  refine (frequently_exists_annihilator_le hX (act_smul e) (isAperiodic_conj h.liesOver he) (by omega)
    hc δ).mono fun n ⟨B, hle, hB, hann⟩ => ⟨B, hle.trans inf_le_left, hB, fun η hη => ?_⟩
  exact ⟨(mem_fixedSocle.1 (hle hη)).2, fun h0 a ha s hs =>
    mem_socle.1 hs _ (hann η hη h0 (Reduction.mk p a) ha)⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
