import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Module

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters DualModule Function IsLocalRing Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

theorem Characters.evalAt_surjective {E : Type} [Group E] [TopologicalSpace E] {U : Subgroup E}
    [CompactSpace U] : Surjective (evalAt p (U := U)) := by
  classical
  intro l
  suffices (⋂ s : Characters p U, {x | s x = l s}).Nonempty from
    this.imp fun x hx => LinearMap.ext (Set.mem_iInter.1 hx)
  refine CompactSpace.iInter_nonempty (fun s => isClosed_eq s.continuous continuous_const) fun S => ?_
  let r : Additive U →+ S → ZMod p := .mk' (fun x s => s.1 x.toMul) fun _ _ => funext fun s => s.1.map_mul _ _
  suffices (fun s : S => l s) ∈ AddSubgroup.toZModSubmodule p r.range by
    obtain ⟨x, hx⟩ := this
    exact ⟨x.toMul, Set.mem_iInter₂.2 fun s hs => congrFun hx ⟨s, hs⟩⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨t, ht⟩ : ∃ t, ∀ l : Module.Dual (ZMod p) (Characters p U), φ (fun s => l s) = l t :=
    ⟨∑ s : S, φ (fun j => if s = j then 1 else 0) • s.1, fun l => by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]⟩
  obtain rfl : t = 0 := Characters.ext fun x =>
    (ht (evalAt p x)).symm.trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ ⟨.ofMul x, rfl⟩)
  rw [ht, map_zero]

namespace Model

variable (M : Model Φ)

private theorem toAdd_hom_surjective : Surjective fun x => (M.hom x).toAdd := M.surjective

theorem exists_duality : ∃ B : DualModule Φ →ₗ[ZMod p] M.complex.module →+ ZMod p,
    ∀ s x, B s (M.hom x).toAdd = s x := by
  have : T2Space (Multiplicative M.complex.module) := inferInstanceAs (T2Space M.complex.module)
  have (s : DualModule Φ) : ∃ f : M.complex.module →+ ZMod p, ∀ x, f (M.hom x).toAdd = s x :=
    have h : M.hom.toMonoidHom.ker ≤ s.toHom.toMonoidHom.ker := fun x hx =>
      s.apply_eq_zero_of_mem_derived ((M.hom_eq_one x).1 hx)
    ⟨AddMonoidHom.toMultiplicative.symm (Tower.Profinite.descend M.hom M.surjective s.toHom h).toMonoidHom,
      Tower.Profinite.descend_apply M.hom M.surjective s.toHom h⟩
  choose B hB using this
  exact ⟨(AddMonoidHom.mk' B fun s t =>
    AddMonoidHom.ext (M.toAdd_hom_surjective.forall.2 (by simp [hB]))).toZModLinearMap p, hB⟩

def duality : DualModule Φ →ₗ[ZMod p] M.complex.module →+ ZMod p := M.exists_duality.choose

section Pairing

variable (a : Iwasawa p (Layer Φ.kernel)) (e : Φ.group) (x : Layer Φ.kernel) (s : DualModule Φ)
  (v : M.complex.module)

@[simp]
theorem duality_hom (y : derived Φ.kernel 1) : M.duality s (M.hom y).toAdd = s y :=
  M.exists_duality.choose_spec s y

theorem continuous_duality : Continuous (M.duality s) := by
  have h : Continuous fun x => (M.hom x).toAdd := M.hom.continuous
  exact (h.isClosedMap.isQuotientMap h M.toAdd_hom_surjective).continuous_iff.2
    (s.continuous.congr fun y => (M.duality_hom s y).symm)

theorem duality_ext {s t : DualModule Φ} (h : ∀ v, M.duality s v = M.duality t v) : s = t :=
  Characters.ext fun y => by simpa using h (M.hom y).toAdd

theorem exists_duality_eq (f : M.complex.module →+ ZMod p) (hf : Continuous f) : ∃ s, M.duality s = f :=
  ⟨.mk (fun y => f (M.hom y).toAdd) (hf.comp M.hom.continuous) (by simp),
    AddMonoidHom.ext (M.toAdd_hom_surjective.forall.2 (M.duality_hom _))⟩

theorem exists_duality_apply_eq (l : Module.Dual (ZMod p) (DualModule Φ)) :
    ∃ v, ∀ s, M.duality s v = l s := by
  obtain ⟨y, rfl⟩ := evalAt_surjective l
  exact ⟨_, (M.duality_hom · y)⟩

theorem duality_act : M.duality (act e s) v = M.duality s (M.action.rep e⁻¹ v) := by
  obtain ⟨y, rfl⟩ := M.toAdd_hom_surjective v
  rw [← M.hom_conj, duality_hom, duality_hom, act_apply]

theorem duality_rep : M.duality s (M.action.rep e v) = M.duality (act e⁻¹ s) v := by
  rw [duality_act, inv_inv]

theorem duality_translation : M.duality (translation Φ x s) v = M.duality s (Iwasawa.of p x⁻¹ • v) := by
  obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
  rw [translation_mk, duality_act, ← map_inv, ← M.inner, Subgroup.coe_inv]

theorem duality_smul : M.duality (a • s) v = M.duality s (a • v) :=
  integral_ext (F' := fun a => M.duality s (a • v)) ((isLocallyConstant_smul s).comp (M.duality · v))
    ((IsLocallyConstant.iff_continuous _).2 ((M.continuous_duality s).comp (continuous_id.smul continuous_const)))
    (by simp [add_smul]) (by simp [add_smul]) (by simp [of_smul, duality_translation]) a

theorem duality_p_smul : M.duality s (p • v) = 0 := by
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Pairing

theorem mem_of_forall_duality_eq_zero {N : AddSubgroup M.complex.module}
    (hN : IsClosed (N : Set M.complex.module)) (hp : ∀ w, p • w ∈ N) {v : M.complex.module}
    (h : ∀ s, (∀ w ∈ N, M.duality s w = 0) → M.duality s v = 0) : v ∈ N := by
  obtain ⟨x, rfl⟩ := M.toAdd_hom_surjective v
  let V := (N.toSubgroup.comap M.hom.toMonoidHom).map (derived Φ.kernel 1).subtype
  have hmem (y : derived Φ.kernel 1) : y.1 ∈ V ↔ (M.hom y).toAdd ∈ N :=
    Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)
  have hV : IsClosed (V : Set Φ.group) :=
    Tower.Profinite.isClosed_map (Tower.Profinite.subtypeMap _) (hN.preimage M.hom.continuous)
  have hle : proPFrattini p (derived Φ.kernel 1) ≤ V := (proPFrattini_le_iff hV).2
    ⟨fun y hy => (hmem (⟨y, hy⟩ ^ p)).2 (by rw [map_pow]; exact hp _),
      Subgroup.commutator_le.2 fun y hy z hz => (hmem (⟨y, hy⟩ * ⟨z, hz⟩ * ⟨y, hy⟩⁻¹ * ⟨z, hz⟩⁻¹)).2
        (by simp only [map_mul, map_inv]; simp)⟩
  by_contra hx
  obtain ⟨s, hs, hV⟩ := exists_apply_ne_zero hV hle (mt (hmem x).1 hx)
  exact hs ((M.duality_hom s x).symm.trans (h s (M.toAdd_hom_surjective.forall.2 fun y hy =>
    (M.duality_hom s y).trans (hV y ((hmem y).2 hy)))))

theorem forall_duality_eq_zero_iff {v : M.complex.module} :
    (∀ s, M.duality s v = 0) ↔ ∃ w : M.complex.module, v = p • w := by
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ s => hw ▸ M.duality_p_smul s w⟩
  obtain ⟨w, hw⟩ := M.mem_of_forall_duality_eq_zero (N := (nsmulAddMonoidHom (α := M.complex.module) p).range)
    (isCompact_range (continuous_nsmul p)).isClosed (fun w => ⟨w, rfl⟩) fun s _ => h s
  exact ⟨w, hw.symm⟩

theorem mem_subspace_of_forall_duality_eq_zero {A : Submodule (ZMod p) (DualModule Φ)} {s : DualModule Φ}
    (h : ∀ v, (∀ t ∈ A, M.duality t v = 0) → M.duality s v = 0) : s ∈ A := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A s).1 fun l hl => ?_
  obtain ⟨v, hv⟩ := M.exists_duality_apply_eq l
  rw [← hv, h v fun t ht => (hv t).trans ((Submodule.mem_dualAnnihilator l).1 hl t ht)]

def orthogonal (N : Submodule (Iwasawa p (Layer Φ.kernel)) M.complex.module) :
    Submodule (Iwasawa p (Layer Φ.kernel)) (DualModule Φ) where
  carrier := {s | ∀ v ∈ N, M.duality s v = 0}
  zero_mem' := by simp
  add_mem' hs ht v hv := by simp [hs v hv, ht v hv]
  smul_mem' a s hs v hv := (M.duality_smul a s v).trans (hs _ (N.smul_mem a hv))

def coorthogonal (A : Submodule (Iwasawa p (Layer Φ.kernel)) (DualModule Φ)) :
    Submodule (Iwasawa p (Layer Φ.kernel)) M.complex.module where
  carrier := {v | ∀ s ∈ A, M.duality s v = 0}
  zero_mem' := by simp
  add_mem' hv hw s hs := by simp [hv s hs, hw s hs]
  smul_mem' a v hv s hs := (M.duality_smul a s v).symm.trans (hv _ (A.smul_mem a hs))

section Orthogonal

variable {N : Submodule (Iwasawa p (Layer Φ.kernel)) M.complex.module}
  {A : Submodule (Iwasawa p (Layer Φ.kernel)) (DualModule Φ)} {s : DualModule Φ} {v : M.complex.module}

theorem mem_coorthogonal : v ∈ M.coorthogonal A ↔ ∀ s ∈ A, M.duality s v = 0 := Iff.rfl

theorem mem_orthogonal_smul_top {J : Ideal (Iwasawa p (Layer Φ.kernel))} :
    s ∈ M.orthogonal (J • ⊤) ↔ ∀ a ∈ J, a • s = 0 := by
  refine ⟨fun h a ha => M.duality_ext fun v => ?_, fun h v hv => ?_⟩
  · simpa [duality_smul] using h (a • v) (Submodule.smul_mem_smul ha trivial)
  · refine Submodule.smul_induction_on hv (fun a ha v _ => ?_) fun v w hv hw => by simp [hv, hw]
    simp [← duality_smul, h a ha]

theorem filtration_eq_orthogonal (n : ℕ) :
    filtration Φ n = M.orthogonal (maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n • ⊤) :=
  Submodule.ext fun _ => mem_filtration.trans M.mem_orthogonal_smul_top.symm

variable (N) in
theorem finite_orthogonal [Finite (M.complex.module ⧸ N)] : (M.orthogonal N : Set (DualModule Φ)).Finite := by
  refine .of_finite_image (f := fun s (v : M.complex.module ⧸ N) => M.duality s v.out) (Set.toFinite _)
    fun s hs t ht e => M.duality_ext fun v => ?_
  have h (s) (hs : s ∈ M.orthogonal N) : M.duality s (N.mkQ v).out = M.duality s v := by
    rw [← sub_eq_zero, ← map_sub]
    exact hs _ ((Submodule.Quotient.eq N).1 (Quotient.out_eq _))
  rw [← h s hs, ← h t ht]
  exact congrFun e _

end Orthogonal

include M

theorem finite_filtration (n : ℕ) : (filtration Φ n : Set (DualModule Φ)).Finite := by
  have := Submodule.finite_quotient_smul (maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n)
    (Module.Finite.fg_top (M := M.complex.module))
  rw [M.filtration_eq_orthogonal]
  exact M.finite_orthogonal _

theorem smul_surjective {a : Iwasawa p (Layer Φ.kernel)} (ha : ¬(p : Iwasawa p (Layer Φ.kernel)) ∣ a) :
    Surjective fun s : DualModule Φ => a • s := by
  refine fun s => M.mem_subspace_of_forall_duality_eq_zero (A := LinearMap.range (scalar Φ a)) fun v hv => ?_
  obtain ⟨w, hw⟩ := M.forall_duality_eq_zero_iff.1 fun t => (M.duality_smul a t v).symm.trans (hv _ ⟨t, rfl⟩)
  obtain ⟨u, rfl⟩ := M.complex.exists_eq_smul_of_dvd (a := p) (v := v) fun l =>
    ((Iwasawa.prime_p p _).dvd_or_dvd ⟨l w, by simpa using congrArg l hw⟩).resolve_left ha
  rw [Nat.cast_smul_eq_nsmul, duality_p_smul]

theorem nontrivial_dualModule : Nontrivial (DualModule Φ) := by
  by_contra! h
  refine top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (M := M.complex.module)
    (maximalIdeal (Iwasawa p (Layer Φ.kernel))) ⊤ Module.Finite.fg_top (fun v _ => ?_)
    (maximalIdeal_le_jacobson _))
  obtain ⟨w, rfl⟩ := (M.forall_duality_eq_zero_iff (v := v)).1 fun s => by simp [Subsingleton.elim s 0]
  rw [← Nat.cast_smul_eq_nsmul (Iwasawa p (Layer Φ.kernel))]
  exact Submodule.smul_mem_smul (Iwasawa.p_mem_maximalIdeal p _) trivial

theorem dvd_of_forall_smul_eq_zero {a : Iwasawa p (Layer Φ.kernel)} (h : ∀ s : DualModule Φ, a • s = 0) :
    (p : Iwasawa p (Layer Φ.kernel)) ∣ a := by
  by_contra ha
  have := M.nontrivial_dualModule
  obtain ⟨s, hs⟩ := exists_ne (0 : DualModule Φ)
  obtain ⟨t, rfl⟩ := M.smul_surjective ha s
  exact hs (h t)

end Model

end MainClauses.AnabelianReciprocity.Tower.Exact
