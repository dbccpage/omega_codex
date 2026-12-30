import Gln.AnabelianGeometry.CoveringTowers.Action.AbelianStep
import Gln.AnabelianGeometry.CoveringTowers.Generic.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {U U₀ U₁ : Cover X} {e e' : X.group}

section Modules

variable {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T'] [TopologicalSpace T']
  {K : Crowell p T} {K' : Crowell p T'} {α β : Type} {φ φ' φ'' : α → K.module}

def Proportional (φ φ' : α → K.module) : Prop := ∃ u : Iwasawa p T, IsUnit u ∧ ∀ v, φ' v = u • φ v

theorem Proportional.symm (h : Proportional φ φ') : Proportional φ' φ := by
  obtain ⟨_, ⟨u, rfl⟩, h⟩ := h
  exact ⟨_, u⁻¹.isUnit, fun v => by rw [h, smul_smul, Units.inv_mul, one_smul]⟩

theorem Proportional.trans : Proportional φ φ' → Proportional φ' φ'' → Proportional φ φ''
  | ⟨_, hu, h⟩, ⟨_, hu', h'⟩ => ⟨_, hu'.mul hu, fun v => by rw [h', h, mul_smul]⟩

theorem Proportional.comp_right (f : β → α) : Proportional φ φ' → Proportional (φ ∘ f) (φ' ∘ f)
  | ⟨u, hu, h⟩ => ⟨u, hu, fun v => h (f v)⟩

theorem Proportional.comp_left {j : T →ₜ* T'} {f : K.module → K'.module}
    (hf : Crowell.IsSemilinear j f) : Proportional φ φ' → Proportional (f ∘ φ) (f ∘ φ')
  | ⟨u, hu, h⟩ => ⟨_, hu.map (Iwasawa.map p j), fun v => (congrArg f (h v)).trans (hf.map_smul u _)⟩

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {τ : E → Iwasawa p T}
  (R : Realization τ)

open Classical in
def operator (n : E) : Module.End (Iwasawa p T) R.complex.module :=
  if hn : n ∈ R.domain then R.rep ⟨n, hn⟩ else 1

theorem operator_of_mem {n : E} (hn : n ∈ R.domain) : operator R n = R.rep ⟨n, hn⟩ := by
  simp [operator, hn]

theorem isGood_operator {s : Set E} (hs : s ∈ large p E) : R.complex.IsGood (operator R '' s) :=
  (R.good s hs).mono fun _ ⟨n, hn, h⟩ => ⟨n, hn, (operator_of_mem R n.2).trans h⟩

end Modules

omit [Fact p.Prime] in
theorem Carries.conj_le (he : Carries e U.subgroup U₀.subgroup) : (U.conj e).subgroup ≤ U₀.subgroup :=
  fun x hx => by simpa [mul_assoc] using he _ (U.mem_conj.1 hx)

omit [Fact p.Prime] in
theorem Carries.mem_normalizer_cover (he : Carries e U.subgroup U.subgroup) : e ∈ U.normalizer := by
  have h := Subgroup.relIndex_mul_relIndex _ _ _ he.conj_le U.le_kernel
  rw [U.relIndex_conj, Nat.mul_eq_right U.relIndex_ne_zero, Subgroup.relIndex_eq_one] at h
  exact fun x => ⟨he x, fun hx => by simpa [mul_assoc] using U.mem_conj.1 (h hx)⟩

omit [Fact p.Prime] in
theorem Carries.isOpen_range (he : Carries e U.subgroup U₀.subgroup) :
    IsOpen (Set.range (move U.subgroup U₀.subgroup e)) := by
  refine Subgroup.isOpen_mono (H₂ := (move U.subgroup U₀.subgroup e).toMonoidHom.range)
    (H₁ := ((U.conj e).subgroup.subgroupOf U₀.subgroup).map (Layer.mk _).toMonoidHom) ?_
    ((Layer.isOpenQuotientMap_mk _).isOpenMap _ (Cover.isOpenIn_of_le he.conj_le).isOpen)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Layer.mk _ ⟨_, U.mem_conj.1 hx⟩, (move_mk he _).trans (by simp [mul_assoc])⟩

theorem Carries.induction_cover {P : Cover X → Prop} (he : Carries e U.subgroup U₀.subgroup)
    (conj : P (U.conj e)) (step : ∀ W W₀ : Cover X, W.subgroup ≤ W₀.subgroup →
      W.subgroup.relIndex W₀.subgroup = p → P W → P W₀) : P U₀ :=
  U₀.induction_le (P := fun W _ => P W → P U₀) id (fun W W₀ h _ hp ih => ih ∘ step W W₀ h hp) _
    he.conj_le conj

variable (R : ∀ U : Cover X, Realization (V.interpolant U.subgroup))

structure IsIntertwiner (U U₀ : Cover X) (e : X.group)
    (φ : (R U).complex.module → (R U₀).complex.module) : Prop where
  carries : Carries e U.subgroup U₀.subgroup
  transition : ∃ f : (R U).complex.Transition (R U₀).complex (move U.subgroup U₀.subgroup e), ⇑f.hom = φ
  eventually : ∀ᶠ n in large p X.group, ∀ v, φ (operator (R U) n v) = operator (R U₀) (e * n * e⁻¹) (φ v)

namespace IsIntertwiner

variable {R} {φ φ' : (R U).complex.module → (R U₀).complex.module}
  {ψ : (R U₀).complex.module → (R U₁).complex.module}

theorem isSemilinear (hφ : IsIntertwiner R U U₀ e φ) :
    Crowell.IsSemilinear (move U.subgroup U₀.subgroup e) φ := by
  obtain ⟨f, rfl⟩ := hφ.transition
  exact f.isSemilinear

theorem comp (hψ : IsIntertwiner R U₀ U₁ e' ψ) (hφ : IsIntertwiner R U U₀ e φ) :
    IsIntertwiner R U U₁ (e' * e) (ψ ∘ φ) := by
  obtain ⟨he, ⟨f, rfl⟩, hf⟩ := hφ
  obtain ⟨he', ⟨f', rfl⟩, hf'⟩ := hψ
  refine ⟨he'.mul he, ⟨(f'.comp f).copy _ (move_move he' he), rfl⟩, ?_⟩
  filter_upwards [hf, (Large.tendsto_conj e).eventually hf'] with n hn hn' v
  rw [Function.comp_apply, hn, hn']
  simp [mul_assoc]

theorem one_comp (hψ : IsIntertwiner R U₀ U₁ 1 ψ) (hφ : IsIntertwiner R U U₀ e φ) :
    IsIntertwiner R U U₁ e (ψ ∘ φ) := one_mul e ▸ hψ.comp hφ

theorem comp_one (hψ : IsIntertwiner R U₀ U₁ e ψ) (hφ : IsIntertwiner R U U₀ 1 φ) :
    IsIntertwiner R U U₁ e (ψ ∘ φ) := mul_one e ▸ hψ.comp hφ

theorem smul (hφ : IsIntertwiner R U U₀ e φ) {u : Iwasawa p (Layer U₀.subgroup)} (hu : IsUnit u) :
    IsIntertwiner R U U₀ e fun v => u • φ v := by
  obtain ⟨he, ⟨f, rfl⟩, hf⟩ := hφ
  exact ⟨he, ⟨f.smul hu.unit, funext (f.smul_hom _)⟩, hf.mono fun n hn v => by rw [hn, map_smul]⟩

theorem proportional (h : Standing ρ X) (hφ : IsIntertwiner R U U₀ e φ)
    (hφ' : IsIntertwiner R U U₀ e φ') (hab : Carries e⁻¹ (derived U₀.subgroup 1) U.subgroup) :
    Proportional φ φ' := by
  obtain ⟨he, ⟨f, rfl⟩, hf⟩ := hφ
  obtain ⟨-, ⟨f', rfl⟩, hf'⟩ := hφ'
  refine exists_unit_smul_transition (rank_eq_of_abelian h he hab _ _)
    (isGood_operator (R U₀) ((Large.tendsto_conj e⁻¹).eventually (hf.and hf'))) f f' ?_
  rintro _ ⟨n, hn, rfl⟩ v
  exact ⟨_, (hn.1 v).trans (by simp [mul_assoc]), (hn.2 v).trans (by simp [mul_assoc])⟩

theorem exists_eq_smul {φ φ' : (R U).complex.module → (R U).complex.module}
    (hφ : IsIntertwiner R U U e φ) (hφ' : Crowell.IsSemilinear (move U.subgroup U.subgroup e) φ')
    (hn : ∀ᶠ n in large p X.group, ∀ v, φ' (operator (R U) n v) = operator (R U) (e * n * e⁻¹) (φ' v)) :
    ∃ a : Iwasawa p (Layer U.subgroup), ∀ v, φ' v = a • φ v := by
  obtain ⟨he, ⟨f, rfl⟩, hf⟩ := hφ
  have hj : Function.Bijective (move U.subgroup U.subgroup e) :=
    move_eq_act ⟨e, he.mem_normalizer_cover⟩ ▸ Layer.act_bijective _
  refine (isGood_operator (R U) (hf.and hn)).exists_eq_smul_of_isSemilinear hj f.isSemilinear
    (f.bijective hj) hφ' ?_
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨_, fun v => ⟨hn.1 v, hn.2 v⟩⟩

end IsIntertwiner

theorem isIntertwiner_rep (n : (R U).domain) (hn : n.1 ∈ layerCentralizer U.subgroup) :
    IsIntertwiner R U U n ((R U).rep n) := by
  obtain ⟨hn, hid⟩ := mem_layerCentralizer.1 hn
  refine ⟨.of_normalizer hn, ?_, ?_⟩
  · rw [move_eq_act ⟨_, hn⟩, hid]
    exact ⟨.ofSurjective (Crowell.isSemilinear_linearMap ((R U).rep n))
      ((Module.End.isUnit_iff _).1 ((Group.isUnit n).map (R U).rep)).2, rfl⟩
  · filter_upwards [(R U).mem_large] with m hm v
    rw [operator_of_mem _ hm, operator_of_mem _ ((R U).normal.conj_mem _ hm _), ← Module.End.mul_apply,
      ← Module.End.mul_apply, ← map_mul, ← map_mul]
    exact congrArg ((R U).rep · v) (Subtype.ext (by simp))

variable (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
include h hV

theorem isIntertwiner_id (he : e ∈ U.subgroup) : IsIntertwiner R U U e id := by
  have hD := Filter.inter_mem (R U).mem_large (layerCentralizer_mem_large h U)
  refine ⟨.of_mem he, ?_, ?_⟩
  · rw [move_of_mem he]
    exact ⟨.ofSurjective (Crowell.isSemilinear_linearMap .id) Function.surjective_id, rfl⟩
  filter_upwards [hD] with n hn
  refine LinearMap.congr_fun ((isGood_operator (R U) hD).eq_of_trace_mul
    (f := operator (R U) n) (g := operator (R U) (e * n * e⁻¹)) ?_)
  rintro _ ⟨m, hm, rfl⟩
  have hc := inv_mem ((mem_layerCentralizer_iff_commutator.1 hn.2).2 e he)
  have := hV.interpolant_mul_left h U ⟨_, derived_le U.isClosed 1 hc⟩
    ((layerCentralizer U.subgroup).mul_mem hn.2 hm.2)
  rw [Layer.mk_eq_one_iff.2 hc, map_one, one_mul] at this
  rw [operator_of_mem _ hn.1, operator_of_mem _ hm.1, operator_of_mem _ ((R U).normal.conj_mem _ hn.1 e),
    ← map_mul, ← map_mul, Realization.trace_rep, Realization.trace_rep]
  simpa [mul_assoc] using this.symm

theorem exists_isIntertwiner_of_conj (he : ∀ x, x ∈ U.subgroup ↔ e * x * e⁻¹ ∈ U₀.subgroup) :
    ∃ φ, IsIntertwiner R U U₀ e φ ∧ ∀ n ∈ (R U).domain ⊓ (R U₀).domain ⊓ layerCentralizer U.subgroup,
      ∀ v, φ (operator (R U) n v) = operator (R U₀) (e * n * e⁻¹) (φ v) := by
  let D := (R U).domain ⊓ (R U₀).domain ⊓ layerCentralizer U.subgroup
  have hD : (D : Set X.group) ∈ large p X.group :=
    Filter.inter_mem (Filter.inter_mem (R U).mem_large (R U₀).mem_large) (layerCentralizer_mem_large h U)
  have hc : Carries e U.subgroup U₀.subgroup := fun x => (he x).1
  let i : D →* (R U).domain := Subgroup.inclusion fun _ hn => hn.1.1
  let i₀ : D →* (R U₀).domain :=
    ((MulAut.conj e).toMonoidHom.comp D.subtype).codRestrict _ fun n => (R U₀).normal.conj_mem _ n.2.1.2 e
  have hgood : (R U).complex.IsGood (Set.range ((R U).rep.comp i)) :=
    ((R U).good _ hD).mono fun _ ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩
  obtain ⟨f, hf, hfn⟩ := hgood.exists_semilinearEquiv (j := Layer.conjugate e hc)
    (Layer.conjugateEquiv e he).bijective ((R U₀).rep.comp i₀) fun n => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Realization.trace_rep, Realization.trace_rep]
      exact hV.interpolant_conjugate h U U₀ e he n.2.2
  have key (n) (hn : n ∈ D) (v) : f (operator (R U) n v) = operator (R U₀) (e * n * e⁻¹) (f v) := by
    rw [operator_of_mem _ hn.1.1, operator_of_mem _ ((R U₀).normal.conj_mem _ hn.1.2 e)]
    exact hfn ⟨n, hn⟩ v
  rw [← move_eq hc] at hf
  exact ⟨f, ⟨hc, ⟨.ofSurjective hf f.surjective, rfl⟩, Filter.mem_of_superset hD key⟩, key⟩

include hk in
theorem exists_isIntertwiner (he : Carries e U.subgroup U₀.subgroup) : ∃ φ, IsIntertwiner R U U₀ e φ := by
  refine he.induction_cover (P := fun W => ∃ φ, IsIntertwiner R U W e φ) ?_ fun W W₀ hle hp ⟨φ, hφ⟩ => ?_
  · exact (exists_isIntertwiner_of_conj R h hV fun x => by simp [Cover.mem_conj, mul_assoc]).imp
      fun _ => And.left
  · obtain ⟨f, hf⟩ := (realizationStep h hk V hV).2 W W₀ hle (R W) (R W₀) hp
    refine ⟨f.hom ∘ φ, .one_comp ⟨.of_le hle, ⟨f.copy _ fun _ => by rw [move_one hle], rfl⟩, ?_⟩ hφ⟩
    filter_upwards [hf, (R W).mem_large, (R W₀).mem_large] with n hf hn hn₀
    rw [one_mul, inv_one, mul_one, operator_of_mem _ hn, operator_of_mem _ hn₀]
    exact hf hn hn₀

variable {R} in
theorem IsIntertwiner.apply_operator {φ} (hφ : IsIntertwiner R U U e φ) {n : X.group}
    (hn : n ∈ (R U).domain ⊓ layerCentralizer U.subgroup) (v) :
    φ (operator (R U) n v) = operator (R U) (e * n * e⁻¹) (φ v) := by
  obtain ⟨ψ, hψ, hψn⟩ :=
    exists_isIntertwiner_of_conj R h hV (U := U) (U₀ := U) hφ.carries.mem_normalizer_cover
  obtain ⟨a, ha⟩ := hψ.exists_eq_smul hφ.isSemilinear hφ.eventually
  rw [ha, ha, hψn n ⟨⟨hn.1, hn.1⟩, hn.2⟩, map_smul]

end MainClauses.AnabelianReciprocity.Tower.Action
