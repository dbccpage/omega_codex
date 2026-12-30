import Gln.AnabelianGeometry.CoveringTowers.Action.Admissible

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {U U₀ U₁ : Cover X} {e e' : X.group}
  (R : ∀ U : Cover X, Realization (V.interpolant U.subgroup))

structure Normalization where
  action : (R (.top X)).complex.Action (move X.kernel X.kernel)
  inner : ∀ (x : X.kernel) v, action.rep x v = Iwasawa.of p (Layer.mk X.kernel x) • v
  eventually : ∀ᶠ n in large p X.group, ∀ v, operator (R (.top X)) n v = action.rep n v
  toTop (U : Cover X) : (R U).complex.module → (R (.top X)).complex.module
  isAdmissible (U : Cover X) : IsAdmissible R U (.top X) 1 (toTop U)

theorem nonempty_normalization (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V) :
    Nonempty (Normalization R) := by
  choose t ht using fun U : Cover X => exists_isAdmissible R h hk hV (U₀ := .top X) (.of_le U.le_kernel)
  obtain ⟨K, A, hinner, hA⟩ := exists_action_kernel h hk
  obtain ⟨f, hf⟩ := (R (.top X)).exists_linearEquiv_of_hasTrace (K := K)
    (A.rep.comp (⊤ : Subgroup X.group).subtype) <| by
      filter_upwards [layerCentralizer_mem_large h (.top X)] with n hn
      obtain ⟨_, hn⟩ := mem_layerCentralizer.1 hn
      exact ⟨trivial, (hA V hV).2 n fun x => DFunLike.congr_fun hn (Layer.mk _ x)⟩
  obtain ⟨r, hr⟩ : ∃ r : Representation ℤ_[p] X.group (R (.top X)).complex.module,
      ∀ e v, r e v = f.symm (A.rep e (f v)) :=
    ⟨(f.symm.restrictScalars ℤ_[p]).conjRingEquiv.toMonoidHom.comp A.rep, fun _ _ => rfl⟩
  refine ⟨⟨r, fun e a v => ?_, fun v => ?_⟩, fun x v => ?_, ?_, t, ht⟩
  · rw [hr, hr, f.map_smul, A.semilinear, f.symm.map_smul, move_eq (.of_normal X.kernel e)]
  · simp only [hr]
    exact (Crowell.isSemilinear_linearMap f.symm.toLinearMap).continuous.comp (A.continuous _)
  · rw [hr, hinner, f.symm.map_smul, f.symm_apply_apply]
  · filter_upwards [hf, (R (.top X)).mem_large] with n hf hn v
    rw [operator_of_mem _ hn, hr, f.eq_symm_apply]
    exact hf hn trivial v

namespace Normalization

variable {R} (N : Normalization R) {φ φ' : (R U).complex.module → (R U₀).complex.module}

theorem isIntertwiner_action (e : X.group) : IsIntertwiner R (.top X) (.top X) e (N.action.rep e) := by
  refine ⟨.of_normal X.kernel e,
    ⟨.ofSurjective (N.action.isSemilinear e) (N.action.rep.apply_bijective e).2, rfl⟩, ?_⟩
  filter_upwards [Large.eventually_forall_conj N.eventually, N.eventually] with n hn' hn v
  rw [hn, hn', ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

def HasMass (e : X.group) (φ : (R U).complex.module → (R U₀).complex.module) (c : ℤ_[p]) : Prop :=
  ∃ u : Iwasawa p (Layer X.kernel), Iwasawa.augmentation p _ u = c ∧
    ∀ v, N.toTop U₀ (φ v) = u • N.action.rep e (N.toTop U v)

theorem hasMass_id (he : e ∈ X.kernel) : N.HasMass (U := U) (U₀ := U) e id 1 :=
  ⟨Iwasawa.of p (Layer.mk X.kernel ⟨e, he⟩)⁻¹, Iwasawa.augmentation_of _, fun v => by
    rw [N.inner ⟨e, he⟩, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, id]⟩

theorem eventually_hasMass (U : Cover X) :
    ∀ᶠ n in large p X.group, N.HasMass (U := U) (U₀ := U) n (operator (R U) n) 1 := by
  filter_upwards [(N.isAdmissible U).eventually, N.eventually] with n hn hn'
  exact ⟨1, map_one _, fun v => by rw [hn, one_mul, inv_one, mul_one, hn', one_smul]⟩

variable {N} {c c' : ℤ_[p]}

theorem HasMass.smul (hφ : N.HasMass e φ c) (a : Iwasawa p (Layer U₀.subgroup)) :
    N.HasMass e (fun v => a • φ v) (Iwasawa.augmentation p _ a * c) := by
  obtain ⟨u, rfl, hu⟩ := hφ
  exact ⟨Iwasawa.map p (move _ X.kernel 1) a * u, by rw [map_mul, Iwasawa.augmentation_map], fun v => by
    rw [(N.isAdmissible U₀).isSemilinear.map_smul, hu, mul_smul]⟩

theorem HasMass.comp {ψ : (R U₀).complex.module → (R U₁).complex.module} (hψ : N.HasMass e' ψ c')
    (hφ : N.HasMass e φ c) : N.HasMass (e' * e) (ψ ∘ φ) (c' * c) := by
  obtain ⟨u, rfl, hu⟩ := hφ
  obtain ⟨u', rfl, hu'⟩ := hψ
  exact ⟨u' * Iwasawa.map p (move _ X.kernel e') u, by rw [map_mul, Iwasawa.augmentation_map], fun v => by
    rw [Function.comp_apply, hu', hu, N.action.semilinear, mul_smul, map_mul, Module.End.mul_apply]⟩

theorem HasMass.unique (hφ : N.HasMass e φ c) (hφ' : N.HasMass e φ c') : c = c' := by
  obtain ⟨u, rfl, hu⟩ := hφ
  obtain ⟨u', rfl, hu'⟩ := hφ'
  have : IsFree p (Layer X.kernel) := (R (.top X)).complex.isFree
  obtain ⟨f, hf⟩ := ((N.isIntertwiner_action e).comp (N.isAdmissible U).1).transition
  obtain ⟨v, hv⟩ := f.exists_ne_zero
  rw [hf, Function.comp_apply] at hv
  rw [smul_left_injective (Iwasawa p (Layer X.kernel)) hv ((hu v).symm.trans (hu' v))]

theorem HasMass.augmentation_eq_one (hφ : N.HasMass e φ 1) (hφ' : N.HasMass e φ' 1)
    {a : Iwasawa p (Layer U₀.subgroup)} (ha : ∀ v, φ' v = a • φ v) : Iwasawa.augmentation p _ a = 1 := by
  obtain rfl := funext ha
  exact (mul_one _).symm.trans ((hφ.smul a).unique hφ')

variable (N) (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
include h hk hV

theorem exists_hasMass_one (he : Carries e U.subgroup U₀.subgroup) :
    ∃ φ, IsAdmissible R U U₀ e φ ∧ N.HasMass e φ 1 := by
  obtain ⟨φ, hφ⟩ := exists_isAdmissible R h hk hV he
  have h₁ := ((N.isIntertwiner_action e).isAdmissible_self h hk hV).comp (N.isAdmissible U)
  have h₂ := (N.isAdmissible U₀).comp hφ
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  obtain ⟨u, hu, heq⟩ := h₁.proportional h hk hV h₂
  obtain ⟨c, hc⟩ := hu.map (Iwasawa.augmentation p _)
  have hmass : N.HasMass e φ c := ⟨u, hc.symm, heq⟩
  have := hmass.smul (algebraMap ℤ_[p] _ ↑c⁻¹)
  rw [AlgHom.commutes, Algebra.algebraMap_self_apply, Units.inv_mul] at this
  exact ⟨_, hφ.smul (c⁻¹.isUnit.map _), this⟩

theorem isClosed_hasMass_one (U : Cover X) :
    IsClosed {x : X.group × ((R U).complex.module → (R U).complex.module) |
      IsAdmissible R U U x.1 x.2 ∧ N.HasMass x.1 x.2 1} := by
  let Z := U.normalizer × ((R U).complex.module → (R U).complex.module) × Iwasawa p (Layer X.kernel)
  have he : Continuous fun z : Z => (z.1 : X.group) := continuous_fst.subtype_val
  have hφ (v) : Continuous fun z : Z => z.2.1 v := (continuous_apply v).comp continuous_snd.fst
  have hS : IsClosed {z : Z | (∀ v w, z.2.1 (v + w) = z.2.1 v + z.2.1 w) ∧
      (∀ (a : Iwasawa p (Layer U.subgroup)) v,
        z.2.1 (a • v) = Iwasawa.map p (Layer.act U.subgroup z.1) a • z.2.1 v) ∧
      (∀ n ∈ (R U).domain ⊓ layerCentralizer U.subgroup, ∀ v,
        z.2.1 (operator (R U) n v) = operator (R U) (z.1.1 * n * z.1.1⁻¹) (z.2.1 v)) ∧
      Iwasawa.augmentation p _ z.2.2 = 1 ∧
      ∀ v, N.toTop U (z.2.1 v) = z.2.2 • N.action.rep z.1 (N.toTop U v)} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine .inter (isClosed_iInter fun v => isClosed_iInter fun w => ?_) <|
      .inter (isClosed_iInter fun a => isClosed_iInter fun v => isClosed_eq (hφ _) ?_) <|
      .inter (isClosed_iInter fun n => isClosed_iInter fun hn => isClosed_iInter fun v =>
        isClosed_eq (hφ _) ?_) <| .inter ?_ (isClosed_iInter fun v => ?_)
    · exact isClosed_eq (hφ _) ((hφ v).add (hφ w))
    · have := Iwasawa.continuous_map_family (p := p) (Layer.continuous_act U.subgroup)
      exact ((this.comp (continuous_fst.prodMk (continuous_const (X := Z) (y := a)))).smul (hφ v) :)
    · have hmem (z : Z) := (R U).normal.conj_mem n hn.1 z.1
      have := Crowell.continuous_uncurry (fun n => Crowell.isSemilinear_linearMap ((R U).rep n))
        (R U).continuous
      refine (this.comp ((((he.mul_const n).mul he.inv).subtype_mk hmem).prodMk (hφ v))).congr fun z => ?_
      rw [operator_of_mem _ (hmem z)]
      rfl
    · exact isClosed_eq (Iwasawa.continuous_augmentation.comp continuous_snd.snd) continuous_const
    · exact isClosed_eq ((N.isAdmissible U).isSemilinear.continuous.comp (hφ v))
        (continuous_snd.snd.smul ((N.action.continuous _).comp he))
  refine Eq.subst (motive := IsClosed) (Set.Subset.antisymm ?_ ?_)
    (hS.isCompact.image (he.prodMk continuous_snd.fst)).isClosed
  · rintro _ ⟨⟨e, φ, u⟩, ⟨hadd, hsmul, hn, hu⟩, rfl⟩
    dsimp only at hadd hsmul hn hu ⊢
    obtain ⟨ψ, hψ, hmass⟩ := N.exists_hasMass_one h hk hV (.of_normalizer e.2)
    rw [← move_eq_act] at hsmul
    obtain ⟨a, ha⟩ := hψ.exists_eq_smul (φ' := φ) ⟨hadd, hsmul⟩
      (Filter.mem_of_superset (Filter.inter_mem (R U).mem_large (layerCentralizer_mem_large h U)) hn)
    have := hψ.smul (isUnit_of_mass (hmass.augmentation_eq_one ⟨u, hu⟩ ha))
    rw [← funext ha] at this
    exact ⟨this, u, hu⟩
  · rintro ⟨e, φ⟩ ⟨hφ, u, hu⟩
    have hsemi := hφ.isSemilinear
    rw [move_eq_act ⟨e, hφ.carries.mem_normalizer_cover⟩] at hsemi
    exact ⟨(⟨e, hφ.carries.mem_normalizer_cover⟩, φ, u),
      ⟨hsemi.map_add, hsemi.map_smul, fun _ => hφ.apply_operator h hV, hu⟩, rfl⟩

end Normalization

end MainClauses.AnabelianReciprocity.Tower.Action
