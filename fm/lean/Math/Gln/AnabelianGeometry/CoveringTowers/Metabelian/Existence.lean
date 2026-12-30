import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Main
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Main
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Twists
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Unimodular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G}
  {X : Level p (n + 1) 1 G} {V : Family p X.group}

namespace Existence

theorem exists_action_eval_eq {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    {F : TraceFamily ρ T} (hM : F.HasModule) :
    ∃ (K : Crowell p T) (A : K.Action F.act), ∀ (t : G → Iwasawa p T) (ψ : G →* ℤ_[p]),
      (∀ γ, Iwasawa.augmentation p T (t γ) = mass ρ γ) →
      (∀ χ hχ, χ ≠ 1 → ∀ γ ∈ F.stabilizer χ,
        K.HasFibreTrace (A.rep γ) χ hχ (algebraMap ℤ_[p] _ (ψ γ) * Iwasawa.eval p χ hχ (t γ))) →
      ∀ χ hχ, χ ≠ 1 → ∀ γ ∈ F.stabilizer χ,
        Iwasawa.eval p χ hχ (F.trace γ) = Iwasawa.eval p χ hχ (t γ) := by
  obtain ⟨K, r, hr, h⟩ := hM
  simp only [K.hasTrace_iff] at hr
  obtain ⟨A, δ, hA, hδ⟩ := exists_action hr h
  refine ⟨K, A, fun t ψ ht hψ χ hχ hne γ hγ => eval_eq_of_twist F (rank_sub_two F K ▸ isUnit_rank F K) ht
    ⟨⟨fun γ => ρ.multiplier γ ^ n * δ γ⁻¹ * ψ γ ^ (2 * n), by simp⟩,
      fun _ _ => by simp only [_root_.mul_inv_rev, map_mul]; ring⟩ (fun χ hχ H hne hH => ?_) hχ hne hγ⟩
  obtain rfl : H = F.stabilizer χ := SetLike.ext hH
  obtain ⟨Φ⟩ := K.nonempty_fibre_eval hχ hne
  obtain ⟨span, s, hs, member⟩ := exists_member hr hne Φ
  choose B hB trace using fun γ : F.stabilizer χ => Φ.hasFibreTrace_iff.1 (hψ χ hχ hne γ γ.2)
  have one : B 1 = 1 := Φ.matrix_ext fun v => by
    rw [← hB, Subgroup.coe_one, map_one, Module.End.one_apply, one_mulVec]
  have mul (a b) : B (a * b) = B a * B b := Φ.matrix_ext fun v => by
    rw [← mulVec_mulVec, ← hB, ← hB, ← hB, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  have ker (ν) : B (Subgroup.inclusion (F.kernel_le_stabilizer χ) ν) = Φ.matrix (r ν) :=
    Φ.matrix_ext fun v => by rw [← hB, ← Φ.map_apply, ← hA, Subgroup.coe_inclusion]
  obtain ⟨μ, -, hμ⟩ := Burnside.exists_twist ((kernel ρ).subgroupOf (F.stabilizer χ)) ⟨⟨B, one⟩, mul⟩ s
    (top_unique <| span.ge.trans <| Submodule.span_mono <| Set.range_subset_iff.2 fun ν =>
      ⟨Subgroup.inclusion (F.kernel_le_stabilizer χ) ν, ν.2, ker ν⟩)
    fun ν hν => (hs ⟨ν, hν⟩).trans (ker _).symm
  replace hμ (γ) : s γ = μ γ • B γ := hμ γ
  refine ⟨⟨⟨fun γ => μ γ * algebraMap ℤ_[p] _ (ψ γ), by simp⟩,
    fun _ _ => by simp only [Subgroup.coe_mul, map_mul]; ring⟩, fun γ => ?_⟩
  have det : (B γ).det = algebraMap ℤ_[p] _ (δ γ) :=
    ((hδ γ).det_fibre Φ (Iwasawa.eval_map_of_eq hχ hχ γ.2) (hB γ)).trans (AlgHom.commutes _ _)
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, map_mul, map_pow, map_pow, ← (member γ).1, ← (member γ).2, hμ, det_smul, trace_smul, det,
    trace, Fintype.card_fin, rank_sub_two F, mul_assoc (μ γ ^ _), ← map_mul, ← map_mul, mul_inv_cancel,
    map_one, map_one, mul_one, mul_pow, smul_eq_mul, mul_assoc]
  exact ⟨rfl, rfl⟩

theorem exists_lift_of_action (h : Standing ρ X) (U : Cover X) {K : Crowell p (Layer U.subgroup)}
    (A : K.Action (Layer.act U.subgroup))
    (hA : ∀ (x : U.subgroup) v, A.rep ⟨x, Subgroup.le_normalizer x.2⟩ v = Iwasawa.of p (Layer.mk _ x) • v) :
    ∃ (L : Lift X) (ψ : U.normalizer →* ℤ_[p]), ∀ χ hχ (e : U.normalizer), χ ≠ 1 →
      e.1 ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) → K.HasFibreTrace (A.rep e) χ hχ
        (algebraMap ℤ_[p] _ (ψ e) * L.family.member (χ.comp (Layer.mk _).toMonoidHom) e) := by
  have eq (U' : Cover X) : U = U' :=
    Cover.ext ((U.le_kernel.trans U'.derived_le).antisymm (U'.le_kernel.trans U.derived_le))
  let D (U' : Cover X) : Σ K : Crowell p (Layer U'.subgroup), K.Action (Layer.act U'.subgroup) :=
    eq U' ▸ ⟨K, A⟩
  obtain ⟨L, S, hS, similar⟩ := groupStep h ⟨fun U => (D U).1, fun U => (D U).2,
    fun U' => by obtain rfl := eq U'; exact hA, fun U₁ U₀ hle => by
      obtain rfl : U₁ = U₀ := (eq _).symm.trans (eq _)
      refine ⟨⟨.id, fun a v => by simp [Layer.inclusion_self, Iwasawa.map_id], ?_⟩, fun _ _ _ _ => rfl⟩
      rw [LinearMap.range_id]
      infer_instance⟩
  obtain ⟨f, ψ, hf⟩ : ∃ (f : K.module ≃ₗ[Iwasawa p (Layer U.subgroup)] (S.complex U).module)
      (ψ : U.normalizer →ₜ* ℤ_[p]), ∀ e v, f (A.rep e v) = ψ e • (S.action U).rep e (f v) := similar U
  refine ⟨L, ψ.toMonoidHom, fun χ hχ e hne he => ?_⟩
  have := ((memberStep h L S hS).2 U χ hχ e hne he).smul (algebraMap _ _ (ψ e))
  rw [AlgHom.commutes] at this
  exact this.of_linearEquiv f.symm fun v => by
    rw [f.symm_apply_eq, hf, f.apply_symm_apply, algebraMap_smul]

variable {F : TraceFamily ρ (Layer X.kernel)} {s : G →ₜ* X.group} (hF : F.Represents V s)
include hF

theorem act_eq (e : Subgroup.normalizer (X.kernel : Set X.group)) :
    Layer.act X.kernel e = F.act (X.proj e) :=
  Layer.hom_ext fun x => (hF.act_mk e x).symm

theorem exists_action_level {K : Crowell p (Layer X.kernel)} (A : K.Action F.act) :
    ∃ A' : K.Action (Layer.act X.kernel), (∀ γ hγ, A'.rep ⟨s γ, hγ⟩ = A.rep γ) ∧ ∀ (x : X.kernel) v,
      A'.rep ⟨x, Subgroup.le_normalizer x.2⟩ v = Iwasawa.of p (Layer.mk _ x) • v := by
  obtain ⟨k, hk, val⟩ : ∃ k : X.group → X.kernel, Continuous k ∧ ∀ e, (k e).1 = e * (s (X.proj e))⁻¹ :=
    ⟨fun e => ⟨e * (s (X.proj e))⁻¹, by simp [hF.proj_apply]⟩, by fun_prop, fun _ => rfl⟩
  have mul (a b) : k (a * b) = k a * MulAut.conjNormal (s (X.proj a)) (k b) := by
    ext
    simp [val, mul_assoc]
  have split (γ) : k (s γ) = 1 := by ext; simp [val, hF.proj_apply]
  let r : Representation ℤ_[p] X.group K.module :=
    { toFun e := Iwasawa.of p (Layer.mk _ (k e)) • A.rep (X.proj e)
      map_one' := by simp only [show k 1 = 1 from map_one s ▸ split 1, map_one, one_smul]
      map_mul' a b := LinearMap.ext fun v => by
        simp only [mul, map_mul, ← hF.act_mk, hF.proj_apply, LinearMap.smul_apply, Module.End.mul_apply,
          A.semilinear, Iwasawa.map_of, mul_smul] }
  have hr (e v) : r e v = Iwasawa.of p (Layer.mk _ (k e)) • A.rep (X.proj e) v := rfl
  refine ⟨⟨r.comp (Subgroup.subtype _), fun e a v => ?_, fun v => ?_⟩,
    fun γ _ => LinearMap.ext fun v => (hr (s γ) v).trans ?_, fun x v => (hr x v).trans ?_⟩
  · simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, hr, A.semilinear, act_eq hF]
    exact smul_comm _ _ _
  · exact (((Iwasawa.continuous_of (p := p)).comp ((Layer.mk _).continuous.comp hk)).smul
      ((A.continuous v).comp X.proj.continuous)).comp continuous_subtype_val
  · rw [split, map_one, map_one, one_smul, hF.proj_apply]
  · have hx : X.proj x = 1 := x.2
    rw [show k x = x by ext; simp [val, hx], hx, map_one, Module.End.one_apply]

end Existence

open Existence

theorem exists_lift (h : Standing ρ X) (hV : IsIntegralFamily ρ X V) {F : TraceFamily ρ (Layer X.kernel)}
    {s : G →ₜ* X.group} (hF : F.Represents V s) (hM : F.HasModule) :
    ∃ L : Lift X, Agree X V L.family := by
  have mem (e) : e ∈ Subgroup.normalizer (X.kernel : Set X.group) := X.kernel.normalizer_eq_top.ge trivial
  have stab (χ : Layer X.kernel →* PadicAlgCl p) (e) :
      e ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) ↔ X.proj e ∈ F.stabilizer χ := by
    rw [mem_characterStabilizer_layer_iff, exists_prop_of_true (mem e), act_eq hF]
    rfl
  have stab' {χ γ} (hγ : γ ∈ F.stabilizer χ) := (stab χ (s γ)).2 ((hF.proj_apply γ).symm ▸ hγ)
  obtain ⟨K, A, key⟩ := exists_action_eval_eq hM
  obtain ⟨A', hA, inner⟩ := exists_action_level hF A
  obtain ⟨L, ψ, hψ⟩ := exists_lift_of_action h (.top X) A' inner
  have hW := lefschetzStep h L
  choose t ht aug using fun γ => hW.exists_interpolates (.refl _) (mem (s γ))
  specialize key t (ψ.comp (s.toMonoidHom.codRestrict _ fun _ => mem _)) (fun γ => ?_)
    fun χ hχ hne γ hγ => ?_
  · have := aug γ
    rw [hW.member_one (.refl _), hW.base, hF.proj_apply] at this
    rw [mass, Iwasawa.algebraMap_padicAlgCl_injective p (a₁ := (ρ.hom γ).trace) this]
    ring
  · rw [ht γ χ hχ hne (stab' hγ), ← hA γ (mem _)]
    exact hψ χ hχ ⟨s γ, mem _⟩ hne (stab' hγ)
  refine ⟨L, fun N _ hN => hV.eq_of_member_eq hW (fun χ hχ₀ hne e he => ?_) hN
    (X.derived_kernel_eq_bot.le.trans bot_le)⟩
  obtain ⟨χ, hχ, rfl⟩ := Layer.exists_character χ hχ₀
  rw [ne_eq, Layer.comp_mk_eq_one_iff] at hne
  rw [stab] at he
  obtain ⟨x, hx⟩ : ∃ x : X.kernel, e = x * s (X.proj e) :=
    ⟨⟨e * (s (X.proj e))⁻¹, by simp [hF.proj_apply]⟩, by simp⟩
  rw [hx, hV.member_mul_left (.refl _) hχ₀, hW.member_mul_left (.refl _) hχ₀,
    ← hF.interpolates _ χ hχ hne (stab' he), ← ht _ χ hχ hne (stab' he), key χ hχ hne _ he]

end MainClauses.AnabelianReciprocity.Tower.Metabelian
