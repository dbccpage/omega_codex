import Gln.AnabelianGeometry.CoveringTowers.Forms.Families
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open Function Matrix

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}

section Pullback

variable {X Y : Level p g k G} (f : Y.Surjection X) {V W : Family p X.group} {V' W' : Family p Y.group}

structure IsPullback (ρ : FullRepresentation p g G) (V : Family p X.group) (V' : Family p Y.group) :
    Prop where
  below : IsIntegralFamily ρ X V
  above : IsIntegralFamily ρ Y V'
  eq : ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    V' (N.comap f.hom.toMonoidHom) = fun y => V N (f.hom y)

theorem extend_comp_subgroupComap {U : Subgroup X.group} (χ : U →* PadicAlgCl p) (y : Y.group) :
    extend Subtype.val (χ.comp (f.hom.toMonoidHom.subgroupComap U)) 0 y =
      extend Subtype.val χ 0 (f.hom y) := by
  by_cases h : f.hom y ∈ U
  · exact (Subtype.val_injective.extend_apply _ _ (⟨y, h⟩ : U.comap f.hom.toMonoidHom)).trans
      (Subtype.val_injective.extend_apply χ 0 ⟨_, h⟩).symm
  · rw [extend_apply' _ _ y (by rintro ⟨a, rfl⟩; exact h a.2),
      extend_apply' _ _ _ fun ⟨a, ha⟩ => h (ha ▸ a.2)]
    rfl

variable {f}

theorem IsPullback.member (h : IsPullback f ρ V V') (U : Cover X) {χ : U.subgroup →* PadicAlgCl p}
    (hχ : IsOpen (χ.ker : Set U.subgroup)) (y : Y.group) :
    V'.member (χ.comp (f.hom.toMonoidHom.subgroupComap U.subgroup)) y = V.member χ (f.hom y) := by
  have hN := ((IsOpenIn.map_subtype hχ).trans U.isOpenIn).normalCore
  have hone (u : U.subgroup) (hu : u.1 ∈ (χ.ker.map U.subgroup.subtype).normalCore) : χ u = 1 :=
    (Subgroup.mem_map_iff_mem U.subgroup.subtype_injective).1 (Subgroup.normalCore_le _ hu)
  have hle := (Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le χ.ker)
  obtain ⟨_, r, hr, ht⟩ := h.below.character _ hN
  rw [h.above.member_eq_eigenspaceTrace (f.isOpenIn_comap U.isOpenIn).le (f.isOpenIn_comap hN)
    (χ := χ.comp (f.hom.toMonoidHom.subgroupComap U.subgroup))
    (fun x hx => ⟨⟨x, hle hx⟩, hone ⟨f.hom x, hle hx⟩ hx, rfl⟩), h.eq _ hN]
  exact Lefschetz.eigenspaceTrace_comap f.hom.toMonoidHom f.surjective
    (fun n hn e => by simp [ht, hr n hn]) hone y

theorem IsPullback.isGenericTwist (hV : IsPullback f ρ V V') (hW : IsPullback f ρ W W') (hk : 1 ≤ k)
    (hf : Injective f.hom) (h : IsGenericTwist Y V' W') : IsGenericTwist X V W := fun U => by
  classical
  obtain ⟨S, hS, h⟩ := h (U.comap f le_rfl)
  let j := f.hom.toMonoidHom.subgroupComap U.subgroup
  refine ⟨S.image j, Finset.forall_mem_image.2 fun x hx hd => hS x hx ((f.comap_derived_one hk U).le hd),
    fun χ hχ hx => ?_⟩
  obtain ⟨ψ, hψ⟩ := h (χ.comp j)
    (hχ.preimage (f := j) ((f.hom.continuous.comp continuous_subtype_val).subtype_mk _))
    fun x h => hx _ (Finset.mem_image_of_mem j h)
  let u := Profinite.descend f.hom f.surjective (.id Y.group) fun y hy => hf (hy.trans (map_one _).symm)
  have hu : ∀ e, f.hom (u e) = e :=
    f.surjective.forall.2 fun y => congrArg f.hom (Profinite.descend_apply ..)
  have hs (e : characterStabilizer χ) : u e ∈ characterStabilizer (χ.comp j) := fun y => by
    rw [extend_comp_subgroupComap, extend_comp_subgroupComap, map_mul, map_mul, map_inv, hu]
    exact e.2 _
  refine ⟨ψ.comp ⟨.mk' (fun e => ⟨u e, hs e⟩) fun _ _ => Subtype.ext (map_mul u _ _),
    (u.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun e => ?_⟩
  have h₁ := hV.member U hχ (u e)
  have h₂ := hW.member U hχ (u e)
  rw [hu] at h₁ h₂
  rw [← h₁, ← h₂]
  exact hψ ⟨u e, hs e⟩

end Pullback

theorem exists_kernelEquiv {X : Level p g 1 G} (h : X.LiesOver ρ) :
    ∃ a : X.kernel ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]), ∀ (e : X.group) x,
      (a (MulAut.conjNormal e x)).toAdd = ρ.hom (X.proj e) *ᵥ (a x).toAdd := by
  obtain ⟨b, hb⟩ := Level.exists_layerEquiv h
  let m := MulEquiv.ofBijective (Layer.mk X.kernel) ⟨(injective_iff_map_eq_one _).2 fun x hx =>
    Subtype.ext (X.derived_kernel_eq_bot.le (Layer.mk_eq_one_iff.1 hx)), Layer.mk_surjective _⟩
  have hm : Continuous m.toEquiv := (Layer.mk X.kernel).continuous
  exact ⟨.trans ⟨m, hm, hm.continuous_symm_of_equiv_compact_to_t2⟩ b,
    fun e x => hb e (fun x hx => Subgroup.Normal.conj_mem inferInstance x hx e) (Layer.mk _ x)⟩

theorem exists_isomorphism_of_split {X Y : Level p g 1 G} (hX : X.LiesOver ρ) (hY : Y.LiesOver ρ)
    {s : G →ₜ* X.group} {s' : G →ₜ* Y.group} (hs : ∀ γ, X.proj (s γ) = γ) (hs' : ∀ γ, Y.proj (s' γ) = γ) :
    ∃ f : Y.Surjection X, Injective f.hom := by
  obtain ⟨t, ht⟩ : ∃ t : Y.kernel ≃ₜ* X.kernel,
      ∀ γ x, t (MulAut.conjNormal (s' γ) x) = MulAut.conjNormal (s γ) (t x) := by
    obtain ⟨a, ha⟩ := exists_kernelEquiv hX
    obtain ⟨b, hb⟩ := exists_kernelEquiv hY
    exact ⟨b.trans a.symm, fun γ x => a.injective <| Multiplicative.toAdd.injective <| by
      simp only [ContinuousMulEquiv.trans_apply, a.apply_symm_apply, ha, hb, hs, hs']⟩
  let c (y : Y.group) : Y.kernel := ⟨y * (s' (Y.proj y))⁻¹, by simp [hs']⟩
  have hc (y z : Y.group) : c (y * z) = c y * MulAut.conjNormal (s' (Y.proj y)) (c z) :=
    Subtype.ext (by simp [c, mul_assoc])
  let F : Y.group →ₜ* X.group := ⟨.mk' (fun y => t (c y) * s (Y.proj y)) fun y z => by
    simp [hc, ht, mul_assoc], (t.continuous.comp (Continuous.subtype_mk
      (by fun_prop : Continuous fun y => y * (s' (Y.proj y))⁻¹) _)).subtype_val.mul (s.comp Y.proj).continuous⟩
  have hF (y : Y.group) : F y = t (c y) * s (Y.proj y) := rfl
  let f : Y.Surjection X := ⟨F, fun e => by
    obtain ⟨x, hx⟩ := t.surjective ⟨e * (s (X.proj e))⁻¹, by simp [hs]⟩
    have h₁ : Y.proj (x * s' (X.proj e)) = X.proj e := by rw [map_mul, Y.mem_kernel.1 x.2, one_mul, hs']
    have h₂ : c (x * s' (X.proj e)) = x := Subtype.ext (by simp only [c, h₁, mul_inv_cancel_right])
    exact ⟨x * s' (X.proj e), by rw [hF, h₁, h₂, hx, inv_mul_cancel_right]⟩,
    fun y => by rw [hF, map_mul, X.mem_kernel.1 (t _).2, one_mul, hs]⟩
  exact ⟨f, f.hom.toMonoidHom.ker_eq_bot_iff.1 (f.ker_eq_derived.trans Y.derived_kernel_eq_bot)⟩

end MainClauses.AnabelianReciprocity.Tower.Forms
