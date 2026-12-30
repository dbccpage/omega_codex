import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover
import Gln.AnabelianGeometry.CoveringTowers.Traces.Reidemeister

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G}
  {X : Level p (n + 1) 1 G} {V : Family p X.group}

omit [Fact p.Prime] in
private theorem mem_normalizer (e : X.group) : e ∈ Subgroup.normalizer (X.kernel : Set X.group) := by
  simp [Subgroup.normalizer_eq_top]

omit [Fact p.Prime] in
private theorem isOpenIn_kernel : IsOpenIn X.kernel X.kernel := (Cover.top X).isOpenIn

private theorem exists_reindex {H ι κ : Type} [Group H] [TopologicalSpace H] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (r : H →ₜ* Matrix ι ι (PadicAlgCl p)) :
    ∃ r' : H →ₜ* Matrix κ κ (PadicAlgCl p), ∀ x, r' x = reindex e e (r x) ∧
      (r' x).trace = (r x).trace :=
  ⟨⟨(reindexAlgEquiv (PadicAlgCl p) (PadicAlgCl p) e).toMonoidHom.comp r.toMonoidHom,
    r.continuous.matrix_reindex e e⟩, fun x => ⟨rfl, e.symm.sum_comp fun i => r x i i⟩⟩

theorem exists_traceFamily (h : Standing ρ X) (hV : IsIntegralFamily ρ X V) (hu : IsUnimodular ρ X V) :
    ∃ (F : TraceFamily ρ (Layer X.kernel)) (s : G →ₜ* X.group), F.Represents V s := by
  obtain ⟨s, hs, hu⟩ := hu
  obtain ⟨b, hb⟩ := Level.exists_layerEquiv h.liesOver
  choose t ht ht₁ using fun γ => hV.exists_interpolates isOpenIn_kernel (mem_normalizer (s γ))
  let α (γ : G) := Layer.act X.kernel ⟨s γ, mem_normalizer _⟩
  have hα (γ x) : (b (α γ x)).toAdd = ρ.hom γ *ᵥ (b x).toAdd := by
    rw [← congrArg ρ.hom (hs γ)]
    exact hb _ _ x
  have ext {x y} (hxy : (b x).toAdd = (b y).toAdd) : x = y := b.injective hxy
  have hmul (γ γ' x) : α γ (α γ' x) = α (γ * γ') x := ext (by simp [hα])
  have haug (γ) : Iwasawa.augmentation p _ (t γ) = (ρ.hom γ).trace - 1 - ρ.multiplier γ := by
    have := ht₁ γ
    rw [hV.member_one isOpenIn_kernel, hV.base, hs, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]] at this
    have := PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective this)
    linear_combination -this
  have hstab {χ : Layer X.kernel →* PadicAlgCl p} {γ} (hγ : ∀ x, χ (α γ x) = χ x) :
      s γ ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) :=
    mem_characterStabilizer_layer_iff.2 ⟨_, hγ⟩
  refine ⟨⟨by have := h.genus; omega, by have := h.prime; omega, b, α, hα, t, haug, ?_, ?_⟩, s, hs,
    fun e x => ext ((hα _ _).trans (hb e (fun x => (mem_normalizer e x).1) _).symm), ht⟩
  · intro χ hχ H hχ₁ hH
    have hχ' := Layer.isOpen_ker_comp_mk_iff.2 hχ
    have hχ₁' := mt Layer.comp_mk_eq_one_iff.1 hχ₁
    obtain ⟨m, r, hr⟩ := hu _ hχ' hχ₁'
    obtain ⟨r₀, -, hr₀⟩ := hV.exists_representation isOpenIn_kernel hχ' hχ₁' (n := n + n)
      (by rw [Subgroup.relIndex_self]; omega)
    obtain rfl : m = n + n := by
      have h₁ := (hr 1).1
      have h₂ := hr₀ 1
      simp only [map_one, OneMemClass.coe_one, trace_one, Fintype.card_fin] at h₁ h₂
      exact Nat.cast_injective (h₁.trans h₂)
    have hle : H ≤ (characterStabilizer (χ.comp (Layer.mk _).toMonoidHom)).comap s.toMonoidHom :=
      fun γ hγ => hstab (hH γ hγ)
    obtain ⟨r', hr'⟩ := exists_reindex finSumFinEquiv.symm
      (r.comp ⟨Subgroup.inclusion hle, continuous_inclusion hle⟩)
    refine ⟨r', fun γ => ⟨?_, ?_⟩⟩
    · exact (hr' γ).2.trans ((hr _).1.trans (ht γ χ hχ hχ₁ (hle γ.2)).symm)
    · rw [(hr' γ).1, det_reindex_self]
      exact (hr _).2
  · intro χ hχ γ γ' hγ
    by_cases hχ₁ : χ = 1
    · subst hχ₁
      simp only [Iwasawa.eval_trivial, Iwasawa.augmentation_map, haug]
      congr 2
      · rw [map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]
      · rw [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
    have hne : χ.comp (α γ).toMonoidHom ≠ 1 := fun e =>
      hχ₁ (MonoidHom.ext ((Layer.act_bijective _).2.forall.2 fun x => congr($e x)))
    have hfix (x) : χ (α γ (α γ' x)) = χ (α γ x) := by
      rw [← hγ (α γ x), hmul, hmul, inv_mul_cancel_right]
    rw [Iwasawa.eval_map, ht _ χ hχ hχ₁ (hstab hγ), ht _ _ _ hne (hstab hfix), map_mul, map_mul, map_inv]
    exact hV.member_conj isOpenIn_kernel
      (Layer.isOpen_ker_comp_mk_iff.2 (Iwasawa.isOpen_ker_comp hχ _)) _ (mem_normalizer _)
      (fun _ => rfl) _

theorem TraceFamily.Represents.isIrreducibleCharacter {F : TraceFamily ρ (Layer X.kernel)}
    {s : G →ₜ* X.group} (hF : F.Represents V s) (hV : IsIntegralFamily ρ X V) (hi : F.IsIrreducible)
    (χ : X.kernel →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set X.kernel)) (hχ₁ : χ ≠ 1) :
    IsIrreducibleCharacter (characterStabilizer χ) (n + n) (V.member χ) := by
  obtain ⟨r, -, hr⟩ := hV.exists_representation isOpenIn_kernel hχ hχ₁ (n := n + n)
    (by rw [Subgroup.relIndex_self]; omega)
  obtain ⟨χ, hχ', rfl⟩ := Layer.exists_character χ hχ
  have hχ₁' := mt Layer.comp_mk_eq_one_iff.2 hχ₁
  obtain ⟨r', hr'⟩ := exists_reindex finSumFinEquiv.symm r
  have hs (ν : kernel ρ) : s ν ∈ characterStabilizer (χ.comp (Layer.mk _).toMonoidHom) := by
    refine mem_characterStabilizer_iff.2 ⟨mem_normalizer _, fun x => congrArg χ ?_⟩
    refine (hF.act_mk (s ν) x).symm.trans (F.equiv.injective (Multiplicative.toAdd.injective ?_))
    rw [F.equiv_act, hF.proj_apply, show ρ.hom ν = 1 from ν.2, one_mulVec]
    rfl
  have := hi χ hχ' hχ₁' (r'.toMonoidHom.comp ((s.toMonoidHom.comp (kernel ρ).subtype).codRestrict _ hs))
    fun ν => (hr' _).2.trans ((hr _).symm.trans (hF.interpolates ν χ hχ' hχ₁' (hs ν)).symm)
  let e := reindexLinearEquiv (PadicAlgCl p) (PadicAlgCl p) (finSumFinEquiv (m := n) (n := n)).symm
    (finSumFinEquiv (m := n) (n := n)).symm
  refine ⟨r, (Submodule.map_eq_top_iff (e := e)).1 (top_unique (this.ge.trans ?_)), hr⟩
  rw [Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨⟨s ν, hs ν⟩, rfl⟩, (hr' _).1.symm⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian
