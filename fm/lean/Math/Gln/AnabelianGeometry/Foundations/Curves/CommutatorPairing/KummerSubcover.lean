import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover

noncomputable section

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension

theorem sub1_holds : KummerSubcoverUnramified := by
  intro k K F' _ _ _ _ _ _ _ _ _hCI hK c l cc hl hcc _hlk Om _ _ _ ζ kp j rs hT x σ₁ hσ₁ f y hf
    hy hrs
  obtain ⟨hζ, -, _hkpadd, -, -, hF', -, -, hrsS⟩ := hT
  have : FiniteDimensional K F' := c.hfin
  have : IsGalois K F' := c.hgal
  have hn1 : 1 < l ^ cc := Nat.one_lt_pow (by omega) hl.one_lt
  have : Fact (1 < l ^ cc) := ⟨hn1⟩
  have : NeZero (l ^ cc) := ⟨by omega⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hy
    exact hf ((algebraMap K F').injective (by rw [← hy, map_zero]))
  have hζ' : IsPrimitiveRoot (algebraMap k F' ζ) (l ^ cc) :=
    hζ.map_of_injective (algebraMap k F').injective
  have hconj : ∀ σ : F' ≃ₐ[K] F', ∃ m : ℕ, σ y = algebraMap k F' ζ ^ m * y := by
    intro σ
    obtain ⟨ρ, rfl⟩ := hrsS σ
    exact ⟨_, hrs ρ⟩
  have hnorm : Normal K (IntermediateField.adjoin K ({y} : Set F')) := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
    obtain ⟨m, hm⟩ := hconj σ
    change σ y ∈ _
    rw [hm]
    refine mul_mem (pow_mem ?_ _) (IntermediateField.mem_adjoin_simple_self K y)
    rw [IsScalarTower.algebraMap_apply k K F']
    exact IntermediateField.algebraMap_mem _ _
  have hgalE : IsGalois K (IntermediateField.adjoin K ({y} : Set F')) := by
    rw [isGalois_iff]
    exact ⟨inferInstance, hnorm⟩
  set E := IntermediateField.adjoin K ({y} : Set F') with hE
  set g : E := IntermediateField.AdjoinSimple.gen K y with hgdef
  have hg : (g : F') = y := rfl
  obtain ⟨hFE, cE, c', hres, -, -⟩ := UnramifiedCoverNorm.sub_holds k K F' hK hF' c _ hgalE
  have hext : ∀ ψ₁ ψ₂ : E ≃ₐ[K] E, ((ψ₁ g : E) : F') = ((ψ₂ g : E) : F') → ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ h
    have := IntermediateField.adjoin_algHom_ext K (φ₁ := (ψ₁ : E →ₐ[K] E))
      (φ₂ := (ψ₂ : E →ₐ[K] E)) (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact Subtype.ext h)
    exact AlgEquiv.ext fun w => DFunLike.congr_fun this w
  have hres_apply : ∀ (σ : F' ≃ₐ[K] F') (w : E), ((σ.restrictNormal E w : E) : F') = σ w :=
    fun σ w => AlgEquiv.restrictNormal_commutes σ E w
  set τ : E ≃ₐ[K] E := (rs σ₁).restrictNormal E with hτdef
  have hτg : ((τ g : E) : F') = algebraMap k F' ζ * y := by
    rw [hτdef, hres_apply, hg, hrs σ₁, hσ₁, ZMod.val_one, pow_one]
  have hz : ∀ ψ : E ≃ₐ[K] E, ψ (algebraMap k E ζ) = algebraMap k E ζ := by
    intro ψ
    rw [IsScalarTower.algebraMap_apply k K E]
    exact ψ.commutes _
  have hcoez : ((algebraMap k E ζ : E) : F') = algebraMap k F' ζ := by
    rw [IsScalarTower.algebraMap_apply k E F']
    rfl
  have hτE : τ g = algebraMap k E ζ * g := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul, hcoez, hg, hτg]
  have hpow : ∀ m : ℕ, (τ ^ m) g = algebraMap k E ζ ^ m * g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hτE, map_mul, hz, ih, pow_succ]
      ring
  have hpowF : ∀ m : ℕ, (((τ ^ m) g : E) : F') = algebraMap k F' ζ ^ m * y := by
    intro m
    rw [hpow, IntermediateField.coe_mul, IntermediateField.coe_pow, hcoez, hg]
  have hrsτ : ∀ σ (w : E), rs σ (w : F') = (((τ ^ (kp σ x).val) w : E) : F') := by
    intro σ w
    have h1 : (rs σ).restrictNormal E = τ ^ (kp σ x).val :=
      hext _ _ (by rw [hres_apply, hg, hrs σ, hpowF])
    rw [← h1, hres_apply]
  have hgen : ∀ ρ : E ≃ₐ[K] E, ∃ m : ℕ, ρ = τ ^ m := by
    intro ρ
    obtain ⟨m, hm⟩ := hconj (ρ.liftNormal F')
    refine ⟨m, hext _ _ ?_⟩
    rw [hpowF, ← hm]
    exact (AlgEquiv.liftNormal_commutes ρ F' g).symm
  have hτn : τ ^ (l ^ cc) = 1 := by
    refine hext _ _ ?_
    rw [hpowF, hζ'.pow_eq_one, one_mul, AlgEquiv.one_apply, hg]
  have hinj : ∀ a b : ℕ, a < l ^ cc → b < l ^ cc → τ ^ a = τ ^ b → a = b := by
    intro a b ha hb h
    have h2 := congrArg (fun ψ : E ≃ₐ[K] E => ((ψ g : E) : F')) h
    simp only [hpowF] at h2
    exact hζ'.pow_inj ha hb (mul_right_cancel₀ hy0 h2)
  have hbij : Function.Bijective (fun a : ZMod (l ^ cc) => τ ^ a.val) := by
    refine ⟨fun a b h => ZMod.val_injective _ (hinj _ _ (ZMod.val_lt a) (ZMod.val_lt b) h), ?_⟩
    intro ρ
    obtain ⟨m, rfl⟩ := hgen ρ
    refine ⟨(m : ZMod (l ^ cc)), ?_⟩
    show τ ^ (m : ZMod (l ^ cc)).val = τ ^ m
    rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div m (l ^ cc)]
    rw [pow_add, pow_mul, hτn, one_pow, mul_one]
  have hcard : Nat.card (E ≃ₐ[K] E) = l ^ cc := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_zmod]
  refine ⟨hFE, (IsGalois.card_aut_eq_finrank K E).symm.trans hcard, cE, c', τ, ?_, hτE, hres, hrsτ⟩
  intro σ
  obtain ⟨m, rfl⟩ := hgen σ
  exact ⟨m, zpow_natCast τ m⟩

end KummerSubcoverDuality
end G
end PadicSections
