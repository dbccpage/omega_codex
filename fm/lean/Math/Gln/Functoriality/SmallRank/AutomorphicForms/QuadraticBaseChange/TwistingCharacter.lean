import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.SplitIsomorphisms
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField Filter
open scoped Classical WithZeroTopology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ThetaCharacterExistence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct WithZero
open AutomorphicTensorProduct.InducedTypeExistence AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem unr_of_hecke {K : Fld} [NumberField K] {ψ : Hecke K} {v : AutomorphicTensorProduct.Pl K} (h : ψ.Unr v) :
    QuadraticCharacterInduction.Unr (lch ψ v) := QuadraticCharacterInduction.unr_iff.2 fun u hu => h u (by
  have := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := ptV K v) u
  rw [F.mem_completionUnits_iff_ord.1 hu, neg_zero, zpow_zero] at this; exact this)

theorem unit_at (x : Pt) (j : ℕ) : ∃ y : x.Kˣ, F.od y = 0 ∧ y ∉ HigherUnitGroup₂ x (j + 1) ∧ y ∈ HigherUnitGroup₂ x j := by
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  have hv : Valued.v ((π : x.K) ^ (j + 1)) = exp (-((j + 1 : ℕ) : ℤ)) := by
    rw [map_pow, F.completion_valued_eq_exp_neg_ord₂, hπ, ← WithZero.exp_nsmul]; simp
  have h1 : Valued.v ((π : x.K) ^ (j + 1)) < 1 := by
    rw [hv, ← exp_zero, exp_lt_exp]; omega
  have hvy : Valued.v (1 + (π : x.K) ^ (j + 1)) = 1 := Valuation.map_one_add_of_lt _ h1
  have hy0 : 1 + (π : x.K) ^ (j + 1) ≠ 0 := fun e => by simp [e] at hvy
  let y : x.Kˣ := Units.mk0 _ hy0
  have e : (y : x.K) - 1 = (π : x.K) ^ (j + 1) := by simp [y]
  have hvy' : Valued.v (y : x.K) = 1 := hvy
  refine ⟨y, F.completion_ord_eq_iff.2 (by simpa using hvy'), fun h => ?_, ?_⟩
  · have h' : Valued.v ((y : x.K) - 1) < exp (-((j + 1 : ℕ) : ℤ)) := h
    rw [e, hv] at h'; exact lt_irrefl _ h'
  · show Valued.v ((y : x.K) - 1) < _
    rw [e, hv]; exact exp_lt_exp.2 (by push_cast; omega)

theorem ram_pair (x : Pt) : ∃ a b : Chr x, Continuous a ∧ Continuous b ∧ (∃ n, 0 < n ∧ ∀ t, a t ^ n = 1) ∧
    (∃ n, 0 < n ∧ ∀ t, b t ^ n = 1) ∧ (∃ u, F.od u = 0 ∧ a u ≠ 1) ∧ (∃ u, F.od u = 0 ∧ b u ≠ 1) ∧
    ∃ u, F.od u = 0 ∧ a u ≠ b u := by
  obtain ⟨y₁, o₁, n₁, -⟩ := unit_at x 0
  obtain ⟨y₂, o₂, n₂, m₂⟩ := unit_at x 1
  obtain ⟨a, ca, fa, ha, ta⟩ := ex_lvl n₁ o₁
  obtain ⟨b, cb, fb, hb, -⟩ := ex_lvl n₂ o₂
  exact ⟨a, b, ca, cb, fa, fb, ⟨y₁, o₁, ha⟩, ⟨y₂, o₂, hb⟩, y₂, o₂, by rw [ta _ m₂]; exact hb.symm⟩

variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem sig_ne (C : CycExt k k' 2 s σ η) : ∃ a : k', σ a ≠ a := by
  by_contra! h
  obtain ⟨ξ, h1, h2⟩ := C.hom
  have hs : s ∈ Gal k' := mem_Gal.2 fun a ha => by
    have := C.res ⟨a, ha⟩
    rw [h] at this
    exact this.symm
  have := (h1 ⟨s, C.mem⟩).2 hs
  rw [h2] at this
  exact absurd this (by decide)

theorem sig_incl (C : CycExt k k' 2 s σ η) : σ.toRingHom.comp (incl C.le) = incl C.le := by
  let _ := (incl C.le).toAlgebra
  exact cyc_comp C

theorem no_fix (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e₁ : (ptV k v).K ≃+* (ptV k' w).K}
    (h₁ : IsSplitCompletionIso (incl C.le) v w e₁) {e : (ptV k' w).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso σ.toRingHom w w e) : False := by
  have h2 : IsSplitCompletionIso (incl C.le) v w (e₁.trans e) := by
    have := isSplitCompletionIso_comp h₁ he
    rwa [sig_incl C] at this
  have h3 := isSplitCompletionIso_unique h2 h₁
  have h4 : ∀ b, e b = b := fun b => by
    obtain ⟨c, rfl⟩ := e₁.surjective b
    exact congrArg (fun f : (ptV k v).K ≃+* (ptV k' w).K => f c) h3
  obtain ⟨a, ha⟩ := sig_ne C
  have h5 := he.2 a
  have h6 : algebraMap k' (w.adicCompletion k') a = algebraMap k' (w.adicCompletion k') (σ a) := (h4 _).symm.trans h5
  exact ha ((algebraMap k' (w.adicCompletion k')).injective h6).symm
end BaseChangeAndInduction.ThetaCharacterExistence
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ThetaCharacterExistence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicTensorProduct.InducedTypeExistence AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open BaseChangeAndInduction.QuadraticBaseChangeDatum

variable [Fact AutomorphicRepresentationsGL.CharCusp]

theorem of_fin0 {K : Fld} [NumberField K] {θ : Hecke K} (f : Fin0 θ) : UH θ := fun a => by
  obtain ⟨N, N0, hN⟩ := isOfFinOrder_iff_pow_eq_one.1 f.1
  have h : ((θ.χ a : ℂˣ) : ℂ) ^ N = 1 := by
    have h0 : θ.χ a ^ N = 1 := by simpa using DFunLike.congr_fun hN a
    simpa using congrArg (Units.val) h0
  exact Complex.norm_eq_one_of_pow_eq_one h N0.ne'

theorem thetaEx : ThetaEx := by
  intro k k' _ _ s σ η C v₀ hv₀
  obtain ⟨w₀, hw₀⟩ := placeUnder_surjective C.le v₀
  obtain ⟨e₁, he₁⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C Nat.prime_two hw₀ hv₀
  obtain ⟨u, hu', e, he⟩ : ∃ u, u = below σ.toRingHom w₀ ∧ ∃ e, IsSplitCompletionIso σ.toRingHom u w₀ e :=
    ⟨_, rfl, (CuspFormLocalComponents₂.localComponent_galoisConj (Hecke.one k').cusp σ w₀).1⟩
  have hu : und C.le u = v₀ := by
    have := below_comp (incl C.le) σ.toRingHom w₀
    rw [sig_incl C, ← hu'] at this
    exact this.symm.trans hw₀
  have hne : w₀ ≠ u := by
    intro h
    subst h
    exact no_fix C he₁ he
  obtain ⟨a, b, ca, cb, ⟨n, n0, fa⟩, ⟨m, m0, fb⟩, ⟨y₁, o₁, ha⟩, ⟨y₂, o₂, hb⟩, y₃, o₃, hab⟩ := ram_pair (ptV k' w₀)
  let Em : (ptV k' u).Kˣ →* (ptV k' w₀).Kˣ := Units.map e.toRingHom.toMonoidHom
  have cE : Continuous Em := Continuous.units_map _ he.1
  have sur : ∀ y : (ptV k' w₀).Kˣ, F.od y = 0 → ∃ t, Em t = y ∧ F.od t = 0 := fun y hy => by
    refine ⟨Units.map e.symm.toRingHom.toMonoidHom y, Units.ext (e.apply_symm_apply _), F.completion_ord_eq_iff.2 ?_⟩
    have h1 := F.completion_ord_eq_iff.1 hy
    have h2 := valuation_isSplitCompletionIso he (e.symm (y : (ptV k' w₀).K))
    rw [e.apply_symm_apply] at h2
    simpa using h2.symm.trans h1
  obtain ⟨χ₁, f₁, l₁, p₁⟩ := SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder ({w₀, u} : Finset (AutomorphicTensorProduct.Pl k')) (by simp) ca n0 fa
  obtain ⟨χ₂, f₂, l₂, p₂⟩ := SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder ({w₀, u} : Finset (AutomorphicTensorProduct.Pl k')) (v₀ := u) (ξ := b.comp Em) (by simp) (cb.comp cE) m0
    fun t => fb _
  have fθ : Fin0 (χ₁.mul χ₂) := fin0_mul f₁ f₂
  have L₀ : lch (χ₁.mul χ₂) w₀ = a := by
    rw [localCharacter_mul, show lch χ₂ w₀ = 1 from p₂ w₀ (by simp) hne, show lch χ₁ w₀ = a from l₁]
    exact char_mul_one _
  have L₁ : lch (χ₁.mul χ₂) u = b.comp Em := by
    rw [localCharacter_mul, show lch χ₁ u = 1 from p₁ u (by simp) hne.symm, show lch χ₂ u = b.comp Em from l₂]
    exact char_one_mul _
  refine ⟨w₀, u, χ₁.mul χ₂, hw₀, hu, hne, of_fin0 fθ, fun w z => fθ.2 _,
    (LocalCoefficients.BaseChangeRankOne.unr_ae _).mono fun w h => unr_of_hecke h, fun z h => ?_, fun z h => ?_, fun μ _ h1 h2 heq => ?_⟩
  · rw [L₀] at h
    exact ha (by rw [h]; exact QuadraticCharacterInduction.nu_unit z (F.mem_completionUnits_iff_ord.2 o₁))
  · rw [L₁] at h
    obtain ⟨t, rfl, ot⟩ := sur y₂ o₂
    exact hb (by
      have := DFunLike.congr_fun h t
      rw [MonoidHom.comp_apply] at this
      rw [this]; exact QuadraticCharacterInduction.nu_unit z (F.mem_completionUnits_iff_ord.2 ot))
  · set τ := (χ₁.mul χ₂).hmul μ with hτ
    have e0 : τ.cusp.cj σ = τ.cusp := by
      have := congrArg Subtype.val heq
      simpa using this
    have c := (CuspFormLocalComponents₂.localComponent_galoisConj τ.cusp σ w₀).2 u e he
    rw [e0, localComponentClass_hecke, localComponentClass_hecke, pull_character] at c
    have c' := charClass_injective c
    obtain ⟨t, rfl, ot⟩ := sur y₃ o₃
    have d := DFunLike.congr_fun c' t
    have dec : ∀ v, lch τ v = lch (χ₁.mul χ₂) v * lch μ v := fun v => localCharacter_mul (χ₁.mul χ₂) μ v
    have m₀ : lch μ w₀ (Em t) = 1 := QuadraticCharacterInduction.unr_iff.1 (unr_of_hecke h1) _ (F.mem_completionUnits_iff_ord.2 o₃)
    have m₁ : lch μ u t = 1 := QuadraticCharacterInduction.unr_iff.1 (unr_of_hecke h2) _ (F.mem_completionUnits_iff_ord.2 ot)
    have d' : lch τ u t = lch τ w₀ (Em t) := d
    rw [dec, dec, MonoidHom.mul_apply, MonoidHom.mul_apply, L₀, L₁, m₀, m₁, mul_one, mul_one] at d'
    exact hab d'.symm
end BaseChangeAndInduction.ThetaCharacterExistence
end
end
