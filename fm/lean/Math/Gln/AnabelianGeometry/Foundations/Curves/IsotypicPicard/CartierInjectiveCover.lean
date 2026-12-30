import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.QuotientAction
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.LevelActionInjective
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.Part01
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem coverWithCartierInjective_of (hUnramifiedGaloisIsCover : UnramifiedGaloisIsCover) (hMdE : MdE) (hDe : DerivationStatement) (hKd0 : CoverDifferentialsFirstProperty) (hKd1 : CoverDifferentialsSecondProperty) (hCa0 : CartierOperatorStatement)
    (hLv0 : TowerLevelProperty) (hB1 : B1) : CoverWithCartierInjective := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q _ _ q ρQ ρYQ χQ s hQd
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  obtain ⟨hq, hker, -, hYQ, hχQ, hs, ho⟩ := hQd
  obtain ⟨-, -, hfxN, -, -⟩ := hLv0 p l K k hlp hfg 𝒯 hOK N hLv
  have hLvE : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := ⟨∅, by simp⟩
  obtain ⟨-, -, hfxE, -, hKuE⟩ := hLv0 p l K k hlp hfg 𝒯 hOK _ hLvE
  have hLvN := hLv
  obtain ⟨J', hJ'⟩ := hLv
  subst hJ'
  have hNle : Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T') ≤ Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') := by
    intro g hg
    simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
    exact ⟨hg.1, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have hle := levelFixedField_anti 𝒯 hNle
  obtain ⟨σ, hσ⟩ := exists_quotient_levelAction 𝒯 hOK.2.1.1 _ hDp.1 hfxN q hq hker
  have hσinj := levelAction_injective 𝒯 _ J' rfl hfxN q hq hker σ hσ
  have hσfix := forall_levelAction_fixed_iff_mem_range_inclusion 𝒯 _ hle hfxE q hq σ hσ
  have hunr := ((hOK.2.1.2 J').2.2.1) hle
  have hF₀ : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := by
    have := (hOK.2.1.2 ∅).1
    rw [Finset.coe_empty] at this
    exact this
  obtain ⟨g', hg', hgen⟩ := hOK.2.2.2.1
  have hg2 : ((g'.toNat : ℕ) : ℤ) = g' := Int.toNat_of_nonneg (by omega)
  obtain ⟨M₀, hM₀⟩ := hMdE p k Ω hp hU2 _ hF₀ g'.toNat (by rw [hg2]; exact hgen) (by omega)
  have hM := h𝓕.1
  obtain ⟨j, ρ, hCov, hjc, hρc⟩ := hUnramifiedGaloisIsCover p k Ω hp hU2 _ _ (IntermediateField.inclusion hle) Q σ hσinj
    hσfix hunr M₀ 𝓕.M hM₀ hM
  have hρeq : ρ = ρYQ := by
    ext g₁ : 1
    obtain ⟨g, rfl⟩ := hq g₁
    apply algEquiv_eq_of_eq_on_fieldRange 𝓕.M.C 𝓕.M.j _ hM.2.1.1.2.2.2.2.1 hM.2.2.2.2.1
    intro x
    rw [hρc, hYQ]
    exact (hPa.2.2.2.2.1 g x (σ (q g) x) (hσ g x)).symm
  rw [hρeq] at hCov
  have hC₀ : M₀.C.IsCurveModel := hM₀.2.1.1
  have hCm : 𝓕.M.C.IsCurveModel := hM.2.1.1
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU2 M₀.C hC₀
  obtain ⟨a₀, ha₀⟩ := ((hOK.2.1).2 J').2.1
  have hSe : Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') = 𝒯.d.ker := by simp [Sab]
  have hkq : q.ker = (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')).subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := by
    ext g; rw [MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hcardQ : Fintype.card Q = l ^ a₀ := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv]
    show q.ker.index = _
    rw [hkq, hSe]; exact ha₀
  have hcard : ¬ p ∣ Fintype.card Q := by
    rw [hcardQ]; intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨Δm, hΔm⟩ := hKd0 p k Ω hp hU2 M₀.C 𝓕.M.C hC₀ hCm Δ Q hcard j ρYQ hCov
  refine ⟨M₀.C, j, Δ, Δm, hC₀, hCov, hΔm, ?_⟩
  intro a ha u hu hEu hCu
  obtain ⟨a', ha', hmod⟩ := exists_not_dvd_mul_modEq_prime_pow hl hp hlp hs ha
  have hpow := pow_pow_eq_pow_of_modEq_orderOf χQ ho hmod
  have hχa : ∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧ ∀ g : ↥(Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')), (g : 𝒯.Pg) ∈ N₁ → (χ ^ a') g = 1 :=
    ⟨_, hLvN, fun g hg => by rw [MonoidHom.pow_apply, hχN g hg, one_pow]⟩
  obtain ⟨⟨x', hKu, -⟩, -⟩ := hKuE (χ ^ a') hχa
  have hKu' := hKu
  obtain ⟨n, y, f, D', hyf, hf0, hdiv, hx', hEig⟩ := hKu
  have hyF : y ∈ Fxd 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')) := by
    intro g hg
    have h1 := hEig ⟨g, hNle hg⟩
    rw [MonoidHom.pow_apply, hχN ⟨g, hNle hg⟩ hg, one_pow, Units.val_one, one_smul] at h1
    exact h1
  have hyE : y ∈ fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')) := by
    rw [← SetLike.mem_coe, hfxN]; exact hyF
  set yE : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')) := ⟨y, hyE⟩ with hyEdef
  have hy0 : y ≠ 0 := by
    intro h0
    apply hf0
    apply Subtype.ext
    rw [← hyf, h0, zero_pow (pow_ne_zero _ hl.ne_zero)]
    simp
  have hyE0 : yE ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have hιf : IntermediateField.inclusion hle f = yE ^ (l ^ n) := by
    apply Subtype.ext
    rw [IntermediateField.coe_inclusion, SubmonoidClass.coe_pow]
    exact hyf.symm
  have hln : l ^ n ≠ 0 := pow_ne_zero _ hl.ne_zero
  obtain ⟨Dy, hDy, hPu⟩ := exists_isDivOf_kummerRoot_pullback hB1 hp hU2 (IntermediateField.inclusion hle) M₀ 𝓕.M hM₀ hM j ρYQ hCov
    hjc hln hyE0 hιf hdiv
  have hEg : IsCharacterEigenvector ρYQ (χQ ^ a') (𝓕.M.j yE) := by
    intro g₁
    obtain ⟨g, rfl⟩ := hq g₁
    have hx₁ : (((((χ ^ a') g : kˣ) : k) • yE : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T'))) : 𝒯.T') = 𝒯.ρ' g yE :=
      by rw [SetLike.val_smul]; exact (hEig g).symm
    rw [hYQ, hPa.2.2.2.2.1 g yE _ hx₁, Algebra.smul_def, map_mul, hM.2.2.1]
    rw [MonoidHom.pow_apply χQ a' (q g), Units.val_pow_eq_pow_val (χQ (q g)) a', hχQ, Algebra.smul_def,
      MonoidHom.pow_apply χ a' g, Units.val_pow_eq_pow_val (χ g) a']
    simp only [map_pow]
  have hInj := hOr a' M₀ Δ D' ha' hM₀ (hx' ▸ hKu')
  have hy₁0 : 𝓕.M.j yE ≠ 0 := (map_ne_zero _).mpr hyE0
  refine eq_zero_of_eigenvector_of_cartier_eq_zero hKd1 hCa0 hp hU2 hC₀ hCm Δ hcard j ρYQ hCov Δm hΔm (χQ ^ a') (𝓕.M.j yE) Dy (M₀.md D')
    hy₁0 hEg hDy hPu hInj u hu ?_ hCu
  rw [hpow]; exact hEu

end PadicSections.G.Mv
