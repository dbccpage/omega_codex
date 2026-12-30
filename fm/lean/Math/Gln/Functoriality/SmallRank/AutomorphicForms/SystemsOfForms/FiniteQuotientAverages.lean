import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.InductionAdjunction
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SupportCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N.FiniteQuotientAverages
variable {d r : ℕ}
abbrev M' (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℂ
theorem avg {Q : Type} [Group Q] [Fintype Q] (ρ : Q →* M' d) (ξ : Q →* ℂˣ) :
    ∃ m : ℕ, m ≤ d ∧ ∑ q, ((ξ q)⁻¹ : ℂˣ).val * (ρ q).trace = (Fintype.card Q : ℂ) * m ∧ (m = d → ∀ q, ρ q = (ξ q : ℂ) • 1) := by
  set n : ℂ := ((Fintype.card Q : ℕ) : ℂ)
  have n0 : n ≠ 0 := by simp [n]
  set S : M' d := ∑ q, ((ξ q)⁻¹ : ℂˣ).val • ρ q with hS
  have key : ∀ q, ρ q * S = (ξ q : ℂ) • S := fun q => by
    rw [hS, Finset.mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft, map_mul, mul_inv, smul_smul, Matrix.mul_smul]
    have : (ξ q : ℂ) * (((ξ q)⁻¹ * (ξ x)⁻¹ : ℂˣ) : ℂ) = ((ξ x)⁻¹ : ℂˣ).val := by
      rw [← Units.val_mul, ← mul_assoc]; simp
    rw [this]
  set E : M' d := n⁻¹ • S with hE
  have keyE : ∀ q, ρ q * E = (ξ q : ℂ) • E := fun q => by
    rw [hE, Matrix.mul_smul, key, smul_comm]
  have SE : S = n • E := by rw [hE, smul_smul, mul_inv_cancel₀ n0, one_smul]
  have idem : E * E = E := by
    have e1 : S * E = n • E := by
      rw [hS, Finset.sum_mul]
      simp only [Matrix.smul_mul, keyE, smul_smul]
      have : ∀ q : Q, ((ξ q)⁻¹ : ℂˣ).val * (ξ q : ℂ) = 1 := fun q => by rw [← Units.val_mul]; simp
      simp only [this, one_smul, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
    rw [hE, Matrix.smul_mul, ← hE, e1, smul_smul, inv_mul_cancel₀ n0, one_smul]
  set f : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' E with hf
  have fi : IsIdempotentElem f := by
    show f * f = f
    rw [hf, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, idem]
  have pr := LinearMap.IsIdempotentElem.isProj_range f fi
  have tr : E.trace = (Module.finrank ℂ (LinearMap.range f) : ℂ) := by
    rw [← pr.trace, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)) f]
    simp [hf, LinearMap.toMatrix_eq_toMatrix']
  refine ⟨Module.finrank ℂ (LinearMap.range f), ?_, ?_, fun e q => ?_⟩
  · exact (Submodule.finrank_le _).trans_eq (by simp)
  · have : ∑ q, ((ξ q)⁻¹ : ℂˣ).val * (ρ q).trace = S.trace := by
      rw [hS, Matrix.trace_sum]
      simp only [Matrix.trace_smul, smul_eq_mul]
    rw [this, SE, Matrix.trace_smul, tr, smul_eq_mul]
  · have top : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using e)
    have idf : f = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      exact (LinearMap.IsIdempotentElem.mem_range_iff fi).1 (top ▸ Submodule.mem_top)
    have E1 : E = 1 := by
      have := congrArg LinearMap.toMatrix' idf
      simpa [hf] using this
    have := keyE q
    rwa [E1, mul_one] at this
theorem tri {H : Type} [Group H] (ρ₁ : H →* M' r) (ρ₂ : H →* M' d) (k₁ : ρ₁.ker.FiniteIndex) (k₂ : ρ₂.ker.FiniteIndex)
    (h : ∀ u, (ρ₁ u).trace + (ρ₂ u).trace = r + d) (u : H) : (ρ₁ u).trace = r := by
  set H₀ : Subgroup H := ρ₁.ker ⊓ ρ₂.ker
  have : H₀.Normal := inferInstance
  have : H₀.FiniteIndex := inferInstance
  haveI : Fintype (H ⧸ H₀) := Fintype.ofFinite _
  let r₁ : (H ⧸ H₀) →* M' r := QuotientGroup.lift H₀ ρ₁ fun x hx => hx.1
  let r₂ : (H ⧸ H₀) →* M' d := QuotientGroup.lift H₀ ρ₂ fun x hx => hx.2
  obtain ⟨m₁, l₁, s₁, e₁⟩ := avg r₁ 1
  obtain ⟨m₂, l₂, s₂, -⟩ := avg r₂ 1
  have hq : ∀ q, (r₁ q).trace + (r₂ q).trace = r + d := fun q => by
    induction q using QuotientGroup.induction_on with
    | H x => exact h x
  simp only [MonoidHom.one_apply, inv_one, Units.val_one, one_mul] at s₁ s₂
  have c0 : (Fintype.card (H ⧸ H₀) : ℂ) ≠ 0 := by simp
  have sum : (Fintype.card (H ⧸ H₀) : ℂ) * (m₁ + m₂) = (Fintype.card (H ⧸ H₀) : ℂ) * (r + d) := by
    rw [mul_add, ← s₁, ← s₂, ← Finset.sum_add_distrib]
    simp [hq]
    ring
  have e : ((m₁ + m₂ : ℕ) : ℂ) = ((r + d : ℕ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ c0 sum
  have e' : m₁ + m₂ = r + d := Nat.cast_injective e
  have := e₁ (by omega) (QuotientGroup.mk u)
  have t : ρ₁ u = r₁ (QuotientGroup.mk u) := rfl
  rw [t, this]
  simp
theorem sep {H T : Type} [Group H] [Fintype T] (ρ : H →* M' d) (ξ : H →* ℂˣ) (ξs : T → H →* ℂˣ) (m : ℂ) (r0 : 0 < r)
    (k₁ : ρ.ker.FiniteIndex) (k₂ : ξ.ker.FiniteIndex) (k₃ : ∀ t, (ξs t).ker.FiniteIndex) (ne : ∀ t, ∃ u, ξs t u ≠ ξ u)
    (h : ∀ u, (r : ℂ) * (ξ u : ℂ) + (ρ u).trace = m * ∑ t, (ξs t u : ℂ)) : False := by
  set H₀ : Subgroup H := ρ.ker ⊓ ξ.ker ⊓ ⨅ t, (ξs t).ker
  have : H₀.Normal := by
    have : (⨅ t, (ξs t).ker).Normal := by
      constructor
      intro n hn g
      rw [Subgroup.mem_iInf] at hn ⊢
      exact fun t => (inferInstance : (ξs t).ker.Normal).conj_mem n (hn t) g
    infer_instance
  have : (⨅ t, (ξs t).ker).FiniteIndex := Subgroup.finiteIndex_iInf k₃
  have : H₀.FiniteIndex := inferInstance
  haveI : Fintype (H ⧸ H₀) := Fintype.ofFinite _
  let r₁ : (H ⧸ H₀) →* M' d := QuotientGroup.lift H₀ ρ fun x hx => hx.1.1
  let x₁ : (H ⧸ H₀) →* ℂˣ := QuotientGroup.lift H₀ ξ fun x hx => hx.1.2
  let xs : T → (H ⧸ H₀) →* ℂˣ := fun t => QuotientGroup.lift H₀ (ξs t) fun x hx => Subgroup.mem_iInf.1 hx.2 t
  obtain ⟨m₁, -, s₁, -⟩ := avg r₁ x₁
  have hq : ∀ q, (r : ℂ) * (x₁ q : ℂ) + (r₁ q).trace = m * ∑ t, (xs t q : ℂ) := fun q => by
    induction q using QuotientGroup.induction_on with
    | H x => exact h x
  have orth : ∀ t, ∑ q, ((x₁ q)⁻¹ : ℂˣ).val * (xs t q : ℂ) = 0 := fun t => by
    obtain ⟨u, hu⟩ := ne t
    set c : H ⧸ H₀ := QuotientGroup.mk u
    let χ : (H ⧸ H₀) →* ℂˣ := x₁⁻¹ * xs t
    have e0 : ∀ q, ((x₁ q)⁻¹ : ℂˣ).val * (xs t q : ℂ) = (χ q : ℂ) := fun q => by
      simp [χ, Units.val_mul]
    simp only [e0]
    have e : (χ c : ℂ) * ∑ q, (χ q : ℂ) = ∑ q, (χ q : ℂ) := by
      rw [Finset.mul_sum]
      have := Equiv.sum_comp (Equiv.mulLeft c) (fun q => (χ q : ℂ))
      rw [← this]
      simp [Units.val_mul]
    have ne1 : (χ c : ℂ) ≠ 1 := fun e1 => hu (by
      have e2 : χ c = 1 := Units.ext e1
      have e3 : (x₁ c)⁻¹ * xs t c = 1 := e2
      exact (inv_mul_eq_one.1 e3).symm)
    by_contra hne
    exact ne1 (mul_right_cancel₀ hne (by rw [one_mul]; exact e))
  have tot : ∑ q, ((x₁ q)⁻¹ : ℂˣ).val * ((r : ℂ) * (x₁ q : ℂ) + (r₁ q).trace) = 0 := by
    have e : ∀ q, ((x₁ q)⁻¹ : ℂˣ).val * (m * ∑ t, (xs t q : ℂ)) = m * ∑ t, ((x₁ q)⁻¹ : ℂˣ).val * (xs t q : ℂ) := fun q => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [hq, e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [orth, Finset.sum_const_zero, mul_zero]
  have : ∀ q : H ⧸ H₀, ((x₁ q)⁻¹ : ℂˣ).val * ((r : ℂ) * (x₁ q : ℂ) + (r₁ q).trace) = r + ((x₁ q)⁻¹ : ℂˣ).val * (r₁ q).trace := fun q => by
    have b : ((x₁ q)⁻¹ : ℂˣ).val * (x₁ q : ℂ) = 1 := by rw [← Units.val_mul]; simp
    linear_combination (r : ℂ) * b
  simp only [this, Finset.sum_add_distrib, s₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tot
  have c0 : (Fintype.card (H ⧸ H₀) : ℂ) ≠ 0 := by simp
  have e : (Fintype.card (H ⧸ H₀) : ℂ) * ((r + m₁ : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination tot
  have := (mul_eq_zero.1 e).resolve_left c0
  have := Nat.cast_eq_zero.1 this
  omega
end SolubleTowers.N.FiniteQuotientAverages
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.FiniteQuotientAverages
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
abbrev LevelInertiaGroup (Q : Ideal Zb) (N : Fld) : Subgroup G := Ine Q ⊓ Gal N
section loc
variable {k N : Fld} [NumberField k] {Q : Ideal Zb} {n m : ℕ}
theorem UU_le_II (hN : k ≤ N) : LevelInertiaGroup Q N ≤ LocalInertiaGroup k Q := fun u hu => ⟨hu.1, CharactersWithLocalConditions.Gal_anti hN hu.2⟩
theorem levelInertiaGroup_le_weilGroup (hN : k ≤ N) [Q.IsMaximal] : LevelInertiaGroup Q N ≤ WW k Q := (UU_le_II hN).trans localInertiaGroup_le_weilGroup
theorem finiteIndex_ker_comp_levelInertia [Q.IsMaximal] (hN : k ≤ N) (ρ : WW k Q →* Mat n ℂ) (s : Smooth ρ) :
    (ρ.comp (Subgroup.inclusion (levelInertiaGroup_le_weilGroup (Q := Q) hN))).ker.FiniteIndex := by
  obtain ⟨L, fL, e⟩ := s
  have := gal_fi fL
  refine Subgroup.finiteIndex_of_le (H := (Gal L).subgroupOf (LevelInertiaGroup Q N)) fun u hu => ?_
  exact e _ (UU_le_II hN u.2) hu
theorem character_apply_levelInertia [Q.IsMaximal] (hN : k ≤ N) (ρ : WW k Q →* Mat n ℂ) (u : LevelInertiaGroup Q N) :
    ch ρ (u : G) = ((ρ.comp (Subgroup.inclusion (levelInertiaGroup_le_weilGroup (Q := Q) hN))) u).trace := by
  rw [WeilDeligneTheory.ch, subgroupExtendByZero₃, dif_pos (levelInertiaGroup_le_weilGroup hN u.2)]
  rfl
theorem character_one_eq_dim₃ {θ : G → ℂ} (h : IsCh k Q n θ) : θ 1 = n := by
  obtain ⟨ρ, -, rfl⟩ := h
  rw [WeilDeligneTheory.ch, subgroupExtendByZero₃, dif_pos (one_mem _)]
  have : ρ ⟨1, one_mem _⟩ = 1 := map_one ρ
  rw [this]
  simp
theorem tri' [Q.IsMaximal] (hN : k ≤ N) {f h : G → ℂ} (hf : IsCh k Q n f) (hh : IsCh k Q m h)
    (e : ∀ u ∈ LevelInertiaGroup Q N, f u + h u = n + m) : ∀ u ∈ LevelInertiaGroup Q N, f u = n := by
  obtain ⟨ρ₁, s₁, rfl⟩ := hf
  obtain ⟨ρ₂, s₂, rfl⟩ := hh
  intro u hu
  have := tri _ _ (finiteIndex_ker_comp_levelInertia hN ρ₁ s₁) (finiteIndex_ker_comp_levelInertia hN ρ₂ s₂) (fun v => by
    rw [← character_apply_levelInertia hN, ← character_apply_levelInertia hN]
    exact e v v.2) ⟨u, hu⟩
  rw [character_apply_levelInertia hN ρ₁ ⟨u, hu⟩]
  exact this
end loc
section psi
variable {K K₁ N : Fld} [NumberField K] [NumberField K₁] {Q : Ideal Zb} {d r : ℕ}
def conjHomToGal (hK : Gal N ≤ Gal K) (a : G) (ha : ∀ u ∈ LevelInertiaGroup Q N, a⁻¹ * u * a ∈ Gal N) : LevelInertiaGroup Q N →* Gal K where
  toFun u := ⟨a⁻¹ * u * a, hK (ha u u.2)⟩
  map_one' := by ext1; simp
  map_mul' x y := by ext1; simp [mul_assoc]
theorem finiteIndex_comap₃ {A B : Type} [Group A] [Group B] (H : Subgroup B) [H.FiniteIndex] (f : A →* B) : (H.comap f).FiniteIndex :=
  ⟨by rw [Subgroup.index_comap]; exact (inferInstance : (H.subgroupOf f.range).FiniteIndex).index_ne_zero⟩
theorem ker_psi (ψ : Gal K →* ℂˣ) (f : HasFiniteLevel₅ ψ) : ψ.ker.FiniteIndex := by
  obtain ⟨L, fL, e⟩ := f
  have := gal_fi fL
  exact Subgroup.finiteIndex_of_le (H := (Gal L).subgroupOf (Gal K)) fun u hu => e u hu
theorem ext_val (ψ : Gal K →* ℂˣ) {g : G} (h : g ∈ Gal K) : subgroupExtendByZero₃ (fun g : Gal K => (ψ g : ℂ)) g = (ψ ⟨g, h⟩ : ℂ) := by
  rw [subgroupExtendByZero₃, dif_pos h]
theorem sep' {T : Type} [Fintype T] [Q.IsMaximal] (hN : K₁ ≤ N) (hK : Gal N ≤ Gal K) (ψ : Gal K →* ℂˣ) (fψ : HasFiniteLevel₅ ψ) {h : G → ℂ}
    (hh : IsCh K₁ Q d h) (r0 : 0 < r) (m : ℂ) (ts : T → G) (nm : ∀ t, ∀ u ∈ LevelInertiaGroup Q N, (ts t)⁻¹ * u * ts t ∈ Gal N)
    (ne : ∀ t, ∃ u ∈ LevelInertiaGroup Q N, subgroupExtendByZero₃ (fun g : Gal K => (ψ g : ℂ)) ((ts t)⁻¹ * u * ts t) ≠ subgroupExtendByZero₃ (fun g : Gal K => (ψ g : ℂ)) u)
    (e : ∀ u ∈ LevelInertiaGroup Q N, (r : ℂ) * subgroupExtendByZero₃ (fun g : Gal K => (ψ g : ℂ)) u + h u =
      m * ∑ t, subgroupExtendByZero₃ (fun g : Gal K => (ψ g : ℂ)) ((ts t)⁻¹ * u * ts t)) : False := by
  obtain ⟨ρ, s, rfl⟩ := hh
  have := ker_psi ψ fψ
  let ξ : LevelInertiaGroup Q N →* ℂˣ := ψ.comp (Subgroup.inclusion (fun u hu => hK hu.2))
  let ξs : T → LevelInertiaGroup Q N →* ℂˣ := fun t => ψ.comp (conjHomToGal hK (ts t) (nm t))
  refine sep (r := r) (ρ.comp (Subgroup.inclusion (levelInertiaGroup_le_weilGroup (Q := Q) hN))) ξ ξs m r0 (finiteIndex_ker_comp_levelInertia hN ρ s) ?_ (fun t => ?_) (fun t => ?_) fun u => ?_
  · rw [← MonoidHom.comap_ker]; exact finiteIndex_comap₃ _ _
  · rw [← MonoidHom.comap_ker]; exact finiteIndex_comap₃ _ _
  · obtain ⟨u, hu, n⟩ := ne t
    refine ⟨⟨u, hu⟩, fun e' => n ?_⟩
    rw [ext_val ψ (hK (nm t u hu)), ext_val ψ (hK hu.2)]
    exact congrArg Units.val e'
  · have := e u u.2
    rw [ext_val ψ (hK u.2.2), character_apply_levelInertia hN ρ u] at this
    simp only [ext_val ψ (hK (nm _ u u.2))] at this
    exact this
end psi
end SolubleTowers.N.FiniteQuotientAverages
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.FiniteQuotientAverages
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section sys
variable {K K₁ : Fld} [NumberField K] [NumberField K₁]
abbrev rs (hl : K ≤ K₁) (ψ : Gal K →* ℂˣ) : Gal K₁ →* ℂˣ := ψ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti hl))
abbrev xt (ψ : Gal K →* ℂˣ) : G → ℂ := subgroupExtendByZero₃ fun g : Gal K => (ψ g : ℂ)
theorem finiteLevel_rs (hl : K ≤ K₁) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (rs hl ψ) := by
  obtain ⟨N, hN, e⟩ := f
  exact ⟨N, hN, fun g hg => e _ hg⟩
theorem finiteLevel_contC {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : Continuous ψ := by
  obtain ⟨N, hN, h⟩ := f
  exact continuous_of_continuousAt_one ψ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (h g hg).symm))
theorem extendZero_restrict_char_of_mem (hl : K ≤ K₁) (ψ : Gal K →* ℂˣ) {g : G} (hg : g ∈ Gal K₁) : xt (rs hl ψ) g = xt ψ g := by
  rw [xt, xt, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (CharactersWithLocalConditions.Gal_anti hl hg)]
  rfl
theorem cS_val (hl : K ≤ K₁) (ψ : Gal K →* ℂˣ) {Q : Ideal Zb} (hQ : Q.IsMaximal) {g : G} (hg : g ∈ WW K₁ Q) :
    cS K₁ (rs hl ψ) Q g = xt ψ g := by
  have a : g ∈ Gal K₁ := (weilGroup_le_loc.trans loc_le) hg
  rw [cS, if_pos hQ, restrictConjCharacter_of_mem hg]
  simp only [inv_one, one_mul, mul_one]
  exact extendZero_restrict_char_of_mem hl ψ a
theorem res_mul (hl : K ≤ K₁) (Θ : PrimeIndexedFunctionSystem) (ψ : Gal K →* ℂˣ) :
    CharacterSystemRestriction K₁ (Θ * cS K ψ) = CharacterSystemRestriction K₁ Θ * cS K₁ (rs hl ψ) := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K₁ P
    · have hg' : g ∈ WW K P := weilGroup_le_of_le hl hg
      have a₁ : g ∈ Gal K₁ := (weilGroup_le_loc.trans loc_le) hg
      have a : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg'
      simp [CharacterSystemRestriction, cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, hg', a, a₁]
      exact Or.inl rfl
    · simp [CharacterSystemRestriction, cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · simp [CharacterSystemRestriction, cS, hP, restrictConjCharacter, subgroupExtendByZero₃]
theorem mt0 (k : Fld) [NumberField k] : MatchesAlmostEverywhere₂ (0 : Isob k) 0 :=
  ⟨fun π h => absurd h (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [satI]⟩
theorem UH_of_isArt (hA : MtA) {χ : Gal K →* ℂˣ} {η : Hecke K} (f : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ η) : UH η :=
  ((hA K 0 0 0 0 (mt0 K)).2.2.2.2.2.2.2.2.1 χ η f a).1
theorem ex_pt (v : AutomorphicTensorProduct.Pl K) : ∃ P hP, (PolarisedDeformation.pt K P hP).v = v :=
  ⟨(ptV K v).P, (ptV K v).max, IsDedekindDomain.HeightOneSpectrum.ext (ptV K v).ov⟩
theorem unitary_eq_of_weilSystem_eq_at_maximal (I : AutomorphicTensorProduct.In) (hW : WsA) {A B : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (e : ∀ P, P.IsMaximal → wS A P = wS B P) : A = B := by
  refine I.smo K A B uA uB ?_
  filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.all_sph I.glob A, BaseChangeAndInduction.UnitarityOfLifts.all_sph I.glob B] with v sA sB
  obtain ⟨P, hP, ev⟩ := ex_pt v
  have sup := ((hW K A B).2.2.2.2.2.1 P hP).1 (e P hP)
  rw [ev] at sup
  obtain ⟨Y, a1, a2⟩ := BaseChangeAndInduction.SplitPlaceTransport.exists_exponents_isobaricSatake_isobaricSupport I.glob I.exp A v uA sA
  obtain ⟨Y', b1, b2⟩ := BaseChangeAndInduction.SplitPlaceTransport.exists_exponents_isobaricSatake_isobaricSupport I.glob I.exp B v uB sB
  have e3 := a2.symm.trans (sup.trans b2)
  have g : ∀ z, (cc (BaseChangeAndInduction.ch (nu (ptV K v) z)) (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := fun z => by
    rw [centralChar_charClass (nu_cont _)]
    exact BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif z
  have m := congrArg (Multiset.map fun a => (cc a (SymplecticTransfer.unif v) : ℂ)) e3
  rw [Multiset.map_map, Multiset.map_map] at m
  rw [a1, b1]
  simpa only [Function.comp_def, g] using m
theorem wS_add_of_WsA (hW : WsA) (A B : Isob K) : wS (A + B) = wS A + wS B := (hW K A B).2.1
theorem ic (hW : WsA) (A : Isob K) (Q : Ideal Zb) (hQ : Q.IsMaximal) : IsCh K Q (rank A) (wS A Q) := (hW K A A).1.1 Q hQ
theorem character_eq_zero_of_not_mem_weilGroup {n : ℕ} {Q : Ideal Zb} {θ : G → ℂ} (h : IsCh K Q n θ) {g : G} (hg : g ∉ WW K Q) : θ g = 0 := by
  obtain ⟨ρ, -, rfl⟩ := h
  rw [WeilDeligneTheory.ch, subgroupExtendByZero₃, dif_neg hg]
theorem thr (hW : WsA) {N : Fld} (hN : K₁ ≤ N) {S₁ : Isob K₁} {a : CF K₁} (m : a ∈ S₁) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (lev : ∀ u ∈ LevelInertiaGroup Q N, ∀ g, wS S₁ Q (g * u) = wS S₁ Q g) : ∀ u ∈ LevelInertiaGroup Q N, wS {a} Q u = a.rk := by
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem m
  have e : wS (a ::ₘ S') = wS {a} + wS S' := by rw [← wS_add_of_WsA hW]; rfl
  haveI := hQ
  have ra : rank ({a} : Isob K₁) = a.rk := by simp [rank]
  have i₁ := ic hW {a} Q hQ
  have i₂ := ic hW S' Q hQ
  rw [ra] at i₁
  refine tri' hN i₁ i₂ fun u hu => ?_
  have := lev u hu 1
  rw [one_mul, e] at this
  simp only [Pi.add_apply] at this
  rw [this, character_one_eq_dim₃ i₁, character_one_eq_dim₃ i₂]
theorem eq_rk_mul_char_of_level (hW : WsA) {N : Fld} (hl : K ≤ K₁) (hN : K₁ ≤ N) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) {μ : Hecke K₁} (art : AutomorphicRepresentationsGL.IsArt (rs hl ψ) μ)
    {S₁ : Isob K₁} {a : CF K₁} (m : a ∈ twI μ S₁) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (lev : ∀ u ∈ LevelInertiaGroup Q N, ∀ g, wS S₁ Q (g * u) = wS S₁ Q g) : ∀ u ∈ LevelInertiaGroup Q N, wS {a} Q u = a.rk * xt ψ u := by
  obtain ⟨a₀, m₀, rfl⟩ := Multiset.mem_map.1 m
  intro u hu
  haveI := hQ
  have e : ({cf (a₀.f.tw μ) a₀.2} : Isob K₁) = twI μ {a₀} := by simp [twI]
  rw [e, (hW K₁ {a₀} {a₀}).2.2.2.1 (rs hl ψ) μ (finiteLevel_rs hl f) art]
  simp only [Pi.mul_apply]
  rw [thr hW hN m₀ hQ lev u hu, cS_val hl ψ hQ (levelInertiaGroup_le_weilGroup hN hu)]
end sys
end SolubleTowers.N.FiniteQuotientAverages
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.FiniteQuotientAverages
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.InductionConfiguration
section kf
variable (c : Kf)
theorem cp (a : c.F₁) : c.τ (incl c.h₁ a) = incl c.h₁ (c.σ a) := by
  apply Subtype.ext
  have e1 : ((c.τ (incl c.h₁ a) : c.K₁) : Qb) = c.t ((incl c.h₁ a : c.K₁) : Qb) := c.D.res _
  have e2 : ((c.σ a : c.F₁) : Qb) = c.s (a : Qb) := c.C.res a
  have e3 := mem_Gal.1 c.ts (a : Qb) a.2
  have e4 : c.s (a : Qb) = c.t (a : Qb) := by
    have := congrArg c.t e3
    simpa using this
  show ((c.τ (incl c.h₁ a) : c.K₁) : Qb) = ((c.σ a : c.F₁) : Qb)
  rw [e1, e2, e4]
  rfl
theorem dec : ∀ g ∈ Gal c.F, ∃ a ∈ Gal c.K, a⁻¹ * g ∈ Gal c.F₁ := by
  intro g hg
  obtain ⟨ξ, h1, h2⟩ := c.C.hom
  haveI : NeZero c.p := ⟨c.pp.ne_zero⟩
  have tF : c.t ∈ Gal c.F := CharactersWithLocalConditions.Gal_anti c.h c.D.mem
  have e : ξ ⟨c.t, tF⟩ = Multiplicative.ofAdd 1 := by
    have k1 : ξ (⟨c.t, tF⟩⁻¹ * ⟨c.s, c.C.mem⟩) = 1 := (h1 _).2 c.ts
    rw [map_mul, map_inv, h2, inv_mul_eq_one] at k1
    exact k1
  refine ⟨c.t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val, pow_mem c.D.mem _, ?_⟩
  have k2 : ξ ((⟨c.t, tF⟩ ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val)⁻¹ * ⟨g, hg⟩) = 1 := by
    rw [map_mul, map_inv, map_pow, e, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    simp
  exact (h1 _).1 k2
theorem gal₁ : GalOver c.F c.F₁ := by
  refine ⟨c.C.le, fun g hg x hx => ?_⟩
  obtain ⟨ξ, h1, -⟩ := c.C.hom
  have xF : x ∈ Gal c.F := CharactersWithLocalConditions.Gal_anti c.C.le hx
  have e : ξ ⟨x, xF⟩ = 1 := (h1 _).2 hx
  have := (h1 (⟨g, hg⟩ * ⟨x, xF⟩ * ⟨g, hg⟩⁻¹)).1 (by rw [map_mul, map_mul, map_inv, e, mul_one, mul_inv_cancel])
  exact this
theorem k₁M : c.K₁ ≤ c.M := by rw [c.e]; exact sup_le c.hM c.le
theorem hq {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) (hT : TwF) : AIx c.F₁ c.K₁ ∧ BCx c.F₁ c.K₁ := by
  have := q c.F₁ c.M c.F₁ c.K₁ (tc₁ c.toCfg) (sol₁ c.toCfg hT) ((rank_lt c.toCfg).trans_le hc) le_rfl c.h₁ (k₁M c)
  exact ⟨this.1, this.2.1⟩
abbrev ψ₁ (ψ : Gal c.K →* ℂˣ) : Gal c.K₁ →* ℂˣ := rs c.D.le ψ
theorem isArtin_comp_norm {ψ : Gal c.K →* ℂˣ} (f : HasFiniteLevel₅ ψ) {μ : Hecke c.K} (a : AutomorphicRepresentationsGL.IsArt ψ μ) : AutomorphicRepresentationsGL.IsArt (ψ₁ c ψ) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) :=
  AutomorphicTensorProduct.isArt_res c.D.le (finiteLevel_contC f) a
theorem unit₂ (hA : MtA) {ψ : Gal c.K →* ℂˣ} (f : HasFiniteLevel₅ ψ) {μ : Hecke c.K} (a : AutomorphicRepresentationsGL.IsArt ψ μ) {S₁ : Isob c.K₁} (u : AutomorphicTensorProduct.Unit S₁) :
    AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) :=
  BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (UH_of_isArt hA (finiteLevel_rs c.D.le f) (isArtin_comp_norm c f a)) u
theorem conj_twist_normChar_eq_self (I : AutomorphicTensorProduct.In) (hW : WsA) (hA : MtA) {ψ : Gal c.K →* ℂˣ} (f : HasFiniteLevel₅ ψ) {μ : Hecke c.K} (a : AutomorphicRepresentationsGL.IsArt ψ μ) {S₁ : Isob c.K₁}
    (i : c.Inv S₁) : cjI c.τ (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) = twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁ := by
  have u₂ := unit₂ c hA f a i.1
  refine unitary_eq_of_weilSystem_eq_at_maximal I hW (AutomorphicTensorProduct.unitary_galoisConj_of_unitary _ u₂) u₂ fun P hP => ?_
  funext g
  have tw := (hW c.K₁ S₁ S₁).2.2.2.1 (ψ₁ c ψ) _ (finiteLevel_rs _ f) (isArtin_comp_norm c f a)
  have c2 := (hW c.K₁ (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) S₁).2.2.2.2.2.2 c.t c.τ c.D.res P g
  have c1 := (hW c.K₁ S₁ S₁).2.2.2.2.2.2 c.t c.τ c.D.res P g
  rw [i.2] at c1
  rw [c2, tw]
  simp only [Pi.mul_apply]
  rw [← c1]
  have hM : (c.t • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  by_cases z : wS S₁ P g = 0
  · rw [z, zero_mul, zero_mul]
  · have m₁ : g ∈ WW c.K₁ P := by
      by_contra h
      exact z (character_eq_zero_of_not_mem_weilGroup (ic hW S₁ P hP) h)
    have m₂ : c.t * g * c.t⁻¹ ∈ WW c.K₁ (c.t • P) := by
      by_contra h
      exact z (c1.trans (character_eq_zero_of_not_mem_weilGroup (ic hW S₁ _ hM) h))
    rw [cS_val c.D.le ψ hM m₂, cS_val c.D.le ψ hP m₁]
    have a₁ : g ∈ Gal c.K := CharactersWithLocalConditions.Gal_anti c.D.le ((weilGroup_le_loc.trans loc_le) m₁)
    have a₂ : c.t * g * c.t⁻¹ ∈ Gal c.K := mul_mem (mul_mem c.D.mem a₁) (inv_mem c.D.mem)
    congr 1
    rw [xt, subgroupExtendByZero_of_mem₂ _ a₁, subgroupExtendByZero_of_mem₂ _ a₂]
    have : (⟨c.t * g * c.t⁻¹, a₂⟩ : Gal c.K) = ⟨c.t, c.D.mem⟩ * ⟨g, a₁⟩ * ⟨c.t, c.D.mem⟩⁻¹ := rfl
    rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
end kf
end SolubleTowers.N.FiniteQuotientAverages
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.FiniteQuotientAverages
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.InductionConfiguration
section kf
variable (c : Kf)
theorem no_psi (hW : WsA) {P : Ideal Zb} (hP : P.IsMaximal) {N : Fld} (l : Lvl c.F c.M N) {ψ : Gal c.K →* ℂˣ} (fψ : HasFiniteLevel₅ ψ)
    (dp : Deep c.F N ψ P) (a b : CF c.K₁) (C : Isob c.K₁) (B : Isob c.F₁)
    (tb : ∀ t ∈ Gal c.F, ∀ u ∈ LevelInertiaGroup (t • P) N, wS {b} (t • P) u = b.rk * xt ψ u)
    (ta : ∀ u ∈ LevelInertiaGroup P N, wS {a} P u = a.rk * xt ψ u)
    (hB : wS B = IndS c.F₁ c.K₁ (wS {b}))
    (hC : wS (b ::ₘ a ::ₘ C) = CharacterSystemRestriction c.K₁ (wS B)) : False := by
  haveI := hP
  have hN : c.K₁ ≤ N := (k₁M c).trans l.2.2
  have hK : Gal N ≤ Gal c.K := CharactersWithLocalConditions.Gal_anti (c.hM.trans l.2.2)
  have hF : Gal c.F₁ ≤ Gal c.F := CharactersWithLocalConditions.Gal_anti c.C.le
  have hK₁ : Gal c.K₁ ≤ Gal c.K := CharactersWithLocalConditions.Gal_anti c.D.le
  have fi := gal_fi (N := c.K₁) inferInstance
  let T := Gal c.F₁ ⧸ (Gal c.K₁).subgroupOf (Gal c.F₁)
  haveI : Finite T := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype T := Fintype.ofFinite T
  let e₁ : T := QuotientGroup.mk 1
  let ts : {t : T // t ≠ e₁} → G := fun t => (t.1.out : G)
  have tF : ∀ t : T, (t.out : G) ∈ Gal c.F₁ := fun t => t.out.2
  have nm : ∀ a ∈ Gal c.F₁, ∀ u ∈ LevelInertiaGroup P N, a⁻¹ * u * a ∈ Gal N := fun a ha u hu => by
    have := l.2.1.2 a⁻¹ (inv_mem (hF ha)) u hu.2
    simpa using this
  have cm : ∀ a ∈ Gal c.F₁, ∀ u ∈ LevelInertiaGroup P N, a⁻¹ * u * a ∈ LevelInertiaGroup (a⁻¹ • P) N := fun a ha u hu =>
    ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hu.1), nm a ha u hu⟩
  have val : ∀ t : T, ∀ u ∈ LevelInertiaGroup P N, wS {b} ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * u * (t.out : G)) =
      b.rk * xt ψ ((t.out : G)⁻¹ * u * (t.out : G)) :=
    fun t u hu => tb _ (inv_mem (hF (tF t))) _ (cm _ (tF t) u hu)
  have fix : ∀ u ∈ LevelInertiaGroup P N, xt ψ ((e₁.out : G)⁻¹ * u * (e₁.out : G)) = xt ψ u := fun u hu => by
    have o : (e₁.out : G) ∈ Gal c.K₁ := by
      have : (QuotientGroup.mk e₁.out : T) = QuotientGroup.mk 1 := QuotientGroup.out_eq' e₁
      have h := QuotientGroup.eq.1 this
      rw [mul_one, Subgroup.mem_subgroupOf] at h
      simpa using inv_mem h
    have oK := hK₁ o
    have a₂ : (e₁.out : G)⁻¹ * u * (e₁.out : G) ∈ Gal c.K := mul_mem (mul_mem (inv_mem oK) (hK hu.2)) oK
    rw [xt, subgroupExtendByZero_of_mem₂ _ a₂, subgroupExtendByZero_of_mem₂ _ (hK hu.2)]
    have : (⟨(e₁.out : G)⁻¹ * u * (e₁.out : G), a₂⟩ : Gal c.K) = (⟨_, oK⟩ : Gal c.K)⁻¹ * ⟨u, hK hu.2⟩ * ⟨_, oK⟩ := rfl
    rw [this, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  have e : ∀ u ∈ LevelInertiaGroup P N, (a.rk : ℂ) * xt ψ u + wS C P u = (b.rk : ℂ) * ∑ t, xt ψ ((ts t)⁻¹ * u * ts t) := fun u hu => by
    have W := levelInertiaGroup_le_weilGroup (k := c.K₁) hN hu
    have h1 : wS (b ::ₘ a ::ₘ C) P u = wS {b} P u + (wS {a} P u + wS C P u) := by
      have : b ::ₘ a ::ₘ C = {b} + ({a} + C) := by rw [Multiset.singleton_add, Multiset.singleton_add]
      rw [this, wS_add_of_WsA hW, wS_add_of_WsA hW]
      rfl
    have h2 : CharacterSystemRestriction c.K₁ (wS B) P u = ∑ t : T, wS {b} ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * u * (t.out : G)) := by
      show restrictConjCharacter (WW c.K₁ P) 1 (wS B P) u = _
      rw [restrictConjCharacter_of_mem W, hB]
      simp only [inv_one, one_mul, mul_one]
      exact finsum_eq_sum_of_fintype _
    have h3 : ∑ t : T, wS {b} ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * u * (t.out : G)) =
        b.rk * xt ψ u + b.rk * ∑ t, xt ψ ((ts t)⁻¹ * u * ts t) := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ e₁, val _ u hu, fix u hu, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ => val t.1 u hu
    have h4 := tb 1 (one_mem _) u (by rwa [one_smul])
    rw [one_smul] at h4
    rw [hC, h2, h3, h4, ta u hu] at h1
    linear_combination -h1
  refine sep' hN hK ψ fψ (ic hW C P hP) a.2 (b.rk : ℂ) ts (fun t u hu => nm _ (tF _) u hu) (fun t => ?_) e
  have notK : ts t ∉ Gal c.K := fun hk => t.2 (by
    have m₁ : ts t ∈ Gal c.K₁ := by
      rw [c.e]
      exact mem_Gal_sup.2 ⟨hk, tF t.1⟩
    rw [← QuotientGroup.out_eq' t.1]
    refine QuotientGroup.eq.2 ?_
    rw [mul_one, Subgroup.mem_subgroupOf]
    simpa using inv_mem m₁)
  obtain ⟨u, hu, n⟩ := dp 1 (one_mem _) (ts t) (hF (tF _)) (by simpa using notK)
  exact ⟨u, hu, fun e' => n (by simpa using e'.symm)⟩
theorem rank_pos_of_ne {k : Fld} [NumberField k] {A : Isob k} (h : A ≠ 0) : 0 < rank A := by
  obtain ⟨x, m⟩ := Multiset.exists_mem_of_ne_zero h
  exact lt_of_lt_of_le x.2 (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk m))
theorem ne_of_rank_pos {k : Fld} [NumberField k] {A : Isob k} (h : 0 < rank A) : A ≠ 0 := by
  rintro rfl
  simp [rank] at h
theorem card_le_isobaricInner_of_le {k : Fld} [NumberField k] {y Z : Isob k} (h : y ≤ Z) : y.card ≤ ipI y Z := by
  have := Multiset.card_nsmul_le_sum (s := y.map fun a => Z.count a) (a := 1) (fun x m => by
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_of_le h ma))
  simpa [ipI] using this
theorem rel_pos : 0 < c.F₁.relfinrank c.K₁ := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have d := IntermediateField.relfinrank_dvd_of_le_left (C := c.K₁) (bot_le : (⊥ : Fld) ≤ c.F₁)
  rw [h, zero_dvd_iff, IntermediateField.relfinrank_bot_left] at d
  exact Module.finrank_pos.ne' d
theorem exists_descent_twist (I : AutomorphicTensorProduct.In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n)
    {S₁ : Isob c.K₁} {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (i : c.Inv S₁) (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ μ) :
    ∃ y, c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) y := by
  obtain ⟨hAI, -⟩ := hq c q hc hT
  have u₂ := unit₂ c hA f a i.1
  obtain ⟨Y, hY⟩ := hAI _ u₂
  have wY := (hX c.F₁ c.K₁ c.h₁ Y _).1 u₂ hY
  have c1 := ((I.wops c.F₁ c.K₁ c.h₁ Y 0 _ 0).1 wY).2.2.2.2 c.σ c.τ (cp c)
  rw [conj_twist_normChar_eq_self c I hW hA f a i] at c1
  have cY : cjI c.σ Y = Y := CMBaseChange.isWeakInduction_unique I (AutomorphicTensorProduct.unitary_galoisConj_of_unitary _ hY.1) hY.1 c1 wY
  obtain ⟨y, uy, wy⟩ := (hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (adm c.toCfg hT)).2.2.2.2.1 Y hY.1 cY
  exact ⟨y, uy, Y, hY.1, wy, wY⟩
theorem inner_weakInduction_eq_ite (I : AutomorphicTensorProduct.In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hA : MtA) (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n)
    {S₁ : Isob c.K₁} {P : Ideal Zb} {N : Fld} {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (i : c.Inv S₁) (hP : P.IsMaximal)
    (l : Lvl c.F c.M N) (f : HasFiniteLevel₅ ψ) (lev : LevAt c.F N (wS S₁) P) (dp : Deep c.F N ψ P) (art : AutomorphicRepresentationsGL.IsArt ψ μ) :
    ∀ a ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁, ∀ b ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁, ∀ A B : Isob c.F₁, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B →
      IsWeakAutomorphicInduction c.h₁ {a} A → IsWeakAutomorphicInduction c.h₁ {b} B → ipI A B = if a = b then 1 else 0 := by
  intro a ha b hb A B uA uB wA wB
  obtain ⟨hAI, hBC⟩ := hq c q hc hT
  have u₂ := unit₂ c hA f art i.1
  have us : ∀ x ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁, AutomorphicTensorProduct.Unit ({x} : Isob c.K₁) := fun x hx π m => by
    rw [Multiset.mem_singleton.1 m]
    exact u₂ x hx
  have hN : c.K₁ ≤ N := (k₁M c).trans l.2.2
  have tx : ∀ x ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁, ∀ t ∈ Gal c.F, ∀ u ∈ LevelInertiaGroup (t • P) N, wS {x} (t • P) u = x.rk * xt ψ u :=
    fun x hx t ht => eq_rk_mul_char_of_level hW c.D.le hN f (isArtin_comp_norm c f art) hx (WeilDeligneTheory.max_smul _ hP) (lev t ht)
  have tp : ∀ x ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁, ∀ u ∈ LevelInertiaGroup P N, wS {x} P u = x.rk * xt ψ u := fun x hx => by
    have := tx x hx 1 (one_mem _)
    rwa [one_smul] at this
  obtain ⟨B', hB'⟩ := hAI {b} (us b hb)
  have wB' := (hX c.F₁ c.K₁ c.h₁ B' {b}).1 (us b hb) hB'
  obtain rfl : B = B' := CMBaseChange.isWeakInduction_unique I uB hB'.1 wB wB'
  obtain ⟨C, hC⟩ := hBC B uB
  have wC := (hX c.F₁ c.K₁ c.h₁ B C).2.1 uB hC
  have adj := CyclicBaseChange.adj I BaseChangeAndInduction.Main.poleX
  have e₁ : ipI A B = ipI {a} C := adj c.F₁ c.K₁ c.h₁ B A C {a} uB uA hC.1 (us a ha) wC wA
  have e₂ : ipI B B = ipI {b} C := adj c.F₁ c.K₁ c.h₁ B B C {b} uB uB hC.1 (us b hb) wC wB
  have ip1 : ∀ x, ipI ({x} : Isob c.K₁) C = C.count x := fun x => by simp [ipI]
  have nzB : B ≠ 0 := by
    refine ne_of_rank_pos ?_
    rw [((I.wops c.F₁ c.K₁ c.h₁ B 0 {b} 0).1 wB).2.1]
    have : 0 < rank ({b} : Isob c.K₁) := rank_pos_of_ne (by simp)
    exact Nat.mul_pos this (rel_pos c)
  have bC : b ∈ C := by
    have h := card_le_isobaricInner_of_le (le_refl B)
    rw [e₂, ip1] at h
    have : 0 < B.card := Multiset.card_pos.2 nzB
    exact Multiset.one_le_count_iff_mem.1 (by omega)
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem bC
  have claim : ∀ x ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁, x ∉ C' := fun x hx m => by
    obtain ⟨C'', rfl⟩ := Multiset.exists_cons_of_mem m
    exact no_psi c hW hP l f dp x b C'' B (tx b hb) (tp x hx) hB'.2 hC.2
  rw [e₁, ip1, Multiset.count_cons, Multiset.count_eq_zero_of_notMem (claim a ha), zero_add]
end kf
end SolubleTowers.N.FiniteQuotientAverages
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.FiniteQuotientAverages
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.InductionConfiguration
theorem tw0 {k : Fld} [NumberField k] (η : Hecke k) (y : Isob k) : twI (η.pow ((0 : ℕ) : ℤ)) y = y := by
  rw [twI]
  refine (Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' y)
  simp only [BaseChangeAndInduction.TwistActionPoleCount.tw_pow_zero]
  rfl
theorem le_twistOrbitSum {k : Fld} [NumberField k] (η : Hecke k) {d : ℕ} (hd : 0 < d) (y : Isob k) : y ≤ twistOrbitSum η d y := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction e with
  | zero =>
    rw [Nat.succ_eq_add_one, CMBaseChange.orbT_succ, tw0]
    exact Multiset.le_add_left _ _
  | succ e ih =>
    rw [Nat.succ_eq_add_one, CMBaseChange.orbT_succ]
    exact (ih (Nat.succ_pos _)).trans (Multiset.le_add_right _ _)
theorem exists_unitary_weakBaseChange₂ (I : AutomorphicTensorProduct.In) {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} (hb : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange h) (y : Isob k) (uy : AutomorphicTensorProduct.Unit y) :
    ∃ y₁, AutomorphicTensorProduct.Unit y₁ ∧ WBC h y y₁ := by
  induction y using Multiset.induction_on with
  | empty => exact ⟨0, fun π m => absurd m (Multiset.notMem_zero _), Eventually.of_forall fun w => by simp [satI]⟩
  | cons a s ih =>
    obtain ⟨A', uA', wA', -⟩ := hb a (uy a (Multiset.mem_cons_self a s))
    obtain ⟨y', u', w'⟩ := ih fun π m => uy π (Multiset.mem_cons_of_mem m)
    refine ⟨A' + y', fun π m => (Multiset.mem_add.1 m).elim (uA' π) (u' π), ?_⟩
    exact ((I.wops k k' h {a} s A' y').2 wA').1 w'
section kf
variable (c : Kf)
theorem descent_unique_up_to_twist (I : AutomorphicTensorProduct.In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n)
    {S₁ : Isob c.K₁} {P : Ideal Zb} {N : Fld} {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (i : c.Inv S₁) (hP : P.IsMaximal)
    (l : Lvl c.F c.M N) (f : HasFiniteLevel₅ ψ) (lev : LevAt c.F N (wS S₁) P) (dp : Deep c.F N ψ P) (art : AutomorphicRepresentationsGL.IsArt ψ μ) (cd : S₁.card = 1) :
    ∀ y y', c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) y → c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) y' →
      y.card = 1 ∧ ∃ j : ℕ, y' = twI (c.η.pow j) y := by
  rintro y y' ⟨uy, Y, uY, by₁, wY⟩ ⟨uy', Y', uY', by₂, wY'⟩
  obtain rfl : Y' = Y := CMBaseChange.isWeakInduction_unique I uY' uY wY' wY
  have c2 : (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁).card = 1 := by rw [twI, Multiset.card_map]; exact cd
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 c2
  have am : a ∈ twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁ := by rw [ha]; exact Multiset.mem_singleton_self a
  have wY₁ : IsWeakAutomorphicInduction c.h₁ {a} Y' := ha ▸ wY
  have one : ipI Y' Y' = 1 := by
    have := inner_weakInduction_eq_ite c I hW hX hA hT q hc i hP l f lev dp art a am a am Y' Y' uY uY wY₁ wY₁
    simpa using this
  have cY : Y'.card ≤ 1 := one ▸ card_le_isobaricInner_of_le (le_refl Y')
  have nY : Y' ≠ 0 := by
    rintro e
    rw [e] at one
    simp [ipI] at one
  have rY : 0 < rank Y' := rank_pos_of_ne nY
  have cy : ∀ z : Isob c.F, AutomorphicTensorProduct.Unit z → WBC c.C.le z Y' → z.card = 1 := fun z uz bz => by
    have p := (I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp z z Y' Y' uz uz uY uY).1 bz
    have e := p.2.2.1 bz
    have l1 := card_le_isobaricInner_of_le (le_twistOrbitSum c.η c.pp.pos z)
    rw [← e, one] at l1
    have rz : rank Y' = rank z := ((I.wops c.F c.F₁ c.C.le z 0 Y' 0).2 bz).2.1
    have nz : z ≠ 0 := ne_of_rank_pos (rz ▸ rY)
    have := Multiset.card_pos.2 nz
    omega
  have y1 := cy y uy by₁
  have y1' := cy y' uy' by₂
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 y1
  obtain ⟨x', rfl⟩ := Multiset.card_eq_one.1 y1'
  obtain ⟨π, rfl⟩ : ∃ π, Y' = {π} := Multiset.card_eq_one.1 (le_antisymm cY (Multiset.card_pos.2 nY))
  exact ⟨y1, (hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (adm c.toCfg hT)).2.2.2.2.2.2 x x' π uy uy' uY by₁ by₂⟩
theorem des (I : AutomorphicTensorProduct.In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) : c.DeepInductionsCuspidalDistinct := by
  rintro S₁ P N ψ S₂ i hP l f lev dp ⟨μ, art, rfl⟩
  exact ⟨exists_descent_twist c I hW hX hAC hA hT q hc i f art, inner_weakInduction_eq_ite c I hW hX hA hT q hc i hP l f lev dp art,
    fun cd => descent_unique_up_to_twist c I hW hX hAC hA hT q hc i hP l f lev dp art cd⟩
theorem fin (I : AutomorphicTensorProduct.In) : c.Fin := by
  refine ⟨fun S₁ => ?_, fun S₁ => ?_⟩
  · by_cases h : ∃ y₀, c.IsInductionDescent S₁ y₀
    · obtain ⟨y₀, u₀, Y, uY, b₀, w₀⟩ := h
      refine (Multiset.powerset (twistOrbitSum c.η c.p y₀)).toFinset.finite_toSet.subset ?_
      rintro y ⟨uy, Y', uY', b, w⟩
      obtain rfl : Y' = Y := CMBaseChange.isWeakInduction_unique I uY' uY w w₀
      have e := ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp y y₀ Y' Y' uy u₀ uY' uY').1 b).2.2.2.1 b₀
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
      rw [← e]
      exact le_twistOrbitSum c.η c.pp.pos y
    · refine Set.Finite.subset Set.finite_empty fun y hy => h ⟨y, hy⟩
  · by_cases h : ∃ X₀, AutomorphicTensorProduct.Unit X₀ ∧ WBC c.D.le X₀ S₁
    · obtain ⟨X₀, u₀, b₀⟩ := h
      have uS := (BaseChangeAndInduction.Main.uniW c.K c.K₁ c.p c.t c.τ _ c.D c.pp X₀ S₁).1 u₀ b₀
      refine (Multiset.powerset (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) c.p X₀)).toFinset.finite_toSet.subset ?_
      rintro X ⟨uX, b⟩
      have e := ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp X X₀ S₁ S₁ uX u₀ uS uS).1 b).2.2.2.1 b₀
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
      rw [← e]
      exact le_twistOrbitSum _ c.pp.pos X
    · refine Set.Finite.subset Set.finite_empty fun X hX => h ⟨X, hX⟩
theorem flatSystemDescent_of_relfinrank_le (I : AutomorphicTensorProduct.In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hXC : WeakCyclicLiftsExact₂) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hT : TwF) {n : ℕ} (q : ExactLiftsUpToDegree n)
    (hc : c.F.relfinrank c.M ≤ n) : c.FlatSystemDescent := by
  rintro S₁ S₂ Θ ψ y uS fl f ⟨μ, art, rfl⟩ uy wy
  obtain ⟨hAI, -⟩ := hq c q hc hT
  have u₂ := unit₂ c hA f art uS
  obtain ⟨y₁, uy₁, b⟩ := exists_unitary_weakBaseChange₂ I (hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (adm c.toCfg hT)).2.1 y uy
  have xb : IsExactBaseChange₂ c.F₁ y y₁ := (hXC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp c.tc y y₁ uy uy₁).1 b
  have s1 : IsCharacterSystem c.K 1 (cS c.K ψ) := (hS c.F c.K c.h 0 0 0 0).2.2.1 ψ f
  have sys : IsCharacterSystem c.K (rank S₁ * 1) (Θ * cS c.K ψ) := (((hS c.F c.K c.h _ 1 Θ (cS c.K ψ)).1 fl.1).2.2.1 s1).2.1
  have mk := ((hS c.F c.K c.h _ 0 (Θ * cS c.K ψ) 0).1 sys).2.2.2.2 c.F₁ (gal₁ c) (dec c)
  rw [← c.e] at mk
  have r : CharacterSystemRestriction c.K₁ (Θ * cS c.K ψ) = wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) := by
    rw [res_mul c.D.le, fl.2.1, (hW c.K₁ S₁ S₁).2.2.2.1 (ψ₁ c ψ) _ (finiteLevel_rs _ f) (isArtin_comp_norm c f art)]
  have wy₁ : wS y₁ = IndS c.F₁ c.K₁ (wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁)) := by rw [xb.2, wy, mk, r]
  obtain ⟨Y, hY⟩ := hAI _ u₂
  obtain rfl : Y = y₁ := unitary_eq_of_weilSystem_eq_at_maximal I hW hY.1 uy₁ fun P _ => by rw [hY.2, wy₁]
  exact ⟨uy, Y, uy₁, b, (hX c.F₁ c.K₁ c.h₁ Y _).1 u₂ hY⟩
end kf
end SolubleTowers.N.FiniteQuotientAverages
end
end
section
set_option linter.unusedVariables false
namespace SolubleTowers.N
theorem allDescentProperties_of_hypotheses (I : AutomorphicTensorProduct.In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hXC : WeakCyclicLiftsExact₂) (hAC : CyclicInductionAndBaseChange) (hA : MtA) (hT : TwF) : AllDescentProperties :=
  fun n q c hc => ⟨FiniteQuotientAverages.des c I hW hX hAC hA hT q hc, FiniteQuotientAverages.fin c I, FiniteQuotientAverages.flatSystemDescent_of_relfinrank_le c I hW hX hS hXC hAC hA hT q hc⟩
end SolubleTowers.N
end
