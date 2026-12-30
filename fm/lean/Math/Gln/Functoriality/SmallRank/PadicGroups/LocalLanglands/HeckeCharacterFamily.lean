import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl Far FieldTower₃ IsUnitaryConjSelfDual clP)
namespace gg
section hecke
variable {K : Fld} [NumberField K]
theorem exists_m [IsCMField K] : ∃ m : (K →+* ℂ) → ℤ, Function.Injective m ∧
    ∀ φ, m (ComplexEmbedding.conjugate φ) = -m φ := by
  let e : (K →+* ℂ) → ℕ := fun φ => (Finite.equivFin (K →+* ℂ) φ : ℕ)
  have he : Function.Injective e := fun a b h => (Finite.equivFin (K →+* ℂ)).injective (Fin.ext h)
  let c : (K →+* ℂ) → (K →+* ℂ) := ComplexEmbedding.conjugate
  have cc : ∀ φ, c (c φ) = φ := fun φ => star_star φ
  have cn : ∀ φ, e (c φ) ≠ e φ := fun φ h => by
    have r : ComplexEmbedding.IsReal φ := he h
    exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk φ)))
      ((InfinitePlace.isReal_mk_iff).2 r)
  refine ⟨fun φ => if e φ < e (c φ) then (e φ : ℤ) + 1 else -((e (c φ) : ℤ) + 1), fun a b h => ?_, fun φ => ?_⟩
  · simp only at h
    split_ifs at h with h1 h2 h2
    · exact he (by omega)
    · omega
    · omega
    · have : c a = c b := he (by omega)
      rw [← cc a, this, cc]
  · show (if e (c φ) < e (c (c φ)) then (e (c φ) : ℤ) + 1 else -((e (c (c φ)) : ℤ) + 1)) = -(if e φ < e (c φ) then (e φ : ℤ) + 1 else -((e (c φ) : ℤ) + 1))
    rw [cc]
    have := cn φ
    split_ifs <;> omega
theorem unitaryHecke_mul {a b : Hecke K} (ha : UH a) (hb : UH b) : UH (a.mul b) := fun x => by
  show ‖((a.χ x * b.χ x : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, ha x, hb x, one_mul]
theorem conjSelfDual_mul {a b : Hecke K} (ha : IsUnitaryConjSelfDual a.cusp) (hb : IsUnitaryConjSelfDual b.cusp) (ua : UH a) (ub : UH b) : IsUnitaryConjSelfDual (a.mul b).cusp := by
  obtain ⟨-, c, e⟩ := ha
  obtain ⟨-, c', e'⟩ := hb
  refine ⟨(Hecke.unitary_iff _).2 (unitaryHecke_mul ua ub), c, ?_⟩
  rw [LocalCoefficients.Lift.cusp_dual, LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp] at e e' ⊢
  have f := Hecke.hecke_cusp_injective e
  have f' := Hecke.hecke_cusp_injective e'
  refine congrArg Hecke.cusp (Hecke.ext' fun x => ?_)
  have g : _ = _ := congrArg (fun h : Hecke K => h.χ x) f
  have g' : _ = _ := congrArg (fun h : Hecke K => h.χ x) f'
  simp only [PotentialAutomorphyCyclicTowers.heckeConj_apply] at g g' ⊢
  show ((a.χ _ * b.χ _ : ℂˣ) : ℂ) = (((a.χ * b.χ) ^ (-1 : ℤ)) x : ℂˣ)
  rw [g, g']
  show (((a.χ ^ (-1 : ℤ)) x * (b.χ ^ (-1 : ℤ)) x : ℂˣ) : ℂ) = _
  simp [mul_comm]
theorem inf_fin0 {ξ : Hecke K} (h : Fin0 ξ) (τ : K →+* ℂ) : ξ.cusp.inf τ = {0} := by
  have w : ξ.cusp.Wt fun τ _ => (0 : (K →+* ℂ) → ℤ) τ := LocalCoefficients.Lift.wt_of fun x h2 _ => by
    obtain ⟨x, y⟩ := x
    obtain rfl : y = 1 := h2
    simpa using h.2 x
  rw [(w τ).2]
  simp [AutomorphicRepresentationsGL.rhoB]
theorem inf_mul [IsCMField K] {θ ξ : Hecke K} (h : Fin0 ξ) (τ : K →+* ℂ) {z : ℂ} (e : θ.cusp.inf τ = {z}) :
    (θ.mul ξ).cusp.inf τ = {z} := by
  have : (θ.mul ξ).cusp = θ.cusp.tw ξ := (Hecke.cusp_tw θ ξ).symm
  rw [this, PolarisedDeformation.da.inf_tw, e, inf_fin0 h]
  simp [PolarisedDeformation.multisetSumset]
theorem unr_mul {a b : Hecke K} {v} (ha : a.Unr v) (hb : b.Unr v) : (a.mul b).Unr v := fun u hu => by
  have := LocalCoefficients.Lift.mul_loc a b v u
  exact Units.ext (by rw [this, ha u hu, hb u hu, one_mul])
theorem chQ_mul (x : Pt) (a b : Chr x) : chQ x (a * b) = chQ x a * chQ x b := by
  funext g
  by_cases hg : g ∈ x.W
  · simp [chQ, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [chQ, subgroupExtendByZero_of_not_mem _ hg]
theorem heckeValue_mul₂ (a b : Hecke K) (P : Ideal Zb) : hq (a.mul b) P = hq a P * hq b P := by
  unfold hq
  split_ifs with hP
  · exact (congrArg (chQ (PolarisedDeformation.pt K P hP)) (MonoidHom.ext fun x => LocalCoefficients.Lift.mul_loc a b _ x :
      (a.mul b).loc _ = (a.loc _ * b.loc _ : Chr (PolarisedDeformation.pt K P hP)))).trans (chQ_mul _ _ _)
  · simp
end hecke
end gg
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open PolarisedDeformation (Fd Spl Far FieldTower₃ IsUnitaryConjSelfDual clP)
namespace gg
section loc
variable {x : Pt}
theorem hq_eq_chQ {K : Fld} [NumberField K] (χ : Hecke K) {P : Ideal Zb} (hP : P.IsMaximal) :
    hq χ P = chQ (PolarisedDeformation.pt K P hP) (χ.loc _) := dif_pos hP
theorem chQ_eq_on_inertia_of_eq_on_units {μ μ' : Chr x} (h : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → μ u = μ' u) {a : G} (ha : a ∈ LocalInertiaGroup x.k x.P) :
    chQ x μ a = chQ x μ' a := by
  have hW : a ∈ x.W := (weil.le x).1 ha
  have d : deg x.k x.P a = 0 := (weil.ker x a hW).1.2 ha
  have n : ‖(weilReciprocityMap x ⟨a, hW⟩ : x.K)‖ = 1 := by rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, LocalCoefficients.Loc.od_recL_eq_neg_deg, d]; simp
  simp only [chQ, subgroupExtendByZero_of_mem₂ _ hW]
  exact congrArg Units.val (h _ n)
theorem unr_nu {μ : Chr x} (h : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → μ u = 1) : ∃ z, μ = nu x z :=
  BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun u hu => h u (by rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu]; simp)
theorem fin_of_pow {μ : Chr x} {N : ℕ} (hN : 0 < N) (h : ∀ g ∈ x.W, chQ x μ g ^ N = 1) : IsOfFinOrder μ :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, MonoidHom.ext fun u => by
    obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x u
    have := h w w.2
    simp only [chQ, subgroupExtendByZero_of_mem₂ _ w.2] at this
    exact Units.ext (by simpa using this)⟩
theorem pow_of_fin {μ : Chr x} (h : IsOfFinOrder μ) : ∃ N, 0 < N ∧ ∀ g ∈ x.W, chQ x μ g ^ N = 1 := by
  obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine ⟨N, hN, fun g hg => ?_⟩
  simp only [chQ, subgroupExtendByZero_of_mem₂ _ hg]
  have := congrArg (fun f : Chr x => ((f (weilReciprocityMap x ⟨g, hg⟩) : ℂˣ) : ℂ)) e
  simpa using this
theorem chQ_conj_weil (μ : Chr x) : ∀ g ∈ x.W, ∀ t ∈ x.W, chQ x μ (t⁻¹ * g * t) = chQ x μ g := fun g hg t ht => by
  have m : t⁻¹ * g * t ∈ x.W := mul_mem (mul_mem (inv_mem ht) hg) ht
  simp only [chQ, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ m]
  have e : (⟨t⁻¹ * g * t, m⟩ : x.W) = (⟨t, ht⟩ : x.W)⁻¹ * ⟨g, hg⟩ * ⟨t, ht⟩ := rfl
  rw [e]
  simp [map_mul, mul_comm]
theorem chQ_eq_zero_of_notMem (μ : Chr x) {g : G} (hg : g ∉ x.W) : chQ x μ g = 0 := by simp [chQ, subgroupExtendByZero_of_not_mem _ hg]
end loc
section core
variable {k K' : Fld} [NumberField k] [NumberField K']
theorem fam_mem (I : In) (h3 : InducedEulerFactors) (c : UnitaryHeckeCharacterOver k) {B : Isob k} (u : AutomorphicTensorProduct.Unit B) (W : IsWeakAutomorphicInduction c.le {cf c.χ.cusp one_pos} B) (P hP) :
    ((sP B P hP, c.R P) : SupportCharacterPair _) ∈ Fam k P hP := by
  have e : RR ({c} : Multiset (UnitaryHeckeCharacterOver k)) = c.R := by funext P; simp [RR]
  exact ⟨B, {c}, e ▸ pg.real_of_weakAutInduction I h3 c u W, by rw [e]⟩
theorem core (I : In) (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) (h3 : InducedEulerFactors) {P : Ideal Zb} (hP : P.IsMaximal) (h : k ≤ K') (θ ξ : Hecke K')
    (uθ : UH θ) (uξ : UH (θ.mul ξ)) {B₁ B₂ : Isob k} (u₁ : AutomorphicTensorProduct.Unit B₁) (w₁ : IsWeakAutomorphicInduction h {cf θ.cusp one_pos} B₁) (u₂ : AutomorphicTensorProduct.Unit B₂)
    (w₂ : IsWeakAutomorphicInduction h {cf (θ.mul ξ).cusp one_pos} B₂) {z : ℂ} (hz : θ.loc (PolarisedDeformation.pt K' P hP).v = nu (PolarisedDeformation.pt K' P hP) z)
    (hξ : ∀ w, und h w = (PolarisedDeformation.pt k P hP).v → w ≠ (PolarisedDeformation.pt K' P hP).v → ξ.loc w = 1) :
    ∃ p q, Sp (Fam k P hP) p ∧ Sp (Fam k P hP) q ∧
      p.2 + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K' P hP).W (WeilDeligneTheory.triv (PolarisedDeformation.pt K' P hP).W) =
        q.2 + induceCharacter (PolarisedDeformation.pt k P hP).W (PolarisedDeformation.pt K' P hP).W (hq ξ P) := by
  set x := PolarisedDeformation.pt k P hP with hx
  set y := PolarisedDeformation.pt K' P hP with hy
  have l : x.IsLocalExtension y := ⟨h, rfl⟩
  let c₁ : UnitaryHeckeCharacterOver k := ⟨K', h, θ, uθ⟩
  let c₂ : UnitaryHeckeCharacterOver k := ⟨K', h, θ.mul ξ, uξ⟩
  have e : c₂.R P + induceCharacter x.W y.W (hq θ P) = c₁.R P + induceCharacter x.W y.W (hq θ P * hq ξ P) :=
    (h1 k c₁ P hP).2 ξ uξ hξ
  set ν := chQ x (nu x z) with hν
  set ν' := chQ x (nu x (-z)) with hν'
  have hr : hq θ P = restrictConjCharacter y.W 1 ν := by
    rw [hq_eq_chQ θ hP, hz, hν, ((A x 0 0 0 0).2.2.2.2.2.2.2 y l).2.1 _ l.1, BaseChangeAndInduction.SupportCharacterSeparation.absValuePow_comp_localNorm l]
  have t1 : WeilDeligneTheory.triv y.W * restrictConjCharacter y.W 1 ν = restrictConjCharacter y.W 1 ν := by
    funext g
    by_cases hg : g ∈ y.W
    · simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg]
    · simp [restrictConjCharacter, subgroupExtendByZero_of_not_mem _ hg]
  have i1 : induceCharacter x.W y.W (hq θ P) = induceCharacter x.W y.W (WeilDeligneTheory.triv y.W) * ν := by
    rw [hr, ← t1]
    exact ga.proj l _ _ (fun g hg => by simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_not_mem _ hg]) (chQ_conj_weil _)
  have i2 : induceCharacter x.W y.W (hq θ P * hq ξ P) = induceCharacter x.W y.W (hq ξ P) * ν := by
    rw [hr, mul_comm]
    exact ga.proj l _ _ (fun g hg => by rw [hq_eq_chQ ξ hP]; exact chQ_eq_zero_of_notMem _ hg) (chQ_conj_weil _)
  have hT : ν * ν' = WeilDeligneTheory.triv x.W := by
    rw [hν, hν', ← chQ_mul, ← BaseChangeAndInduction.nu_add, add_neg_cancel, BaseChangeAndInduction.nu_zero]
    exact (A x 0 0 0 0).2.2.2.2.2.1
  have ht : ∀ f : G → ℂ, induceCharacter x.W y.W f * WeilDeligneTheory.triv x.W = induceCharacter x.W y.W f := fun f => by
    funext g
    by_cases hg : g ∈ x.W
    · simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg]
    · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
  refine ⟨twP (nu x (-z)) (sP B₂ P hP, c₂.R P), twP (nu x (-z)) (sP B₁ P hP, c₁.R P),
    Sp.tw _ _ (BaseChangeAndInduction.nu_cont _) (Sp.base _ (fam_mem I h3 c₂ u₂ w₂ P hP)),
    Sp.tw _ _ (BaseChangeAndInduction.nu_cont _) (Sp.base _ (fam_mem I h3 c₁ u₁ w₁ P hP)), ?_⟩
  show c₂.R P * ν' + _ = c₁.R P * ν' + _
  rw [i1, i2] at e
  have e' := congrArg (· * ν') e
  simp only [add_mul, mul_assoc, hT, ht] at e'
  exact e'
end core
end gg
end LocalLanglandsCorrespondence
end
end
