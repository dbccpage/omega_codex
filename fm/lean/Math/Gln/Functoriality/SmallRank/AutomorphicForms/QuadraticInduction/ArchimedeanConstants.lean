import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.TwistsAndNonvanishing
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicTensorProduct.ComplexGammaQuotient (ind_eta ind_sgn heckeCharCompNorm_one)
open RankinSelbergTheory.CuspFormTwists (ind_tw)
theorem ind_triv {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (χ : Hecke K) (h : ∀ w z, χ.co w z = 1) :
    RankinSelbergTheory.Ind χ.cusp 0 0 0 0 := by
  obtain ⟨A, hA, eA⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 χ.cusp
  have z : A = fun _ _ => (0, 0) := funext fun w => funext fun i => by
    have p := Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 χ w 0 0 fun z => by rw [h]; simp [chC]
    rw [eA w] at p
    have : A w i ∈ Finset.univ.val.map (A w) := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [p] at this
    exact Multiset.mem_singleton.1 this
  subst z
  exact hA
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem gam_data (C : CycExt k k' 2 s σ η) {hn : 0 < n} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} {c} (h : IsExactLiftWithConstants C.le η hn ρ T c) :
    ∃ (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), (∀ j : ℕ, (ρ.tw (η.pow j)).Unitary) ∧ RankinSelbergTheory.Gam T (Hecke.one k').cusp x y ∧ (∀ j : ℕ, RankinSelbergTheory.Gam (ρ.tw (η.pow j)) (Hecke.one k).cusp (x' j) (y' j)) ∧
      ∀ s, (∏ᶠ v, c v) * x s * ∏ j ∈ Finset.range 2, y' j s = (∏ j ∈ Finset.range 2, x' j s) * y s := by
  have uρ := h.1
  have uT := h.2.1
  have FE := RankinSelbergTheory.Main.fe
  obtain ⟨x, y, hab⟩ := FE k' n 1 T (Hecke.one k').cusp hn one_pos uT BaseChangeAndInduction.Ar.one_unitary
  have hxy := hab T (Hecke.one k').cusp uT BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have ut : ∀ j : ℕ, (ρ.tw (η.pow j)).Unitary := fun j => uρ.tw ((Hecke.unitary_iff _).2 fun a => by
    show ‖((η.χ a ^ (j : ℤ) : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, quadraticChar_unitary C, one_zpow])
  have ex : ∀ j : ℕ, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam (ρ.tw (η.pow j)) (Hecke.one k).cusp x' y' := fun j => by
    obtain ⟨a₀, b₀, h'⟩ := FE k n 1 (ρ.tw (η.pow j)) (Hecke.one k).cusp hn one_pos (ut j) BaseChangeAndInduction.Ar.one_unitary
    exact ⟨a₀, b₀, h' _ _ (ut j) BaseChangeAndInduction.Ar.one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hG using ex
  refine ⟨x, y, x', y', ut, hxy, hG, h.2.2.2.2.2.2.2 x y x' y' (by rw [heckeCharCompNorm_one, Hecke.one_cusp_twist]; exact hxy) fun j _ => ?_⟩
  rw [Hecke.one_cusp_twist]; exact hG j
theorem finprod_constants_eq_I_pow (hx : MbX) (hi : InfinitesimalCharBaseChange) (C : CycExt k k' 2 s σ η) (hk : IsTotallyRealOrCM₂ k) (hr : IsTotallyReal k) {hn : 0 < n} {ρ : Cusp k (Fin n)}
    {T : Cusp k' (Fin n)} {c} (h : IsExactLiftWithConstants C.le η hn ρ T c) (hT : TpA ρ) : ∏ᶠ v, c v = I ^ (Fintype.card (RP k) * n) := by
  letI := (incl C.le).toAlgebra
  have uρ := h.1
  have uT := h.2.1
  have hW := h.2.2.1
  haveI : IsEmpty (CP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
  haveI : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨e, u, iρ, -⟩ := ind_half ρ hT
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  obtain ⟨τ, hτ, bij⟩ := exists_embeddings_over_real_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  obtain ⟨x, y, x', y', ut, hxy, hG, H⟩ := gam_data C h
  have i1' : RankinSelbergTheory.Ind (Hecke.one k').cusp _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k')
  have i1 : RankinSelbergTheory.Ind (Hecke.one k).cusp _ _ _ _ := ind_sgn (Hecke.one k) false fun w y => by simp [Hecke.re, Hecke.one, chR]
  have ET := hx k' n 1 T (Hecke.one k').cusp _ _ _ _ _ _ _ _ x y hn one_pos uT BaseChangeAndInduction.Ar.one_unitary iT i1' hxy
  have E0 := hx k n 1 _ (Hecke.one k).cusp _ _ _ _ _ _ _ _ (x' 0) (y' 0) hn one_pos (ut 0) BaseChangeAndInduction.Ar.one_unitary
    (ind_tw iρ (ind_eta C false)) i1 (hG 0)
  have E1 := hx k n 1 _ (Hecke.one k).cusp _ _ _ _ _ _ _ _ (x' 1) (y' 1) hn one_pos (ut 1) BaseChangeAndInduction.Ar.one_unitary
    (ind_tw iρ (ind_eta C true)) i1 (hG 1)
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  refine const_eq (GT := fun s => ∏ w, ∏ i, gC (lT w i) (zT w i) s) (G0 := fun s => ∏ w, ∏ i, gR (e w i) (u w i) s)
    (G1 := fun s => ∏ w, ∏ i, gR (e w i + 1) (u w i) s) hxy.2.1 hxy.2.2.2.1 (fun j => (hG j).2.1) (fun j => (hG j).2.2.2.1)
    (ET.trans (MeromorphicEq.of_eq fun s => ?_)) (E0.trans (MeromorphicEq.of_eq fun s => ?_)) (E1.trans (MeromorphicEq.of_eq fun s => ?_))
    (IsMeromorphicNowhereLocallyZero.prod _ fun w _ => IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_complexGammaFactor _ _) ?_ H
  · simp [gP, lT, zT]
  · simp [gP]
  · simp [gP]
  · have s1 : ∀ s, (∏ w, ∏ i, gR (e w i) (u w i) s) * ∏ w, ∏ i, gR (e w i + 1) (u w i) s =
        I ^ (Fintype.card (RP k) * n) * ∏ w, ∏ i, gC 0 (u w i) s := fun s => by
      simp only [← Finset.prod_mul_distrib, realGamma_mul_succ_eq_I_mul_complexGamma]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [mul_comm n]
    refine (MeromorphicEq.of_eq s1).trans (MeromorphicEq.mul MeromorphicEq.rfl ?_)
    refine MeromorphicEq.trans ?_ (MeromorphicEq.of_eq fun s => bij.prod_comp fun w => ∏ i, gC (lT w i) (zT w i) s)
    refine MeromorphicEq.prod _ fun v _ => ?_
    have hc : (pl (τ v)).1.comap (incl C.le) = v.1 := by
      have m : τ v ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k' v.1.embedding := by rw [hτ]; exact Finset.mem_insert_self _ _
      show (InfinitePlace.mk (τ v)).comap (incl C.le) = v.1
      rw [InfinitePlace.comap_mk, show (τ v).comp (incl C.le) = v.1.embedding from BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.1 m, InfinitePlace.mk_embedding]
    obtain ⟨p, q⟩ := hi k k' s σ η C hk hr n hn ρ T _ _ _ _ _ _ _ _ uρ uT hW iρ iT v (pl (τ v)) hc
    refine rel_F ?_ ?_
    · simpa [pE] using p.symm
    · simpa [parametersMinusHalfWeight] using q.symm
theorem inf_eq (hb : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) [IsCMField k] (C : CycExt k k' 2 s σ η) {hn : 0 < n} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)}
    (uρ : ρ.Unitary) (uT : T.Unitary) (hW : WBC C.le {cf ρ hn} {cf T hn}) (φ : k' →+* ℂ) : T.inf φ = ρ.inf (φ.comp (incl C.le)) := by
  have uA : AutomorphicTensorProduct.Unit {cf ρ hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uρ
  have uB : AutomorphicTensorProduct.Unit {cf T hn} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uT
  have := (hb k k' 2 s σ η C Nat.prime_two inferInstance {cf ρ hn} {cf T hn} uA uB).1 hW φ
  simpa [isobaricInfinitesimalCharacter] using this
theorem prodc_cplx (hx : MbX) (hb : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) [IsCMField k] (C : CycExt k k' 2 s σ η) {hn : 0 < n} {ρ : Cusp k (Fin n)}
    {T : Cusp k' (Fin n)} {c} (h : IsExactLiftWithConstants C.le η hn ρ T c) : ∏ᶠ v, c v = 1 := by
  letI := (incl C.le).toAlgebra
  have uρ := h.1
  have uT := h.2.1
  have hW := h.2.2.1
  haveI : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  haveI : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨Aρ, iρ, pρ⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 ρ
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
  obtain ⟨τ, -, hτ, bij⟩ := exists_embeddings_over_complex_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  obtain ⟨x, y, x', y', ut, hxy, hG, H⟩ := gam_data C h
  have i1' : RankinSelbergTheory.Ind (Hecke.one k').cusp _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k')
  have i1 : RankinSelbergTheory.Ind (Hecke.one k).cusp _ _ _ _ := AutomorphicTensorProduct.Ar.sgn_one (k := k)
  have iη : ∀ j : ℕ, RankinSelbergTheory.Ind (η.pow j).cusp 0 0 0 0 := fun j => ind_triv _ fun w z => by
    show η.co w z ^ (j : ℤ) = 1
    rw [eta_co C, one_zpow]
  have ET := hx k' n 1 T (Hecke.one k').cusp _ _ _ _ _ _ _ _ x y hn one_pos uT BaseChangeAndInduction.Ar.one_unitary iT i1' hxy
  have E : ∀ j : ℕ, _ := fun j => hx k n 1 _ (Hecke.one k).cusp _ _ _ _ _ _ _ _ (x' j) (y' j) hn one_pos (ut j) BaseChangeAndInduction.Ar.one_unitary
    (ind_tw iρ (iη j)) i1 (hG j)
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  let l : CP k → Fin n → ℤ := fun w i => (Aρ w i).1
  let z : CP k → Fin n → ℂ := fun w i => (Aρ w i).2
  have E' : ∀ j : ℕ, MeromorphicEq (x' j / y' j) fun s => ∏ w, ∏ i, gC (l w i) (z w i) s := fun j => (E j).trans (MeromorphicEq.of_eq fun s => by simp [gP, l, z])
  have key := const_eq (P := ∏ᶠ v, c v) (κ := 1) (GT := fun s => ∏ w, ∏ i, gC (lT w i) (zT w i) s) hxy.2.1 hxy.2.2.2.1 (fun j => (hG j).2.1)
    (fun j => (hG j).2.2.2.1) (ET.trans (MeromorphicEq.of_eq fun s => ?_)) (E' 0) (E' 1)
    (IsMeromorphicNowhereLocallyZero.prod _ fun w _ => IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_complexGammaFactor _ _) ?_ H
  · exact key
  · simp [gP, lT, zT]
  · have s1 : ∀ s, (∏ w, ∏ i, gC (l w i) (z w i) s) * ∏ w, ∏ i, gC (l w i) (z w i) s =
        ∏ w, ∏ t : Fin 2, ∏ i, gC (l w i) (z w i) s := fun s => by
      simp only [Fin.prod_univ_two, Finset.prod_mul_distrib]
    have s2 : ∀ s, ∏ w, ∏ t : Fin 2, ∏ i, gC (lT (pl (τ w t)) i) (zT (pl (τ w t)) i) s = 1 * ∏ w, ∏ i, gC (lT w i) (zT w i) s := fun s => by
      rw [one_mul, ← bij.prod_comp fun w => ∏ i, gC (lT w i) (zT w i) s, Fintype.prod_prod_type]
    refine (MeromorphicEq.of_eq s1).trans (MeromorphicEq.trans ?_ (MeromorphicEq.of_eq s2))
    refine MeromorphicEq.prod _ fun u _ => MeromorphicEq.prod _ fun t _ => ?_
    have m : τ u t ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k' u.1.embedding := by
      rw [hτ]; fin_cases t <;> simp
    obtain ⟨p, q⟩ := rel_c (inf_eq hb C uρ uT hW) u (τ u t) (BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.1 m) _ _ (pT _) (pρ u)
    refine (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun i _ => (complexGamma_sign_mul (embeddingSign_eq_one_or_neg_one (τ u t) (pl (τ u t))) _ _ s).symm).trans ?_
    exact rel_F p.symm q.symm
end
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem prod_complexGamma_eq_of_exponents_eq {I J : Type} [Fintype I] [Fintype J] (l : I → ℤ) (z : I → ℂ) {l₁ l₂ : J → ℤ} {z₁ z₂ : J → ℂ}
    (hp : pE l₁ z₁ = pE l₂ z₂) (hq : parametersMinusHalfWeight l₁ z₁ = parametersMinusHalfWeight l₂ z₂) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gC (l i + l₁ j) (z i + z₁ j) s) fun s => ∏ i, ∏ j, gC (l i + l₂ j) (z i + z₂ j) s :=
  (prod_prod_complexGammaFactor _ _ _ _).trans (by rw [hp, hq]; exact (prod_prod_complexGammaFactor _ _ _ _).symm)
theorem ex_alpha {I : Type} [Finite I] (f : I → ℝ) (h : ∀ i, |f i| < 1 / 2) : ∃ α : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧ ∀ i, |f i| ≤ α := by
  rcases isEmpty_or_nonempty I with e | e
  · exact ⟨0, le_rfl, by norm_num, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => |f i|
    exact ⟨|f i₀|, abs_nonneg _, h i₀, hi⟩
theorem finish {K : Type} [Field K] [NumberField K] {n : ℕ} {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ)} {ρ : Cusp K (Fin n)} {α : ℝ}
    {g₀ G x y : ℂ → ℂ} {Q C₀ κ : ℂ} (fe : ArchFE 𝒲 ρ α g₀) (hG : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt G s)
    (e : MeromorphicEq g₀ fun s => κ * G s) (dx : Differentiable ℂ x) (dy : Differentiable ℂ y) (y0 : y ≠ 0) (exy : MeromorphicEq (x / y) G)
    (hQ : Q = C₀ * κ) : ∃ g, ArchFE 𝒲 ρ α g ∧ ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s ∧ Q * x s = C₀ * g s * y s := by
  have hg : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt (fun s => κ * G s) s := fun s a b => continuousAt_const.mul (hG s a b)
  refine ⟨fun s => κ * G s, archFE_congr_of_meromorphic_eq fe hg e, fun s a b => ⟨hg s a b, ?_⟩⟩
  rw [xy_fin dx dy y0 exy s (hG s a b), hQ]
  ring
theorem G_cont {W : Type} [Fintype W] {n m : ℕ} (lT : W → Fin n → ℤ) (zT : W → Fin n → ℂ) (lB : W → Fin m → ℤ) (zB : W → Fin m → ℂ)
    {α : ℝ} (t : ∀ w i, (zT w i).re = 0) (b : ∀ w i, |(zB w i).re| ≤ α) (s : ℂ) (h1 : α < s.re) (h2 : s.re < 1 - α) :
    ContinuousAt (fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s) s := by
  refine tendsto_finsetProd _ fun w _ => tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_
  refine continuousAt_complexGammaFactor _ _ _ ?_
  have := abs_le.1 (b w j)
  simp only [Complex.add_re, t w i]
  linarith
theorem re_eq_zero_of_halfIntegral_exponents {n : ℕ} {lT : Fin n → ℤ} {zT : Fin n → ℂ} {P : Multiset ℂ} (hs : ∀ i, |(zT i).re| < 1 / 2) (hP : pE lT zT = P)
    (hh : ∀ x ∈ P, ∃ m : ℤ, 2 * x.re = m) (a : Fin n) : (zT a).re = 0 := by
  refine re_zero (l := lT a) (hs a) (hh _ ?_)
  rw [← hP]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ a)
theorem half_re {z : ℂ} (hz : z.re = 0) (L : ℤ) : 2 * (z + (L : ℂ) / 2).re = L := by
  have : ((L : ℂ) / 2).re = (L : ℝ) / 2 := by simp
  rw [Complex.add_re, hz, this]; ring
theorem shiftedParameters_zero_weight {J : Type} [Fintype J] (u : J → ℂ) : pE (fun _ => 0) u = Finset.univ.val.map u := by simp [pE]
theorem normPower_zero {J : Type} [Fintype J] (u : J → ℂ) : parametersMinusHalfWeight (fun _ => 0) u = Finset.univ.val.map u := by simp [parametersMinusHalfWeight]
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem abs_re_complexParameter_lt_half (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (hn : 0 < n) (π : Cusp K (Fin n)) (u : π.Unitary) (A : CP K → Fin n → ℤ × ℂ)
    (hA : ∀ w, π.parC w = Finset.univ.val.map (A w)) (w i) : |(A w i).2.re| < 1 / 2 :=
  (hm K n π hn u).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) (A w i) (by rw [hA]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
end
theorem archimedean_quadratic_automorphic_induction (hx : MbX) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hR : ArchimedeanWhittakerTheory.R.RealArchimedeanFactorCodiscrete) (hi : InfinitesimalCharBaseChange) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (hg : RankinSelbergTheory.GodementJacquetGammaFactor) : InductionArchimedeanFactor := by
  intro k k' _ _ _ s σ η C hk b n hn ub hrk
  have hb : BaseChangeAndInduction.InfinitesimalCharacterOfLifts := BaseChangeAndInduction.Main.archimedeanBaseChange_of_godementJacquet hg hm
  letI := (incl C.le).toAlgebra
  haveI : IsEmpty (RP k') := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨AB, iB, pB⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 b.f
  let lB : CP k' → Fin b.rk → ℤ := fun w i => (AB w i).1
  let zB : CP k' → Fin b.rk → ℂ := fun w i => (AB w i).2
  have msB := abs_re_complexParameter_lt_half hm b.2 b.f ub AB pB
  obtain ⟨α, a0, a1, aB⟩ := ex_alpha (fun p : CP k' × Fin b.rk => (AB p.1 p.2).2.re) fun p => msB p.1 p.2
  have aB' : ∀ w i, |(zB w i).re| ≤ α := fun w i => aB (w, i)
  have ccg := fun v hv => cc_good BaseChangeAndInduction.Main.glob AutomorphicTensorProduct.places C b v hv
  rcases hk with hr | hcm
  · haveI : IsEmpty (CP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
    obtain ⟨τ, hτ, bij⟩ := exists_embeddings_over_real_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
    let l : RP k → Fin b.rk → ℤ := fun u i => lB (pl (τ u)) i
    let z : RP k → Fin b.rk → ℂ := fun u i => zB (pl (τ u)) i
    obtain ⟨𝒲, c, c0, fam, H⟩ := hR k b.rk n l z α (datumCentralCharacter₂ C.le η b) hn hrk (datumCentralCharacter_unitary C b ub) (fun u i => aB' _ i) a1
      (fun u y => datumCentralCharacter_realComponent_of_parC C b AB pB u (τ u) (hτ u) y)
    refine ⟨datumCentralCharacter₂ C.le η b, 𝒲, α, (I ^ (Fintype.card (RP k) * n)) ^ b.rk / c, datumCentralCharacter_unitary C b ub, fam, a0, a1,
      div_ne_zero (pow_ne_zero _ (pow_ne_zero _ I_ne_zero)) c0, ccg, fun ρ T cc x y hGB hT hxy => ?_⟩
    have uρ := hGB.1
    have uT := hGB.2.1
    have hW := hGB.2.2.1
    obtain ⟨e', u', iρ, hh⟩ := ind_half ρ hT
    obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
    let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
    let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
    have hc : ∀ v : RP k, (pl (τ v)).1.comap (incl C.le) = v.1 := fun v => by
      have m : τ v ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k' v.1.embedding := by rw [hτ]; exact Finset.mem_insert_self _ _
      show (InfinitePlace.mk (τ v)).comap (incl C.le) = v.1
      rw [InfinitePlace.comap_mk, show (τ v).comp (incl C.le) = v.1.embedding from BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.1 m, InfinitePlace.mk_embedding]
    have inr := fun v => hi k k' s σ η C (.inl hr) hr n hn ρ T _ _ _ _ _ _ _ _ uρ uT hW iρ iT v (pl (τ v)) (hc v)
    have tmp : ∀ w i, (zT w i).re = 0 := fun w i => by
      obtain ⟨v, rfl⟩ := bij.2 w
      refine re_eq_zero_of_halfIntegral_exponents (lT := lT _) (zT := zT _) (abs_re_complexParameter_lt_half hm hn T uT AT pT _) (inr v).1 (fun x hx => ?_) i
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hh v j
    have exy : MeromorphicEq (x / y) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s :=
      (hx k' n b.rk T b.f _ _ _ _ _ _ _ _ x y hn b.2 uT ub iT iB hxy).trans (MeromorphicEq.of_eq fun s => gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
    refine finish (κ := c) (H ρ e' u' 0 0 uρ hT iρ).choose_spec.1 (fun s h1 h2 => G_cont lT zT lB zB tmp aB' s h1 h2)
      (MeromorphicEq.trans (H ρ e' u' 0 0 uρ hT iρ).choose_spec.2 ?_) hxy.1 hxy.2.1 hxy.2.2.2.1 exy
      (by rw [finprod_constants_eq_I_pow hx hi C (.inl hr) hr hGB hT, div_mul_cancel₀ _ c0])
    refine MeromorphicEq.mul MeromorphicEq.rfl ?_
    refine MeromorphicEq.trans ?_ (MeromorphicEq.of_eq fun s => bij.prod_comp fun w => ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s)
    refine MeromorphicEq.prod _ fun v _ => ?_
    have r := prod_complexGamma_eq_of_exponents_eq (lB (pl (τ v))) (zB (pl (τ v))) (l₁ := fun _ => 0) (z₁ := u' v) (l₂ := lT (pl (τ v))) (z₂ := zT (pl (τ v)))
      ((shiftedParameters_zero_weight _).trans (inr v).1.symm) ((normPower_zero _).trans (inr v).2.symm)
    refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
    · simp [l, z]
    · rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (lB _ _), add_comm (zB _ _)]
  · haveI := hcm
    obtain ⟨τ, h01, hτ, bij⟩ := exists_embeddings_over_complex_places (K := k) (L := k') (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
    let e : Fin (n + 1) ≃ Fin 2 × Fin b.rk := (finCongr hrk).trans finProdFinEquiv.symm
    let W : CP k → Fin 2 → CP k' := fun u t => pl (τ u t)
    let l : CP k → Fin (n + 1) → ℤ := fun u a => sg (τ u (e a).1) (W u (e a).1) * lB (W u (e a).1) (e a).2
    let z : CP k → Fin (n + 1) → ℂ := fun u a => zB (W u (e a).1) (e a).2
    obtain ⟨𝒲, c, c0, fam, H⟩ := hC k n l z α (datumCentralCharacter₂ C.le η b) hn (datumCentralCharacter_unitary C b ub) (fun u a => aB' _ _) a1
      (fun u y => datumCentralCharacter_complexComponent_of_parC C b AB pB u (τ u) (h01 u) (hτ u) e y)
    refine ⟨datumCentralCharacter₂ C.le η b, 𝒲, α, 1 / c, datumCentralCharacter_unitary C b ub, fam, a0, a1, one_div_ne_zero c0, ccg, fun ρ T cc x y hGB hT hxy => ?_⟩
    have uρ := hGB.1
    have uT := hGB.2.1
    have hW := hGB.2.2.1
    obtain ⟨Aρ, iρ, pρ⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 ρ
    obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 T
    let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
    let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
    let lρ : CP k → Fin n → ℤ := fun w i => (Aρ w i).1
    let zρ : CP k → Fin n → ℂ := fun w i => (Aρ w i).2
    have rel : ∀ u t, pE (lT (W u t)) (zT (W u t)) = pE (fun i => sg (τ u t) (W u t) * lρ u i) (zρ u) ∧
        parametersMinusHalfWeight (lT (W u t)) (zT (W u t)) = parametersMinusHalfWeight (fun i => sg (τ u t) (W u t) * lρ u i) (zρ u) := fun u t => by
      have m : τ u t ∈ BaseChangeAndInduction.QuadraticCharacterInduction.ovE k' u.1.embedding := by
        rw [hτ]; fin_cases t <;> simp
      exact rel_c (inf_eq hb C uρ uT hW) u (τ u t) (BaseChangeAndInduction.QuadraticCharacterInduction.mem_embeddingsAbove.1 m) _ _ (pT _) (pρ u)
    have tmp : ∀ w i, (zT w i).re = 0 := fun w i => by
      obtain ⟨⟨u, t⟩, rfl⟩ := bij.2 w
      refine re_eq_zero_of_halfIntegral_exponents (lT := lT _) (zT := zT _) (abs_re_complexParameter_lt_half hm hn T uT AT pT _) (rel u t).1 (fun x hx => ?_) i
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      have r0 : (Aρ u j).2.re = 0 := hT.2 u _ ((LocalHarmonicAnalysis.parC_jC_iff_eq ρ u _).2 rfl) (Aρ u j) (by
        rw [pρ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j))
      exact ⟨_, half_re r0 _⟩
    have exy : MeromorphicEq (x / y) fun s => ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s :=
      (hx k' n b.rk T b.f _ _ _ _ _ _ _ _ x y hn b.2 uT ub iT iB hxy).trans (MeromorphicEq.of_eq fun s => gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
    refine finish (κ := c) (H ρ 0 0 lρ zρ uρ hT iρ).choose_spec.1 (fun s h1 h2 => G_cont lT zT lB zB tmp aB' s h1 h2)
      (MeromorphicEq.trans (H ρ 0 0 lρ zρ uρ hT iρ).choose_spec.2 ?_) hxy.1 hxy.2.1 hxy.2.2.2.1 exy
      (by rw [prodc_cplx hx hb C hGB, one_pow, one_div, inv_mul_cancel₀ c0])
    refine MeromorphicEq.mul MeromorphicEq.rfl ?_
    have s1 : ∀ s, ∏ u, ∏ a, ∏ j, gC (l u a + lρ u j) (z u a + zρ u j) s =
        ∏ u, ∏ t : Fin 2, ∏ i, ∏ j, gC (sg (τ u t) (W u t) * lB (W u t) i + lρ u j) (zB (W u t) i + zρ u j) s := fun s => by
      refine Finset.prod_congr rfl fun u _ => ?_
      refine (Equiv.prod_comp e fun p : Fin 2 × Fin b.rk =>
        ∏ j, gC (sg (τ u p.1) (W u p.1) * lB (W u p.1) p.2 + lρ u j) (zB (W u p.1) p.2 + zρ u j) s).trans ?_
      exact Fintype.prod_prod_type _
    have s2 : ∀ s, ∏ u, ∏ t : Fin 2, ∏ i, ∏ j, gC (lT (W u t) i + lB (W u t) j) (zT (W u t) i + zB (W u t) j) s =
        ∏ w, ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s := fun s => by
      rw [← bij.prod_comp fun w => ∏ i, ∏ j, gC (lT w i + lB w j) (zT w i + zB w j) s, Fintype.prod_prod_type]
    refine (MeromorphicEq.of_eq s1).trans (MeromorphicEq.trans ?_ (MeromorphicEq.of_eq s2))
    refine MeromorphicEq.prod _ fun u _ => MeromorphicEq.prod _ fun t _ => ?_
    have r := prod_complexGamma_eq_of_exponents_eq (lB (W u t)) (zB (W u t)) (rel u t).1.symm (rel u t).2.symm
    refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      have so := embeddingSign_eq_one_or_neg_one (τ u t) (W u t)
      rw [← complexGamma_sign_mul so (sg (τ u t) (W u t) * lB (W u t) i + lρ u j)]
      congr 1
      rcases so with q | q <;> simp [q] <;> ring
    · rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (lB _ _), add_comm (zB _ _)]
end TotallyRealFunctoriality.InductionCentralCharacter
namespace TotallyRealFunctoriality
theorem archimedean_quadratic_automorphic_induction (hx : MbX) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hR : ArchimedeanWhittakerTheory.R.RealArchimedeanFactorCodiscrete) (hi : InfinitesimalCharBaseChange) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (hg : RankinSelbergTheory.GodementJacquetGammaFactor) : InductionArchimedeanFactor := InductionCentralCharacter.archimedean_quadratic_automorphic_induction hx hC hR hi hm hg
end TotallyRealFunctoriality
end
end
