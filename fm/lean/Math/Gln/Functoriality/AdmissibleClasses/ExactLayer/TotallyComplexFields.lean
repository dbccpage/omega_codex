import Gln.Functoriality.AdmissibleClasses.ExactLayer.TensorProducts
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CyclicBaseChange AdmissibleField.HalfLevelMultiplicities
open AdmissibleField.In (atEm isobaricFamily)
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem top_statement_of_exact_lifts (H : _root_.AdmissibleField.Prerequisites₂) (O : AdmissibleField.In.BaseFieldArchimedeanResults) (Lf : ExactLifts₂.In.Lifts) (Ex : ExactLifts₂.In.Exact) : ExactLifts₂.In.ArchimedeanExponentBound := by
  intro K _ aK π δ uπ b w a ma
  obtain ⟨k, L, _, _, _, bk, gal, h₁, aL, ak, -⟩ := fields aK
  have h₂ : k ≤ L := gal.1
  have uπ1 : AutomorphicTensorProduct.Unit ({π} : Isob K) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact uπ
  obtain ⟨A', W, -, uA', -⟩ := (Lf K _ h₁ aK aL).1 {π}
  have uA := uA' uπ1
  obtain ⟨u, hu⟩ := exAbove h₁ w
  have rs := (((Ex.1 K _ h₁ aK aL {π} A' uπ1 uA).2 W).2).2 u
  obtain ⟨c, mc, ec⟩ := atEmMem (isobaricFamily ({π} : Isob K)) w _ hu (a := a) (by show a ∈ TotallyRealFunctoriality.coI {π} w; rwa [mem1])
  rw [← rs] at mc
  obtain ⟨σ, mσ, mc⟩ := Multiset.mem_bind.1 mc
  have bσ := CyclicBaseChange.FiniteExponentBound.bd_up h₁ W b mσ
  have uσ : AutomorphicTensorProduct.Unit ({σ} : Isob _) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact uA σ mσ
  obtain ⟨B, WB, uB⟩ := (Lf k _ h₂ ak aL).2 {σ}
  have uB' := uB uσ
  obtain ⟨v, τ, e1, e2⟩ := exBelow h₂ u
  have ind := (((Ex.1 k _ h₂ ak aL B {σ} uB' uσ).1 WB).2).2 v
  obtain ⟨d, md, ed⟩ := atEmMem (isobaricFamily ({σ} : Isob _)) u τ e2 (a := c) (by show c ∈ TotallyRealFunctoriality.coI {σ} u; rwa [mem1])
  have mB : d ∈ TotallyRealFunctoriality.coI B v := by
    show d ∈ (isobaricFamily B).co v
    rw [ind]
    exact Multiset.mem_sum.2 ⟨τ, by simpa using e1, md⟩
  obtain ⟨ξ, mξ, md⟩ := Multiset.mem_bind.1 mB
  have := O.topI k bk ξ δ (uB' ξ mξ) (bdDown h₂ WB bσ mξ) v d md
  rwa [ed, ec] at this
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField AdmissibleField.SatakeParameterBounds
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open TotallyRealFunctoriality (coI)
open CyclicBaseChange (projectionDatum ExponentBoundAE)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open SolubleTowers.N (wS IndS CharacterSystemRestriction)
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
section
variable {K L : Fld} [NumberField K] [NumberField L] [IsTotallyComplex K] [IsTotallyComplex L]
theorem lift_mem (I : AutomorphicTensorProduct.In) (LF : Lifts) (EX : Exact) (h : K ≤ L) (aK : SO.Adm K) (aL : SO.Adm L) (B : Isob K) :
    ∃ B' : Isob L, WBC h B B' ∧ ∀ τ : L →+* ℂ, pE B' τ = pE B (τ.comp (incl h)) := by
  have ex : ∀ σ : CF K, ∃ Y : Isob L, WBC h {U σ} Y ∧ ResInf h (isobaricFamily {U σ}) (isobaricFamily Y) := fun σ => by
    have u : AutomorphicTensorProduct.Unit ({U σ} : Isob K) := AutomorphicTensorProduct.unit_one.2 (unitaryNormalisation_unitary σ)
    obtain ⟨Y, w, -, uY, -⟩ := (LF K L h aK aL).1 {U σ}
    exact ⟨Y, w, ((EX.1 K L h aK aL {U σ} Y u (uY u)).2 w).2⟩
  choose Y wY rY using ex
  refine ⟨B.bind fun σ => twA (yy σ) (Y σ), ?_, fun τ => ?_⟩
  · have H : ∀ σ ∈ B.toFinset, ∀ᶠ v in cofinite, satI (twA (yy σ) (Y σ)) v = (satI {σ} (und h v)).map (· ^ fd h v) :=
      fun σ _ => by
        have := isobaricSatake_absTwist_of_isWeakBaseChange I h (U σ) (yy σ) (wY σ)
        rwa [absTwist_unitaryPart] at this
    filter_upwards [(Filter.eventually_all_finset _).2 H] with v hv
    rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun σ m => ?_
    have := hv σ (Multiset.mem_toFinset.2 m)
    simpa [satI] using this
  · rw [embeddingParameter_bind]
    have eB : B.bind (fun σ => ({σ} : Isob K)) = B := by rw [Multiset.bind_singleton, Multiset.map_id']
    conv_rhs => rw [← eB, embeddingParameter_bind]
    refine Multiset.bind_congr fun σ _ => ?_
    rw [embeddingParameter_twist_real, embeddingParameter_restrict h (rY σ) τ]
    conv_rhs => rw [show ({σ} : Isob K) = {twF (yy σ) (U σ)} by rw [absTwist_unitaryPart], ← absTwist_singleton, embeddingParameter_twist_real]
end
section
variable {k : Fld} [NumberField k] [IsCMField k]
theorem dom_sum (H : _root_.AdmissibleField.Prerequisites₂) (DW : ArchimedeanDominanceWithoutBound) (TI : ArchimedeanExponentBound) (TA : WeakTensorProductsExist₂) (bk : Base k) (ak : SO.Adm k) {A A' : Isob k}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (bA : ExponentBoundAE A (1 / 4)) (bA' : ExponentBoundAE A' (1 / 4)) :
    ∃ C : Isob k, IsWeakTensorProduct₂ A A' C ∧ ∀ (φ : k →+* ℂ) (c : ℤ × ℂ), c.2.re = -1 / 2 → projectionDatum (pE A φ) (pE A' φ) c ≤ (pE C φ).count c := by
  have ex : ∀ a b : CF k, ∃ Q : Isob k, a.f.Unitary → b.f.Unitary → IsWeakTensorProduct₂ {a} {b} Q := fun a b => by
    by_cases ua : a.f.Unitary
    · by_cases ub : b.f.Unitary
      · obtain ⟨Q, -, hQ⟩ := TA k ak {a} {b} (AutomorphicTensorProduct.unit_one.2 ua) (AutomorphicTensorProduct.unit_one.2 ub)
        exact ⟨Q, fun _ _ => hQ⟩
      · exact ⟨0, fun _ x => (ub x).elim⟩
    · exact ⟨0, fun x => (ua x).elim⟩
  choose Q hQ using ex
  refine ⟨A.bind fun a => A'.bind (Q a), ?_, fun φ c hc => ?_⟩
  · have Hf : ∀ a ∈ A.toFinset, ∀ᶠ v in cofinite, ∀ b ∈ A'.toFinset, satI (Q a b) v = tens (satI {a} v) (satI {b} v) :=
      fun a ma => (Filter.eventually_all_finset _).2 fun b mb =>
        hQ a b (uA a (Multiset.mem_toFinset.1 ma)) (uA' b (Multiset.mem_toFinset.1 mb))
    filter_upwards [(Filter.eventually_all_finset _).2 Hf] with v e1
    have s1 : ∀ a : CF k, satI {a} v = sat (a.f.loc v) := fun a => by simp [satI]
    rw [show tens (satI A v) (satI A' v) = _ from CMBaseChange.tens_bind A A' _ _]
    simp only [isobaricSatake_bind]
    refine Multiset.bind_congr fun a ma => Multiset.bind_congr fun b mb => ?_
    rw [e1 a (Multiset.mem_toFinset.2 ma) b (Multiset.mem_toFinset.2 mb), s1, s1]
  · have l : projectionDatum (pE A φ) (pE A' φ) c = (A.map fun a => (A'.map fun b => projectionDatum (a.f.parameterAtEmbedding φ) (b.f.parameterAtEmbedding φ) c).sum).sum := by
      unfold pE
      rw [pairCount_bind_left]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => pairCount_bind_right _ _ _ _)
    have r : (pE (A.bind fun a => A'.bind (Q a)) φ).count c =
        (A.map fun a => (A'.map fun b => (pE (Q a b) φ).count c).sum).sum := by
      rw [embeddingParameter_bind, Multiset.count_bind]
      exact congrArg _ (Multiset.map_congr rfl fun a _ => by rw [embeddingParameter_bind, Multiset.count_bind])
    rw [l, r]
    refine Multiset.sum_map_le_sum_map _ _ fun a ma => Multiset.sum_map_le_sum_map _ _ fun b mb => ?_
    have ua := uA a ma
    have ub := uA' b mb
    have W := hQ a b ua ub
    have ba := bd_mem ma bA
    have bb := bd_mem mb bA'
    exact dom_emb DW bk ua ub W (fun w => ⟨TI k ak a (1 / 4) ua ba w, TI k ak b (1 / 4) ub bb w⟩)
      (fun σ mσ => H.sh k {a} {b} (Q a b) (1 / 4) (AutomorphicTensorProduct.unit_one.2 ua) (AutomorphicTensorProduct.unit_one.2 ub) W (by norm_num) ba σ mσ) φ c hc
end
section
variable {k L : Fld} [NumberField k] [NumberField L] [IsTotallyComplex k] [IsTotallyComplex L]
theorem ind_step (H : _root_.AdmissibleField.Prerequisites₂) (LF : Lifts) (ER : ExRes) (EX : Exact) (ak : SO.Adm k) (aL : SO.Adm L) (sol : GalOver k L)
    {ι : Type} [Fintype ι] (σ : ι → L ≃+* L) (mk : ∀ X A : Isob L, wS A = CharacterSystemRestriction L (IndS k L (wS X)) → A = ∑ i, BaseChangeAndInduction.cjI (σ i) X)
    {Y : Isob L} (uY : AutomorphicTensorProduct.Unit Y) {δ : ℝ} (bY : ExponentBoundAE Y δ) : ∃ (A : Isob k) (A₁ : Isob L), AutomorphicTensorProduct.Unit A ∧ ExponentBoundAE A δ ∧
      WBC sol.1 A A₁ ∧ A₁ = ∑ i, BaseChangeAndInduction.cjI (σ i) Y ∧ ∀ τ : L →+* ℂ, pE A₁ τ = pE A (τ.comp (incl sol.1)) := by
  obtain ⟨A, uA, eA⟩ := (exact_induction_and_baseChange_of_admissible sol.1 ak aL).1 _ uY
  have WA : IsWeakAutomorphicInduction sol.1 Y A := (H.xw k L sol.1 A Y).1 uY ⟨uA, eA⟩
  obtain ⟨A₁, w₁, -, u₁, -⟩ := (LF k L sol.1 ak aL).1 A
  have e1 := (ER k L sol.1 ak aL A A₁ w₁).1
  have r := ((EX.1 k L sol.1 ak aL A A₁ uA (u₁ uA)).2 w₁).2
  exact ⟨A, A₁, uA, satakeBound_induction sol.1 WA bY, w₁, mk Y A₁ (by rw [e1, eA]), embeddingParameter_restrict sol.1 r⟩
end
theorem infiniteDominanceAdmissible_holds (H : _root_.AdmissibleField.Prerequisites₂) (DW : ArchimedeanDominanceWithoutBound) (TI : ArchimedeanExponentBound) (LF : Lifts) (ER : ExRes) (EX : Exact) (TA : WeakTensorProductsExist₂) : In.ArchimedeanDominanceAdmissible := by
  intro K _ aK tcK π ρ B w c uπ uρ W bπ bρ hc
  have := tcK
  obtain ⟨k, L, nk, ck, nL, bk, sol, hKL, aL, ak, tcL⟩ := fields aK
  have := tcL
  have gal := sol
  obtain ⟨τ₀, hτ₀⟩ := emb_ext hKL w.1.embedding
  have u1 : AutomorphicTensorProduct.Unit ({π} : Isob K) := AutomorphicTensorProduct.unit_one.2 uπ
  have u2 : AutomorphicTensorProduct.Unit ({ρ} : Isob K) := AutomorphicTensorProduct.unit_one.2 uρ
  obtain ⟨X, wX, -, uX, -⟩ := (LF K L hKL aK aL).1 {π}
  obtain ⟨Z, wZ, -, uZ, -⟩ := (LF K L hKL aK aL).1 {ρ}
  have uX' := uX u1
  have uZ' := uZ u2
  have rX := ((EX.1 K L hKL aK aL {π} X u1 uX').2 wX).2
  have rZ := ((EX.1 K L hKL aK aL {ρ} Z u2 uZ').2 wZ).2
  obtain ⟨B', wB, pB⟩ := lift_mem H.I LF EX hKL aK aL B
  have WB : IsWeakTensorProduct₂ X Z B' := AutomorphicTensorProduct.wten_of_weak_base_change hKL W wX wZ wB
  obtain ⟨ι, _, o, σ, fix, σo, σi, mk⟩ := reps H gal
  have ex : ∀ s t : ι, ∃ B0 : Isob L, IsWeakTensorProduct₂ (BaseChangeAndInduction.cjI (σ s) X) (BaseChangeAndInduction.cjI (σ t) Z) B0 := fun s t => by
    obtain ⟨B0, -, hB⟩ := TA L aL _ _ (AutomorphicTensorProduct.unitary_galoisConj uX' _) (AutomorphicTensorProduct.unitary_galoisConj uZ' _)
    exact ⟨B0, hB⟩
  choose B0 hB0 using ex
  let Fs : Finset ℝ := Finset.univ.biUnion fun s => Finset.univ.biUnion fun t =>
    ((pE (B0 s t) τ₀).map fun b => (c.2 - b.2).im).toFinset
  have hF : ∀ s t, ∀ b ∈ pE (B0 s t) τ₀, (c.2 - b.2).im ∈ Fs := fun s t b mb =>
    Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
      Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ mb)⟩⟩
  obtain ⟨ψ, tt, uψ, tx, hψ, F1, F2⟩ := ex_psi ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (wOf τ₀) Fs
  have bY : ExponentBoundAE (twI ψ X) (1 / 4) := bd_tw H.I ψ uψ (satakeBound_baseChange hKL wX bπ)
  have bY' : ExponentBoundAE (twI ψ Z) (1 / 4) := bd_tw H.I ψ uψ (satakeBound_baseChange hKL wZ bρ)
  obtain ⟨A, A₁, uA, bA, wA, eA, pA⟩ := ind_step H LF ER EX ak aL sol σ mk (AutomorphicTensorProduct.Ar.unit_tw uψ uX') bY
  obtain ⟨A', A₁', uA', bA', wA', eA', pA'⟩ := ind_step H LF ER EX ak aL sol σ mk (AutomorphicTensorProduct.Ar.unit_tw uψ uZ') bY'
  obtain ⟨C, WC, dC⟩ := dom_sum H DW TI TA bk ak uA uA' bA bA'
  obtain ⟨D, wD, pD⟩ := lift_mem H.I LF EX sol.1 ak aL C
  have eD := decomp H.I sol.1 σ ψ B0 WC wA wA' wD eA eA' hB0
  have e00 : B0 o o = B' := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I L _ _ (by
    filter_upwards [hB0 o o, WB] with v a b
    rw [a, b, σo, AutomorphicTensorProduct.galoisConj_one, AutomorphicTensorProduct.galoisConj_one])
  have t0 : ∀ G : Isob L, pE (twI ψ G) τ₀ = pE G τ₀ := fun G => by
    rw [embeddingParameter_twist ψ G τ₀ (tt (wOf τ₀)) (hψ _), tx, map_shift_zero_mul_I]
  have lX : pE X τ₀ = π.f.parC w := by rw [embeddingParameter_restrict hKL rX τ₀, hτ₀, embeddingParameter_singleton, BaseChangeAndInduction.Ar.embeddingParam_embedding₂]
  have lZ : pE Z τ₀ = ρ.f.parC w := by rw [embeddingParameter_restrict hKL rZ τ₀, hτ₀, embeddingParameter_singleton, BaseChangeAndInduction.Ar.embeddingParam_embedding₂]
  have sub : ∀ (G : Isob L) (A₀ : Isob k) (A₂ : Isob L), A₂ = ∑ i, BaseChangeAndInduction.cjI (σ i) G →
      (∀ τ, pE A₂ τ = pE A₀ (τ.comp (incl sol.1))) → pE G τ₀ ≤ pE A₀ (τ₀.comp (incl sol.1)) := fun G A₀ A₂ e p => by
    rw [← p τ₀, e, embeddingParameter_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), σo, AutomorphicTensorProduct.galoisConj_one]
    exact Multiset.le_add_right _ _
  have step1 : projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤
      projectionDatum (pE A (τ₀.comp (incl sol.1))) (pE A' (τ₀.comp (incl sol.1))) c := by
    rw [← lX, ← lZ, ← t0 X, ← t0 Z]
    exact (pairCount_mono_left _ _ (sub _ _ _ eA pA)).trans (pairCount_mono_right _ _ (sub _ _ _ eA' pA'))
  have nn : ∀ i, σ i = 1 ∨ wOf (τ₀.comp (σ i).symm.toRingHom) ≠ wOf τ₀ := fun i => by
    by_cases e : σ i = 1
    · exact .inl e
    · exact .inr (wOf_ne sol.1 (σ i) (fix i) e τ₀)
  have ne : ∀ i, i ≠ o → σ i ≠ 1 := fun i hi e => hi (σi i e)
  have r2 : (pE D τ₀).count c = (pE B' τ₀).count c := by
    rw [eD, embeddingParameter_sum, Multiset.count_sum', Finset.sum_eq_single o (fun s _ hs => ?_) (by simp)]
    · rw [embeddingParameter_sum, Multiset.count_sum', Finset.sum_eq_single o (fun t _ ht => ?_) (by simp)]
      · rw [σo, embeddingParameter_twist_conj_character hψ, embeddingParameter_twist_conj_character hψ, comp_one, tx, map_shift_zero_mul_I, map_shift_zero_mul_I, e00]
      · exact count_piece hψ tx F1 F2 (hF o t) (nn o) (nn t) (.inr (ne t ht))
    · rw [embeddingParameter_sum, Multiset.count_sum']
      exact Finset.sum_eq_zero fun t _ => count_piece hψ tx F1 F2 (hF s t) (nn s) (nn t) (.inl (ne s hs))
  calc projectionDatum (π.f.parC w) (ρ.f.parC w) c ≤ _ := step1
    _ ≤ (pE C (τ₀.comp (incl sol.1))).count c := dC _ c hc
    _ = (pE D τ₀).count c := by rw [pD τ₀]
    _ = (pE B' τ₀).count c := r2
    _ = (coI B w).count c := by rw [pB τ₀, hτ₀, embeddingParameter_place_embedding]
end AdmissibleClasses.P.ExactLifts₂
end
