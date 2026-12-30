import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.WeierstrassNormalFormTorsion
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.G

lemma charZero_geometricGenericField : CharZero (AlgClosureRatFunc Qb) := by
  have : CharZero (FractionRing Qb[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective Qb[X] (FractionRing Qb[X]))
  exact charZero_of_injective_algebraMap (algebraMap (FractionRing Qb[X]) (AlgClosureRatFunc Qb)).injective

lemma mem_of_fixed {K : Fld} {z : Qb} (h : ∀ g ∈ Gal K, g z = z) : z ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact fun g => h g.1 g.2

lemma th_act {l : ℕ} [Fact l.Prime] (hpm : EllipticTateModule.T.PointMapAdditive) {K : Type} [Field K] {V : WeierstrassCurve K}
    {α : (Fin 2 → ZMod l) →+ Pt V} {A : GG l → Tp V (fun _ : Fin 2 => l)}
    (hA : ∀ g i m, (A g).1 i m = α (g.val *ᵥ m)) (τ : K ≃+* K) (hf : Ok V τ)
    {c : TorsionCoordIndex (fun _ : Fin 2 => l) → K} (hc : ∀ μ, τ (c μ) = c μ) {y : K} (hy : τ y = y) {u : GG l}
    (hu : ∀ m, pm V V τ (α m) = α (u.val *ᵥ m)) :
    (sg u → τ (th y fun g => TorsionCoordCombination c (A g)) = th y fun g => TorsionCoordCombination c (A g)) ∧
    (¬ sg u → τ (th y fun g => TorsionCoordCombination c (A g)) = - th y fun g => TorsionCoordCombination c (A g)) := by
  have h1 : τ (th y fun g => TorsionCoordCombination c (A g)) = th y fun g => TorsionCoordCombination c (A (u * g)) := by
    have := map_th (τ : K →+* K) y fun g => TorsionCoordCombination c (A g)
    simp only [RingHom.coe_coe] at this
    rw [this, hy]
    congr 1
    funext g
    exact tw_e hpm hA hf hc hu g
  exact ⟨fun h => h1.trans (auxFunction_translate_eq y (fun g => TorsionCoordCombination c (A g)) h), fun h => h1.trans (th_notSign y (fun g => TorsionCoordCombination c (A g)) h)⟩

lemma exists_u (hpm : EllipticTateModule.T.PointMapAdditive) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] {V : WeierstrassCurve K} (hV : V.Δ ≠ 0) {α : (Fin 2 → ZMod l) →+ Pt V} (hα : IsTorsionBasis₂ V l α)
    {f : K → K} (hf : Ok V f) : ∃ u : GG l, ∀ m, pm V V f (α m) = α (u.val *ᵥ m) := by
  obtain ⟨φ, hi, hφ⟩ := exists_injective_addMonoidHom_of_ok hpm hf
  obtain ⟨u, hu, -⟩ := ((torsionBasisReduction_of.1 K V l Fact.out hV).2.2 _ hα).2.2 φ hi
  exact ⟨u, fun m => by rw [← hu, (hφ _).1]⟩

theorem monodromySquareDet_of_tateModule (sqh : PolynomialSquareValuesStatement) (hpm : EllipticTateModule.T.PointMapAdditive) (ti : MoretBaillyTheory.T.UnitOrderTorsionIntegral) (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction)
    (sep : MoretBaillyTheory.T.EquivariantSeparatingFunctions) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (tdet : EllipticTateModule.T.TateDeterminantCyclotomic) : MonodromySquareDet := by
  intro l W α h M hl hW hα hh hM
  have : Fact l.Prime := ⟨hl⟩
  have := charZero_geometricGenericField
  have hlp : ∀ _ : Fin 2, l.Prime := fun _ => hl
  obtain ⟨s₁, hs₁⟩ : ∃ s, (spc Qb W s).Δ ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hW (Polynomial.funext fun a => by rw [← discriminant_specialization, hn a, eval_zero])
  obtain ⟨p₁⟩ := (placeExtension_holds Qb).1 s₁
  have hΔ : (MoretBaillyTheory.gen Qb W).Δ ≠ 0 := (torsionBasisReduction_of.2 Qb Qb W s₁ p₁ hs₁).1
  obtain ⟨A, hA⟩ := exists_A torsionBasisReduction_of hΔ hα
  obtain ⟨c, hc⟩ := exists_c1 (l := l) sep torsionBasisReduction_of hs₁
  obtain ⟨r₁, R₁, hb₁, hr₁, hy₁, -⟩ := exists_R (l := fun _ : Fin 2 => l) W hpm torsionBasisReduction_of hlp p₁ hs₁
  have hAi : Function.Injective A := fun g g' e => by
    have : g.val = g'.val := mat_ext fun m => hα.1 (by rw [← hA g 0 m, ← hA g' 0 m, e])
    exact Units.ext this
  set e₁ : GG l → Qb := fun g => TorsionCoordCombination c (R₁ (A g)) with he₁
  have he₁i : Function.Injective e₁ := hc.comp (hb₁.1.comp hAi)
  set ι := algebraMap Qb[X] (AlgClosureRatFunc Qb) with hι
  set y : AlgClosureRatFunc Qb := ι (C (e₁ 1)) with hy
  set θ : AlgClosureRatFunc Qb := th y fun g => TorsionCoordCombination (up c) (A g) with hθ
  have hmem : ∀ (a : Qb) (p : PlaceOverPoint₂ a), θ ∈ p.O ∧ p.π θ = th (p.π y) fun g => p.π (TorsionCoordCombination (up c) (A g)) :=
    fun a p => pi_th p _ _ (p.pol _).1 fun g => yy_up_mem_valuationRing W ti hΔ c p _
  have hθ0 : θ ≠ 0 := by
    intro h0
    have h1 := (hmem s₁ p₁).2
    have h2 : p₁.π y = e₁ 1 := by
      rw [hy, (p₁.pol _).2, eval_C]
    have h3 : (fun g => p₁.π (TorsionCoordCombination (up c) (A g))) = e₁ := funext fun g => hy₁ c _
    rw [h2, h3, h0, (p₁.rd.ker 0 (by simp)).2 (by simp)] at h1
    exact th_ne e₁ he₁i h1.symm
  have hGeo : ∀ h', Geo h' → h' (θ ^ 2) = θ ^ 2 := fun h' hh' => by
    obtain ⟨u, hu⟩ := exists_u hpm torsionBasisReduction_of hΔ hα (ok_gen_of_geo W hh')
    have := th_act hpm hA h' (ok_gen_of_geo W hh') (c := up c) (fun μ => hh' (C (c μ))) (y := y) (hh' (C (e₁ 1))) hu
    by_cases hs : sg u
    · rw [map_pow, hθ, this.1 hs]
    · rw [map_pow, hθ, this.2 hs, neg_sq]
  obtain ⟨-, hint, hinv, -⟩ := placeExtension_holds Qb
  obtain ⟨G₀, hG₀⟩ := hinv (θ ^ 2) (hint _ fun a p => p.O.pow_mem (hmem a p).1 2) hGeo
  let T : Finset Qb := W.a₁.coeffs ∪ W.a₂.coeffs ∪ W.a₃.coeffs ∪ W.a₄.coeffs ∪ W.a₆.coeffs ∪
    Finset.univ.image c ∪ {e₁ 1} ∪ Polynomial.nthRootsFinset l (1 : Qb)
  let k : Fld := IntermediateField.adjoin ℚ (T : Set Qb)
  have hk : FiniteDimensional ℚ k :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hTk : ∀ x ∈ T, x ∈ k := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have hsq : ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → {s | s ∈ K ∧ ¬ ∃ z ∈ K, G₀.eval s = z ^ 2}.Finite := by
    intro K hK hfd
    refine (Polynomial.finite_setOfPred_isRoot hW).subset ?_
    rintro s ⟨hsK, hns⟩
    by_contra hne
    have hsΔ : (spc Qb W s).Δ ≠ 0 := by
      rw [discriminant_specialization]
      exact hne
    apply hns
    obtain ⟨p⟩ := (placeExtension_holds Qb).1 s
    have hθp := (hmem s p).1
    obtain ⟨r, R, -, hr, -, hcomm⟩ := exists_R (l := fun _ : Fin 2 => l) W hpm torsionBasisReduction_of hlp p hsΔ
    have hWg : ∀ g ∈ Gal K, W.map (mapRingHom (g.toRingEquiv : Qb →+* Qb)) = W := fun g hg => by
      have hf : ∀ x ∈ T, (g.toRingEquiv : Qb →+* Qb) x = x := fun x hx => mem_Gal.1 hg x (hK (hTk x hx))
      exact WeierstrassCurve.ext (map_fix _ _ fun z hz => hf z (by simp [T, hz]))
        (map_fix _ _ fun z hz => hf z (by simp [T, hz])) (map_fix _ _ fun z hz => hf z (by simp [T, hz]))
        (map_fix _ _ fun z hz => hf z (by simp [T, hz])) (map_fix _ _ fun z hz => hf z (by simp [T, hz]))
    have hU : ∀ g ∈ Gal K, spc Qb W s = (spc Qb W s).map (g.toRingEquiv : Qb →+* Qb) := fun g hg => by
      obtain ⟨t, ht, he⟩ := Ok_spc_of_map_eq W (g.toRingEquiv : Qb →+* Qb) (mem_Gal.1 hg s hsK) (hWg g hg)
      rwa [DFunLike.coe_injective ht] at he
    have hOv : IsEllipticCurveOver K (spc Qb W s) :=
      ⟨hfd, mem_of_fixed fun g hg => (congrArg WeierstrassCurve.a₁ (hU g hg)).symm,
        mem_of_fixed fun g hg => (congrArg WeierstrassCurve.a₂ (hU g hg)).symm,
        mem_of_fixed fun g hg => (congrArg WeierstrassCurve.a₃ (hU g hg)).symm,
        mem_of_fixed fun g hg => (congrArg WeierstrassCurve.a₄ (hU g hg)).symm,
        mem_of_fixed fun g hg => (congrArg WeierstrassCurve.a₆ (hU g hg)).symm, hsΔ⟩
    refine ⟨p.π θ, mem_of_fixed fun σ hσ => ?_, ?_⟩
    · have hfixT : ∀ x ∈ T, σ x = x := fun x hx => mem_Gal.1 hσ x (hK (hTk x hx))
      have hσs : (σ.toRingEquiv : Qb →+* Qb) s = s := mem_Gal.1 hσ s hsK
      obtain ⟨g₀, g1, -, g3⟩ := dec Qb s p σ.toRingEquiv (Polynomial.mapEquiv σ.toRingEquiv) (fun q => by
        have := hom_eval₂ q (RingHom.id Qb) (σ.toRingEquiv : Qb →+* Qb) s
        rw [RingHom.comp_id, hσs, eval₂_id, ← eval_map] at this
        exact this.symm)
      have g1' : ∀ q, g₀ (ι q) = ι (q.map (σ.toRingEquiv : Qb →+* Qb)) := g1
      have hok := Ok_gen_of_map_eq W _ g₀ g1' (hWg σ hσ)
      have hyp456 := Ok_spc_of_map_eq W _ hσs (hWg σ hσ)
      obtain ⟨u, hu⟩ := exists_u hpm torsionBasisReduction_of hΔ hα hok
      have hE : Eqv (spc Qb W s) ((R (A 1)).1 0) 1 σ u.val := fun m => by
        rw [one_mulVec, one_mulVec, hr, hr, hA, hA, Units.val_one, one_mulVec, one_mulVec, ← hu]
        exact hcomm g₀ _ hok hyp456 g3 l _ hl.ne_zero (tors α m)
      have hdet := det_one existenceProperty tdet torsionBasisReduction_of hOv ((R (A 1)).2 0) hσ hE fun z hz =>
        hfixT z (by simp [T, Polynomial.mem_nthRootsFinset hl.pos, hz])
      have hfx := (th_act hpm hA g₀ hok (c := up c) (fun μ => by
          rw [up, g1', map_C]
          exact congrArg (fun z => ι (C z)) (hfixT _ (by simp [T])))
        (y := y) (by
          rw [hy, g1', map_C]
          exact congrArg (fun z => ι (C z)) (hfixT _ (by simp [T]))) hu).1 (by
        change IsSquare u.val.det
        rw [hdet]
        exact IsSquare.one)
      exact (g3 θ hθp).symm.trans (congrArg p.π hfx)
    · rw [← (p.pol G₀).2, ← hι, hG₀, sq, sq]
      exact p.rd.mul _ _ (vle p hθp) (vle p hθp)
  obtain ⟨G₁, rfl⟩ := sqh G₀ k hk hsq
  have h2 : θ ^ 2 = ι G₁ ^ 2 := by rw [← hG₀, map_mul, sq]
  have hfix : h θ = θ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e <;> rw [e]
    · exact hh G₁
    · rw [map_neg]
      exact congrArg Neg.neg (hh G₁)
  obtain ⟨u, hu⟩ := exists_u hpm torsionBasisReduction_of hΔ hα (ok_gen_of_geo W hh)
  have hMu : M = u.val := mat_ext fun m => hα.1 (by
    have := hM m
    rw [one_mulVec, one_mulVec] at this
    rw [this, hu])
  rw [hMu]
  by_contra hns
  have h3 := (th_act hpm hA h (ok_gen_of_geo W hh) (c := up c) (fun μ => hh (C (c μ))) (y := y) (hh (C (e₁ 1))) hu).2 hns
  have h4 : θ = -θ := hfix.symm.trans h3
  have h5 : (2 : AlgClosureRatFunc Qb) * θ = 0 := by linear_combination h4
  exact hθ0 ((mul_eq_zero.1 h5).resolve_left two_ne_zero)
end TotallyRealModularity.P.G

namespace TotallyRealModularity.P

theorem sq : PolynomialSquareValuesStatement := G.sq'
theorem monodromySquareDet_of_square (s : PolynomialSquareValuesStatement) : MonodromySquareDet :=
  G.monodromySquareDet_of_tateModule s EllipticTateModule.pointMap_additivity_holds MoretBaillyTheory.ti MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds) MoretBaillyTheory.torsionBasisReduction_holds MoretBaillyTheory.sep MoretBaillyTheory.tateModuleExistence_holds MoretBaillyTheory.elTdet
end TotallyRealModularity.P
