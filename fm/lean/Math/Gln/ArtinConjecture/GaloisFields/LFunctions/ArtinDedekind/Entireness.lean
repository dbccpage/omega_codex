import Gln.ArtinConjecture.GaloisFields.LFunctions.ArtinDedekind.NormPowerRigidity
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinRepLocalWeilGroups
open DworkFamily.St (Qb Fld AbsGaloisRat)
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
variable {k : Fld} [NumberField k] {N : ℕ}

theorem artinRep_of_continuous {ρ : Gal(Qb/k) →* GL (Fin N) ℂ} (hc : Continuous ρ) : ArtinRep k (rq ρ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, rq_val_eq_dualI ρ ⟨a, ha⟩, rq_val_eq_dualI ρ ⟨b, hb⟩, ← map_mul]
    exact rq_val_eq_dualI ρ (⟨a, ha⟩ * ⟨b, hb⟩ : CharactersWithLocalConditions.Gal k)
  · rw [continuousOn_iff_continuous_restrict]
    have : (fun g : CharactersWithLocalConditions.Gal k => (rq ρ g).val) = fun g : CharactersWithLocalConditions.Gal k => ArtinSatoTate.dualI ρ g :=
      funext fun g => rq_val_eq_dualI ρ g
    show Continuous fun g : CharactersWithLocalConditions.Gal k => (rq ρ g).val
    rw [this]
    exact ArtinSatoTate.DualRepresentation₂.cont_dual ArtinSatoTate.openKer ρ hc

theorem artinIrr_of_isIrreducible {ρ : Gal(Qb/k) →* GL (Fin N) ℂ} (hI : (ArtinSatoTate.rep ρ).IsIrreducible) : ArtinIrr k (rq ρ) := by
  obtain ⟨h0, h⟩ := ArtinSatoTate.DualRepresentation₂.irr_dual ρ hI
  exact ⟨h0, fun W hW => h W fun g y hy => rq_val_eq_dualI ρ g ▸ hW g g.2 y hy⟩

theorem artin_one (hk : ∀ d, StrongArtinUpToDimension k d) {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) :
    ∃ (f : RamanujanSelberg.Form k) (A : Fam k), Sph f.φ ∧ OfArtin k (fun _ => (1 : GL (Fin 1) ℂ)) A ∧ OfForm r f A := by
  have h1 : ArtinRep k (fun _ => (1 : GL (Fin 1) ℂ)) := ⟨fun _ _ _ _ => (one_mul _).symm, continuousOn_const⟩
  have h2 : ArtinIrr k (fun _ => (1 : GL (Fin 1) ℂ)) := by
    refine ⟨one_pos, fun W _ => or_iff_not_imp_left.2 fun hW => ?_⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    refine (Submodule.eq_top_iff').2 fun y => ?_
    have x0 : x 0 ≠ 0 := fun e => hx0 (funext fun i => by rw [Subsingleton.elim i 0]; exact e)
    have : y = (y 0 / x 0) • x := funext fun i => by
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ x0]
    exact this ▸ W.smul_mem _ hx
  obtain ⟨f, hf, hfA⟩ := hk 1 1 _ le_rfl h1 h2
  obtain ⟨A, hA, hfo⟩ := hfA a ε r hL
  exact ⟨f, A, hf, hA, hfo⟩

theorem monodromy_tensor_eq_zero {x : LocalCorrespondence.LF} {n m l : ℕ} {V : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x m} {U : LocalCorrespondence.WD x l} (h : V.IsTensorProductWD V' U)
    (hV : V.N = 0) (hV' : V'.N = 0) : U.N = 0 := by
  obtain ⟨-, t, ht, hN⟩ := h
  refine Matrix.toLin'.injective (LinearMap.ext_on ht ?_)
  rintro c ⟨a, b, rfl⟩
  simp [Matrix.toLin'_apply, (hN a b).1, hV, hV']

theorem mem_range {L : Type} [Field L] [CharZero L] (i : Qb →+* L) (w : L ≃+* L) (z : Qb) : ∃ y, i y = w (i z) := by
  have hx : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have h : Polynomial.aeval ((w.toRingHom.comp i).toRatAlgHom z) (minpoly ℚ z) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hr := ((IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ Qb))).image_rootSet i.toRatAlgHom)
  obtain ⟨y, -, hy⟩ : w (i z) ∈ i.toRatAlgHom '' (minpoly ℚ z).rootSet Qb := by
    rw [hr, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx)]
    exact h
  exact ⟨y, hy⟩

theorem conj_ex (w : InfinitePlace k) (hw : w.IsReal) : ∃ (c : AbsGaloisRat) (j : Qb →+* ℂ), c ∈ DworkFamily.St.Gal k ∧
    (∀ z, j (c z) = star (j z)) ∧ w = InfinitePlace.mk (j.comp (algebraMap k Qb)) := by
  letI : Algebra k ℂ := w.embedding.toAlgebra
  let j : Qb →ₐ[k] ℂ := IsAlgClosed.lift
  have hinj : Function.Injective j.toRingHom := j.toRingHom.injective
  choose f hf using mem_range j.toRingHom (starRingAut : ℂ ≃+* ℂ)
  let φ : Qb →+* Qb :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hf, hf, hf, map_add, map_add]) }
  have hb : Function.Bijective φ.toRatAlgHom := Algebra.IsAlgebraic.algHom_bijective _
  refine ⟨AlgEquiv.ofBijective φ.toRatAlgHom hb, j.toRingHom, ?_, hf, ?_⟩
  · rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    refine hinj ((hf a).trans ?_)
    rw [show j.toRingHom a = w.embedding ⟨a, ha⟩ from j.commutes ⟨a, ha⟩]
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)) ⟨a, ha⟩
  · rw [show j.toRingHom.comp (algebraMap k Qb) = w.embedding from RingHom.ext j.commutes, InfinitePlace.mk_embedding]

theorem zero_re {n : ℕ} {σ : AbsGaloisRat → GL (Fin n) ℂ} {A : Fam k} (hA : OfArtin k σ A) (w : InfinitePlace k) (hw : w.IsReal) :
    ∀ c ∈ A.re w hw, c.2 = 0 := by
  obtain ⟨c, j, h1, h2, h3⟩ := conj_ex w hw
  rw [hA.2.2.1 w hw c j h1 h2 h3]
  intro x hx
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
  rfl

theorem zero_co {n : ℕ} {σ : AbsGaloisRat → GL (Fin n) ℂ} {A : Fam k} (hA : OfArtin k σ A) (w : InfinitePlace k) (hw : w.IsComplex) :
    ∀ c ∈ A.co w hw, c.2 = 0 := by
  rw [hA.2.2.2 w hw]
  intro x hx
  rw [Multiset.eq_of_mem_replicate hx]

theorem sumDatum_single_eq_formDatum {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F) : isobaricSumDatum (ArtinGalois.Par.single g) = cuspFormDatum g := by
  funext v m
  simp [isobaricSumDatum, ArtinGalois.Par.single]

theorem hasDat (hM : Main) {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hEx : OpsEx) {f : RamanujanSelberg.Form k} {φ : Fam k}
    (hf : Sph f.φ) (h : OfForm r f φ) : HasDat φ (cuspFormDatum f) := by
  have h1 := ((hM.comp a ε r hL k (ArtinGalois.Par.single f) fun _ => hf).2 φ (((hEx a ε r hL k k).2.2.2.2.2 f φ).2 h)).2.1
  rwa [sumDatum_single_eq_formDatum] at h1

theorem core (hE : ArtinGalois.DeligneLocalConstants.Loc) (hM : Main) (hEx : OpsEx) (hA : ArtinGalois.EL.WDa) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hk : ∀ d, StrongArtinUpToDimension k d)
    (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) (hI : (ArtinSatoTate.rep ρ).IsIrreducible) (h1 : ρ ≠ 1) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨f, hf, hfA⟩ := hk N N (rq ρ) le_rfl (artinRep_of_continuous hc) (artinIrr_of_isIrreducible hI)
  obtain ⟨A, hA1, hfo⟩ := hfA a ε r hL
  obtain ⟨g, B, hg, hB1, hgo⟩ := artin_one hk hL
  obtain ⟨⟨η, hη⟩, -⟩ := (hEx a ε r hL k k).1 A B
  have hdA := hasDat hM hL hEx hf hfo
  have hdB := hasDat hM hL hEx hg hgo
  have hn1 : A.n = N := hA1.1
  have htr : ∀ (v : RamanujanSelberg.Pl k) (i : Qb →+* (LocalCorrespondence.lf v).Kb), RegularReciprocity.St.Over v i → ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g →
      (A.fin v).tr w = (rq ρ g).val.trace ∧ (B.fin v).tr w = 1 := fun v i hi w g hg => by
    refine ⟨(hA1.2.1 v i hi).2 w g hg, ?_⟩
    rw [(hB1.2.1 v i hi).2 w g hg]
    simp
  obtain ⟨-, hnice⟩ := hM.rs a ε r hL k f g A B η hfo hgo hη
  have hN := hnice ?_ ?_ ?_
  · obtain ⟨D, hD⟩ := (hE.2.2 k).1
    have hΦ : ∀ v : RamanujanSelberg.Pl k, ∃ Φ : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg Φ = -1 := fun v => by
      obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (LocalCorrespondence.lf v)
      exact ⟨_, WeilDeligneDictionary.WeilDeligneLFactor.deg_modelFrobenius M⟩
    choose Φ hΦ using hΦ
    obtain ⟨φ', hφ'⟩ := ((hEx a ε r hL k k).1 η η).2.1
    obtain ⟨Λ, Λ', hd, -, -, -, hLS, -, -⟩ := hN D Φ φ' hD hΦ hφ'
    have hfin := finRange hc
    have : IsGalois k Qb := inferInstance
    have hΨ : ∀ v : RamanujanSelberg.Pl k, ∀ Ψ : ArtinSatoTate.FrobAt Qb v, ∀ s : ℂ,
        (η.fin v).WeilDeligneLFactorInv (Φ v) s = Ψ.euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := fun v Ψ s => by
      have hT := hη.1 v
      refine inverse_lFactor_eq_euler_factor hA ρ hc v (η.fin v) ?_ (fun i hi w g hg => ?_) Ψ (Φ v) (hΦ v) s
      · obtain ⟨i, θ, hi, -⟩ := model v (WeilDeligneTheory.ptV k v).P (WeilDeligneTheory.ptV k v).max (WeilDeligneTheory.ptV k v).ov
        exact monodromy_tensor_eq_zero hT (hA1.2.1 v i hi).1 (hB1.2.1 v i hi).1
      · rw [hR.2.2.2.1 _ _ _ _ _ _ _ hT, Pi.mul_apply, (htr v i hi w g hg).1, (htr v i hi w g hg).2, mul_one]
    have hex : ∀ v : RamanujanSelberg.Pl k, ∃ Ψ : ArtinSatoTate.FrobAt Qb v, True := fun v => by
      obtain ⟨Ψ, -⟩ := ArtinSatoTate.frobeniusContragredientCompat₂ k N ρ hfin v (contragredientWeilDeligne ρ hc _) rfl fun w g hg => by
        simp only [contragredientWeilDeligne, MonoidHom.comp_apply]
        exact congrArg _ (Subtype.ext hg.symm)
      exact ⟨Ψ, trivial⟩
    choose Ψ _ using hex
    choose R hRt using fun v => ArtinSatoTate.roots k Qb N ρ hfin v (Ψ v)
    obtain ⟨x₀, hx⟩ := hLS
    have hdiff : Differentiable ℂ fun s => Λ s * invLFactorInfinite η s := hd.mul (ArtinGaloisProofs.FunctionalEquationGammaDivision.diff_invLFactorInfinite η)
    refine ⟨fun s => Λ s * invLFactorInfinite η s, hdiff, fun Ψ' s hs => ?_⟩
    have hp : ∀ s : ℂ, x₀ < s.re → HasProd
        (fun v : RamanujanSelberg.Pl k => ((R v).map fun z => 1 - z * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod⁻¹) (Λ s * invLFactorInfinite η s) := by
      intro s hs
      have e := (hx s hs).1
      rw [← (Equiv.subtypeUnivEquiv (p := fun v : RamanujanSelberg.Pl k => v ∉ (∅ : Finset (RamanujanSelberg.Pl k))) fun v => Finset.notMem_empty v).hasProd_iff]
      convert e using 1
      funext v
      simp only [Function.comp_apply, Equiv.subtypeUnivEquiv_apply]
      rw [hΨ v.1 (Ψ v.1), (hRt v.1).2.2]
    have := ArtinSatoTate.hol k N R _ x₀ (fun v => ⟨(hRt v).1, fun z hz => ((hRt v).2.1 z hz).le⟩) hdiff hp s hs
    simpa only [← (hRt _).2.2, ArtinSatoTate.FrobAt.euler_eq, ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds k Qb _ _ _ (Ψ _) (Ψ' _)] using this
  · intro t hAE
    refine h1 (rigid ρ hc t ?_)
    filter_upwards [hdA, hdB, hAE] with v e1 e2 e3 i w g m hi hg hw hm
    have e1' := e1 w m hw hm
    have e2' := e2 w m hw hm
    rw [(htr v i hi w g hg).1] at e1'
    rw [(htr v i hi w g hg).2] at e2'
    have e := e3 m hm
    rw [← e1', ← e2'] at e
    exact e.symm
  · intro w hw c hc'
    rw [hη.2.1 w hw] at hc'
    obtain ⟨x, hx, hc'⟩ := Multiset.mem_bind.1 hc'
    obtain ⟨y, hy, hc'⟩ := Multiset.mem_bind.1 hc'
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hc'
    simp [zero_re hA1 w hw x hx, zero_re hB1 w hw y hy]
  · intro w hw c hc'
    rw [hη.2.2 w hw] at hc'
    obtain ⟨x, hx, hc'⟩ := Multiset.mem_bind.1 hc'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hc'
    simp [zero_co hA1 w hw x hx, zero_co hB1 w hw y hy]

end ArtinGaloisProofs.ArtinRepLocalWeilGroups
