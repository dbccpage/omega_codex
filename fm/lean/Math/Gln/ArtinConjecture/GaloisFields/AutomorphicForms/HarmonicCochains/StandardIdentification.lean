import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.UnconjugatedIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.AdelicIdentification
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.PrincipalCongruenceLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGaloisProofs.CochainLevelInvariance
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section gen
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] {m : ℕ}
theorem loc_prod_eq (F F' : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ w x, F (ArithmeticGroupCohomology.localToAdelicGL w x) = F' (ArithmeticGroupCohomology.localToAdelicGL w x)) : F = F' := by
  refine MonoidHom.ext fun g => ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_inj fun w => ?_
  rw [← inv_mul_eq_one]
  refine ArtinGaloisProofs.ArithmeticGroupFiniteComplex.principalCongruenceSubgroupGL_inter w _ fun k => ?_
  let V : Subgroup (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) k).comap ((ArithmeticGroupCohomology.localComponentGL w).comp F) ⊓
    (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) k).comap ((ArithmeticGroupCohomology.localComponentGL w).comp F')
  have hc : Continuous (ArithmeticGroupCohomology.localComponentGL (E := E) (ι := Fin m) w) := AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w
  have hV : IsOpen (V : Set (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
    ((SymplecticTransfer.principalCongruenceSubgroupGL_open _).preimage (hc.comp hF)).inter ((SymplecticTransfer.principalCongruenceSubgroupGL_open _).preimage (hc.comp hF'))
  obtain ⟨J, hJ, hJV⟩ := ArtinGaloisProofs.ArithmeticGroupFiniteComplex.open_lev V hV
  have hfin : {v : Pl E | ArithmeticGroupCohomology.localComponentGL v g ∉ J v}.Finite := by
    refine (hJ.2.union (Filter.eventually_cofinite.1 (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g))).subset fun v hv => ?_
    by_cases hv' : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin m)
    · exact Or.inr fun h' => hv (hv' ▸ h')
    · exact Or.inl hv'
  obtain ⟨p, hp, hpe⟩ : ∃ p, p⁻¹ * g ∈ ArithmeticGroupCohomology.prodGL J ∧ F p = F' p := by
    have key : ∀ T : Finset (Pl E), ∃ p, F p = F' p ∧ ∀ v, ArithmeticGroupCohomology.localComponentGL v p = if v ∈ T then ArithmeticGroupCohomology.localComponentGL v g else 1 := by
      intro T
      induction T using Finset.induction with
      | empty => exact ⟨1, by rw [map_one, map_one], fun v => by simp⟩
      | @insert a T ha ih =>
        obtain ⟨p, hp, hpv⟩ := ih
        refine ⟨p * ArithmeticGroupCohomology.localToAdelicGL a (ArithmeticGroupCohomology.localComponentGL a g), by rw [map_mul, map_mul, hp, h], fun v => ?_⟩
        rw [map_mul, hpv]
        by_cases hva : v = a
        · subst hva; rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc, if_neg ha, if_pos (Finset.mem_insert_self _ _), one_mul]
        · rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne hva, mul_one]; simp [hva]
    obtain ⟨p, hp, hpv⟩ := key hfin.toFinset
    refine ⟨p, ArtinGaloisProofs.ArithmeticGroupFiniteComplex.mem_prodGL.2 fun v => ?_, hp⟩
    show ArithmeticGroupCohomology.localComponentGL v (p⁻¹ * g) ∈ J v
    rw [map_mul, map_inv, hpv]
    by_cases hv : v ∈ hfin.toFinset
    · rw [if_pos hv, inv_mul_cancel]; exact one_mem _
    · rw [if_neg hv, inv_one, one_mul]; simpa using hv
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ ArithmeticGroupCohomology.prodGL J, g = p * u := ⟨p⁻¹ * g, hp, by rw [mul_inv_cancel_left]⟩
  have := hJV hu
  rw [map_mul, map_mul, hpe, map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (inv_mem this.1) this.2
end gen

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
  (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N)

theorem fin_eq (hι : IsStandardIdentification j M ι) (gf : AutomorphicCohomology.GfN D.K M.n) :
    ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (ι (1, gf))) = UnitaryTraceFormula.e0 D.K (M.n + 1) gf := by
  let F : GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) →* GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) :=
    (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN _).toMonoidHom.comp ((adelicFinitePart D).comp (ι.toMonoidHom.comp
      ((MonoidHom.inr _ _).comp (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom)))
  have hf : Continuous (adelicFinitePart D) := Continuous.units_map _ (continuous_id.matrix_map continuous_snd)
  have hF : Continuous F := (ArtinGaloisProofs.StandardAdelicIdentification.continuous_cE_and_symm M.hN _).1.comp (hf.comp (hι.cont.1.comp
    (continuous_const.prodMk (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm.continuous)))
  have := loc_prod_eq F (MonoidHom.id _) hF continuous_id fun w x => by
    obtain ⟨t, rfl⟩ := (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN _).2 x
    refine ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_inj fun v => ?_
    show ArithmeticGroupCohomology.localComponentGL v (ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (ι (1, hwQ M w t)))) = ArithmeticGroupCohomology.localComponentGL v (ArithmeticGroupCohomology.localToAdelicGL w _)
    refine (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map M.hN (AutomorphicRepresentationsGL.ev v) (adelicFinitePart D (ι (1, hwQ M w t)))).symm.trans ?_
    by_cases hv : v = w
    · subst hv
      rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc]
      exact congrArg _ (Units.ext (hι.loc v t).2)
    · rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne hv]
      refine (congrArg (ArtinGalois.HarmonicCochainModel.cG M.hN _) (Units.ext ((hι.loc w t).1 v hv))).trans (map_one _)
  have e := congrArg (fun f : _ →* _ => f (UnitaryTraceFormula.e0 D.K (M.n + 1) gf)) this
  simpa [F, ArtinGaloisProofs.StandardAdelicIdentification.generalLinearMap_apply] using e

theorem ker (hι : IsStandardIdentification j M ι) (gf : AutomorphicCohomology.GfN D.K M.n) (i : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (1, gf))) = 1 := by
  by_cases hP : Phi D j (AutomorphicRepresentationsGL.coE i)
  · have := hι.inf1 gf (AutomorphicRepresentationsGL.coE i)
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hP] at this
    rw [this, map_one]
  · have := hι.inf1 gf (cj D (AutomorphicRepresentationsGL.coE i))
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos (ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j _ hP)] at this
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ rfl] at this
    have h1 := ArtinGaloisProofs.CoefficientsAtInfinityIso.gl_inj (RingHom.injective (starRingEnd ℂ)) (this.trans (map_one _).symm)
    rw [h1, map_one]

theorem inf_eq (hι : IsStandardIdentification j M ι) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (i : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = g i := by
  obtain ⟨sg, hsg⟩ := hι.inf
  obtain ⟨z, hz, hΓ⟩ := hι.lat
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.K →+* ℂ, ψ = if Phi D j (AutomorphicRepresentationsGL.coE i) then AutomorphicRepresentationsGL.coE i else cj D (AutomorphicRepresentationsGL.coE i) := ⟨_, rfl⟩
  have hψP : Phi D j ψ := by
    rw [hψ]; split_ifs with h
    · exact h
    · exact ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j _ h
  have hψi : plQ ψ = i := by
    apply Subtype.ext
    show InfinitePlace.mk ψ = i.1
    rw [hψ]; split_ifs
    · exact InfinitePlace.mk_embedding i.1
    · rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding, InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding i.1
  have hcc : ∀ x : GL (Fin (M.n + 1)) ℂ,
      Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) x) = x :=
    fun x => Units.ext (Matrix.ext fun a b => by simp)
  have hraw : ∀ x, twistedInfiniteCoordinate D j ψ x = ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ψ x := fun x => by
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hψP]
  have hconv : ∀ x, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) x) = if Phi D j (AutomorphicRepresentationsGL.coE i) then
      ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (twistedInfiniteCoordinate D j ψ x) else
      Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (twistedInfiniteCoordinate D j ψ x)) := fun x => by
    rw [hraw]
    by_cases h : Phi D j (AutomorphicRepresentationsGL.coE i)
    · rw [if_pos h] at hψ; subst hψ; rw [if_pos h]
    · rw [if_neg h] at hψ; rw [if_neg h, ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) ψ hψ.symm, ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map, hcc]
  have hdich : (∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = g i) ∨
      (∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) =
        Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i)) := by
    by_cases hP : Phi D j (AutomorphicRepresentationsGL.coE i) <;> cases hs : sg ψ
    · exact Or.inr fun g => by rw [hconv, if_pos hP, hsg g ψ hψP, hs, hψi]; rfl
    · exact Or.inl fun g => by rw [hconv, if_pos hP, hsg g ψ hψP, hs, hψi]; rfl
    · exact Or.inl fun g => by rw [hconv, if_neg hP, hsg g ψ hψP, hs, hψi]; exact hcc _
    · exact Or.inr fun g => by rw [hconv, if_neg hP, hsg g ψ hψP, hs, hψi]; rfl
  rcases hdich with hgood | hbad
  · exact hgood g
  exfalso
  have hker : ∀ gf, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (1, gf))) = 1 := fun gf => ker j M ι hι gf i
  have key : ∀ a : D.K, a ≠ 0 → starRingEnd ℂ (AutomorphicRepresentationsGL.coE i a) = AutomorphicRepresentationsGL.coE i a := by
    intro a ha
    obtain ⟨γ, hγ⟩ := (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN D.K).2 (Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1)) (Units.mk0 a ha))
    obtain ⟨⟨g, gf⟩, hX⟩ : ∃ X, X = ι.symm (rationalPointsToAdelic D γ) := ⟨_, rfl⟩
    have hιX : ι (g, 1) * ι (1, gf) = rationalPointsToAdelic D γ := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, hX, MulEquiv.apply_symm_apply]
    have hmem : (g, gf) ∈ M.u.Γ := (hΓ _).2 ⟨γ, 0, by rw [zpow_zero, ← Prod.one_eq_mk, mul_one]; exact hX⟩
    obtain ⟨γ', k, hk⟩ := (ArtinGaloisProofs.cohn.mem_Γ M.u _).1 hmem
    have hgf : UnitaryTraceFormula.e0 D.K (M.n + 1) gf = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K _ γ' := by
      rw [← ArtinGaloisProofs.cohn.e0_xA γ' k, ← hk]
    have hgf2 : UnitaryTraceFormula.e0 D.K (M.n + 1) gf = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K _ (ArtinGalois.HarmonicCochainModel.cG M.hN D.K γ) := by
      rw [← fin_eq j M ι hι, ArithmeticGroupCohomology.rationalToAdelicGL₅, ← ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map]
      refine congrArg _ ?_
      have := congrArg (adelicFinitePart D) hιX
      rw [map_mul, hι.fin1, one_mul] at this
      exact this
    have hγ' : γ' = ArtinGalois.HarmonicCochainModel.cG M.hN D.K γ :=
      ArtinGaloisProofs.CoefficientsAtInfinityIso.gl_inj (f := algebraMap D.K (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) (RingHom.injective _) (hgf.symm.trans hgf2)
    have hg : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i) =
        Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (ArtinGalois.HarmonicCochainModel.cG M.hN D.K γ) := by
      rw [← hbad g, ← ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map, ← ArtinGaloisProofs.CoefficientsAtInfinityIso.rawH_rationalPointsToAdelic, ← hιX, map_mul, map_mul, hker, mul_one]
    have hg' : g i = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ' * Matrix.GeneralLinearGroup.scalar _ (ArtinGaloisProofs.cohn.t2 k) := by
      rw [← ArtinGaloisProofs.cohn.adelicSplit_fst_rational_two_pow, ← hk]
    rw [hγ', hγ] at hg'
    rw [hγ] at hg
    have e1 := congrArg (fun x : GL (Fin (M.n + 1)) ℂ => x.val 0 0) hg
    have e2 := congrArg (fun x : GL (Fin (M.n + 1)) ℂ => x.val 0 0) hg'
    have ht : ((ArtinGaloisProofs.cohn.t2 k : ℂˣ) : ℂ) = (2 : ℂ) ^ k := by simp [ArtinGaloisProofs.cohn.t2]
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Units.val_mk0, ht] at e1 e2
    rw [e2, map_mul, map_zpow₀, Complex.conj_ofNat] at e1
    have ha' : AutomorphicRepresentationsGL.coE i a ≠ 0 := (map_ne_zero _).2 ha
    have hk2 : ((2 : ℝ) ^ k) = 1 := by
      have := congrArg norm e1
      simp [norm_ne_zero_iff.2 ha'] at this
      simpa using this
    have hk2' : ((2 : ℂ) ^ k) = 1 := by simpa using congrArg (fun r : ℝ => (r : ℂ)) hk2
    rw [hk2', mul_one] at e1
    exact e1
  refine IsTotallyComplex.complexEmbedding_not_isReal (AutomorphicRepresentationsGL.coE i) (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => ?_))
  by_cases ha : a = 0
  · subst ha; simp
  · exact key a ha

theorem toGA_eq_eH_symm (hι : IsStandardIdentification j M ι) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    ArtinGaloisProofs.StandardAdelicIdentification.toAdelicGroup M.hN (ι x) = (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x := by
  obtain ⟨g, gf⟩ := x
  refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun w => ?_)) ?_
  · exact absurd v.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v.1))
  · refine Eq.trans ?_ (ArtinGaloisProofs.StandardAdelicIdentification.eH_symm_archimedean_component M.n (g, gf) w).symm
    refine (ArtinGaloisProofs.StandardAdelicIdentification.cG_map M.hN (RamanujanSelberg.AdelicModelIsomorphism.co w) _).symm.trans ?_
    have e : ∀ y, Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co w) y = ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE w) y := fun y => by
      have hw : plQ (D := D) (AutomorphicRepresentationsGL.coE w) = w := Subtype.ext (InfinitePlace.mk_embedding w.1)
      have := ArtinGaloisProofs.StandardAdelicIdentification.twc_eq_ite_map_co (D := D) (AutomorphicRepresentationsGL.coE w) y
      rw [hw, if_pos rfl] at this
      exact this.symm
    have hm : ι (g, gf) = ι (g, 1) * ι (1, gf) := by rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    have h1 : ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE w) (ι (1, gf))) = 1 := ker j M ι hι gf w
    rw [e, hm]
    refine ((congrArg (ArtinGalois.HarmonicCochainModel.cG M.hN ℂ) (map_mul _ _ _)).trans (map_mul _ _ _)).trans ?_
    exact (congrArg₂ (· * ·) (inf_eq j M ι hι g w) h1).trans (mul_one _)
  · refine Eq.trans ?_ ((ArtinGaloisProofs.StandardAdelicIdentification.key_fin M (g, gf)).symm.trans ((ArtinGaloisProofs.StandardAdelicIdentification.cG_map M.hN _ _).trans
      (congrArg Prod.snd (ArtinGaloisProofs.StandardAdelicIdentification.toGA_iota_eq_eH_symm M (g, gf)))))
    refine (ArtinGaloisProofs.StandardAdelicIdentification.cG_map M.hN _ _).symm.trans ?_
    show ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (ι (g, gf))) = _
    have hm : ι (g, gf) = ι (g, 1) * ι (1, gf) := by rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [hm, map_mul, hι.fin1, one_mul]
    exact fin_eq j M ι hι gf

end ArtinGaloisProofs.CochainLevelInvariance
