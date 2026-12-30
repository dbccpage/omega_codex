import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.StandardCharacterTrace
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.TrivialFamily
import Gln.ArtinConjecture.GaloisFields.Adeles.StandardCharacter.TraceCompatibility
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Induction.RootNumbers
namespace ArtinSoluble.X.D10.InducedFactors
open ArtinGalois.Par

open LocalCorrespondence (lf WD)

theorem LanglandsConstant.hom_aux {F K A B C : Type} [Field F] [Field K] [NontriviallyNormedField A] [CompleteSpace A] [NormedField B] [Field C] [Algebra F K] [Normal F K]
    [Algebra F A] [Algebra K B] [Algebra A B] [Module.Finite A B] [Algebra A C] (c : Continuous (algebraMap A B))
    (o : ∀ a, algebraMap A B (algebraMap F A a) = algebraMap K B (algebraMap F K a)) (d : DenseRange (algebraMap K B)) (j : B →ₐ[A] C) :
    ∃ f : Gal(C/A) →* Gal(K/F), ∀ g, f g = 1 ↔ ∀ b, g (j b) = j b := by
  let _ := ((algebraMap A C).comp (algebraMap F A)).toAlgebra
  let _ := (j.toRingHom.comp (algebraMap K B)).toAlgebra
  have : IsScalarTower F A C := .of_algebraMap_eq' rfl
  have : IsScalarTower F K C := .of_algebraMap_eq fun a => (j.commutes _).symm.trans (congrArg j (o a))
  have := continuousSMul_of_algebraMap A B c
  refine ⟨(AlgEquiv.restrictNormalHom K).comp (MulSemiringAction.toAlgAut Gal(C/A) F C), fun g => ?_⟩
  have k := (g.restrictScalars F).restrictNormal_commutes K
  exact ⟨fun h b => d.induction_on b (LinearMap.eqLocus (g.toAlgHom.comp j).toLinearMap j.toLinearMap).closed_of_finiteDimensional fun a =>
    (k a).symm.trans (congrArg (algebraMap K C) (AlgEquiv.congr_fun h a)), fun h => AlgEquiv.ext fun a => (algebraMap K C).injective ((k a).trans (h _))⟩

open scoped Valued in
theorem LanglandsConstant.exists_hom {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}
    {e : LocalCorrespondence.Ext (lf v) (lf w)} (o : e.Over) : ∃ f : (lf v).W →* Gal(K/F), ∀ g, f g = 1 ↔ ∃ g', e.Im g' g := by
  let _ := e.f.toAlgebra
  let j : (lf w).K →ₐ[(lf v).K] (lf v).Kb := ⟨e.b.symm.toRingHom.comp (algebraMap _ _), fun a => e.b.symm_apply_eq.2 (e.comm a).symm⟩
  have : Module.Finite (lf v).K (lf w).K := ArtinGaloisProofs.InducedConductorBound.f_fin e
  obtain ⟨f, h⟩ := LanglandsConstant.hom_aux (F := F) (K := K) e.cont o (w.denseRange_algebraMap K) j
  refine ⟨f.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _)), fun g => (h g.1.1).trans ⟨fun h => ?_, fun ⟨g', h⟩ b => e.b.eq_symm_apply.2 ?_⟩⟩
  · obtain ⟨M, M', l, hb, -, -, im⟩ := LocalCorrespondence.exAll' _ _ e
    refine ⟨M'.θ.symm ⟨M.θ g, (WeilDeligneTheory.weil.sub _ _ l).1.ge ⟨(M.θ g).2, fun z => M.ι.injective ((M.eq g z).trans ?_)⟩⟩, (im _ _).2 (by simp)⟩
    rw [e.b.eq_symm_apply.2 ((hb z).trans (M'.alg z))]; exact h _
  · exact (h _).trans ((congrArg _ (e.b.apply_symm_apply _)).trans (g'.1.1.commutes b))

theorem LanglandsConstant.exists_local {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y} (e : LocalCorrespondence.Ext x y) (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms y) (h : ∀ b, D'.ψ b = D.ψ (e.tr b)) :
    ∃ u : ℂ, u ^ 4 = 1 ∧ (∀ H : Subgroup x.W, H.Normal → Odd H.index → (∀ g, g ∈ H ↔ ∃ g', e.Im g' g) → u = 1) ∧
      ∀ m n (V : WD y m) (U : WD x n), WD.IsInd (fun _ : Unit => e) (fun _ => V) U → ∀ s,
        ε x D.ψ (U.tr * LocalCorrespondence.LF.nrm s) = u ^ m * ε y D'.ψ (V.tr * LocalCorrespondence.LF.nrm s) := by
  obtain ⟨M, M', l, hb, -, tr, im⟩ := LocalCorrespondence.exAll' _ _ e
  have K := LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic
  have g := K.good x M D.ψ D.cont D.ne
  refine ⟨_, LanglandsConstant.lam_pow g l, fun H N odd k => ?_, fun m n V U i s => ?_⟩
  · have : M'.pt.W.subgroupOf M.pt.W = H.comap M.θ.symm.toMonoidHom := Subgroup.ext fun w => by
      simp only [Subgroup.mem_comap, k, im, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, Subgroup.mem_subgroupOf]
      exact ⟨fun m => ⟨M'.θ.symm ⟨_, m⟩, by simp⟩, fun ⟨g, e⟩ => e ▸ (M'.θ g).2⟩
    exact LanglandsConstant.lam_odd g l (this ▸ N.comap _) (by rwa [Subgroup.relIndex, this, Subgroup.index_comap_of_surjective _ M.θ.symm.surjective])
  have k x M D n V := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).2.1 D n (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V s)
  simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, K.chn] at k
  rw [k x M, k y M', (LocalCorrespondence.Fin1.chi LocalCorrespondence.dic x y e M M' l hb m V).2 n U i]
  exact LanglandsConstant.eps_ind g l (fun b => (h _).trans (congrArg D.ψ (tr b))) (K.isCh y M' m V) s

theorem LanglandsConstant.eps_prod {a ε} (hε : LocalCorrespondence.IsEps a ε) {x k m n} {y : Fin k → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)} {V : ∀ i, WD (y i) m} {W : WD x n} (I : WD.IsInd e V W)
    (D : LocalCorrespondence.Ms x) (D' : ∀ i, LocalCorrespondence.Ms (y i)) (Φ : x.W) (Ψ : ∀ i, (y i).W) (u : Fin k → ℂ) (s) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hΨ : ∀ i, LocalCorrespondence.LF.deg (Ψ i) = -1)
    (ind : ∀ i n (U : WD x n), WD.IsInd (fun _ : Unit => e i) (fun _ => V i) U →
      ε x D.ψ (U.tr * LocalCorrespondence.LF.nrm s) = u i ^ m * ε (y i) (D' i).ψ ((V i).tr * LocalCorrespondence.LF.nrm s)) :
    W.eps ε Φ D.ψ s = (∏ i, u i) ^ m * ∏ i, (V i).eps ε (Ψ i) (D' i).ψ s := by
  have llc := ArtinGaloisProofs.InductionFunctionalEquation.llc
  choose U hU using fun i => ArtinGaloisProofs.InducedConductorBound.ind_ex (e i) (V i)
  have q i : ∃ f, 1 ≤ f ∧ (y i).q = x.q ^ f := by
    obtain ⟨M, M', l, -⟩ := LocalCorrespondence.exAll' _ _ (e i)
    rw [← M.q, ← M'.q]; exact (WeilDeligneTheory.weil.sub _ _ l).2.imp fun _ h => ⟨h.1, h.2.1⟩
  choose f pos q using q
  have sum := ArtinGaloisProofs.InducedConductorBound.eps_sum hε D k _ (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (U i) s) _ (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ W s)
  simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, fun i => ind i _ _ (hU i)] at sum
  simp only [WD.eps]
  rw [sum (by rw [ArtinGaloisProofs.InducedConductorBound.ind_tr e _ _ I U hU, Finset.sum_mul]),
    ArtinGaloisProofs.InductionFunctionalEquation.ratio_ind (ArtinGalois.EL.weilRepThirdReduction_holds llc (ArtinGalois.EL.weilRepFirstReduction_holds llc)) e _ _ I f pos q hΦ hΨ s,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc]

set_option maxHeartbeats 800000 in
theorem exists_lambda (ex : ArtinGalois.ZZ.Extra) {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {D D' Φ Φ'} (hD : StdPsi (F := F) D) (hD' : StdPsi (F := K) D') (hΦ : IsGeometricFrobeniusFamily (F := F) Φ) (hΦ' : IsGeometricFrobeniusFamily (F := K) Φ') (v : RamanujanSelberg.Pl F) :
    ∃ u : ℂ, u ^ 4 = 1 ∧ (IsGalois F K → Odd (Module.finrank F K) → u = 1) ∧ ∀ (φ' : Fam K) (φ : Fam F), Ind φ' φ →
      ∀ t : Finset (RamanujanSelberg.Pl K), (∀ w, w ∈ t ↔ w.under (NumberField.RingOfIntegers F) = v) → ∀ s,
        (φ.fin v).eps ε (Φ v) (D v).ψ s = u ^ φ'.n * ∏ w ∈ t, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s := by
  have := ArtinGaloisProofs.e_e51.finite_over (K := K) v
  obtain ⟨k, ⟨w⟩⟩ := Finite.exists_equiv_fin {w : RamanujanSelberg.Pl K // w.under (NumberField.RingOfIntegers F) = v} (h := this)
  replace w := w.symm
  choose e he using fun i => ArtinGaloisProofs.InductionFunctionalEquation.ext_over (w i).1 v (w i).2
  choose u four odd ind using fun i => LanglandsConstant.exists_local hL (e i) (D v) (D' (w i)) (ArtinGalois.StandardCharacterTrace.stdTr_holds F K D D' hD hD' v _ _ (w i).2 (he i))
  refine ⟨∏ i, u i, by simp [← Finset.prod_pow, four], fun _ o => Finset.prod_eq_one fun i _ => ?_, fun φ' φ h t ht s => ?_⟩
  · obtain ⟨f, hf⟩ := LanglandsConstant.exists_hom (he i)
    refine odd i f.ker inferInstance (o.of_dvd_nat ?_) hf
    rw [Subgroup.index_ker, ← IsGalois.card_aut_eq_finrank]; exact Subgroup.card_subgroup_dvd_card _
  let _ := Fintype.ofEquiv _ w
  rw [Finset.prod_subtype (F := inferInstance) t ht, ← w.prod_comp]
  exact LanglandsConstant.eps_prod hL.2.1 (h.1 v _ w e he) (D v) (fun i => D' (w i).1) (Φ v) (fun i => Φ' (w i).1) u s (hΦ v) (fun i => hΦ' (w i).1)
    fun i n U h => ind i _ n _ U h s

end ArtinSoluble.X.D10.InducedFactors
