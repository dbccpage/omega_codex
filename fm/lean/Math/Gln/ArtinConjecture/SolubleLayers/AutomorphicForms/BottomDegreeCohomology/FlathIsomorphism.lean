import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.Irreducible
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.Flath
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.LocalMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.HeckeStable
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.BottomDegree
open scoped NumberField TensorProduct Topology Classical Matrix.Norms.Operator ArtinGalois.ArchimedeanStandardDatum
open NumberField Filter UnitaryBaseChange ArtinGaloisProofs.HarmonicModuleConstituents
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel)
open ArtinGalois.CohomologicalHeckeSystems (Fix)
namespace ArtinSoluble.X.F3
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
namespace LocalMultiplicityOne
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (GiN E n)] [SimpleTraceFormula.LG (GfN E n)] {M : AutomorphicComparison.Rp (GfN E n)}

theorem tail (d : LatticeDatumChoices₃ E n) (hM : IsSmoothAdmissibleUnitarisable M) (y : M.Y) : ∃ S : Finset (RamanujanSelberg.Pl E),
    ∀ x, (∀ v, cpt v x = 1 ∨ v ∉ S ∧ cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → M.π x y = y := by
  obtain ⟨S, V, hV, h⟩ := d.hS.nhd ((UnitaryTraceFormula.e0 E (n + 1)).symm ⁻¹' {h | M.π h y = y})
    (((hM.1 y).preimage (UnitaryTraceFormula.e0 E (n + 1)).symm.continuous).mem_nhds (by simp))
  refine ⟨S, fun x hx => ?_⟩
  have a (v) (hv : v ∈ S) : cpt v x ∈ V v := (hx v).resolve_right (·.1 hv) ▸ mem_of_mem_nhds (hV v)
  have b (v) : cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) := (hx v).elim (· ▸ one_mem _) (·.2)
  simpa using h (UnitaryTraceFormula.e0 E (n + 1) x) a fun v _ => b v

theorem induct (d : LatticeDatumChoices₃ E n) (hM : IsSmoothAdmissibleUnitarisable M) (x : GfN E n) (p : M.Y → Prop) (h : ∀ v y, p y → p (M.π (ArtinGaloisProofs.HarmonicModuleConstituents.inc v (cpt v x)) y)) {y} (hy : p y) :
    p (M.π x y) := by
  have key (T : Finset (RamanujanSelberg.Pl E)) : ∃ a, p (M.π a y) ∧ ∀ v, cpt v a = if v ∈ T then cpt v x else 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simpa, by simp [cpt]⟩
    | insert w T hw ih =>
      obtain ⟨a, pa, ha⟩ := ih
      refine ⟨ArtinGaloisProofs.HarmonicModuleConstituents.inc w (cpt w x) * a, by rw [map_mul]; exact h _ _ pa, fun v => ?_⟩
      rw [cpt_mul, ha]
      obtain rfl | ne := eq_or_ne v w
      · rw [cpt_inc]; simp [hw]
      · rw [cpt_inc_ne ne]; simp [ne]
  obtain ⟨S, hS⟩ := tail d hM y
  obtain ⟨a, pa, ha⟩ := key (S ∪ (eventually_cofinite.1 (d.hS.ae (UnitaryTraceFormula.e0 E (n + 1) x))).toFinset)
  rwa [← mul_inv_cancel_left a x, map_mul, Module.End.mul_apply, hS]
  intro v
  rw [cpt_mul, cpt_inv, ha]
  split_ifs with m
  exacts [.inl (inv_mul_cancel _), .inr (by simpa using m)]

set_option maxHeartbeats 1000000 in
theorem tensor (d : LatticeDatumChoices₃ E n) (hM : IsSmoothAdmissibleUnitarisable M) {N} (hN : IsIrreducibleSubrepresentation M N) (σ : ∀ w : RamanujanSelberg.Pl E, LocalCorrespondence.Irr (LocalCorrespondence.lf w) (n + 1))
    (sp : ∀ w, ∃ ρ, AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGaloisProofs.FlathLocalFixedLines.repOfIrreducible (σ w)) ρ ∧ LocallySymmetricDeRham.LevelFixedVectors.Split (LocA.invariantSubrepresentation₂ M N hN.2.1) (ArtinGaloisProofs.HarmonicModuleConstituents.inc w) ρ.π)
    (U : ∀ w : RamanujanSelberg.Pl E, Subgroup (GL (Fin (n + 1)) (w.adicCompletion E))) (S : Finset (RamanujanSelberg.Pl E)) [DecidableEq S]
    (hU : ∀ w ∉ S, U w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (line : ∀ w ∉ S, Module.finrank ℂ (Fix (σ w) (U w)) = 1)
    (X : Submodule ℂ M.Y) (hX : ∀ y, y ∈ X ↔ y ∈ N ∧ ∀ k, eN E n k ∈ ArithmeticGroupCohomology.prodGL U → M.π k y = y) :
    ∃ e : X ≃ₗ[ℂ] (⨂[ℂ] w : S, Fix (σ w) (U w)), ∀ (w : S) (t : GL (Fin (n + 1)) (w.1.adicCompletion E)) T, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σ w) (U w) t T →
      ∀ y y' : X, y'.1 = M.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (ArtinGaloisProofs.HarmonicModuleConstituents.inc w.1) (U w) t) y →
        e y' = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T) (e y) := by
  obtain ⟨Φ, inj, ran, hk⟩ := FlathDecomposition.main (V := N) (U := fun w => (σ w).V) (G := fun w : RamanujanSelberg.Pl E => GL (Fin (n + 1)) (w.adicCompletion E))
    (fun w => (LocA.invariantSubrepresentation₂ M N hN.2.1).comp (ArtinGaloisProofs.HarmonicModuleConstituents.inc w)) (fun w => (σ w).π) (fun w => (ArtinGaloisProofs.FlathLocalFixedLines.irred (σ w)).1) S U
    (fun w => Fix (σ w) (U w)) (fun w => ArtinGaloisProofs.FlathLocalFixedLines.mem_fix _ _) line
    (fun v w ne a b => Commute.map ((spl' d v).comm a _ (cpt_inc_ne ne b)) (LocA.invariantSubrepresentation₂ M N hN.2.1))
    (fun W h => by
      refine (hN.2.2 _ (N.map_subtype_le W) fun x y => induct d hM x (· ∈ W.map N.subtype) ?_).imp ?_ ?_
      · rintro v _ ⟨y, hy, rfl⟩; exact ⟨_, h v _ hy, rfl⟩
      all_goals exact fun e => Submodule.map_injective_of_injective N.injective_subtype (by rw [e]; simp))
    (fun w y => by
      obtain ⟨ρ, ⟨e, he⟩, s⟩ := sp w
      obtain ⟨m, ι, q, a, b, c⟩ := s y
      refine ⟨m, fun k => ι k ∘ₗ e.toLinearMap, fun k => e.symm.toLinearMap ∘ₗ q k, fun k g v => (congrArg (ι k) (he g v)).trans (a k g _),
        fun k g v => e.symm_apply_eq.2 (((b k g v).trans ?_).trans (he g _).symm), by simpa using c⟩
      exact congrArg _ (e.apply_symm_apply _).symm)
    (fun w => schur (σ w)) (by
      obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
      obtain ⟨T, hT⟩ := tail d hM y
      refine ⟨⟨y, hy⟩, by simpa, S ∪ T, fun w hw k hk => Subtype.ext (hT _ fun v => ?_)⟩
      rw [Finset.notMem_union] at hw
      obtain rfl | ne := eq_or_ne v w
      exacts [.inr ⟨hw.2, by rwa [cpt_inc, ← hU v hw.1]⟩, .inl (cpt_inc_ne ne k)])
  obtain rfl : (N.subtype ∘ₗ Φ).range = X := by
    ext y
    rw [hX]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(Φ t).2, fun k hk => induct d hM k (· = (Φ t).1) ?_ rfl⟩
      rintro v _ rfl
      exact congrArg Subtype.val ((ran _).1 ⟨t, rfl⟩ v _ (Subgroup.mem_iInf.1 hk v))
    · exact fun ⟨a, b⟩ => ((ran ⟨y, a⟩).2 fun w k hk => Subtype.ext (b _ (by rw [equiv_placeInclusion_eq_localGL]; exact ArtinGaloisProofs.HarmonicModuleConstituents.loc_mem hk))).imp fun _ => congrArg Subtype.val
  obtain ⟨e, he⟩ : ∃ e : (⨂[ℂ] w : S, Fix (σ w) (U w)) ≃ₗ[ℂ] (N.subtype ∘ₗ Φ).range, ∀ t, (e t).1 = (Φ t).1 :=
    ⟨.ofInjective _ (N.injective_subtype.comp inj), fun _ => rfl⟩
  refine ⟨e.symm, fun w t T hT y y' h => e.symm_apply_eq.2 (Subtype.ext ?_)⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨s, hs⟩ := exists_finset (MulAction.orbit (U w) (t : _ ⧸ U w))
  have k := hk w T _ s Quotient.out (fun v => (hT v).trans (hs _ _ fun i j z =>
    (congrArg _ ((map_eq_zero_iff _ ((σ w).π.apply_bijective _).1).1 z)).trans (map_zero _))) y
  rw [h, he, he, e.symm_apply_apply, k, ArithmeticGroupCohomology.dbl, hs _ _ (by simp)]
  simp only [map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single, one_smul, Submodule.coe_sum]; rfl

theorem core {l : ArtinGalois.RCt.WeightWithModels E (n + 1)} (u : GeneralLinearDatum₂ l) {Pi Zs} (cor : u.d.cor Zs Pi) {Y} (hY : IsIrreducibleSubrepresentation u.M Y) (le : Y ≤ part u.d.g u.i Zs)
    {N : ℕ} (hN : N = n + 1) (f : RamanujanSelberg.Form E) (hn : f.n = N) (U : ∀ w : RamanujanSelberg.Pl E, Subgroup (GL (Fin N) (w.adicCompletion E)))
    (S : Finset (RamanujanSelberg.Pl E)) [DecidableEq S] (hU : ∀ w ∉ S, U w = RamanujanSelberg.KO w N) (sat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (RamanujanSelberg.satR Pi w))
    (σ : ∀ w : RamanujanSelberg.Pl E, LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (hσ : ∀ w, ArtinGalois.Aut.Loc w (hn ▸ f.φ) (σ w)) (X : Submodule ℂ u.M.Y)
    (hX : ∀ y, y ∈ X ↔ y ∈ Y ∧ ∀ k, eN E n k ∈ ArithmeticGroupCohomology.prodGL (fun w => (U w).map (ArtinGalois.HarmonicCochainModel.cG hN _)) → u.M.π k y = y) :
    ∃ e : X ≃ₗ[ℂ] (⨂[ℂ] w : S, Fix (σ w) (U w)), ∀ (w : S) (t : GL (Fin N) (w.1.adicCompletion E)) T, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σ w) (U w) t T →
      ∀ y y' : X, y'.1 = u.M.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (ArtinGaloisProofs.HarmonicModuleConstituents.inc w.1) ((U w).map (ArtinGalois.HarmonicCochainModel.cG hN _)) (ArtinGalois.HarmonicCochainModel.cG hN _ t)) y →
        e y' = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w T) (e y) := by
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down E f
  obtain ⟨m, pos, φ, hφ⟩ := f
  dsimp only at hn; subst hn hN
  have c (R : Type) [CommRing R] : ArtinGalois.HarmonicCochainModel.cG (n := n) rfl R = .id _ := rfl
  simp only [c, Subgroup.map_id, MonoidHom.id_apply] at hX ⊢
  refine tensor u.d u.harm.hm hY σ (fun w => ⟨_, ?_, split_of_hasLocalIntertwiners u hY (hasLocalIntertwiners_of_le_part u cor hY le) w⟩) U S (fun w hw => (hU w hw).trans (RamanujanSelberg.hkL E _ w).1)
    (fun w hw => by rw [hU w hw]; exact ArtinGaloisProofs.FlathLocalFixedLines.line_link pos (hσ w) hL (sat w hw)) X hX
  obtain ⟨e, he⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link pos (hσ w) hL
  obtain ⟨e', he'⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds E _ π Pi pos (S.eventually_cofinite_notMem.mono fun v hv =>
    ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds E _ φ π v hL).1 _ (sat v hv)).2) w).1
  exact ⟨e.trans e', fun g y => (congrArg e' (he g y)).trans (he' g _)⟩

open ArtinGalois.Fam ArtinGalois.HarmonicCochainModel in
theorem satake_eq_of_model {B : Base} {D : Datum B} {Uw S A} (M : CohomologyModelData D Uw S A) {w} (hw : w ∉ S) (hA : (A w).card = D.N) : RamanujanSelberg.satR M.Pi w = A w := by
  have h0 : w ∉ M.S0 := fun h => hw (M.hS0.le h)
  obtain ⟨y, y0, hK, hE⟩ := M.eig w
  obtain ⟨J, -, e, hJ⟩ := M.hLev.prod
  refine satake_eq_of_hecke_eigenvalues M.Pi (hA.trans M.hN) y0 (fun k hk => ?_) fun j z hz => ?_
  · rw [hK k (e.ge (ArtinGaloisProofs.c3.loc_mem J ((hJ w h0).ge hk))), ArtinGaloisProofs.c3.chi_triv _ _ M.hL, one_smul]
  · rw [hE (.X (⟨w, h0⟩, j)) z (by rw [← hz]; exact M.sph (⟨w, h0⟩, j)), thA, MvPolynomial.aeval_X]
    exact congrArg (fun N => ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ ((j.1 + 1) * (N - (j.1 + 1))) * (A w).esymm (j + 1)) • y) M.hN
end LocalMultiplicityOne

set_option maxHeartbeats 1600000 in
open ArtinGaloisProofs.c3 in
theorem harmonicCochain_flath_isomorphism : ArtinGalois.HarmonicCochainModel.BottomDegreeHarmonicIsomorphism := by
  intro _ B D U Uw S A M f hn hS ex lev _ sat σ hσ
  obtain ⟨Y, hY, mem⟩ := bot_irr M.u M.hPi M.cor
  rw [bottomDegree_eq_beta D M.n M.hN] at mem
  have cor := M.cor
  rw [ex, Complex.ofReal_zero, zero_div, AutomorphicRepresentationsGL.twAbs_zero] at cor
  have K := K_triv M.L _ M.hL
  refine LocalMultiplicityOne.core M.u cor hY (fun y hy p _ => ((mem y).1 hy).1 p) M.hN f hn Uw hS.toFinset (fun w hw => lev.2.2.1 w (by simpa using hw))
    (fun w hw => ?_) σ hσ (ArtinGalois.HarmonicCochainModel.X3 M D.β) fun y => ⟨fun h => ⟨(mem y).2 ⟨component_mem_subspace_of_mem_degreePiece M h, mem_deg M h⟩, fun k hk => lev_fix M h ⟨k, K.ge hk⟩⟩,
      fun h => mem_X3 M ((mem y).1 h.1).1 ((mem y).1 h.1).2 fun k => h.2 k (K.le k.2)⟩
  rw [hS.mem_toFinset] at hw
  rw [LocalMultiplicityOne.satake_eq_of_model M hw ((sat w hw).1.trans hn)]
  exact sat w hw

end ArtinSoluble.X.F3
