import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.ConjugateCuspidalIsobaric
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.ConjugateHighestWeight
open scoped Matrix Classical
open NumberField ArtinGalois.RCt ArtinGaloisProofs.l1c
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localToAdelicGL dbl)
open AutomorphicCohomology (matRep coefficientCohomology principalLevel₂)
noncomputable section
namespace ArtinSoluble.X.Clozel
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem exists_cm : ∃ (F : CharactersWithLocalConditions.Fld) (_ : NumberField F), IsCMField F := by
  obtain ⟨F, h⟩ : ∃ F : CharactersWithLocalConditions.Fld, IsCyclotomicExtension {4} ℚ F := by
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot CharactersWithLocalConditions.Qb 4
    exact ⟨_, by convert hz.intermediateField_adjoin_isCyclotomicExtension ℚ <;> first | exact Subsingleton.elim _ _ | rfl⟩
  have := IsCyclotomicExtension.numberField {4} ℚ F
  exact ⟨F, this, IsCyclotomicExtension.Rat.isCMField F (S := {4}) ⟨4, rfl, by norm_num⟩⟩

theorem isWt_prod {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ (E →+* ℂ)) {a : (E →+* ℂ) → Fin N → ℤ} (ha : ∀ s, Antitone (a s)) {d : J → ℕ}
    (ξ : ∀ j, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d j) ℂ) (hw : ∀ j, DefiniteUnitaryGroup.IsHighestWeightRep (a (e j)) (ξ j)) {W : GLq E N →* Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ}
    (hW : ∀ γ p q, W γ p q = ∏ j, ξ j (Matrix.GeneralLinearGroup.map (e j) γ) (p j) (q j)) : IsWt a (matRep W) := by
  obtain ⟨b, b1, b2⟩ : ∃ b : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E ≃ J, (∀ i, e (b (.inl i)) = AutomorphicRepresentationsGL.coE i) ∧ ∀ i, e (b (.inr i)) = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) :=
    ⟨(Equiv.ofBijective _ ArtinGaloisProofs.TotallyComplexHighestWeight.emb_bij).trans e.symm, fun _ => e.apply_symm_apply _, fun _ => e.apply_symm_apply _⟩
  let l : WeightWithModels E N := ⟨a, ha, _, _, fun i => ξ (b (.inl i)), fun i => ξ (b (.inr i)), fun i => b1 i ▸ hw _, fun i => b2 i ▸ hw _⟩
  let u : (∀ j, Fin (d j)) ≃ l.δ := ((Equiv.piCongrLeft (fun j => Fin (d j)) b).symm.trans (Equiv.sumPiEquivProdPi _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  refine ⟨l, .funCongrLeft ℂ ℂ u.symm, rfl, fun γ v p => ?_⟩
  obtain ⟨p, rfl⟩ := u.surjective p
  show ∑ q, W γ (u.symm (u p)) q * v q = ∑ q, _ * v (u.symm q)
  refine Fintype.sum_equiv u _ _ fun q => ?_
  rw [u.symm_apply_apply, u.symm_apply_apply, hW, ← b.prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp only [b1, b2]; rfl

def perm (τ : ℂ ≃+* ℂ) : Equiv.Perm (E →+* ℂ) := ⟨(τ : ℂ →+* ℂ).comp, (τ.symm : ℂ →+* ℂ).comp, fun _ => by ext1; simp, fun _ => by ext1; simp⟩

theorem exists_coef (hN : 0 < N) {a : (E →+* ℂ) → Fin N → ℤ} (ha : ∀ s, Antitone (a s)) : ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ)
    (W : GLq E N →* Matrix δ δ ℂ), IsWt a (matRep W) ∧ ∀ τ, IsWt (a ∘ (perm τ).symm) (matRep (cW τ W)) := by
  obtain ⟨F, _, _⟩ := exists_cm
  choose d ξ hξ using fun s => AutomorphicCohomology.HighestWeightExistenceProof.highestWeightExistence_holds F N (a s) hN (ha s)
  obtain ⟨W, hW⟩ : ∃ W : GLq E N →* Matrix (∀ j, Fin (d j)) (∀ j, Fin (d j)) ℂ,
      ∀ γ p q, W γ p q = ∏ j, ξ j (Matrix.GeneralLinearGroup.map j γ) (p j) (q j) := by
    refine ⟨⟨⟨fun γ => .of fun p q => ∏ j, ξ j (Matrix.GeneralLinearGroup.map j γ) (p j) (q j), ?_⟩, fun γ γ' => ?_⟩, fun _ _ _ => rfl⟩ <;> ext1 p q
    · simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
    · simp only [map_mul, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  refine ⟨_, _, _, W, isWt_prod (.refl _) ha ξ hξ hW, fun τ => isWt_prod (perm τ) (fun _ => ha _) (fun j => sRep τ (ξ j))
    (fun j => by simpa using isHighestWeight_conjugateRep τ (hξ j)) fun γ p q => ?_⟩
  show τ (W γ p q) = _
  rw [hW, map_prod]
  exact Finset.prod_congr rfl fun j _ => congrArg (fun g => τ (ξ j g (p j) (q j))) (Units.ext (Matrix.ext fun _ _ => (τ.symm_apply_apply _).symm))

theorem hecke_sph (P : Cusp E (Fin N)) {v} {y : (P.loc v).Y} (y0 : y ≠ 0) (hy : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (P.loc v).π g y = y) {j} (hj : j ≤ N) :
    (P.loc v).π.asAlgebraHom (dbl ℂ (.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N j)) y = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v)) • y := by
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
  exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (LocalHarmonicAnalysis.locAll.1 E N P v).1.1 ⟨y, y0, hy⟩ hj hy

theorem conj_of_not_iso (hA : A2i) (hO : A2o) (hN : 0 < N) {P : Cusp E (Fin N)} {wt} (hwt : P.Wt wt) (τ : ℂ ≃+* ℂ) {S : Finset (Pl E)}
    (hS : ∀ w ∉ S, (P.loc w).Sph) (ni : ¬ IsIsobaricSystem N 2 S fun v j => τ (UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v)))) :
    ∃ Q : Cusp E (Fin N), Q.Wt (wt ∘ (perm τ).symm) ∧
      ∀ v ∉ S, (Q.loc v).Sph ∧ ∀ j ∈ Finset.Icc 1 N, τ (UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v))) = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (Q.loc v)) := by
  obtain ⟨δ, _, _, W, hW, hW'⟩ := exists_coef hN fun s => (hwt s).1
  have vec w : ∃ k : ℕ, (w ∉ S → k = 0) ∧ ∃ y : (P.loc w).Y, y ≠ 0 ∧ ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N k, (P.loc w).π g y = y := by
    by_cases hw : w ∈ S
    · obtain ⟨k, h, -⟩ := NormFunctor.SphericalLevelExistence.ex_k P 2 Nat.prime_two w
      exact ⟨k, absurd hw, h⟩
    · exact ⟨0, fun _ => rfl, by rw [NormFunctor.SphericalLevelExistence.Km_zero_eq_integralGL]; exact hS w hw⟩
  choose m hm y y0 hy using vec
  have km v (h : v ∉ S) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N (m v) = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by rw [hm v h, NormFunctor.SphericalLevelExistence.Km_zero_eq_integralGL]
  have lev := ArtinGaloisProofs.ParameterInduction.principalLevel_isLevel (N := N) UnitaryTraceFormula.os0 hm
  obtain ⟨a, ha⟩ := sph_act (principalLevel₂ N m) S lev
  have db (v : Pl E) j := dbl_map (localToAdelicGL v) _ _ (orb_fin v _ (heckeElement_apply_ne_eq_zero (N := N) v j))
  obtain ⟨k, x, -, -, x0, hx⟩ := hA E N wt _ (matRep W) (principalLevel₂ N m) S _ a hN hW lev P y hwt fun w => ⟨y0 w, fun z h =>
    (hy w z (by have := mem_prod.1 h w; rwa [cmp_loc] at this)).trans (one_smul ℂ _).symm⟩
  let θ : AutomorphicCohomology.TS S N →ₐ[ℂ] ℂ := MvPolynomial.aeval fun p => τ (UnitaryTraceFormula.ev p.1.1 N (p.2.val + 1) (AutomorphicTensorProduct.sat (P.loc p.1.1)))
  obtain ⟨e, hs⟩ := coh_conj τ a W (rationalToAdelicGL₅ E N) k
  have hX p : (.X p : AutomorphicCohomology.TS S N) • e x = algebraMap ℂ (AutomorphicCohomology.TS S N) (θ (.X p)) • e x := by
    have := congrArg e (hx (.X p) p.1.1 _ _ (by rw [← db]; exact ha p) (hecke_sph P (y0 _) (km _ p.1.2 ▸ hy _) (j := p.2.1 + 1) p.2.2))
    rw [hs, hs, MvPolynomial.map_X, MvPolynomial.algebraMap_eq, MvPolynomial.map_C] at this
    rw [MvPolynomial.aeval_X]; exact this
  have he (t : AutomorphicCohomology.TS S N) : t • e x = algebraMap ℂ (AutomorphicCohomology.TS S N) (θ t) • e x := by
    induction t using MvPolynomial.induction_on with
    | C c => rw [show θ (.C c) = c from MvPolynomial.aeval_C _ c]; rfl
    | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
    | mul_X p i hp => rw [mul_smul, hX, smul_comm, hp, map_mul, map_mul, mul_comm, mul_smul]
  have ex v (hv : v ∉ S) j (hj : j ∈ Finset.Icc 1 N) : ∃ t, IsSphericalHeckeOperatorGL (L := principalLevel₂ N m) (cAct τ a) v j t ∧ θ t = τ (UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v))) := by
    obtain _ | j := j
    · simp at hj
    exact ⟨_, cAct_sph τ a ha (⟨v, hv⟩, ⟨j, (Finset.mem_Icc.1 hj).2⟩), MvPolynomial.aeval_X ..⟩
  choose! s s1 s2 using ex
  obtain ⟨-, Q, hQ, eig⟩ := hO E N _ _ _ (principalLevel₂ N m) S _ (cAct τ a) hN (hW' τ) lev θ s k (e x) s1 (e.map_ne_zero_iff.2 x0) he
    fun ⟨B, b1, b2, b3, b4⟩ => ni ⟨B, b1, b2, b3, fun v hv => ⟨(b4 v hv).1, fun j hj => (s2 v hv j hj).symm.trans ((b4 v hv).2 j hj)⟩⟩
  refine ⟨Q, hQ, fun v hv => ?_⟩
  obtain ⟨z, z0, fix, eig⟩ := eig v
  replace fix g (h : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : (Q.loc v).π g z = z := (fix g (loc_mem (by rwa [km v hv]))).trans (one_smul ℂ _)
  refine ⟨⟨z, z0, fix⟩, fun j hj => (s2 v hv j hj).symm.trans (smul_left_injective ℂ z0 ?_)⟩
  exact (eig _ _ (by rw [← db]; exact s1 v hv j hj)).symm.trans (hecke_sph Q z0 fix (Finset.mem_Icc.1 hj).2)
end ArtinSoluble.X.Clozel
