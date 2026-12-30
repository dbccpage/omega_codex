import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteDimensionality.ProductLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.Reduction
import Gln.ArtinConjecture.GaloisFields.Families.Matching.NonEisenstein
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.BalancedEigensystem
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.CuspForm
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.PrincipalSeriesHomology
open NumberField Polynomial ModuleCat.Algebra
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL)

section
variable {T : Type} [CommRing T] [Algebra ℂ T] {M : ModuleCat.{0} T} {θ : T →ₐ[ℂ] ℂ}

variable (M θ) in
def space : Submodule ℂ M := ⨅ t, ((Algebra.lsmul ℂ ℂ M : T →ₐ[ℂ] _) t).maxGenEigenspace (θ t)

lemma mem_space {x : M} : x ∈ space M θ ↔ ∀ t : T, ∃ n : ℕ, (t - algebraMap ℂ T (θ t)) ^ n • x = 0 := by
  refine (Submodule.mem_iInf _).trans (forall_congr' fun t => (Module.End.mem_maxGenEigenspace ..).trans (exists_congr fun n => ?_))
  rw [← Algebra.algebraMap_eq_smul_one, ← (Algebra.lsmul ℂ ℂ M : T →ₐ[ℂ] _).commutes, ← map_sub, ← map_pow]; rfl

lemma not_dies_ker_of_cdim_ne_zero (h : characterEigenspaceDim M θ ≠ 0) : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) M := by
  rintro ⟨t, ne, z⟩
  have : space M θ = ⊥ := (Submodule.eq_bot_iff _).2 fun x m => by
    obtain ⟨n, e⟩ := mem_space.1 m t
    induction n with
    | zero => simpa using e
    | succ n ih =>
      rw [pow_succ', mul_smul, sub_smul, z, zero_sub, neg_eq_zero, algebraMap_smul] at e
      exact ih ((smul_eq_zero.1 e).resolve_left ne)
  exact h (show Module.finrank ℂ (space M θ) = 0 by rw [this, finrank_bot])

lemma cdim_ne_zero_of_eigenvector (_ : FiniteDimensional ℂ M) {x : M} (ne : x ≠ 0) (e : ∀ t, t • x = algebraMap ℂ T (θ t) • x) : characterEigenspaceDim M θ ≠ 0 := fun z =>
  ne ((space M θ).eq_bot_iff.1 (Submodule.finrank_eq_zero.1 z) x (mem_space.2 fun t => ⟨1, by rw [pow_one, sub_smul, e t, sub_self]⟩))

variable (M θ) in
lemma exists_indep : ∃ f : Fin (characterEigenspaceDim M θ) → M, (∀ i, f i ∈ ThetaMeasures.gEig M θ) ∧ ThetaMeasures.IndepC (T := T) f := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (show characterEigenspaceDim M θ ≤ Module.finrank ℂ (space M θ) from le_rfl)
  exact ⟨fun i => f i, fun i => mem_space.1 (f i).2, Fintype.linearIndependent_iff.1 (hf.map' _ (space M θ).ker_subtype)⟩

lemma finite_of (h : ArtinGaloisProofs.x2fin.Spn T M) : FiniteDimensional ℂ M :=
  let ⟨_, v, h⟩ := h
  Module.Finite.of_surjective (Fintype.linearCombination ℂ v) fun x => (h x).imp fun _ e => e.symm

lemma dies_of_dies_comp_aeval {G Γ W σ : Type} [Group G] [Group Γ] [AddCommGroup W] [Module ℂ W] {L : ArithmeticGroupCohomology.Level ℂ G} (a : L.Act T) (b : L.Act (MvPolynomial σ ℂ))
    (s : σ → T) (h : ∀ i, ∃ z, a.op (s i) - z ∈ L.ideal ∧ b.op (.X i) - z ∈ L.ideal) {ρ : Representation ℂ Γ W} {ι : Γ →* G} {k}
    {W' : Type} [AddCommGroup W'] [Module ℂ W'] (ρ' : Representation ℂ Γ W') (e : W ≃ₗ[ℂ] W') (he : ∀ γ x, e (ρ γ x) = ρ' γ (e x))
    (d : ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (θ.comp (MvPolynomial.aeval s))) (AutomorphicCohomology.coefficientCohomology b ρ' ι k)) : ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (AutomorphicCohomology.coefficientCohomology a ρ ι k) := by
  obtain ⟨t, ne, z⟩ := AutomorphicCohomology.TwistCharacterVanishing.dies_of_linearEquiv₂ _ (AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds b ρ ρ' ι e he k).some.symm d
  obtain ⟨g, hg⟩ := AutomorphicCohomology.LyingOverRestrictedAction.resAct ℂ T (MvPolynomial σ ℂ) G Γ W L a b ρ ι k
  have q := AutomorphicCohomology.GroupAlgebraIdealTwist.op_comp (fun _ => id) a b s (fun i => by obtain ⟨_, x, y⟩ := h i; simpa using sub_mem x y) t
  exact ⟨MvPolynomial.aeval s t, ne, fun x => g.map_eq_zero_iff.1 <| (hg _ _ q x).trans (z _)⟩

lemma smul_of_X {σ M : Type} [AddCommGroup M] [Module (MvPolynomial σ ℂ) M] {c : σ → ℂ} {x : M}
    (h : ∀ i, (.X i : MvPolynomial σ ℂ) • x = algebraMap ℂ (MvPolynomial σ ℂ) (c i) • x) (t : MvPolynomial σ ℂ) :
    t • x = algebraMap ℂ (MvPolynomial σ ℂ) (MvPolynomial.aeval c t) • x := by
  induction t using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => rw [add_smul, a, b, map_add, map_add, add_smul]
  | mul_X _ i a => rw [mul_smul, h, smul_comm, a, map_mul, map_mul, MvPolynomial.aeval_X, mul_comm, mul_smul]
end

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} {S V : Finset (Pl K)} {ξ : Top.Chars K N ℂ} {r : Pl K → ℕ} {v : Pl K}

lemma dbl_loc (J : Subgroup (GL (Fin N) (Fv K v))) (t) : ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) J t = MonoidAlgebra.mapDomain (localToAdelicGL v) (ArithmeticGroupCohomology.dbl ℂ (.id _) J t) := by
  refine Eq.trans ?_ (AutomorphicCohomology.GroupAlgebraIdealTwist.map_finsum_inj (MonoidAlgebra.mapDomainRingHom ℂ (localToAdelicGL (ι := Fin N) v)).toAddMonoidHom
    (MonoidAlgebra.mapDomain_injective (Function.LeftInverse.injective (AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc (N := N) v))) _ _).symm
  exact finsum_mem_congr rfl fun _ _ => by simp

lemma loc_mem {z : GL (Fin N) (Fv K v)} : localToAdelicGL v z ∈ (AutomorphicCohomology.principalLevel₂ N r).K ↔ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N (r v) :=
  ⟨fun h => by have := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h v); rwa [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc] at this,
    AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (r w)⟩

lemma one_lt (v : Pl K) : 1 < SymplecticTransfer.qv v := Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)

lemma exists_level {χ : Fin N → (Fv K v)ˣ →* ℂ} (h : ∀ i, ∀ᶠ u in nhds 1, χ i u = 1) : ∃ r > 0, ∀ t, Loc.diag t ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r → ∏ i, χ i (t i) = 1 := by
  have := Filter.eventually_all.2 h
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.eventually_comap] at this
  obtain ⟨ε, pos, e⟩ := Metric.eventually_nhds_iff.1 this
  obtain ⟨r, l⟩ := exists_pow_lt_of_lt_one (lt_min pos one_pos) (inv_lt_one_of_one_lt₀ (one_lt v))
  refine ⟨r, Nat.pos_of_ne_zero (by rintro rfl; simp at l), fun t m => Finset.prod_eq_one fun i _ => e (lt_of_le_of_lt ?_ (lt_min_iff.1 l).1) _ rfl i⟩
  simpa [dist_eq_norm, Loc.diag] using ((((UnitaryTraceFormula.os0 K v N).2.2.2.2.2.1 _).2.2.1 _).1 m).2 i i

structure IsVec {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin N) (Fv K v)) W) (S : Finset (Pl K)) (ξ : Top.Chars K N ℂ) (r : ℕ) (y : W) : Prop where
  ne : y ≠ 0
  fix : ∀ k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r, π k y = y
  eig : v ∈ S → ∀ t : Dom N v, π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (.id _) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r) (Loc.diag t.1)) y = (∏ i, ξ v i (t.1 i)) • y

lemma dbl_of_mem {G : Type} [Group G] {J : Subgroup G} {g} (m : g ∈ J) : ∃ k ∈ J, ArithmeticGroupCohomology.dbl ℂ (.id _) J g = .single k 1 := by
  have : MulAction.orbit J (g : G ⧸ J) = {(g : G ⧸ J)} := Set.range_eq_singleton fun k =>
    QuotientGroup.eq.2 (J.mul_mem (J.inv_mem (J.mul_mem k.2 m)) m)
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul J g
  exact ⟨g * k, J.mul_mem m k.2, by rw [ArithmeticGroupCohomology.dbl, this, finsum_mem_singleton, e]; rfl⟩

lemma IsVec.one {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GL (Fin N) (Fv K v)) W} {r y} (h : IsVec π S ξ r y) (hv : v ∈ S)
    (t) (m : Loc.diag t ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r) : ∏ i, ξ v i (t i) = 1 := by
  have le (t) (m : Loc.diag t ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N r) (i) : ‖(t i).1‖ ≤ 1 := by
    have := (((UnitaryTraceFormula.os0 K v N).1 _).1 ((((UnitaryTraceFormula.os0 K v N).2.2.2.2.2.1 _).2.2.1 _).1 m).1).1 i i
    rwa [show (Loc.diag t).val i i = t i from Matrix.diagonal_apply_eq _ i] at this
  have e := h.eig hv ⟨t, fun i j _ => (le t m j).trans <| (inv_le_one₀ (norm_pos_iff.2 (t i).ne_zero)).1 (by
    simpa only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv] using le t⁻¹ (by rw [map_inv]; exact inv_mem m) i)⟩
  obtain ⟨k, hk, q⟩ := dbl_of_mem m
  rw [q, Representation.asAlgebraHom_single_one, h.fix k hk] at e
  exact smul_left_injective ℂ h.ne (e.symm.trans (one_smul ..).symm)

lemma exists_vec {π : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) v)} (s : v ∉ S → π.Sph) (c : v ∈ S → HasChr π.π (ξ v)) : ∃ r y, (0 < r ↔ v ∈ S) ∧ IsVec π.π S ξ r y := by
  by_cases m : v ∈ S
  · obtain ⟨r, pos, y, ne, f, e⟩ := c m
    exact ⟨r, y, iff_of_true pos m, ne, f, fun _ => e⟩
  obtain ⟨y, ne, f⟩ := s m
  exact ⟨0, y, by simp [m], ne, fun k hk => f k ((UnitaryTraceFormula.os0 K v N).2.2.2.2.1.le hk), (absurd · m)⟩

variable {a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ)} {Q : Pl K → ℂ[X]}

lemma lev_zero (h : IsAct a) : ∀ v ∉ V, r v = 0 := fun v n => Nat.eq_zero_of_not_pos fun p => n (h.le ((h.lev v).1 p))

variable (ξ Q) in
lemma exists_sph (h : IsAct a) : ∀ v ∉ V, ∀ j ∈ Finset.Icc 1 N, ∃ t, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j t ∧ MvPolynomial.aeval (value S V ξ Q) t = heckeEigenvalue₂ v (Q v) j := by
  rintro v hv (_ | j) m
  · simp at m
  · exact ⟨_, h.sph (⟨v, hv⟩, ⟨j, (Finset.mem_Icc.1 m).2⟩), MvPolynomial.aeval_X ..⟩

lemma sph_eig [NeZero N] (π : AutomorphicRepresentationsGL.Cusp K (Fin N)) {y} (ne : y ≠ 0) (f : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (π.loc v).π k y = y) {j} (l : j ≤ N) :
    (π.loc v).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N j)) y = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (π.loc v)) • y :=
  (AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 K v N (UnitaryTraceFormula.tk v N j)).1 y).trans <|
    ((UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 K N v (NeZero.pos N) (π.loc v) (LocalHarmonicAnalysis.locAll.1 K N π v).1.1).2.2.2.2.2.2.2 ⟨y, ne, f⟩).2.2.2.2.1 y
      ((Representation.mem_invariants _ _).2 fun u => f u u.2) j l

variable [NeZero N] [IsTotallyComplex K] {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GLq K N) W} {wt : (K →+* ℂ) → Fin N → ℤ}
  {π : AutomorphicRepresentationsGL.Cusp K (Fin N)}

lemma exists_mat (hw : ArtinGalois.RCt.IsWt wt ρ) : ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (M : GLq K N →* Matrix δ δ ℂ), ArtinGalois.RCt.IsAlgebraicRepresentationGL M ∧
    ∃ e : W ≃ₗ[ℂ] δ → ℂ, ∀ γ x, e (ρ γ x) = AutomorphicCohomology.matRep M γ (e x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos N)
  obtain ⟨l, M, -, -, alg, -, e⟩ := ArtinGaloisProofs.t5_a2i.wt_red ArtinGaloisProofs.CohomologyOccurrenceReduction.inGt.1 hw
  exact ⟨_, _, _, M, alg, e⟩

lemma not_isoS (sat : ∀ v ∉ V, Sat (π.loc v) (Q v)) {θ : AutomorphicCohomology.TS V N →ₐ[ℂ] ℂ} (e : ∀ x, θ (.X x) = eigs N V Q x) : ¬ ArtinGalois.RCt.IsIsobaricSystem N 2 V (AutomorphicCohomology.heckeEigensystemOfHom θ) :=
  ArtinGaloisProofs.NonEisensteinSystem.core (NeZero.pos N) π V _ fun v hv => ⟨fun _ m => by obtain rfl := Multiset.mem_singleton.1 m; exact (sat v hv).1, fun j m => by
    have l := Finset.mem_Icc.1 m
    rw [AutomorphicCohomology.heckeEigensystemOfHom, dif_pos ⟨hv, l⟩, e]
    simpa [AutomorphicTensorProduct.satI, eigs, Nat.sub_add_cancel l.1] using (sat v hv).2 j m⟩

variable (h : IsAct a)
include h

lemma levG : ArtinGalois.RCt.IsLevelOutsideGL (AutomorphicCohomology.principalLevel₂ N r) V := ArtinGaloisProofs.ParameterInduction.principalLevel_isLevel UnitaryTraceFormula.os0 (lev_zero h)

lemma sat (l : ArtinGalois.RCt.LocEig a (MvPolynomial.aeval (value S V ξ Q)) π) (v) (hv : v ∉ V) : Sat (π.loc v) (Q v) := by
  obtain ⟨s, -, e⟩ := GaloisLifts.Classicality₂.BalancedEigensystem.sph_of (NeZero.pos N) (levG h) l hv
  refine ⟨s, fun j m => ?_⟩
  obtain ⟨t, ht, q⟩ := exists_sph ξ Q h v hv j m
  exact q.symm.trans (e j (Finset.mem_Icc.1 m).2 t ht)

lemma hasChr (l : ArtinGalois.RCt.LocEig a (MvPolynomial.aeval (value S V ξ Q)) π) (v) (hv : v ∈ S) : HasChr (π.loc v).π (ξ v) := by
  obtain ⟨y, ne, f, e⟩ := l v
  refine ⟨r v, (h.lev v).2 hv, y, ne, fun k m => (f k (loc_mem.2 m)).trans (one_smul ℂ y), fun t => ?_⟩
  rw [e (.X (.inr ⟨⟨v, hv⟩, t⟩)) _ (by rw [← dbl_loc]; exact h.dom ⟨v, hv⟩ t), MvPolynomial.aeval_X]; rfl

variable (hw : ArtinGalois.RCt.IsWt wt ρ)
include hw

theorem finite (k) : FiniteDimensional ℂ (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ K N) k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos N)
  obtain ⟨hwd, gn, -⟩ := ArtinGaloisProofs.CohomologyOccurrenceReduction.inGt
  obtain ⟨l, M, uni, -, -, -, e, he⟩ := ArtinGaloisProofs.t5_a2i.wt_red hwd hw
  obtain ⟨_, _, ex⟩ := gn K n
  obtain ⟨u⟩ := ex l uni
  obtain ⟨f⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds a ρ _ (rationalToAdelicGL₅ K _) e he k
  exact finite_of (.of_equiv (@ArtinGaloisProofs.x2fin.finitelySpanned_cohomology_productLevel K _ _ n l ‹_› ‹_› u _ _ _ _ a rfl V (levG h) _ (_) (_) M k) f)

variable (ξ) in
theorem boundary_vanishes_at_eigensystem (sat : ∀ v ∉ V, Sat (π.loc v) (Q v)) {σ : Finset ℕ} (hσ : ∃ j ∈ σ, 0 < j ∧ j < N) (k) :
    ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (MvPolynomial.aeval (R := ℂ) (value S V ξ Q))) (AutomorphicCohomology.coefficientCohomology a (ρ.comp (AutomorphicCohomology.standardParabolic K N σ).subtype) ((rationalToAdelicGL₅ K N).comp (AutomorphicCohomology.standardParabolic K N σ).subtype) k) := by
  obtain ⟨δ, _, _, M, alg, e, he⟩ := exists_mat hw
  obtain ⟨b, hb⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act (AutomorphicCohomology.principalLevel₂ N r) V ⟨(levG h).prod, (levG h).ker⟩
  refine dies_of_dies_comp_aeval a b (fun x => .X (.inl x)) (fun x => ⟨_, h.sph x, hb x⟩) (AutomorphicCohomology.matRep (M.comp (AutomorphicCohomology.standardParabolic K N σ).subtype)) e (fun γ => he γ.1) ?_
  exact (ArtinGalois.RCt.parDAll_holds K N (NeZero.pos N)).2 σ hσ V r b δ M _ k (lev_zero h) hb alg
    (not_isoS sat fun x => by rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl)

theorem occurs (w : π.Wt wt) (sat : ∀ v ∉ V, Sat (π.loc v) (Q v)) {y : ∀ v, (π.loc v).Y} (hy : ∀ v, IsVec (π.loc v).π S ξ (r v) (y v)) :
    ∃ k ≤ AutomorphicCohomology.cohomologyBottomDegree K N + AutomorphicCohomology.lz K N, characterEigenspaceDim (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ K N) k) (MvPolynomial.aeval (value S V ξ Q)) ≠ 0 := by
  obtain ⟨k, x, -, le, ne, e⟩ := ArtinGaloisProofs.CohomologyOccurrenceReduction.a2i K N wt W ρ _ V _ a (NeZero.pos N) hw (levG h) π y w
    fun v => ⟨(hy v).ne, fun z m => ((hy v).fix z (loc_mem.1 m)).trans (one_smul ℂ _).symm⟩
  refine ⟨k, le, cdim_ne_zero_of_eigenvector (finite h hw k) ne (smul_of_X ?_)⟩
  rintro (⟨v, j⟩ | ⟨v, t⟩)
  · refine e _ v.1 _ _ ?_ ((sph_eig π (hy v).ne (fun k m => (hy v).fix k ?_) (j := j + 1) j.2).trans
      (congrArg (· • y v) ((sat v v.2).2 _ (Finset.mem_Icc.2 ⟨Nat.succ_pos _, j.2⟩)).symm))
    · rw [← dbl_loc]; exact h.sph (v, j)
    · rw [lev_zero h v v.2]; exact (UnitaryTraceFormula.os0 K v N).2.2.2.2.1.ge m
  · exact e _ v.1 _ _ (by rw [← dbl_loc]; exact h.dom v t) ((hy v).eig v.2 t)

theorem cusp (bal : ∃ w, ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N fun v => heckeEigenvalue₂ v (Q v)) {k} (le : AutomorphicCohomology.cohomologyBottomDegree K N + AutomorphicCohomology.lz K N ≤ k)
    (ne : characterEigenspaceDim (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ K N) k) (MvPolynomial.aeval (value S V ξ Q)) ≠ 0) :
    ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin N), π.Wt wt ∧ ArtinGalois.RCt.LocEig a (MvPolynomial.aeval (value S V ξ Q)) π := by
  choose! s sph e using exists_sph ξ Q h
  refine (GaloisLifts.Classicality₂.BalancedEigensystem.weightBalancedTopDegreeCuspidal_holds K N (NeZero.pos N) wt W ρ _ V _ a _ s k hw (levG h) sph (not_dies_ker_of_cdim_ne_zero ne)
    (bal.imp fun w b n ω pos rk ra ev => b n ω pos rk ra ?_) le).2
  filter_upwards [ev, V.eventually_cofinite_notMem] with v ⟨u, A, c, q, B⟩ hv
  exact ⟨u, A, c, fun j m => (e v hv j m).symm.trans (q j m), B⟩

theorem bound (w : π.Wt wt) (l : ArtinGalois.RCt.LocEig a (MvPolynomial.aeval (value S V ξ Q)) π) {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (wild : ∀ v, v ∈ S ↔ (p : 𝓞 K) ∈ v.asIdeal)
    (slope : ∀ v ∈ S, ∃ m : Fin N → ℤ, StrictMono m ∧ ∀ i u, ∃ c, ‖c‖ = 1 ∧ ξ v i u = ι c * (‖u.1‖ : ℂ) ^ m i) (s : Finset ℕ) :
    ∑ k ∈ s, characterEigenspaceDim (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ K N) k) (MvPolynomial.aeval (value S V ξ Q)) ≤ 2 ^ AutomorphicCohomology.lz K N := by
  choose f mem ind using fun k => exists_indep (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ K N) k) (MvPolynomial.aeval (value S V ξ Q))
  have ex (v) (hv : ThetaMeasures.Above p v) (e : Fin N → ℤ) (m : Monotone e) : ∃ t, a.op t - ThetaMeasures.ut N r v e ∈ (AutomorphicCohomology.principalLevel₂ N r).ideal ∧
      MvPolynomial.aeval (value S V ξ Q) t = ∏ i, ξ v i (SymplecticTransfer.unif v ^ e i) := by
    rw [ThetaMeasures.ut, show SymplecticTransfer.tμ N v e = Loc.diag fun i => SymplecticTransfer.unif v ^ e i from Units.ext rfl]
    refine ⟨_, h.dom ⟨v, (wild v).2 hv⟩ ⟨fun i => SymplecticTransfer.unif v ^ e i, fun i j le => ?_⟩, MvPolynomial.aeval_X ..⟩
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, SymplecticTransfer.norm_unif, inv_zpow']
    exact zpow_le_zpow_right₀ (one_lt v).le (neg_le_neg (m le))
  refine ThetaMeasures.betti_holds K N wt W ρ p r V _ a _ π ((NormedField.toAbsoluteValue (PadicAlgCl p)).comp (f := ι.symm.toRingHom) ι.symm.injective)
    (fun v i => (ξ v i).toHomUnits (SymplecticTransfer.unif v)) Fact.out (fun v n => Nat.eq_zero_of_not_pos fun q => n ((wild v).1 ((h.lev v).1 q))) (NeZero.pos N) hw w l
    (fun v m => h.le ((wild v).2 m)) (fun v hv j m => (exists_sph ξ Q h v hv j m).imp fun _ => And.left) (fun v hv e m => (ex v hv e m).imp fun _ => And.left)
    (fun v hv e m t ht => ?_) (fun x y => ?_) (fun v hv i j lt => ?_) s _ f (fun k _ => mem k) fun k _ => ind k
  · obtain ⟨u, hu, q⟩ := ex v hv e m
    obtain ⟨y, ne, -, eig⟩ := l v
    rw [ThetaMeasures.ut, dbl_loc] at ht hu
    exact (smul_left_injective ℂ ne ((eig _ _ ht).symm.trans (eig _ _ hu))).trans (q.trans (by simp))
  · show ‖ι.symm (x + y)‖ ≤ max ‖ι.symm x‖ ‖ι.symm y‖
    rw [map_add]; exact IsUltrametricDist.norm_add_le_max ..
  obtain ⟨m, mono, e⟩ := slope v ((wild v).2 hv)
  have q (i) : ‖ι.symm (ξ v i (SymplecticTransfer.unif v))‖ = ‖(Ideal.absNorm v.asIdeal : PadicAlgCl p)‖⁻¹ ^ m i := by
    obtain ⟨c, one, e⟩ := e i (SymplecticTransfer.unif v)
    rw [e, SymplecticTransfer.norm_unif]; simp [one, SymplecticTransfer.qv]
  have gt := NumberField.HeightOneSpectrum.one_lt_absNorm v
  refine (q i).trans_lt (lt_of_lt_of_eq (zpow_lt_zpow_right₀ (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (Nat.cast_ne_zero.2 (by omega)), ?_⟩) (mono lt)) (q j).symm)
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_natCast_lt_one_iff]
  have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hv)
  rw [Ideal.absNorm_span_natCast] at this
  obtain ⟨n, -, e⟩ := (Nat.dvd_prime_pow Fact.out).1 this
  exact e ▸ dvd_pow_self p (by rintro rfl; exact gt.ne' e)

end ArtinAllFields.EF.Sh.PatchedCuspForms.PrincipalSeriesHomology
