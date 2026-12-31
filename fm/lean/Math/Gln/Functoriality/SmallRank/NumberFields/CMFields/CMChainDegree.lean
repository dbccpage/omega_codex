import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.EigenformCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory PolarisedDeformation
open scoped Classical
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison
variable {F : Fld}

theorem fix_of {c : G} (hc : GreenbergWilesCohomology.Conj c) {a : Qb} (ha : a ∈ kp F) : c a = a := by
  have h := (IntermediateField.mem_inf.1 ha).2
  exact (IntermediateField.mem_fixedField_iff _ _).1 h c (Subgroup.subset_closure hc)

theorem sq_of {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc

theorem mem_realSubfield_of_conj_eq (h : CM (kp F) F) {c : G} (hc : GreenbergWilesCohomology.Conj c) {a : Qb} (ha : a ∈ F) (e : c a = a) : a ∈ kp F := by
  refine IntermediateField.mem_inf.2 ⟨ha, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
  have key : ∀ c' : G, GreenbergWilesCohomology.Conj c' → c' a = a := fun c' hc' => by
    have m : c' * c ∈ Gal F := h.two c' (mem_Gal.2 fun x hx => fix_of hc' hx) c
      (mem_Gal.2 fun x hx => fix_of hc hx) (h.cx c' hc') (h.cx c hc)
    have := mem_Gal.1 m a ha
    rwa [AlgEquiv.mul_apply, e] at this
  have : Subgroup.closure {c | GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G a :=
    (Subgroup.closure_le _).2 fun c' hc' => key c' hc'
  exact this hf

theorem tc [NumberField F] (h : CM (kp F) F) : IsTotallyComplex F := ⟨fun v => by
  rw [InfinitePlace.isComplex_iff]
  intro hr
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb v.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  refine h.cx c ⟨φ, hc⟩ (mem_Gal.2 fun x hx => φ.injective ?_)
  have e := hφ ⟨x, hx⟩
  have := RingHom.congr_fun hr ⟨x, hx⟩
  simp only [ComplexEmbedding.conjugate_coe_eq] at this
  rw [hc]
  exact (congrArg _ e).trans (this.trans e.symm)⟩

theorem cF (h : CM (kp F) F) {c : G} (hc : GreenbergWilesCohomology.Conj c) {a : Qb} (ha : a ∈ F) : c a ∈ F := by
  have cc : ∀ x, c (c x) = x := fun x => congr($(sq_of hc) x)
  have ck : c ∈ Gal (kp F) := mem_Gal.2 fun x hx => fix_of hc hx
  have hfix : ∀ g ∈ Gal F, g (c a) = c a := fun g hg => by
    have gk : g ∈ Gal (kp F) := mem_Gal.2 fun x hx => mem_Gal.1 hg x (h.le hx)
    have m : c * g * c ∈ Gal F := by
      by_contra n
      have m1 := h.two (c * g * c) ((Gal (kp F)).mul_mem ((Gal (kp F)).mul_mem ck gk) ck) c ck n (h.cx c hc)
      have e : c * g * c * c = c * g := by rw [mul_assoc, mul_assoc, sq_of hc, mul_one]
      rw [e] at m1
      have : c ∈ Gal F := by
        have := (Gal F).mul_mem m1 ((Gal F).inv_mem hg)
        simpa using this
      exact h.cx c hc this
    have := mem_Gal.1 m a ha
    simp only [AlgEquiv.mul_apply] at this
    have e := congrArg c this
    rwa [cc] at e
  have fd := h.fd
  have : IsGalois F Qb := inferInstance
  have := InfiniteGalois.fixedField_fixingSubgroup F
  rw [← this]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => hfix g hg

theorem two_basis (h : CM (kp F) F) : letI := (IntermediateField.inclusion h.le).toAlgebra
    Module.finrank (kp F) F = 2 := by
  letI := (IntermediateField.inclusion h.le).toAlgebra
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hc : GreenbergWilesCohomology.Conj c := hc
  have cc : ∀ x, c (c x) = x := fun x => congr($(sq_of hc) x)
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ F, c a ≠ a := by
    by_contra! n
    exact h.cx c hc (mem_Gal.2 n)
  have two0 : (2 : Qb) ≠ 0 := two_ne_zero
  set d : Qb := a - c a with hd
  have cd : c d = -d := by rw [hd, map_sub, cc]; ring
  have d0 : d ≠ 0 := sub_ne_zero.2 fun e => hne e.symm
  have dF : d ∈ F := sub_mem ha (cF h hc ha)
  have co : ∀ (s : kp F) (f : F), ((s • f : F) : Qb) = (s : Qb) * f := fun s f => rfl
  let v : Fin 2 → F := ![1, ⟨d, dF⟩]
  have li : LinearIndependent (kp F) v := by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    have e1 : (s : Qb) + t * d = 0 := by
      have := congrArg (Subtype.val) e
      simpa [co] using this
    have e2 : (s : Qb) - t * d = 0 := by
      have := congrArg c e1
      rw [map_add, map_mul, fix_of hc s.2, fix_of hc t.2, cd, map_zero] at this
      linear_combination this
    have s0 : (s : Qb) = 0 := by
      have : 2 * (s : Qb) = 0 := by linear_combination e1 + e2
      exact (mul_eq_zero.1 this).resolve_left two0
    have t0 : (t : Qb) = 0 := by
      have : (t : Qb) * d = 0 := by rw [s0, zero_add] at e1; exact e1
      exact (mul_eq_zero.1 this).resolve_right d0
    exact ⟨Subtype.ext s0, Subtype.ext t0⟩
  have sp : ⊤ ≤ Submodule.span (kp F) (Set.range v) := fun b _ => by
    have hb : (b : Qb) ∈ F := b.2
    have hcb := cF h hc hb
    have hx : ((b : Qb) + c b) / 2 ∈ kp F := by
      refine mem_realSubfield_of_conj_eq h hc (div_mem (add_mem hb hcb) (ofNat_mem F 2)) ?_
      rw [map_div₀, map_add, cc, map_ofNat]; ring
    have hy : ((b : Qb) - c b) / (2 * d) ∈ kp F := by
      refine mem_realSubfield_of_conj_eq h hc (div_mem (sub_mem hb hcb) (mul_mem (ofNat_mem F 2) dF)) ?_
      rw [map_div₀, map_sub, cc, map_mul, cd, map_ofNat]
      field_simp
      ring
    have e : b = (⟨_, hx⟩ : kp F) • v 0 + (⟨_, hy⟩ : kp F) • v 1 := by
      apply Subtype.ext
      show (b : Qb) = ((b : Qb) + c b) / 2 * 1 + ((b : Qb) - c b) / (2 * d) * d
      field_simp
      ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  simpa using Module.finrank_eq_card_basis (Module.Basis.mk li sp)

theorem cm_of [NumberField F] (h : CM (kp F) F) : IsCMField F := by
  letI := (IntermediateField.inclusion h.le).toAlgebra
  have := h.tr.2
  have := tc h
  have : Algebra.IsQuadraticExtension (kp F) F := ⟨two_basis h⟩
  exact IsCMField.ofCMExtension (kp F) F

theorem rank_of [NumberField F] (h : CM (kp F) F) : Module.finrank ℚ (kp F) = Fintype.card (AutomorphicRepresentationsGL.CP F) := by
  letI := (IntermediateField.inclusion h.le).toAlgebra
  have := h.tr.1
  have := tc h
  have : IsScalarTower ℚ (kp F) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e := Module.finrank_mul_finrank ℚ (kp F) F
  rw [two_basis h] at e
  have e2 : Module.finrank ℚ F = 2 * InfinitePlace.nrComplexPlaces F := IsTotallyComplex.finrank ..
  have e' : InfinitePlace.nrComplexPlaces F = Fintype.card (AutomorphicRepresentationsGL.CP F) := by
    unfold InfinitePlace.nrComplexPlaces
    simp only [Fintype.card_eq_nat_card]
  omega

end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
section
open scoped Classical
open TameTaylorWilesSystems Matrix
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison
section gen
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {a : ℕ}

theorem diag_mem (b : Fin a → ℕ) (g : Gv v a) (t s : Fin a → Fv v) (h1 : g.val = diagonal t) (h2 : (g⁻¹).val = diagonal s)
    (ht : ∀ i, Valued.v (t i) = 1) (hs : ∀ i, Valued.v (s i) = 1) : g ∈ Par v b := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j hb => ?_⟩
  · rw [h1, h2]
    by_cases e : i = j
    · subst e; simp [ht, hs]
    · simp [diagonal_apply_ne _ e]
  · have e : i ≠ j := fun e => by subst e; exact lt_irrefl _ hb
    rw [h1, diagonal_apply_ne _ e]
    simp

theorem unif_quot {ϖ ϖ' : (Fv v)ˣ} (h : Unif ϖ) (h' : Unif ϖ') (b : Fin a → ℕ) (S : Finset (Fin a)) :
    (diagonalPowerOnSet ϖ' S)⁻¹ * diagonalPowerOnSet ϖ S ∈ Par v b := by
  have val : ∀ {p p' : (Fv v)ˣ}, Unif p → Unif p' → ∀ i : Fin a, Valued.v
      (((p' ^ (-(if i ∈ S then (1 : ℤ) else 0)) : (Fv v)ˣ) : Fv v) * ((p ^ (if i ∈ S then (1 : ℤ) else 0) : (Fv v)ˣ) : Fv v)) = 1 := fun {p p'} hp hp' i => by
    by_cases m : i ∈ S
    · simp only [m, if_true, _root_.zpow_neg, zpow_one, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
      rw [hp, hp']
      simp
      all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
    · simp [m]
  refine diag_mem b _ (fun i => ((ϖ' ^ (-(if i ∈ S then (1 : ℤ) else 0)) : (Fv v)ˣ) : Fv v) * ((ϖ ^ (if i ∈ S then (1 : ℤ) else 0) : (Fv v)ˣ) : Fv v))
    (fun i => ((ϖ ^ (-(if i ∈ S then (1 : ℤ) else 0)) : (Fv v)ˣ) : Fv v) * ((ϖ' ^ (if i ∈ S then (1 : ℤ) else 0) : (Fv v)ˣ) : Fv v)) ?_ ?_ (val h h') (val h' h)
  · show (diagonalPowerOnSet ϖ' S)⁻¹.val * (diagonalPowerOnSet ϖ S).val = _
    show diagonal _ * diagonal _ = _
    rw [diagonal_mul_diagonal]
  · rw [_root_.mul_inv_rev, inv_inv]
    show (diagonalPowerOnSet ϖ S)⁻¹.val * (diagonalPowerOnSet ϖ' S).val = _
    show diagonal _ * diagonal _ = _
    rw [diagonal_mul_diagonal]

theorem hecke_diagonalPowerOnSet_indep_uniformizer {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gv v a) M) (b : Fin a → ℕ) (U : Subgroup (Gv v a))
    {ϖ ϖ' : (Fv v)ˣ} (h : Unif ϖ) (h' : Unif ϖ') (S : Finset (Fin a)) {y : M}
    [Finite (U ⧸ cap U (Par v b) (diagonalPowerOnSet ϖ' S))] (hy : ∀ k ∈ Par v b, ρ k y = y) :
    hkR ρ U (Par v b) 1 (diagonalPowerOnSet ϖ S) y = hkR ρ U (Par v b) 1 (diagonalPowerOnSet ϖ' S) y := by
  have m := unif_quot h h' b S
  have e : diagonalPowerOnSet ϖ S = diagonalPowerOnSet ϖ' S * ((diagonalPowerOnSet ϖ' S)⁻¹ * diagonalPowerOnSet ϖ S) := by group
  rw [e]
  exact heckeOperator_mul_of_fixed ρ U _ _ _ m (hy _ m)

theorem unif_unif (w : AdelicSymplecticBasics.Pl K) : Unif (SymplecticTransfer.unif w) :=
  (GT.Loc.unif_iff' _).1 ((GT.Loc.unif_iff _).2 (SymplecticTransfer.norm_unif w))
end gen
theorem heckeElement_two_eq_diagonalPowerOnSet {K : Type} [Field K] [NumberField K] (w : AdelicSymplecticBasics.Pl K) : UnitaryTraceFormula.tk w 2 1 = diagonalPowerOnSet (SymplecticTransfer.unif w) (firstS 2 1) := by
  apply Units.ext
  show diagonal _ = diagonal _
  congr 1
  funext i
  simp [firstS]

theorem sph_eig (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hh : UnitaryTraceFormula.HeckePreservesSpherical) (lo : UnitaryTraceFormula.LocalTraceProperties) {E : CharactersWithLocalConditions.Fld} [NumberField E] (w : AdelicSymplecticBasics.Pl E) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) w))
    (g : ρ.Good) (s : ρ.Sph) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) {y : ρ.Y} (hy : ∀ k ∈ Kx w 2, ρ.π k y = y) :
    hkR ρ.π (Kx w 2) (Kx w 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) y = UnitaryTraceFormula.ev w 2 1 (AutomorphicTensorProduct.sat ρ) • y := by
  have f1 := (ParahoricHeckeTheory.finIdx E w 2 (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet (SymplecticTransfer.unif w) (firstS 2 1))).1
  have f2 : Finite (Kx w 2 ⧸ cap (Kx w 2) (Kx w 2) (diagonalPowerOnSet (SymplecticTransfer.unif w) (firstS 2 1))) := f1
  rw [hecke_diagonalPowerOnSet_indep_uniformizer ρ.π (fun _ => 0) (Kx w 2) hϖ (unif_unif w) _ hy, heckeOperator_eq_hk_of_fixed ρ (Kx w 2) _ hy, ← heckeElement_two_eq_diagonalPowerOnSet, UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  have hy' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), ρ.π k y = y := fun k hk => hy k (by rwa [UnitaryFormTowers.maximalCompact_eq_integralGL₃])
  have L := (lo o hh E 2 w (by norm_num) ρ g).2.2.2.2.2.2.2 s
  exact L.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun k => hy' k k.2) 1 (by norm_num)

theorem card_sat (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hh : UnitaryTraceFormula.HeckePreservesSpherical) (lo : UnitaryTraceFormula.LocalTraceProperties) {E : CharactersWithLocalConditions.Fld} [NumberField E] (w : AdelicSymplecticBasics.Pl E) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) w))
    (g : ρ.Good) (s : ρ.Sph) : (AutomorphicTensorProduct.sat ρ).card = 2 := ((lo o hh E 2 w (by norm_num) ρ g).2.2.2.2.2.2.2 s).1

theorem ev_two {E : CharactersWithLocalConditions.Fld} [NumberField E] (w : AdelicSymplecticBasics.Pl E) (s : Multiset ℂ) :
    UnitaryTraceFormula.ev w 2 1 s = ((√(SymplecticTransfer.qv w) : ℝ) : ℂ) * s.sum := by
  have hq : (0 : ℝ) ≤ SymplecticTransfer.qv w := (SymplecticTransfer.residueCard_pos₃ w).le
  have e : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((1 * (2 - 1) : ℕ) : ℂ) / 2) = ((√(SymplecticTransfer.qv w) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq]
    norm_num
  rw [UnitaryTraceFormula.ev, e]
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem hp2_c1 {K : CharactersWithLocalConditions.Fld} [NumberField K] (π : AutomorphicRepresentationsGL.Cusp K (Fin 2)) (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal)
    (h : (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).card = 2) :
    (TotallyRealModularity.hp2 π P hP).coeff 1 = -(((√(GaloisComparison.qq K P) : ℝ) : ℂ) * (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).sum) := by
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.1 h
  unfold TotallyRealModularity.hp2
  rw [e]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  have k : ∀ a b : ℂ, ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).coeff 1 = -(a + b) := fun a b => by
    rw [show (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) by
        rw [Polynomial.C_add, Polynomial.C_mul]; ring]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, Polynomial.coeff_C]
    simp
  rw [k]
  ring
end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
section
open scoped Classical
open TameTaylorWilesSystems
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}

theorem fin_J (D : Finset (TameTaylorWilesSystems.Pl F)) (w : TameTaylorWilesSystems.Pl F) (δ : Gv w 2) : Finite (DerivedPatching.IwahoriLevelOn D w ⧸ cap (DerivedPatching.IwahoriLevelOn D w) (DerivedPatching.IwahoriLevelOn D w) δ) := by
  by_cases h : w ∈ D
  · have e : DerivedPatching.IwahoriLevelOn D w = IwahoriSubgroup₃ w 2 := if_pos h
    rw [e]
    exact (ParahoricHeckeTheory.finIdx F w 2 _ _ δ).1
  · have e : DerivedPatching.IwahoriLevelOn D w = Kx w 2 := if_neg h
    rw [e]
    exact (ParahoricHeckeTheory.finIdx F w 2 _ _ δ).1

theorem psi_one (w : TameTaylorWilesSystems.Pl F) (g : Gv w 2) : DerivedPatching.psi w (1 : TameTaylorWilesSystems.Fv w → ℂ) g = 1 := by
  simp [DerivedPatching.psi, chB, Fin.prod_univ_two]

theorem psi_fun (w : TameTaylorWilesSystems.Pl F) : DerivedPatching.psi w (1 : TameTaylorWilesSystems.Fv w → ℂ) = 1 := funext fun g => psi_one w g

theorem iwahori_le_integralGL₁₃ (w : TameTaylorWilesSystems.Pl F) : IwahoriSubgroup₃ w 2 ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  refine Subgroup.closure_mono fun g h => ⟨h.1, fun i j hb => ?_⟩
  exact (lt_irrefl _ hb).elim

theorem lev_J (D : Finset (TameTaylorWilesSystems.Pl F)) : ArithmeticGroupCohomology.IsLev (DerivedPatching.IwahoriLevelOn D) := by
  refine ⟨fun w => ?_, D.finite_toSet.subset fun w h => ?_⟩
  · unfold DerivedPatching.IwahoriLevelOn
    split_ifs
    · exact ⟨A2.par_open _, iwahori_le_integralGL₁₃ w⟩
    · exact ⟨A2.par_open _, (UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := w) (a := 2)).le⟩
  · by_contra m
    exact h ((if_neg m).trans UnitaryFormTowers.maximalCompact_eq_integralGL₃)

theorem triv_L {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} (Y : DerivedPatching.PGL2IwahoriSystem ℂ D 1 I ϖ) :
    Y.L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D)) := by
  obtain ⟨⟨K, χ⟩, hK, hχ, a, hop⟩ := Y
  dsimp only at hK hχ
  subst hK
  have e : χ = 1 := by
    ext ⟨x, hx⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hx
    have := hχ g hg hx
    rw [this]
    simp [psi_one]
  subst e
  rfl

theorem loc_u (w : TameTaylorWilesSystems.Pl F) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) w)) {ϖ ϖ' : (TameTaylorWilesSystems.Fv w)ˣ} (h : Unif ϖ) (h' : Unif ϖ') {y : ρ.Y} {c : ℂ}
    (hy : ∀ z ∈ IwahoriSubgroup₃ w 2, ρ.π z y = y) (he : hkR ρ.π (IwahoriSubgroup₃ w 2) (IwahoriSubgroup₃ w 2) 1 (diagonalPowerOnSet ϖ' (firstS 2 1)) y = c • y) :
    hkR ρ.π (IwahoriSubgroup₃ w 2) (IwahoriSubgroup₃ w 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) y = c • y := by
  have := (ParahoricHeckeTheory.finIdx F w 2 (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ' (firstS 2 1))).1
  have f : Finite (IwahoriSubgroup₃ w 2 ⧸ cap (IwahoriSubgroup₃ w 2) (IwahoriSubgroup₃ w 2) (diagonalPowerOnSet ϖ' (firstS 2 1))) := this
  rw [hecke_diagonalPowerOnSet_indep_uniformizer ρ.π (fun i => i.val) _ h h' _ hy]
  exact he

theorem ex_y (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hh : UnitaryTraceFormula.HeckePreservesSpherical) (lo : UnitaryTraceFormula.LocalTraceProperties) {U : Set (Ideal CharactersWithLocalConditions.Zb)} {I : Set (TameTaylorWilesSystems.Pl F)}
    {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {u : I → ℂ} (hUnd : DerivedPatching.IsPlacesUnder U D) (hϖ : ∀ w, Unif (ϖ w))
    (hLev : ModularityOverCMFields.Lev U π) (hH : DerivedPatching.Hke D π u) (w : TameTaylorWilesSystems.Pl F) :
    ∃ y : (π.loc w).Y, y ≠ 0 ∧ (∀ z ∈ DerivedPatching.IwahoriLevelOn D w, (π.loc w).π z y = y) ∧ ∀ hw : w ∈ I,
      hkR (π.loc w).π (DerivedPatching.IwahoriLevelOn D w) (DerivedPatching.IwahoriLevelOn D w) 1 (diagonalPowerOnSet (ϖ w) (firstS 2 1)) y = u ⟨w, hw⟩ • y := by
  have good : (π.loc w).Good := (LocalCoefficients.locF_holds F 2 π w).1.1
  by_cases hD : w ∈ D
  · have hJ : DerivedPatching.IwahoriLevelOn D w = IwahoriSubgroup₃ w 2 := if_pos hD
    rw [hJ]
    obtain ⟨P, hPU, hO⟩ := (hUnd w).1 hD
    by_cases hI : w ∈ I
    · have hP := hO.1
      have h1 : ModularityOverCMFields.UEig π P hP (u ⟨w, hI⟩) := by
        have h1 := hH ⟨w, hI⟩ P hO
        rwa [if_pos hD] at h1
      have e := S1.place_eq_of_over hO hP
      subst e
      obtain ⟨ϖ', y, h', y0, hy, he⟩ := h1
      have hy' : ∀ z ∈ IwahoriSubgroup₃ (PolarisedDeformation.pt F P hP).v 2, (π.loc (PolarisedDeformation.pt F P hP).v).π z y = y := fun z hz =>
        (S1.mem_Iso.1 hy z hz).trans (one_smul ℂ y)
      refine ⟨y, y0, hy', fun hw => ?_⟩
      exact loc_u _ _ (hϖ _) h' hy' he
    · obtain ⟨hP, y, y0, hy⟩ := hLev.2.2 P hPU
      have e := S1.place_eq_of_over hO hP
      subst e
      exact ⟨y, y0, fun z hz => hy z (A2.iwahoriSubgroup_le_iwahoriSubgroup hz), fun hw => absurd hw hI⟩
  · have hJ : DerivedPatching.IwahoriLevelOn D w = Kx w 2 := if_neg hD
    rw [hJ]
    obtain ⟨P, hO⟩ := A2.exists_prime_over_place₂ w
    have hPU : P ∉ U := fun m => hD ((hUnd w).2 ⟨P, m, hO⟩)
    obtain ⟨hP, s⟩ := hLev.2.1 P hO.1 hPU
    have e := S1.place_eq_of_over hO hP
    subst e
    obtain ⟨y, y0, hy⟩ := id s
    have hy' : ∀ z ∈ Kx (PolarisedDeformation.pt F P hP).v 2, (π.loc (PolarisedDeformation.pt F P hP).v).π z y = y := fun z hz =>
      hy z (by rwa [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hz)
    refine ⟨y, y0, hy', fun hw => ?_⟩
    rw [sph_eig o hh lo _ _ good s (hϖ _) hy']
    refine (congrArg (· • y) (ev_two (E := F) (PolarisedDeformation.pt F P hP).v _)).trans ?_
    have h1 := hH ⟨_, hw⟩ P hO
    rw [if_neg hD, hp2_c1 π P hO.1 (card_sat o hh lo _ _ good s)] at h1
    have e2 : SymplecticTransfer.qv (PolarisedDeformation.pt F P hP).v = (GaloisComparison.qq F P : ℝ) := by
      have q := SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := F) hO
      exact_mod_cast q.symm
    have e3 : ((√(SymplecticTransfer.qv (PolarisedDeformation.pt F P hP).v) : ℝ) : ℂ) = ((√(GaloisComparison.qq F P : ℝ) : ℝ) : ℂ) :=
      congrArg (fun t : ℝ => ((√t : ℝ) : ℂ)) e2
    exact congrArg (· • y) ((congrArg (· * _) e3).trans (neg_inj.1 h1))
end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
section
open scoped Classical
open TameTaylorWilesSystems
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}

theorem cmp_loc (w : TameTaylorWilesSystems.Pl F) (x : Gv w 2) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : TameTaylorWilesSystems.Pl F} (h : w' ≠ w) (x : Gv w 2) : ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem loc_mem (J : ∀ w : TameTaylorWilesSystems.Pl F, Subgroup (Gv w 2)) {w : TameTaylorWilesSystems.Pl F} {x : Gv w 2} (h : x ∈ J w) : ArithmeticGroupCohomology.localToAdelicPGL w x ∈ ArithmeticGroupCohomology.prodSubgroupPGL J := by
  refine Subgroup.mem_map.2 ⟨ArithmeticGroupCohomology.localToAdelicGL w x, Subgroup.mem_iInf.2 fun w' => ?_, rfl⟩
  rw [Subgroup.mem_comap]
  by_cases e : w' = w
  · subst e
    rwa [cmp_loc]
  · rw [cmp_loc_ne e]
    exact one_mem _

theorem gen_mem (J : ∀ w : TameTaylorWilesSystems.Pl F, Subgroup (Gv w 2)) {w : TameTaylorWilesSystems.Pl F} {x : Gv w 2} (h : x ∈ J w) :
    MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w x) (1 : ℂ) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL J)).ideal :=
  Ideal.subset_span ⟨⟨_, loc_mem J h⟩, by
    simp [ArithmeticGroupCohomology.Level.triv, MonoidAlgebra.one_def]
    rfl⟩

theorem sing_sub (J : ∀ w : TameTaylorWilesSystems.Pl F, Subgroup (Gv w 2)) {w : TameTaylorWilesSystems.Pl F} (g : Gv w 2) {k k' : Gv w 2} (h : k ∈ J w) (h' : k' ∈ J w) :
    MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w (g * k)) (1 : ℂ) - MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w (g * k')) 1 ∈
      (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL J)).ideal := by
  have e : MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w (g * k)) (1 : ℂ) - MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w (g * k')) 1 =
      MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w g) 1 * ((MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w k) 1 - 1) - (MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicPGL w k') 1 - 1)) := by
    simp [mul_sub, MonoidAlgebra.single_mul_single, map_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ (sub_mem (gen_mem J h) (gen_mem J h'))

theorem orbit_eq {w : TameTaylorWilesSystems.Pl F} (J : Subgroup (Gv w 2)) (t : Gv w 2) :
    MulAction.orbit J (t : Gv w 2 ⧸ J) = Set.range (doubleCosetMap J t) := by
  rw [range_doubleCosetMap]
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

theorem hecke_sub_doubleCoset_mem_ideal (J : ∀ w : TameTaylorWilesSystems.Pl F, Subgroup (Gv w 2)) {w : TameTaylorWilesSystems.Pl F} (t k : Gv w 2) (hk : k ∈ J w) [Finite (J w ⧸ cap (J w) (J w) t)] :
    DerivedPatching.hkE w (J w) 1 (t * k) - ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicPGL w) (J w) t ∈ (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL J)).ideal := by
  have := Fintype.ofFinite (J w ⧸ cap (J w) (J w) t)
  unfold DerivedPatching.hkE ArithmeticGroupCohomology.dbl
  rw [cap_unit _ _ _ _ hk, orbit_eq, finsum_mem_range (doubleCosetMap_injective _ t), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_sub_distrib]
  refine sum_mem fun x _ => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (J w) ((x.out : J w) * t : Gv w 2)
  have e' : Quotient.out (doubleCosetMap (J w) t x) = (x.out : J w) * t * h := e
  rw [e']
  have := sing_sub J (((x.out : J w) : Gv w 2) * t) hk h.2
  simp only [Pi.one_apply]
  rw [← mul_assoc ((x.out : J w) : Gv w 2) t k]
  exact this

theorem sph_mem {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : Unif ϖ) {m : MonoidAlgebra ℂ (ArithmeticGroupCohomology.PGa F)}
    (h : m - DerivedPatching.hkE w (DerivedPatching.IwahoriLevelOn D w) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D))).ideal) :
    m - ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicPGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (UnitaryTraceFormula.tk w 2 1) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D))).ideal := by
  have hJ : DerivedPatching.IwahoriLevelOn D w = Kx w 2 := if_neg hw
  have hk : (UnitaryTraceFormula.tk w 2 1)⁻¹ * diagonalPowerOnSet ϖ (firstS 2 1) ∈ DerivedPatching.IwahoriLevelOn D w := by
    rw [hJ, heckeElement_two_eq_diagonalPowerOnSet]
    exact unif_quot hϖ (unif_unif w) _ _
  have := fin_J D w (UnitaryTraceFormula.tk w 2 1)
  have d := hecke_sub_doubleCoset_mem_ideal (DerivedPatching.IwahoriLevelOn D) (UnitaryTraceFormula.tk w 2 1) _ hk
  rw [mul_inv_cancel_left] at d
  have e : ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicPGL w) (DerivedPatching.IwahoriLevelOn D w) (UnitaryTraceFormula.tk w 2 1) = ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicPGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (UnitaryTraceFormula.tk w 2 1) := by
    rw [hJ, UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  rw [e] at d
  have := add_mem h d
  rwa [sub_add_sub_cancel] at this

theorem iwahori_le_iwahori₂ (w : TameTaylorWilesSystems.Pl F) : AutomorphicRepresentationsGL.Iw w 2 ≤ IwahoriSubgroup₃ w 2 := (Subgroup.closure_le _).2 fun g h => by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 h.1
  exact Subgroup.subset_closure ⟨fun i j => ⟨Valued.toNormedField.norm_le_one_iff.1 (h1 i j),
    Valued.toNormedField.norm_le_one_iff.1 (h2 i j)⟩, fun i j hb => Valued.toNormedField.norm_lt_one_iff.1 (h.2 i j hb)⟩

theorem hecke_poly_coeff_one_eq_neg (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hh : UnitaryTraceFormula.HeckePreservesSpherical) (lo : UnitaryTraceFormula.LocalTraceProperties) {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {w : TameTaylorWilesSystems.Pl F} {P : Ideal CharactersWithLocalConditions.Zb} (hO : Ov w P)
    {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : Unif ϖ) {y : (π.loc w).Y} (y0 : y ≠ 0) (hy : ∀ k ∈ Kx w 2, (π.loc w).π k y = y) {c : ℂ}
    (he : hkR (π.loc w).π (Kx w 2) (Kx w 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) y = c • y) : (TotallyRealModularity.hp2 π P hO.1).coeff 1 = -c := by
  have hP := hO.1
  have good : (π.loc w).Good := (LocalCoefficients.locF_holds F 2 π w).1.1
  have s : (π.loc w).Sph := ⟨y, y0, fun k hk => hy k (by rwa [UnitaryFormTowers.maximalCompact_eq_integralGL₃])⟩
  have ev1 := sph_eig o hh lo w _ good s hϖ hy
  have ec : UnitaryTraceFormula.ev w 2 1 (AutomorphicTensorProduct.sat (π.loc w)) = c := smul_left_injective ℂ y0 (ev1.symm.trans he)
  have e2 : SymplecticTransfer.qv w = (GaloisComparison.qq F P : ℝ) := by
    have q := SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := F) hO
    exact_mod_cast q.symm
  have ct := card_sat o hh lo w _ good s
  have c2 : c = ((√(GaloisComparison.qq F P : ℝ) : ℝ) : ℂ) * (AutomorphicTensorProduct.sat (π.loc w)).sum := by
    have := ec.symm.trans (ev_two (E := F) w _)
    rwa [e2] at this
  clear ev1 ec he hy y0 y s good e2
  have e := S1.place_eq_of_over hO hP
  subst e
  rw [hp2_c1 π P hO.1 ct]
  exact congrArg Neg.neg c2.symm
end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
