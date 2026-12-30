import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.UniformGrowth
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.ExteriorContraction
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum (GiN ιN SymmetricSpaceGL₂ GeneralLinearDatum₂ fN δN loI)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel Form IsEquivariantForm Frm)
open TwistedTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open TwistedTraceFormula.S.PolynomialDegreeBounds AutomorphicCohomology.PolynomialEntryFamilies
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem polynomialDegree_entry (w : AutomorphicRepresentationsGL.CP E) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => (k.1.1.2 w).val a b := by
  have h := (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, false))).add
    (IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul Complex.I (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, true))))
  obtain ⟨P, p1, p2⟩ := h
  refine ⟨P, p1, fun k => ?_⟩
  rw [← p2 k]
  simp only [cK, kx]
  rw [mul_comm]
  exact (Complex.re_add_im _).symm
theorem polynomialDegree_conj_entry (w : AutomorphicRepresentationsGL.CP E) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => conj ((k.1.1.2 w).val a b) := by
  have h := (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, false))).add
    (IsPolynomialOfDegreeLE.isPolynomialOfDegreeLE_const_mul (-Complex.I) (IsPolynomialOfDegreeLE.var (c := cK E n) (.inr (w, a, b, true))))
  obtain ⟨P, p1, p2⟩ := h
  refine ⟨P, p1, fun k => ?_⟩
  rw [← p2 k]
  simp only [cK, kx]
  apply Complex.ext <;> simp
def kc (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) : GC (n + 1) := ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) 1 k.1.1 i
theorem compactComponent_eq₂ (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) :
    kc k i = ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i (k.1.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i)) := by
  simp [kc, ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply]
theorem compactComponent_val_apply₂ (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) (a b : Fin (n + 1)) :
    (kc k i).val a b = if (ArtinGalois.ArchimedeanStandardDatum.A0 E n).φ i = AutomorphicRepresentationsGL.coE (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i) then
      (k.1.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i)).val a b else conj ((k.1.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i)).val a b) := by
  rw [compactComponent_eq₂]
  unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
  split_ifs <;> simp [UnitaryBaseChange.MatrixLatticeDatum.cj]
theorem kc1 (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => (kc k i).val a b := by
  simp only [compactComponent_val_apply₂]
  split_ifs
  exacts [polynomialDegree_entry _ a b, polynomialDegree_conj_entry _ a b]
theorem kc2 (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) (a b : Fin (n + 1)) : IsPolynomialOfDegreeLE (cK E n) 1 fun k => conj ((kc k i).val a b) := by
  simp only [compactComponent_val_apply₂]
  split_ifs
  · exact polynomialDegree_conj_entry _ a b
  · simpa using polynomialDegree_entry _ a b
theorem compactComponent_mem₂ (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) : kc k i ∈ (SymmetricComplexGL (n + 1)).K := by
  have h : k.1.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i) ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (n + 1)) := k.2.2.1 _
  show kc k i ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (n + 1))
  rw [AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact] at h ⊢
  rw [compactComponent_eq₂]
  unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
  split_ifs
  · exact h
  · set M := (k.1.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i)).val with hM
    show (M.map (starRingEnd ℂ))ᴴ * M.map (starRingEnd ℂ) = 1
    have e : (M.map (starRingEnd ℂ))ᴴ = Mᴴ.map (starRingEnd ℂ) := by
      ext a b; simp [Matrix.conjTranspose_apply]
    rw [e, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
theorem cd (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) : IsLinearCompactParametrisation (cK E n) fun k => (kc k i)⁻¹ := by
  have hi : ∀ k a b, ((kc k i)⁻¹).val a b = conj ((kc k i).val b a) := fun k a b => by
    rw [C.MatrixEntryBounds₄.inv_eq_conjTranspose_of_mem_KU (compactComponent_mem₂ k i)]; rfl
  refine ⟨fun k => inv_mem (compactComponent_mem₂ k i), fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · simpa only [hi] using kc2 i b a
  · simpa only [hi, Complex.conj_conj] using kc1 i b a
  · simpa only [inv_inv] using kc1 i a b
  · simpa only [inv_inv] using kc2 i a b
def yS (S : Finset (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear := fun i => if i ∈ S then kc k i else 1
theorem partialProduct_empty₂ (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : yS ∅ k = 1 := funext fun i => by simp [yS]
theorem partialProduct_insert₂ {S : Finset (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I} {i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I} (hi : i ∉ S) (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) :
    yS (insert i S) k = yS S k * Pi.mulSingle i (kc k i) := by
  funext j
  by_cases e : j = i
  · subst e; simp [yS, hi]
  · simp [yS, e]
theorem j1_univ (d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n) (k : CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : UnitaryBaseChange.Glob.j1 d.g (yS Finset.univ k) = k.1 := by
  apply (ArtinGalois.ArchimedeanStandardDatum.eH E n).injective
  refine ((ArtinGalois.ArchimedeanStandardDatum.eH E n).apply_symm_apply _).trans ?_
  refine Prod.ext ?_ ?_
  · funext i; simp [yS, kc, eH_fst_eq_eI]
  · have : k.1.2 = 1 := k.2.2.2
    simp [eH_snd_eq_symm_snd, this]
variable [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
abbrev FormEntryFunction₂ (u : GeneralLinearDatum₂ l) (ψ : Frm (GiN E n) (GfN E n) (ιN E n) (δN l)) (p : Finset (ιN E n) × δN l) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ :=
  fun x => ψ (u.d.g.e x) p
def yK (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : GiN E n := fun i => kc k i
theorem inv_mem_symmetricSpace_compact (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : (yK k)⁻¹ ∈ (SymmetricSpaceGL₂ E n).K :=
  (Sym.pi_mem_K _ _ _ _).2 fun i => inv_mem (compactComponent_mem₂ k i)
theorem adjoint_inv_polynomial_degree (p q : ιN E n) : IsPolynomialOfDegreeLE (cK E n) 2 fun k => (((SymmetricSpaceGL₂ E n).adp (yK k)⁻¹ p q : ℝ) : ℂ) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  by_cases h : i = j
  · subst h
    have e : ∀ k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1), (SymmetricSpaceGL₂ E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨i, b⟩ = Sy.adp (kc k i)⁻¹ a b := fun k =>
      (show (SymmetricSpaceGL₂ E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨i, b⟩ = Matrix.blockDiagonal' (fun i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I => Sy.adp (kc k i)⁻¹) ⟨i, a⟩ ⟨i, b⟩ from rfl).trans
        (Matrix.blockDiagonal'_apply_eq _ _ _ _)
    simp only [e]
    exact PD_two_adp (cd i) a b
  · have e : ∀ k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1), (SymmetricSpaceGL₂ E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨j, b⟩ = 0 := fun k =>
      (show (SymmetricSpaceGL₂ E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨j, b⟩ = Matrix.blockDiagonal' (fun i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I => Sy.adp (kc k i)⁻¹) ⟨i, a⟩ ⟨j, b⟩ from rfl).trans
        (Matrix.blockDiagonal'_apply_ne _ _ _ h)
    simp only [e]
    simpa using IsPolynomialOfDegreeLE.const (c := cK E n) 0 2
theorem coefficient_inv_polynomial_degree (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) : ∃ D : ℕ, ∀ P Q : fN l i, IsPolynomialOfDegreeLE (cK E n) D fun k =>
    (l.ξ i (kc k i)⁻¹ ⊗ₖ l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (kc k i)⁻¹)) P Q := by
  obtain ⟨D, hD⟩ := exists_isPolynomialOfDegreeLE_highestWeight_entries (l.hw i)
  obtain ⟨D', hD'⟩ := exists_isPolynomialOfDegreeLE_highestWeight_entries (l.hw' i)
  exact ⟨D + D', fun P Q => (hD _ _ _ _ (cd i) P.1 Q.1).mul (hD' _ _ _ _ (polynomial_entries_conj (cd i)) P.2 Q.2)⟩
theorem wPd (u : GeneralLinearDatum₂ l) : ∃ D : ℕ, ∀ p q : δN l, IsPolynomialOfDegreeLE (cK E n) D fun k => u.w.W (yK k)⁻¹ p q := by
  choose Di hDi using fun i => coefficient_inv_polynomial_degree (n := n) l i
  refine ⟨∑ i, Di i, fun p q => ?_⟩
  refine IsPolynomialOfDegreeLE.prod (c := cK E n) Finset.univ (D := Di) (f := fun i k => (u.c i).W (kc k i)⁻¹ (p i) (q i)) fun i _ => ?_
  have e : ∀ k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1), (u.c i).W (kc k i)⁻¹ (p i) (q i) =
      (l.ξ i (kc k i)⁻¹ ⊗ₖ l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (kc k i)⁻¹)) (p i) (q i) := fun k => by
    rw [u.cW, normDet (inv_mem (compactComponent_mem₂ k i))]
    simp
  simp only [e]
  exact hDi i _ _
def mK (u : GeneralLinearDatum₂ l) (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : Matrix (Finset (ιN E n) × δN l) (Finset (ιN E n) × δN l) ℂ :=
  (Lam ((SymmetricSpaceGL₂ E n).adp (yK k)⁻¹)).map Complex.ofReal ⊗ₖ u.w.W (yK k)⁻¹
theorem mPd (u : GeneralLinearDatum₂ l) : ∃ D : ℕ, ∀ P Q : Finset (ιN E n) × δN l, IsPolynomialOfDegreeLE (cK E n) D fun k => mK u k P Q := by
  obtain ⟨D, hD⟩ := wPd u
  exact ⟨_, fun P Q => (exteriorPower_polynomial_degree (fun k => (SymmetricSpaceGL₂ E n).adp (yK k)⁻¹) adjoint_inv_polynomial_degree P.1 Q.1).mul (hD P.2 Q.2)⟩
theorem transl (u : GeneralLinearDatum₂ l) {L : Level ℂ (GfN E n)} {ψ} (h : IsEquivariantForm u.w u.Γ L ψ) (x : GiN E n × GfN E n)
    (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : ψ (x.1 * yK k, x.2) = mK u k *ᵥ ψ x := by
  have e := h.eqK _ (inv_mem_symmetricSpace_compact k) (x.1 * yK k, x.2)
  simp only [mul_inv_cancel_right, Prod.mk.eta] at e
  exact e.symm
theorem eMul (u : GeneralLinearDatum₂ l) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) :
    u.d.g.e (a * k.1) = ((u.d.g.e a).1 * yK k, (u.d.g.e a).2) := by
  have h := j1_univ u.d k
  have e : yS Finset.univ k = yK k := funext fun i => by simp [yS, yK]
  rw [e] at h
  have e2 : u.d.g.e (u.d.g.j1 (yK k)) = (yK k, 1) := u.d.g.e.apply_symm_apply _
  rw [← h, map_mul, e2]
  exact Prod.ext rfl (mul_one _)
theorem zKt (u : GeneralLinearDatum₂ l) : ∃ dg : ℕ, ∀ (L : Level ℂ (GfN E n)) ψ, IsEquivariantForm u.w u.Γ L ψ →
    ∀ p, TwistedTraceFormula.S.KTd dg (FormEntryFunction₂ u ψ p) ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (TwistedTraceFormula.S.ArchimedeanMaximalCompactSet E (n + 1)) (FormEntryFunction₂ u ψ p) := by
  obtain ⟨D, hD⟩ := mPd u
  refine ⟨D, fun L ψ h p => ?_⟩
  have hP : TwistedTraceFormula.S.KTd D (FormEntryFunction₂ u ψ p) := fun a => by
    have h1 : IsPolynomialOfDegreeLE (cK E n) D fun k => ∑ q, mK u k p q * ψ (u.d.g.e a) q :=
      IsPolynomialOfDegreeLE.sum _ fun q _ => (hD p q).mul (IsPolynomialOfDegreeLE.const (ψ (u.d.g.e a) q) 0)
    obtain ⟨P, p1, p2⟩ := h1
    refine ⟨P, p1, fun k hk => ?_⟩
    refine Eq.trans ?_ (p2 ⟨k, hk⟩)
    show ψ (u.d.g.e (a * k)) p = _
    rw [eMul u a ⟨k, hk⟩, transl u h]
    rfl
  refine ⟨hP, ?_⟩
  obtain ⟨s, e, -, h2⟩ := TwistedTraceFormula.S.CasimirFiniteness.exists_finset_kType_interpolation E (n + 1) D
  have hf : Set.Finite ((fun x : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) => SymplecticTransfer.rt x.1 (FormEntryFunction₂ u ψ p)) '' (s : Set (TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)))) :=
    s.finite_toSet.image _
  have := FiniteDimensional.span_of_finite ℂ hf
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun x : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) => SymplecticTransfer.rt x.1 (FormEntryFunction₂ u ψ p)) '' (s : Set (TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1))))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e1 : SymplecticTransfer.rt k (FormEntryFunction₂ u ψ p) = ∑ x ∈ s, e x ⟨k, hk⟩ • SymplecticTransfer.rt x.1 (FormEntryFunction₂ u ψ p) := by
    funext a
    have t := h2 (FormEntryFunction₂ u ψ p) hP a ⟨k, hk⟩
    simpa [SymplecticTransfer.rt, Finset.sum_apply] using t
  show SymplecticTransfer.rt k (FormEntryFunction₂ u ψ p) ∈ _
  rw [e1]
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
end ArtinGaloisProofs.ReproducedFormModerateGrowth
