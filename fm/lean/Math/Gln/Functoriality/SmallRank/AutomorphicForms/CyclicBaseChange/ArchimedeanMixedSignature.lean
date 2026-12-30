import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NormCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CentralCharacter
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open Matrix (diagonal)
open TotallyRealFunctoriality.Ba (ArchimedeanContinuousParameter ArchimedeanDiscreteParameter qj pj)
open BaseChangeAndInduction.LocalBaseChange₃ (om1 omL omI)
section cc
variable {n : ℕ} {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)} {j : GL (Fin n) ℝ →* H}
theorem cc_re (om : ℝˣ →* ℂ) (hV : ∀ φ ∈ V, ∀ z g, φ (g * j (Matrix.GeneralLinearGroup.scalar _ z)) = om z * φ g)
    {e : Fin n → ℕ} {u : Fin n → ℂ} {P : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    (hP : P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i))) (hM : Maps j P V) (t : ℝ) :
    om (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) = cexp (t * ∑ i, u i) := by
  obtain ⟨T, t1, f, hf, t2⟩ := hM
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  let E : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have E1 : ∀ s t, E (s + t) = E s * E t := fun s t => Units.ext (by simp [E, Real.exp_add])
  have E0 : E 0 = 1 := Units.ext (by simp [E])
  have e1 : ∀ t, matrixExpGL (diagonal fun _ : Fin n => (1 : ℝ)) t = Matrix.GeneralLinearGroup.scalar _ (E t) := fun t => Units.ext (by
    rw [Loc.expG_val, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    ext i k
    simp [E, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply, Pi.exp_def, Real.exp_eq_exp_ℝ])
  set S := ∑ i, u i with hS
  let c : ℝ → ℂ := fun t => cexp (t * S)
  have cd : HasDerivAt c S 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const S).cexp
    simpa [c] using this
  have cs : ∀ t, ∏ a, chR (e a) (u a) (E t : ℝ) = c t := fun t => by
    have pos : (0 : ℝ) < (E t : ℝ) := Real.exp_pos t
    have one : ∀ a, chR (e a) (u a) (E t : ℝ) = cexp (t * u a) := fun a => by
      rw [chR, sign_pos pos, abs_of_pos pos]
      simp only [SignType.coe_one, Complex.ofReal_one, one_pow, one_mul]
      show ((Real.exp t : ℝ) : ℂ) ^ u a = _
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_ne_zero t)), ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    simp only [one, c, hS]
    rw [← Complex.exp_sum, Finset.mul_sum]
  have fs : ∀ x t, f (x * matrixExpGL (diagonal fun _ : Fin n => (1 : ℝ)) t) = c t * f x := fun x t => by
    rw [e1, Loc.span_scalar (fun _ h => h) (hP hf), cs]
  have d := (t1 f hf).2.2 (diagonal fun _ => 1) g
  rw [show lieDerivativeAlong _ _ f = S • f from funext fun x => Loc.lD_eq_of_hasDerivAt (by
    simp only [fs]; exact cd.mul_const _), map_smul] at d
  simp only [e1, hV _ (t1 f hf).1] at d
  have := Loc.hom_eq (h := fun t => om (E t)) (c := c) (by simp [E1]) (fun s t => by simp [c, add_mul, Complex.exp_add])
    (by simp [E0]) (by simp [c])
    (by simpa [mul_assoc, show T f g ≠ 0 from hg] using d.mul_const (T f g)⁻¹) cd t
  exact this
end cc
section
variable {k : Fld} [NumberField k] {n : ℕ}
theorem centralCharacter_real_normSq {π : Cusp k (Fin n)} {ω : Hecke k} (hω : π.IsCC ω) (v : RP k) {e : Fin n → ℕ} {u : Fin n → ℂ}
    {P : Submodule ℂ (GL (Fin n) ℝ → ℂ)} (hP : P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i))) (hM : Maps (jR v) P π.1)
    (y : ℂˣ) : ((ω.re v (Units.map Complex.normSq.toMonoidHom y) : ℂˣ) : ℂ) = chC 0 (∑ i, u i) y := by
  have pos : 0 < Complex.normSq y := Complex.normSq_pos.2 y.ne_zero
  have E : Units.map Complex.normSq.toMonoidHom y =
      Units.mk0 (Real.exp (Real.log (Complex.normSq y))) (Real.exp_ne_zero _) :=
    Units.ext (by simp [Real.exp_log pos])
  have := cc_re (V := π.1) (j := jR v) ((Units.coeHom ℂ).comp (ω.re v)) (fun φ h z g => by
    rw [Loc.jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h, hecke_det_realInclusion]; rfl) hP hM (Real.log (Complex.normSq y))
  rw [E]
  refine this.trans ?_
  rw [← LocalCoefficients.BaseChangeRankOne.chR_normSq_eq_chC 0 _ y, chR, sign_pos (by simpa using pos), abs_of_pos (by simpa using pos)]
  simp only [pow_zero, one_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pos.ne'), ← Complex.ofReal_log pos.le]
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (D : TotallyRealFunctoriality.RealPlaceInduction.Dat k)
def bc (a : CF k) (w : CP k') : Multiset (ℤ × ℂ) :=
  Finset.univ.val.map fun j => (bl h (qj (D.d a) j) w, bz h (pj (D.d a) j) w)
def bA (A : Isob k) (w : CP k') : Multiset (ℤ × ℂ) := A.bind fun a => bc h D a w
theorem centralCharacter_eq_baseChangeParameter (σ : CF k) (w : CP k') (y : ℂˣ) : ((om1 σ).χ (iE (φb h w) y) : ℂ) =
    chC ((bc h D σ w).map Prod.fst).sum ((bc h D σ w).map Prod.snd).sum y := by
  have cc : σ.f.IsCC (om1 σ) := σ.f.exists_cc.choose_spec
  have s1 : ((bc h D σ w).map Prod.fst).sum = ∑ j, bl h (qj (D.d σ) j) w := by
    simp only [bc, Multiset.map_map, Function.comp_def]; rfl
  have s2 : ((bc h D σ w).map Prod.snd).sum = ∑ j, bz h (pj (D.d σ) j) w := by
    simp only [bc, Multiset.map_map, Function.comp_def]; rfl
  have par : ∀ v, σ.f.parC v = Finset.univ.val.map fun i => ((D.d σ).l v i, (D.d σ).z v i) := fun v => (D.c σ v).symm
  rw [s1, s2]
  rcases emb_tri (φb h w) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · simp only [bl, bz, e, embeddingCases_real, TotallyRealFunctoriality.Ba.pj]
    obtain ⟨P, hP, -, hM⟩ := (D.ind σ).1 v
    rw [iE, embeddingCases_real, ← re_eq, Finset.sum_const_zero]
    exact centralCharacter_real_normSq cc v hP hM y
  · simp only [bl, bz, e, embeddingCases_complex, TotallyRealFunctoriality.Ba.pj, TotallyRealFunctoriality.Ba.qj]
    rw [TotallyRealFunctoriality.InductionCentralCharacter.heckeChar_embedding_eq_complexComponent]
    exact TotallyRealFunctoriality.InductionCentralCharacter.ex_co σ.f cc v _ (par v) y
  · simp only [bl, bz, e, embeddingCases_conj, TotallyRealFunctoriality.Ba.pj, TotallyRealFunctoriality.Ba.qj]
    rw [TotallyRealFunctoriality.InductionCentralCharacter.chi_iE_cnj_eq_co_uC, TotallyRealFunctoriality.InductionCentralCharacter.ex_co σ.f cc v _ (par v), unitsConj_val, Loc.chC_conj _ _ y.ne_zero, Finset.sum_neg_distrib]
theorem listCentralCharacter_eq_baseChangeParameter (l : List (CF k)) (w : CP k') (y : ℂˣ) : ((omL l).χ (iE (φb h w) y) : ℂ) =
    chC (((l : Multiset (CF k)).bind fun a => bc h D a w).map Prod.fst).sum
      (((l : Multiset (CF k)).bind fun a => bc h D a w).map Prod.snd).sum y := by
  induction l with
  | nil => simp [omL, Hecke.one, chC]
  | cons π l ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      ← Loc.chC_mul _ _ _ _ y.ne_zero, ← ih, ← centralCharacter_eq_baseChangeParameter]
    show (((om1 π).χ _ * (omL l).χ _ : ℂˣ) : ℂ) = _
    rw [Units.val_mul]
theorem heckeCharCompNorm_isobaricCentralCharacter (A : Isob k) (w : CP k') (y : ℂˣ) : ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)).co w y : ℂ) =
    chC ((bA h D A w).map Prod.fst).sum ((bA h D A w).map Prod.snd).sum y := by
  rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_complex_component₂]
  show (((omI A).χ (iE (φb h w) y) : ℂˣ) : ℂ) = _
  rw [omI, listCentralCharacter_eq_baseChangeParameter, Multiset.coe_toList, bA]
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants)
open TotallyRealFunctoriality.Ba (ArchimedeanContinuousParameter ArchimedeanDiscreteParameter qj pj mN multisetDenominatorProduct)
open TotallyRealFunctoriality.Rx (Bk ex Ex)
open ComplexPlaceBaseChange (PairExponentFunction)
open BaseChangeAndInduction.LocalBaseChange₃ (om1 omL omI)
theorem pExponents_bind {I : Type} (A : Multiset I) (f : I → Multiset (ℤ × ℂ)) : pz (A.bind f) = A.bind fun a => pz (f a) := by
  simp only [pz, Multiset.map_bind]
theorem qExponents_bind {I : Type} (A : Multiset I) (f : I → Multiset (ℤ × ℂ)) : antiholomorphicExponents (A.bind f) = A.bind fun a => antiholomorphicExponents (f a) := by
  simp only [antiholomorphicExponents, Multiset.map_bind]
theorem pq_restrict_real_blocks (M : Bk) : pz (restrictRealParameterToComplex (M.map Prod.fst)) = (ex M).map Prod.snd ∧ antiholomorphicExponents (restrictRealParameterToComplex (M.map Prod.fst)) = (ex M).map Prod.snd := by
  induction M using Multiset.induction_on with
  | empty => simp [pz, antiholomorphicExponents, restrictRealParameterToComplex, ex]
  | cons m M ih =>
    have e : ex (m ::ₘ M) = Ex m.1 m.2 + ex M := Multiset.cons_bind ..
    have r : restrictRealParameterToComplex ((m ::ₘ M).map Prod.fst) = restrictRealParameterToComplex {m.1} + restrictRealParameterToComplex (M.map Prod.fst) := by
      simp only [restrictRealParameterToComplex, Multiset.map_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [e, r, ComplexPlaceBaseChange.pExponents_add, ComplexPlaceBaseChange.qExponents_add, Multiset.map_add, ih.1, ih.2]
    obtain ⟨⟨c | c, x⟩, ε⟩ := m
    · simp [restrictRealParameterToComplex, pz, antiholomorphicExponents, TotallyRealFunctoriality.Rx.Ex]
    · constructor
      · simp [restrictRealParameterToComplex, pz, antiholomorphicExponents, TotallyRealFunctoriality.Rx.Ex]
        ring
      · simp [restrictRealParameterToComplex, pz, antiholomorphicExponents, TotallyRealFunctoriality.Rx.Ex]
        rw [Multiset.cons_swap]
        congr 1
        ring
section
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (D : TotallyRealFunctoriality.RealPlaceInduction.Dat k)
def ComplexPlaceParameter (A : Isob k) (w : CP k') : Multiset (ℤ × ℂ) :=
  embeddingCases (fun v => restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum A v)) (fun v => TotallyRealFunctoriality.coI A v) (fun v => (TotallyRealFunctoriality.coI A v).map fun a => (-a.1, a.2)) (φb h w)
theorem pz_qz_Dm_eq_bA (A : Isob k) (w : CP k') : pz (ComplexPlaceParameter h A w) = pz (bA h D A w) ∧ antiholomorphicExponents (ComplexPlaceParameter h A w) = antiholomorphicExponents (bA h D A w) := by
  rcases emb_tri (φb h w) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · have bc : ∀ a, bc h D a w = Finset.univ.val.map fun j => ((0 : ℤ), (D.d a).u v j) := fun a => by
      simp only [NormCharacterParameters.bc, bl, bz, e, embeddingCases_real, TotallyRealFunctoriality.Ba.pj]
    have R : restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum A v) = A.bind fun a => restrictRealParameterToComplex (a.f.parR v) := by
      simp only [restrictRealParameterToComplex, TotallyRealFunctoriality.realParameterOfSum, Multiset.bind_assoc]
    have H : ∀ a, pz (restrictRealParameterToComplex (a.f.parR v)) = pz (NormCharacterParameters.bc h D a w) ∧ antiholomorphicExponents (restrictRealParameterToComplex (a.f.parR v)) = antiholomorphicExponents (NormCharacterParameters.bc h D a w) := fun a => by
      rw [← D.m1 a v]
      obtain ⟨p1, p2⟩ := pq_restrict_real_blocks (D.M a v)
      rw [p1, p2, ← D.m2, bc, TotallyRealFunctoriality.Rx.chM]
      simp [pz, antiholomorphicExponents, Multiset.map_map, Function.comp_def]
    simp only [ComplexPlaceParameter, e, embeddingCases_real, bA]
    rw [R, pExponents_bind, pExponents_bind, qExponents_bind, qExponents_bind]
    exact ⟨Multiset.bind_congr fun a _ => (H a).1, Multiset.bind_congr fun a _ => (H a).2⟩
  · have : ComplexPlaceParameter h A w = bA h D A w := by
      simp only [ComplexPlaceParameter, e, embeddingCases_complex, bA, D.complexParam_sum_eq_bind]
      refine Multiset.bind_congr fun a _ => ?_
      simp only [NormCharacterParameters.bc, bl, bz, e, embeddingCases_complex, TotallyRealFunctoriality.Ba.pj, TotallyRealFunctoriality.Ba.qj, TotallyRealFunctoriality.RealPlaceInduction.chK]
    rw [this]; exact ⟨rfl, rfl⟩
  · have : ComplexPlaceParameter h A w = bA h D A w := by
      simp only [ComplexPlaceParameter, e, embeddingCases_conj, bA, D.complexParam_sum_eq_bind, Multiset.map_bind]
      refine Multiset.bind_congr fun a _ => ?_
      simp only [NormCharacterParameters.bc, bl, bz, e, embeddingCases_conj, TotallyRealFunctoriality.Ba.pj, TotallyRealFunctoriality.Ba.qj, TotallyRealFunctoriality.RealPlaceInduction.chK, Multiset.map_map, Function.comp_def]
    rw [this]; exact ⟨rfl, rfl⟩
theorem card_isobaricBaseChangeParameter (A : Isob k) (w : CP k') : Multiset.card (bA h D A w) = rank A := by
  simp [bA, bc, Multiset.card_bind, rank]
theorem card_archimedeanBaseChangeDatum (A : Isob k) (w : CP k') : Multiset.card (ComplexPlaceParameter h A w) = rank A := by
  obtain ⟨D⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k
  have := congrArg Multiset.card (pz_qz_Dm_eq_bA h D A w).1
  simp only [pz, Multiset.card_map] at this
  rw [this, card_isobaricBaseChangeParameter]
theorem sum_fst_snd_eq_of_pq_eq {M N : Multiset (ℤ × ℂ)} (p : pz M = pz N) (q : antiholomorphicExponents M = antiholomorphicExponents N) :
    (M.map Prod.fst).sum = (N.map Prod.fst).sum ∧ (M.map Prod.snd).sum = (N.map Prod.snd).sum := by
  have sp : ∀ L : Multiset (ℤ × ℂ), (pz L).sum = (L.map Prod.snd).sum + (((L.map Prod.fst).sum : ℤ) : ℂ) / 2 ∧
      (antiholomorphicExponents L).sum = (L.map Prod.snd).sum - (((L.map Prod.fst).sum : ℤ) : ℂ) / 2 := fun L => by
    induction L using Multiset.induction_on with
    | empty => simp [pz, antiholomorphicExponents]
    | cons a L ih =>
      simp only [pz, antiholomorphicExponents, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
      rw [ih.1, ih.2]
      push_cast
      constructor <;> ring
  have a := congrArg Multiset.sum p
  have b := congrArg Multiset.sum q
  rw [(sp M).1, (sp N).1] at a
  rw [(sp M).2, (sp N).2] at b
  constructor
  · have : (((M.map Prod.fst).sum : ℤ) : ℂ) = (((N.map Prod.fst).sum : ℤ) : ℂ) := by linear_combination a - b
    exact_mod_cast this
  · linear_combination (a + b) / 2
theorem abs_re_archimedeanBaseChangeDatum_lt_half (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (w : CP k') : ∀ x ∈ ComplexPlaceParameter h A w, |x.2.re| < 1 / 2 := fun x hx => by
  rcases emb_tri (φb h w) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · simp only [ComplexPlaceParameter, e, embeddingCases_real] at hx
    obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
    have s := TotallyRealFunctoriality.RealPlaceInduction.small_re hm uA v a ha
    rcases a with ⟨c | c, y⟩
    · simp at hx
      subst hx
      simpa using s
    · simp at hx
      rcases hx with rfl | rfl <;> simpa using s
  · simp only [ComplexPlaceParameter, e, embeddingCases_complex] at hx
    exact TotallyRealFunctoriality.RealPlaceInduction.small_co hm uA v x hx
  · simp only [ComplexPlaceParameter, e, embeddingCases_conj] at hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact TotallyRealFunctoriality.RealPlaceInduction.small_co hm uA v a ha
theorem Ps_bind_l {I : Type} (B : Multiset I) (g : I → Multiset (ℤ × ℂ)) (N : Multiset (ℤ × ℂ)) (s : ℂ) :
    PairExponentFunction (B.bind g) N s = (B.map fun a => PairExponentFunction (g a) N s).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [ComplexPlaceBaseChange.Ps_zero_l]
  | cons a B ih => simp [ComplexPlaceBaseChange.Ps_add_l, ih]
theorem multiset_prod_pow_mul {I : Type} (r : I → ℕ) (B : Multiset I) (C : ℂ) (f : I → ℂ) :
    (B.map fun a => C ^ r a * f a).prod = C ^ (B.map r).sum * (B.map f).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]; ring
variable [IsTotallyComplex k']
theorem T_Ps {m : ℕ} (lT : CP k' → Fin m → ℤ) (zT : CP k' → Fin m → ℂ) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) :
    MeromorphicEq (T h lT zT q p) fun s => ∏ w, PairExponentFunction {(bl h q w, bz h p w)} (Finset.univ.val.map fun i => (lT w i, zT w i)) s := by
  refine MeromorphicEq.prod _ fun w _ => ?_
  have := ComplexPlaceBaseChange.Ps_map (fun _ : Unit => (bl h q w, bz h p w)) fun i => (lT w i, zT w i)
  simp only [Finset.univ_unique, Finset.prod_singleton] at this
  refine (MeromorphicEq.of_eq fun s => ?_).trans this
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm (lT w i), add_comm (zT w i)]
theorem G_eq (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {τ : CF k'} {X A : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) (uA : AutomorphicTensorProduct.Unit A)
    {lT : CP k' → Fin τ.rk → ℤ} {zT : CP k' → Fin τ.rk → ℂ} {e₀ u₀} (iT : RankinSelbergTheory.Ind τ.f e₀ u₀ lT zT) {g : ℂ → ℂ} (hg : IsIsobaricArchimedeanGamma X A g) :
    MeromorphicEq g fun s => (∏ᶠ v, c v) ^ rank A * ∏ w, PairExponentFunction (bA h D A w) (Finset.univ.val.map fun i => (lT w i, zT w i)) s := by
  obtain ⟨a', b', h1, rfl⟩ := hg
  have uX := hG.2.1
  set Cc := ∏ᶠ v, c v
  let N : CP k' → Multiset (ℤ × ℂ) := fun w => Finset.univ.val.map fun i => (lT w i, zT w i)
  have s1 : MeromorphicEq (fun s => (X.map fun π => (A.map fun a => a' π a s / b' π a s).prod).prod)
      fun s => (A.map fun a => ∏ j, mN X D.d (qj (D.d a) j) (pj (D.d a) j) s / multisetDenominatorProduct X D.d (qj (D.d a) j) (pj (D.d a) j) s).prod := by
    have t : ∀ π ∈ X, ∀ a ∈ A, MeromorphicEq (fun s => a' π a s / b' π a s)
        fun s => ∏ j, TotallyRealFunctoriality.Ba.gN (D.d π) (qj (D.d a) j) (pj (D.d a) j) s / TotallyRealFunctoriality.Ba.gD (D.d π) (qj (D.d a) j) (pj (D.d a) j) s := fun π hπ a ha =>
      (hx k π.rk a.rk π.f a.f _ _ _ _ _ _ _ _ _ _ π.2 a.2 (uX π hπ) (uA a ha) (D.ind π) (D.ind a) (h1 π hπ a ha)).trans
        (MeromorphicEq.of_eq fun s => TotallyRealFunctoriality.Ba.gammaPair_eq_prod_gammaNum_div_gammaDen (D.d π) (D.d a) s)
    refine (MeromorphicEq.mprod X fun π hπ => MeromorphicEq.mprod A fun a ha => t π hπ a ha).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [Multiset.prod_map_prod_map]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => TotallyRealFunctoriality.Ba.swap X D.d (D.d a) s)
  have s2 : MeromorphicEq (fun s => (A.map fun a => ∏ j, mN X D.d (qj (D.d a) j) (pj (D.d a) j) s / multisetDenominatorProduct X D.d (qj (D.d a) j) (pj (D.d a) j) s).prod)
      fun s => (A.map fun a => ∏ j, Cc * T h lT zT (qj (D.d a) j) (pj (D.d a) j) s).prod :=
    MeromorphicEq.mprod A fun a _ => MeromorphicEq.prod _ fun j _ => (side_all hx hd hG iT D.d D.ind _ _).symm
  have s3 : MeromorphicEq (fun s => (A.map fun a => ∏ j, Cc * T h lT zT (qj (D.d a) j) (pj (D.d a) j) s).prod)
      fun s => Cc ^ rank A * (A.map fun a => ∏ j, ∏ w, PairExponentFunction {(bl h (qj (D.d a) j) w, bz h (pj (D.d a) j) w)} (N w) s).prod := by
    refine (MeromorphicEq.of_eq fun s => ?_).trans (MeromorphicEq.mul MeromorphicEq.rfl (MeromorphicEq.mprod A fun a _ => MeromorphicEq.prod _ fun j _ => T_Ps h lT zT _ _))
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact multiset_prod_pow_mul CF.rk A Cc _
  refine s1.trans (s2.trans (s3.trans (MeromorphicEq.of_eq fun s => ?_)))
  congr 1
  simp only [Finset.prod_comm (s := Finset.univ (α := Fin _)) (t := Finset.univ (α := CP k'))]
  rw [TotallyRealFunctoriality.RealPlaceInduction.multiset_prod_map_prod_comm_complex]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [bA, Ps_bind_l]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  have : bc h D a w = Finset.univ.val.bind fun j => {(bl h (qj (D.d a) j) w, bz h (pj (D.d a) j) w)} := by
    simp [bc, Multiset.bind_singleton]
  rw [this, Ps_bind_l]
  rfl
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants ArchFE TpA)
open ComplexPlaceBaseChange (PairExponentFunction)
open BaseChangeAndInduction.LocalBaseChange₃ (omI)
namespace NormCharacterParameters
theorem enum {α : Type} (M : Multiset α) {n : ℕ} (h : Multiset.card M = n) : ∃ f : Fin n → α, M = Finset.univ.val.map f := by
  subst h; exact ComplexPlaceBaseChange.ex_enum M
theorem P_cont {W : Type} [Fintype W] {n m : ℕ} (lB : W → Fin m → ℤ) (zB : W → Fin m → ℂ) (lT : W → Fin n → ℤ) (zT : W → Fin n → ℂ)
    {α : ℝ} (t : ∀ w i, (zT w i).re = 0) (b : ∀ w i, |(zB w i).re| ≤ α) (s : ℂ) (h2 : s.re < 1 - α) :
    ContinuousAt (fun s => ∏ w, ∏ i, ∏ j, gC (lB w i + lT w j) (zB w i + zT w j) s) s := by
  refine tendsto_finsetProd _ fun w _ => tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_
  refine TotallyRealFunctoriality.InductionCentralCharacter.continuousAt_complexGammaFactor _ _ _ ?_
  have := abs_le.1 (b w i)
  simp only [Complex.add_re, t w j]
  linarith
theorem arch_at (hx : MbX) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k']
    (h : k ≤ k') : ArchBAt h := by
  intro A n hn uA hrk
  obtain ⟨D⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k
  have hm : RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
  haveI := re_empty (k' := k')
  choose b hb using fun w : CP k' => enum (ComplexPlaceParameter h A w) ((card_archimedeanBaseChangeDatum h A w).trans hrk)
  have sm : ∀ w i, |(b w i).2.re| < 1 / 2 := fun w i => abs_re_archimedeanBaseChangeDatum_lt_half h hm uA w _ (by
    rw [hb]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  obtain ⟨α, a0, a1, aB⟩ := TotallyRealFunctoriality.InductionCentralCharacter.ex_alpha (fun p : CP k' × Fin (n + 1) => (b p.1 p.2).2.re) fun p => sm p.1 p.2
  have uω : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)) := ComplexPlaceBaseChange.UH_nmH h (ComplexPlaceBaseChange.unitary_isobaricCentralCharacter uA)
  have cc : ∀ w (y : ℂˣ), ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)).co w y : ℂ) = chC (∑ i, (b w i).1) (∑ i, (b w i).2) y := fun w y => by
    obtain ⟨p, q⟩ := pz_qz_Dm_eq_bA h D A w
    obtain ⟨f1, f2⟩ := sum_fst_snd_eq_of_pq_eq p q
    rw [heckeCharCompNorm_isobaricCentralCharacter h D, ← f1, ← f2, hb]
    simp only [Multiset.map_map, Function.comp_def]
    rfl
  obtain ⟨𝒲, c, c0, fam, H⟩ := hC k' n (fun w i => (b w i).1) (fun w i => (b w i).2) α (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)) hn uω
    (fun w i => aB (w, i)) a1 cc
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A), 𝒲, α, 1 / c, uω, fam, a0, a1, one_div_ne_zero c0, fun w hg => ComplexPlaceBaseChange.cc_good h A w hg,
    fun τ X cc' G hGI hT hG => ?_⟩
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 τ
  let lT : CP k' → Fin n → ℤ := fun w i => (AT w i).1
  let zT : CP k' → Fin n → ℂ := fun w i => (AT w i).2
  have tmp : ∀ w i, (zT w i).re = 0 := fun w i => hT.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq τ w _).2 rfl) (AT w i) (by
    rw [pT]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have uτ : τ.Unitary := hGI.1
  obtain ⟨g, fe, eg⟩ := H τ _ _ _ _ uτ hT iT
  set P : ℂ → ℂ := fun s => ∏ w, ∏ i, ∏ j, gC ((b w i).1 + lT w j) ((b w i).2 + zT w j) s with hP
  have cP : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt (fun s => c * P s) s := fun s _ h2 =>
    continuousAt_const.mul (P_cont _ _ lT zT tmp (fun w i => aB (w, i)) s h2)
  refine ⟨fun s => c * P s, TotallyRealFunctoriality.InductionCentralCharacter.archFE_congr_of_meromorphic_eq fe cP eg, cP, ?_⟩
  have e1 := G_eq h D hx hd hGI uA (lT := lT) (zT := zT) iT hG
  refine e1.trans ?_
  have e2 : MeromorphicEq (fun s => ∏ w, PairExponentFunction (bA h D A w) (Finset.univ.val.map fun i => (lT w i, zT w i)) s) P := by
    refine (MeromorphicEq.prod _ fun w _ => ?_)
    obtain ⟨p, q⟩ := pz_qz_Dm_eq_bA h D A w
    have := ComplexPlaceBaseChange.Ps_map (b w) fun i => (lT w i, zT w i)
    rw [← hb] at this
    refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) this.symm
    rw [PairExponentFunction, PairExponentFunction, p, q]
  rw [hrk]
  refine (MeromorphicEq.mul MeromorphicEq.rfl e2).trans (MeromorphicEq.of_eq fun s => ?_)
  field_simp
end NormCharacterParameters
theorem archBm (hx : MbX) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : ArchBaseChangeQuadratic := by
  intro k k' _ _ d s σ η C hp _ hT
  haveI := hT
  exact NormCharacterParameters.arch_at hx hC hd C.le
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
