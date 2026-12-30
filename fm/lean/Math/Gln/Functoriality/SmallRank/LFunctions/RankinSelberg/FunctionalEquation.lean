import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C4
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)}
  {P Pd : Pl K → ℂ[X]} {ε : Pl K → ℂ → ℂ}
theorem map_sc {A : Type} [CommRing A] (f : K →+* A) : GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin n) (-1)) =
    GeneralLinearGroup.scalar (Fin n) (-1) := Units.ext (Matrix.ext fun a b => by by_cases e : a = b <;> simp [e])
variable (K n) in
def centralMinusOne : G K n := rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin n) (-1))
theorem mul_comm_centralElement (g : G K n) : g * centralMinusOne K n = centralMinusOne K n * g := by
  have k : ∀ {A : Type} [CommRing A] (f : K →+* A) (x : GL (Fin n) A),
      x * GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin n) (-1)) =
        GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin n) (-1)) * x := fun f x => by
    rw [map_sc, GeneralLinearGroup.scalar_commute]
  exact Prod.ext (Prod.ext (funext fun w => k _ _) (funext fun w => k _ _)) (k _ _)
theorem cp_zz_eq_scalar_neg_one (v : Pl K) : cp v (centralMinusOne K n).2 = GeneralLinearGroup.scalar (Fin n) (-1) :=
  Eq.trans (Units.ext rfl) (map_sc (AdelicSymplecticBasics.toV v))
theorem Dat.sgn (D : Dat π π') {w} (w1 : w 1 = 1) (h : Fac false π' w) (k : ℕ) :
    ∏ᶠ v, centralCharacterNegOne (π'.loc v) ^ k = (w (centralMinusOne K m).1)⁻¹ ^ k ∧ w (centralMinusOne K m).1 ≠ 0 := by
  classical
  choose W a b using fun v => (D.g' v).inv.one
  let W' : ∀ v : Pl K, GLv (Fin m) v → ℂ := fun v => if v ∈ D.S then W v else D.W' v
  have p : ∀ v, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ ∧ W' v 1 = 1 := fun v => by
    simp only [W']; split_ifs with e
    exacts [⟨a v, b v⟩, ⟨(D.w' v e).1, cs_one (D.w' v e).2⟩]
  obtain ⟨φ, -, s, e⟩ := h W' (D.adm' (fun v => (p v).1) fun v hv => if_neg hv)
  have : PartialWhittakerCoefficient (χb K false) 1 φ (centralMinusOne K m) = PartialWhittakerCoefficient (χb K false) 1 φ 1 := by
    simp only [PartialWhittakerCoefficient, mul_comm_centralElement, mul_one]; simp only [centralMinusOne, s.inv]
  simp only [e, pW, cp_zz_eq_scalar_neg_one, whittaker_apply_neg_one (D.g' _).good (p _).1, (p _).2, mul_one, Prod.fst_one, Prod.snd_one, map_one, w1,
    finprod_one] at this
  refine ⟨?_, left_ne_zero_of_mul_eq_one this⟩
  rw [← finprod_pow (D.S.finite_toSet.subset fun v h => by_contra fun l => h (sgn_sph (D.g' v).good (D.h' v l).1)),
    eq_inv_of_mul_eq_one_right this]
theorem pack_lt (B : ConjugateRankinSelbergEntire) {Ψ Ψd} (D : Dat π π') (hm : 0 < m) (l : m < n) (u : π.Unitary) (u' : π'.Unitary)
    (J : IsLocalFactorData π π' P Pd ε) (h : ∀ W W', Adm true π W → Adm false π' W' → HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
      fun v => PsiJ (psi v) (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m v) (tilde (W v))) (tilde (W' v))) :
    Pack Ψ Ψd (∏ᶠ v, centralCharacterNegOne (π'.loc v) ^ (n - 1)) P Pd fun s => ∏ᶠ v, ε v s := by
  have hn := hm.trans l
  obtain ⟨⟨E, e⟩, E', e'⟩ := D.ep hn hm J
  obtain ⟨f, f1, -, f2⟩ := (B K n m π π' P Pd ε hn hm u u' J).1 l.ne'
  refine pack_abs (ok := okJ π π') (Z := fun v x => PsiJ (psi v) 0 x.1 x.2)
    (Zd := fun v x => PsiJ (psi v) (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m v) (tilde x.1)) (tilde x.2)) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v)) e e' (differentiable_const 1) (differentiable_const 1) one_ne_zero one_ne_zero f1 f2
    (D.mono hn hm J) (fun v => pow_ne_zero _ (MirabolicRankinSelberg.sgn_ne (D.g' v).good)) (fun v x o => feJ (D.g v) l (le_lt l (J v)) o.1 o.2)
    (fun v => ?_) (fun v hv => ⟨⟨(D.w v hv).1, (D.w' v hv).1⟩, by rw [sgn_sph (D.g' v).good (D.h' v hv).1, one_pow],
      (D.unr hn hm J v hv).2.2⟩) (D.valJ hn hm J l) fun W p q => h _ _
      (D.adm (fun v => (p v).1) fun v hv => congrArg Prod.fst (q v hv))
      (D.adm' (fun v => (p v).2) fun v hv => congrArg Prod.snd (q v hv))
  obtain ⟨W', a, b⟩ := (D.g' v).inv.one
  obtain ⟨W, c, d⟩ := exists_whittaker_integral_one_of_lt (j := 0) (D.g v) (D.g' v).inv l (psi_cont v) (psi_ne v) a b
  exact ⟨(W, W'), ⟨c, a⟩, fun s => (d.zt _ s).2⟩
theorem pack_eq (B : ConjugateRankinSelbergEntire) {Ψ Ψd} {π' : Cusp K (Fin n)} (D : Dat π π') (hn : 0 < n) (u : π.Unitary) (u' : π'.Unitary)
    (J : IsLocalFactorData π π' P Pd ε) {t : ℝ} (h : ∀ W W' Φ, Adm true π W → Adm false π' W' → AdmΦ Φ →
      HasDualCommonContinuation (fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I)) Ψ Ψd (fun v => PsiE (W v) (W' v) (Φ v))
        fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))) :
    Pack Ψ Ψd (∏ᶠ v, centralCharacterNegOne (π'.loc v) ^ (n - 1)) P Pd fun s => ∏ᶠ v, ε v s := by
  obtain ⟨⟨E, e⟩, E', e'⟩ := D.ep hn hn J
  obtain ⟨Q, k⟩ : ∃ Q, IsPoleCancellingFactor π π' Q := by
    by_cases z : ∃ t, IsTwistedConjugate π π' t
    · exact let ⟨t, z⟩ := z; ⟨_, .inr ⟨t, z, rfl⟩⟩
    · exact ⟨1, .inl ⟨not_exists.1 z, rfl⟩⟩
  obtain ⟨f, f1, -, f2⟩ := (B K n n π π' P Pd ε hn hn u u' J).2 rfl Q k
  refine pack_abs (ok := okE π π') (Z := fun v x => PsiE x.1 x.2.1 x.2.2)
    (Zd := fun v x => PsiE (tilde x.1) (tilde x.2.1) (hat (psi v) x.2.2)) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v, integralVectorIndicator n v)) e e' (kill_d k).1 (by fun_prop) (kill_d k).2
    (mul_ne (by fun_prop) (by fun_prop) (fun e => by simpa using congrArg Complex.re (congrFun e 0))
      fun e => by simpa using congrArg Complex.re (congrFun e 1)) f1 f2
    (D.mono hn hn J) (fun v => pow_ne_zero _ (MirabolicRankinSelberg.sgn_ne (D.g' v).good))
    (fun v x o => functional_equation_equal_rank (psi_cont v) (psi_ne v) (le_eq (J v)) o.1 o.2.1 o.2.2)
    (fun v => ?_) (fun v hv => ⟨⟨(D.w v hv).1, (D.w' v hv).1, integralIndicator_mem_schwartzBruhat₂⟩, by rw [sgn_sph (D.g' v).good (D.h' v hv).1, one_pow],
      (D.unr hn hn J v hv).2.2⟩) (D.unramified_zetaIntegral_mul_eval_eq_one hn J) fun W p q => h _ _ _
      (D.adm (fun v => (p v).1) fun v hv => congrArg Prod.fst (q v hv))
      (D.adm' (fun v => (p v).2.1) fun v hv => congrArg (·.2.1) (q v hv))
      (admΦ (fun v => (p v).2.2) fun v hv => congrArg (·.2.2) (q v hv))
  obtain ⟨W', a, b⟩ := (D.g' v).inv.one
  obtain ⟨W, c, Φ, c', d⟩ := exists_whittaker_integral_one_of_eq hn (D.g v) (D.g' v).inv a b
  exact ⟨(W, W', Φ), ⟨c, a, c'⟩, fun s => (congrFun psiE_eq_zeta s).trans (d.zt _ s).2⟩
def GammaFactorFunctionalEquation (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (a b : ℂ → ℂ) : Prop := Differentiable ℂ a ∧ Differentiable ℂ b ∧
  a ≠ 0 ∧ b ≠ 0 ∧ ∀ P Pd ε, IsLocalFactorData π π' P Pd ε → ∃ f g Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ Q ∧
    Q ≠ 0 ∧ LfK P Q f ∧ LfK Pd (fun s => Q (1 - s)) g ∧ ∀ s, f s * b s = a s * (∏ᶠ v, ε v s) * g (1 - s)
theorem exJ (D : Dat π π') (hn : 0 < n) (hm : 0 < m) : ∃ P Pd ε, IsLocalFactorData π π' P Pd ε := by
  choose P Pd ε h using fun v => MirabolicRankinSelberg.exists_LE _ _ (psi v) hn hm (D.g v).good (D.g' v).good (psi_cont v) (psi_ne v)
    (D.g v).gen (D.g' v).gen
  exact ⟨P, Pd, ε, h⟩
theorem functionalEquation_of_localData (F : FacEx) (Cr : CrudeSatakeBound) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {Ψ Ψd : ℂ → ℂ}
    (d : Differentiable ℂ Ψd) (d0 : Ψd ≠ 0) (k : ℕ) (h : ∀ (π₁ : Cusp K (Fin n)) (π₁' : Cusp K (Fin m)), π₁.Unitary → π₁'.Unitary →
      SameInf π π₁ → SameInf π' π₁' → Dat π₁ π₁' → ∀ P Pd ε, IsLocalFactorData π₁ π₁' P Pd ε →
        Pack Ψ Ψd (∏ᶠ v, centralCharacterNegOne (π₁'.loc v) ^ k) P Pd fun s => ∏ᶠ v, ε v s) :
    ∃ a b, ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → GammaFactorFunctionalEquation π₁ π₁' a b := by
  obtain ⟨-, i', w, -, w1, -, hw⟩ := F K m π' false hm u'
  have i := (F K n π false hn u).2.1
  obtain ⟨D⟩ := exDat F Cr hn hm u u'
  obtain ⟨P, Pd, ε, J⟩ := exJ D hn hm
  have s := D.sgn w1 (hw π' u' i') k
  obtain ⟨a, b, a1, b1, a2, b2, r⟩ := pack_ab (s.1 ▸ h π π' u u' i i' D P Pd ε J) d d0 (pow_ne_zero _ (inv_ne_zero s.2))
  refine ⟨a, b, fun π₁ π₁' u₁ u₁' j j' => ⟨a1, b1, a2, b2, fun P Pd ε J => ?_⟩⟩
  obtain ⟨D₁⟩ := exDat F Cr hn hm u₁ u₁'
  exact pack_gam ((D₁.sgn w1 (hw π₁' u₁' j') k).1 ▸ h π₁ π₁' u₁ u₁' j j' D₁ P Pd ε J) d d0 a1 b1 r
theorem functionalEquation_of_lt (A : DualLt) (B : ConjugateRankinSelbergEntire) (F : FacEx) (Cr : CrudeSatakeBound) (hm : 0 < m) (l : m < n) (u : π.Unitary) (u' : π'.Unitary) :
    ∃ a b, ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → GammaFactorFunctionalEquation π₁ π₁' a b := by
  obtain ⟨Ψ, Ψd, d, d0, h⟩ := A K m n π π' hm l u u'
  exact functionalEquation_of_localData F Cr (hm.trans l) hm u u' d d0 (n - 1) fun π₁ π₁' u₁ u₁' j j' D P Pd ε J =>
    pack_lt B D hm l u₁ u₁' J (h π₁ π₁' u₁ u₁' j j')
theorem feK (A : DualLt) (A' : DualEq) (B : ConjugateRankinSelbergEntire) (F : FacEx) (Cr : CrudeSatakeBound) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary)
    (u' : π'.Unitary) : ∃ a b, ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → GammaFactorFunctionalEquation π₁ π₁' a b := by
  rcases lt_trichotomy n m with l | rfl | l
  · obtain ⟨a, b, h⟩ := functionalEquation_of_lt A B F Cr hn l u' u
    exact ⟨a, b, fun π₁ π₁' u₁ u₁' j j' => let ⟨p, q, r, s, t⟩ := h π₁' π₁ u₁' u₁ j' j
      ⟨p, q, r, s, fun P Pd ε J => t P Pd ε fun v => le_symm l (J v)⟩⟩
  · obtain ⟨Ψ, Ψd, d, d0, h⟩ := A' K n π π' hn u u'
    exact functionalEquation_of_localData F Cr hn hn u u' d d0 (n - 1) fun π₁ π₁' u₁ u₁' j j' D P Pd ε J =>
      let ⟨_, h⟩ := h π₁ π₁' u₁ u₁' j j'; pack_eq B D hn u₁ u₁' J h
  · exact functionalEquation_of_lt A B F Cr hm l u u'
theorem areFiniteLocalFactors_iff_isLocalFactorData {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} :
    AreFiniteLocalFactors π π' P Pd ε ↔ IsLocalFactorData π π' P Pd ε := forall_congr' fun v => by rw [standard_characters_eq]; rfl
theorem gam_iff {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {a b} :
    Gam π π' a b ↔ GammaFactorFunctionalEquation π π' a b := by simp only [Gam, GammaFactorFunctionalEquation, areFiniteLocalFactors_iff_isLocalFactorData]; rfl
theorem fe (A : DualLt) (A' : DualEq) (B : ConjugateRankinSelbergEntire) (F : FacEx) (Cr : CrudeSatakeBound) : GlobalFunctionalEquation₂ := fun k _ n m π π' hn hm u u' => by
  simp only [gam_iff]; exact feK A A' B F Cr hn hm u u'
end RankinSelbergTheory.C4
