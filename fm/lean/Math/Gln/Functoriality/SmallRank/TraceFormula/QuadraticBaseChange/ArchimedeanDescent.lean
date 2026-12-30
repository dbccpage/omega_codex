import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.BanachComplexification
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.ArchimedeanStatements
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
section
open scoped NumberField Topology ContDiff ENNReal Classical ComplexConjugate
open MeasureTheory Topology Matrix NumberField
open scoped Matrix.Norms.Operator
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M.MatrixAlgebraDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison UnitaryWhittaker.R.BanachComplexificationDescent
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsEmpty (RP L)]
  (n : ℕ) (w : RP F ⊕ CP F × Fin 2 ≃ CP L) (κ : CP F × Fin 2 → ℂ →+* ℂ)
def kq : RP F ⊕ CP F × Fin 2 → ℂ →+* ℂ := Sum.elim (fun _ => RingHom.id ℂ) κ
def BaseGroupToMatrixAlgebra : ArchimedeanGL₄ F n →* BaseMatrixAlgebra (RP F) (CP F) n where
  toFun g := (fun p => (g.1 p).val, fun p => (g.2 p).val)
  map_one' := rfl
  map_mul' _ _ := rfl
def ExtensionGroupToMatrixAlgebra : ArchimedeanGL₄ L n →* ExtensionMatrixAlgebra (RP F) (CP F) n where
  toFun y q := (GeneralLinearGroup.map (kq κ q) (y.2 (w q))).val
  map_one' := by funext q; simp
  map_mul' a b := by funext q; simp
def eL : ArchimedeanGL₄ L n ≃ₜ (RP F ⊕ CP F × Fin 2 → GL (Fin n) ℂ) where
  toFun y q := y.2 (w q)
  invFun z := (fun x => isEmptyElim x, fun x => z (w.symm x))
  left_inv y := Prod.ext (Subsingleton.elim _ _) (funext fun x => by simp)
  right_inv z := funext fun q => by simp
  continuous_toFun := continuous_pi fun q => (continuous_apply _).comp continuous_snd
  continuous_invFun := (continuous_pi fun x => isEmptyElim x).prodMk (continuous_pi fun x => continuous_apply _)
variable {κ}
theorem IC_kq_of_forall_IC (hk : ∀ p, IC (κ p)) (q) : IC (kq κ q) := by
  rcases q with p | P
  · exact .inl rfl
  · exact hk P
theorem continuous_of_IC {τ : ℂ →+* ℂ} (h : IC τ) : Continuous τ := by
  rcases h with rfl | rfl
  exacts [continuous_id, Complex.continuous_conj]
def EntrywiseMatrixHomeomorph {τ : ℂ →+* ℂ} (h : IC τ) : Matrix (Fin n) (Fin n) ℂ ≃ₜ Matrix (Fin n) (Fin n) ℂ where
  toFun a := a.map τ
  invFun a := a.map τ
  left_inv a := Matrix.ext fun i l => h.inv _
  right_inv a := Matrix.ext fun i l => h.inv _
  continuous_toFun := continuous_id.matrix_map (continuous_of_IC h)
  continuous_invFun := continuous_id.matrix_map (continuous_of_IC h)
theorem oeR : IsOpenEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := Units.isOpenEmbedding_val
theorem oeC : IsOpenEmbedding (Units.val : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := Units.isOpenEmbedding_val
theorem oK {τ : ℂ →+* ℂ} (h : IC τ) : IsOpenEmbedding fun g : GL (Fin n) ℂ => (GeneralLinearGroup.map τ g).val :=
  (EntrywiseMatrixHomeomorph n h).isOpenEmbedding.comp (oeC n)
theorem oPF : IsOpenEmbedding (BaseGroupToMatrixAlgebra (F := F) n) :=
  (IsOpenEmbedding.piMap fun _ : RP F => oeR n).prodMap (IsOpenEmbedding.piMap fun _ : CP F => oeC n)
theorem oPL (hk : ∀ p, IC (κ p)) : IsOpenEmbedding (ExtensionGroupToMatrixAlgebra (L := L) n w κ) :=
  (IsOpenEmbedding.piMap fun q => oK n (IC_kq_of_forall_IC hk q)).comp (eL (L := L) n w).isOpenEmbedding
variable {σ : L ≃ₐ[F] L} {j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
structure ArchimedeanInclusionDatum (σ : L ≃ₐ[F] L) (w : RP F ⊕ CP F × Fin 2 ≃ CP L) (κ : CP F × Fin 2 → ℂ →+* ℂ) (j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) : Prop where
  W : FieldPlaceMatching σ w κ
  l : ∀ p g, (j g).2 (w (.inl p)) = GeneralLinearGroup.map Complex.ofRealHom (g.1 p)
  r : ∀ P g, (j g).2 (w (.inr P)) = GeneralLinearGroup.map (κ P) (g.2 P.1)
variable {n} {w} (J : ArchimedeanInclusionDatum n σ w κ j)
include J
theorem iF : IsUnitGroupRealisation (MatrixComplexification (RP F) (CP F) n) j (θM σ n) (BaseGroupToMatrixAlgebra n) (ExtensionGroupToMatrixAlgebra n w κ) where
  oP := oPF n
  oP' := oPL n w J.W.k
  uP a h := by
    have h1 := Pi.isUnit_iff.1 (Prod.isUnit_iff.1 h).1
    have h2 := Pi.isUnit_iff.1 (Prod.isUnit_iff.1 h).2
    exact ⟨(fun p => (h1 p).unit, fun p => (h2 p).unit),
      Prod.ext (funext fun p => (h1 p).unit_spec) (funext fun p => (h2 p).unit_spec)⟩
  uP' a h := by
    have h' := Pi.isUnit_iff.1 h
    choose u hu using h'
    refine ⟨(fun x => isEmptyElim x, fun x => GeneralLinearGroup.map (kq κ (w.symm x)) (u (w.symm x))), funext fun q => ?_⟩
    show (GeneralLinearGroup.map (kq κ q) (GeneralLinearGroup.map (kq κ (w.symm (w q))) (u (w.symm (w q))))).val = a q
    rw [w.symm_apply_apply, ← hu q]
    exact Matrix.ext fun i l => (IC_kq_of_forall_IC J.W.k q).inv _
  jP g := by
    funext q
    rcases q with p | ⟨P, k⟩
    · show (GeneralLinearGroup.map (RingHom.id ℂ) ((j g).2 (w (.inl p)))).val = _
      rw [J.l]
      rfl
    · show (GeneralLinearGroup.map (κ (P, k)) ((j g).2 (w (.inr (P, k))))).val = (g.2 P).val
      rw [J.r]
      exact Matrix.ext fun i l => (J.W.k (P, k)).inv _
  θP y := by
    show ExtensionGroupToMatrixAlgebra n w κ (θM σ n y) = cjM (RP F) (CP F) n (ExtensionGroupToMatrixAlgebra n w κ y)
    funext q
    rcases q with p | ⟨P, k⟩
    · rw [cjM_apply_inl]
      show (GeneralLinearGroup.map (RingHom.id ℂ) ((θM σ n y).2 (w (.inl p)))).val = _
      rw [θ_l J.W]
      rfl
    · rw [cjM_apply_inr]
      exact congrArg Units.val (θ_r J.W y (P, k))
theorem quadratic_hilbert90_archimedean (s : ArchimedeanGL₄ L n) (hs : θM σ n s * s = 1) :
    ∃ k, (θM σ n k)⁻¹ * k = s ∧ ∀ t, Commute t s → Commute t k := by
  have I := iF J
  have cjP : ∀ y, ExtensionGroupToMatrixAlgebra n w κ (θM σ n y) = cjM (RP F) (CP F) n (ExtensionGroupToMatrixAlgebra n w κ y) := I.θP
  have e : cjM (RP F) (CP F) n (ExtensionGroupToMatrixAlgebra n w κ s) * ExtensionGroupToMatrixAlgebra n w κ s = 1 := by
    rw [← cjP, ← map_mul, hs, map_one]
  obtain ⟨k', hu, e1, e2⟩ := hilbert90_matrixAlgebra _ _ _ _ e
  obtain ⟨k, rfl⟩ := I.uP' _ hu
  refine ⟨k, ?_, fun t ht => ?_⟩
  · have : k = θM σ n k * s := I.oP'.injective (by rw [map_mul, cjP, e1])
    nth_rw 2 [this]
    group
  · have := e2 _ (ht.map (ExtensionGroupToMatrixAlgebra n w κ))
    exact I.oP'.injective (by rw [map_mul, map_mul]; exact this)
theorem quadratic_charpoly_separable_of_regular {γ : ArchimedeanGL₄ F n} (hγ : IsRegularSemisimpleArchimedean γ) (x : CP L) : ((j γ).2 x).val.charpoly.Separable := by
  obtain ⟨q, rfl⟩ := w.surjective x
  rcases q with p | P
  · rw [J.l]
    show ((γ.1 p).val.map Complex.ofRealHom).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact (hγ.1 _).map
  · rw [J.r]
    show ((γ.2 P.1).val.map (κ P)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact (hγ.2 _).map
theorem apL (hn : 0 < n) {γ : ArchimedeanGL₄ F n} (hγ : IsRegularSemisimpleArchimedean γ) : IsTwistedConjProperMod (ElementCentralizer (j γ)).subtype id (j γ) ∧
    ∀ a ∈ ElementCentralizer (j γ), ∀ b ∈ ElementCentralizer (j γ), a * b = b * a :=
  have h := (AP_holds L n hn).2.1 (j γ) (fun x => isEmptyElim x) (quadratic_charpoly_separable_of_regular J hγ)
  ⟨h.1, h.2.1⟩
omit J in
theorem apF (hn : 0 < n) {γ : ArchimedeanGL₄ F n} (hγ : IsRegularSemisimpleArchimedean γ) : (∀ a ∈ ElementCentralizer γ, ∀ b ∈ ElementCentralizer γ, a * b = b * a) ∧
    ∀ g' : ArchimedeanGL₄ F n, (∀ p, (g'.1 p).val.charpoly = (γ.1 p).val.charpoly) → (∀ p, (g'.2 p).val.charpoly = (γ.2 p).val.charpoly) →
      IsConj γ g' :=
  have h := (AP_holds F n hn).2.1 γ hγ.1 hγ.2
  ⟨h.2.1, h.2.2⟩
theorem cmL (hn : 0 < n) (γ : ArchimedeanGL₄ F n) (hγ : IsRegularSemisimpleArchimedean γ) (a b : ArchimedeanGL₄ L n) (ha : Commute a (j γ))
    (hb : Commute b (j γ)) : Commute a b :=
  (apL J hn hγ).2 a (Subgroup.mem_centralizer_singleton_iff.2 ha.eq) b (Subgroup.mem_centralizer_singleton_iff.2 hb.eq)
omit J in
theorem cmF (hn : 0 < n) (γ : ArchimedeanGL₄ F n) (hγ : IsRegularSemisimpleArchimedean γ) (a b : ArchimedeanGL₄ F n) (ha : Commute a γ) (hb : Commute b γ) : Commute a b :=
  (apF hn hγ).1 a (Subgroup.mem_centralizer_singleton_iff.2 ha.eq) b (Subgroup.mem_centralizer_singleton_iff.2 hb.eq)
theorem cjF (hn : 0 < n) (γ : ArchimedeanGL₄ F n) (hγ : IsRegularSemisimpleArchimedean γ) (t : ArchimedeanGL₄ L n) (γ' : ArchimedeanGL₄ F n) (h : t⁻¹ * j γ * t = j γ') :
    ∃ c, γ' = c⁻¹ * γ * c := by
  have e : ∀ x, (t.2 x)⁻¹ * (j γ).2 x * t.2 x = (j γ').2 x := fun x => congrArg (fun z : ArchimedeanGL₄ L n => z.2 x) h
  have e1 : ∀ p, (γ'.1 p).val.charpoly = (γ.1 p).val.charpoly := fun p =>
    BaseChangeTraceIdentity₂.charpoly_eq_of_conj_map Complex.ofRealHom (t.2 (w (.inl p))) (γ.1 p) (γ'.1 p) (by rw [← J.l, ← J.l]; exact e _)
  have e2 : ∀ P, (γ'.2 P).val.charpoly = (γ.2 P).val.charpoly := fun P =>
    BaseChangeTraceIdentity₂.charpoly_eq_of_conj_map (κ (P, 0)) (t.2 (w (.inr (P, 0)))) (γ.2 P) (γ'.2 P) (by
      have a := J.r (P, 0) γ
      have b := J.r (P, 0) γ'
      simp only at a b
      rw [← a, ← b]; exact e _)
  obtain ⟨c, hc⟩ := isConj_iff.1 ((apF hn hγ).2 γ' e1 e2)
  exact ⟨c⁻¹, by rw [← hc, inv_inv]⟩
end
end UnitaryWhittaker.M.MatrixAlgebraDescent
end
end
section
open scoped NumberField Topology ContDiff ENNReal Classical ComplexConjugate
open MeasureTheory Topology Matrix NumberField
open scoped Matrix.Norms.Operator
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison UnitaryWhittaker.R.BanachComplexificationDescent MatrixAlgebraDescent
theorem desc : QuadraticDescentAtOne := by
  intro F L _ _ _ _ _ _ _ σ m n j hm hf ho hn hw
  subst hm
  obtain ⟨w, κ, h1, h2⟩ := hw
  have e2 : IsEmpty (RP L) := ⟨fun x => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex x.1) x.2⟩
  have W : FieldPlaceMatching σ w κ := ⟨fun h => by simp [h] at ho, fun p a => (h1 p).1 a, fun p => (h2 p).1, fun p a => (h2 p).2.1 a⟩
  have J : ArchimedeanInclusionDatum n σ w κ j := ⟨W, fun p g => (h1 p).2 g, fun P g => (h2 P).2.2 g⟩
  have I := iF J
  have T : Tw j (θM σ n) IsRegularSemisimpleArchimedean := I.tw (cmL J hn) (fun γ hγ => (apL J hn hγ).1) (quadratic_hilbert90_archimedean J)
  refine ⟨T.tp, ?_⟩
  obtain ⟨U, hU, h⟩ := I.desc T (cmF hn) (cjF J hn) (mI F n) (mI L n)
  refine ⟨U, hU, fun f hf hs => ?_⟩
  obtain ⟨-, Φ, cΦ, e⟩ := hf
  let lin : BaseMatrixAlgebra (RP F) (CP F) n →ₗ[ℝ] (RP F → Fin n → Fin n → ℝ) × (CP F → Fin n → Fin n → ℂ) :=
    { toFun := fun a => (fun p i k => a.1 p i k, fun p i k => a.2 p i k)
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl }
  let lin' : (RP L → Fin n → Fin n → ℝ) × (CP L → Fin n → Fin n → ℂ) →ₗ[ℝ] ExtensionMatrixAlgebra (RP F) (CP F) n :=
    { toFun := fun p q => Matrix.of fun a b => kq κ q (p.2 (w q) a b)
      map_add' := fun a b => by
        funext q; ext i l; simp
      map_smul' := fun r a => by
        funext q; ext i l
        simp [(IC_kq_of_forall_IC W.k q).real] }
  have eft : ∀ g, Φ (lin.toContinuousLinearMap (BaseGroupToMatrixAlgebra n g)) = f g := fun g => (e g).symm
  obtain ⟨q, cq, sq, om⟩ := h (Φ ∘ lin.toContinuousLinearMap) (cΦ.comp (ContinuousLinearMap.contDiff _))
    (fun g hg => hs (subset_tsupport _ (by rw [Function.mem_support, ← eft]; exact hg)))
  refine ⟨q ∘ ExtensionGroupToMatrixAlgebra n w κ, ⟨sq, q ∘ lin'.toContinuousLinearMap, cq.comp (ContinuousLinearMap.contDiff _), fun y => rfl⟩, ?_⟩
  have : (Φ ∘ lin.toContinuousLinearMap) ∘ BaseGroupToMatrixAlgebra n = f := funext eft
  rw [this] at om
  exact om
end UnitaryWhittaker.M
end
end
