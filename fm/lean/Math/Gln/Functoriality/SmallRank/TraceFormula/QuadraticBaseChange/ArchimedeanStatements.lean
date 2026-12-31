import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.Halving
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
section defs
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
def θM (σ : L ≃ₐ[F] L) (n : ℕ) : ArchimedeanGL₄ L n →* ArchimedeanGL₄ L n := (MonoidHom.fst _ _).comp
  ((AutomorphicRepresentationsGL.cjE σ.toRingEquiv : GA L (Fin n) ≃ₜ* GA L (Fin n)).toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _))
def IsArchimedeanInclusion {n : ℕ} (j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) : Prop := ∃ (wI : RP F ⊕ CP F × Fin 2 ≃ CP L) (κ : CP F × Fin 2 → ℂ →+* ℂ),
  (∀ p, (∀ a : F, AutomorphicRepresentationsGL.coE (wI (.inl p)) (algebraMap F L a) = AutomorphicRepresentationsGL.reE p a) ∧
    ∀ g, (j g).2 (wI (.inl p)) = GeneralLinearGroup.map Complex.ofRealHom (g.1 p)) ∧
  ∀ p, (κ p = RingHom.id ℂ ∨ κ p = starRingEnd ℂ) ∧ (∀ a : F, AutomorphicRepresentationsGL.coE (wI (.inr p)) (algebraMap F L a) = κ p (AutomorphicRepresentationsGL.coE p.1 a)) ∧
    ∀ g, (j g).2 (wI (.inr p)) = GeneralLinearGroup.map (κ p) (g.2 p.1)
def IsRegularSemisimpleArchimedean {n : ℕ} (g : ArchimedeanGL₄ F n) : Prop := (∀ w, (g.1 w).val.charpoly.Separable) ∧ ∀ w, (g.2 w).val.charpoly.Separable
abbrev QuadraticLocalGLProduct (n : ℕ) (T : Finset (Pl F)) : Type := ∀ u : T, GLv (Fin n) u.1
structure QuadraticBaseChangeDatum₂ (σ : L ≃ₐ[F] L) (m n : ℕ) (T N : Finset (Pl F)) (wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) where
  SL : Finset (Pl L)
  w : N → Pl L
  le : ∀ u : N, LocalCyclicExtension u.1 (w u) (m + 1)
  wT : T → Fin (m + 1) → Pl L
  ιT : ∀ u k, Fv F u.1 ≃+* Fv L (wT u k)
  eF : GA F (Fin n) ≃ₜ* (QuadraticLocalGLProduct n T × ∀ u : N, GLv (Fin n) u.1) × (FiniteAdelicGLAwayFrom₂ n (T ∪ N) × ArchimedeanGL₄ F n)
  eL : GA L (Fin n) ≃ₜ* ((Fin (m + 1) → QuadraticLocalGLProduct n T) × ∀ u : N, GLv (Fin n) (w u)) × (FiniteAdelicGLAwayFrom₂ n SL × ArchimedeanGL₄ L n)
  jS : FiniteAdelicGLAwayFrom₂ n (T ∪ N) →* FiniteAdelicGLAwayFrom₂ n SL
  θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL
  SL_iff : ∀ (u : Pl F) (x : Pl L) (ι : Fv F u →+* Fv L x), IsExt ι → (x ∈ SL ↔ u ∈ T ∪ N)
  le_ext : ∀ u, IsExt (le u).ι
  w_uniq : ∀ (u : N) (x : Pl L) (ι : Fv F u.1 →+* Fv L x), IsExt ι → x = w u
  ιT_ext : ∀ u k, IsExt (ιT u k).toRingHom ∧ (∀ a, ‖ιT u k a‖ = ‖a‖) ∧ SymplecticTransfer.qv (wT u k) = SymplecticTransfer.qv u.1
  wT_all : ∀ (u : T) (x : Pl L) (ι : Fv F u.1 →+* Fv L x), IsExt ι → ∃! k, x = wT u k
  F_inf : ∀ g, (eF g).2.2 = g.1
  F_T : ∀ g u, (eF g).1.1 u = cp u.1 g.2
  F_N : ∀ g u, (eF g).1.2 u = cp u.1 g.2
  F_S : ∀ g, ∀ u ∉ T ∪ N, cp u (eF g).2.1.1 = cp u g.2
  L_inf : ∀ x, (eL x).2.2 = x.1
  L_T : ∀ x u k, cp (wT u k) x.2 = GeneralLinearGroup.map (ιT u k).toRingHom ((eL x).1.1 k u)
  L_N : ∀ x u, (eL x).1.2 u = cp (w u) x.2
  L_S : ∀ x, ∀ y ∉ SL, cp y (eL x).2.1.1 = cp y x.2
  j_S : ∀ g (u : Pl F) (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → cp y (jS g).1 = GeneralLinearGroup.map ι (cp u g.1)
  θ_S : ∀ g : FiniteAdelicGLAwayFrom₂ n SL, ((1, (θS g).1) : GA L (Fin n)) = AutomorphicRepresentationsGL.cjE σ.toRingEquiv (1, g.1)
  cj : ∀ x, eL (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) = ((fun k => (eL x).1.1 (k + 1), fun u => (le u).θ n ((eL x).1.2 u)),
    (θS (eL x).2.1, θM σ n x.1))
  rat : ∀ γ : GL (Fin n) F, eL (rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ)) =
    ((fun _ => (eF (rationalToAdelicGL₄ F _ γ)).1.1, fun u => (le u).j n ((eF (rationalToAdelicGL₄ F _ γ)).1.2 u)),
      (jS (eF (rationalToAdelicGL₄ F _ γ)).2.1, wI (rationalToAdelicGL₄ F _ γ).1))
  cen : ∀ t, eL (scA (aI t)) = (1, (1, wI (scA (aI t) : GA F (Fin n)).1))
variable {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
abbrev quadraticPlacesAbove (b : QuadraticBaseChangeDatum₂ σ m n T N wI) : (Fin (m + 1) × T) ⊕ N → Pl L := Sum.elim (fun p => b.wT p.2 p.1) b.w
def fL (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : T) (t : SimpleSupercuspidalType v.1 n) (κ : Fin (m + 1) → ℤ)
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) : ∀ i, GLv (Fin n) (quadraticPlacesAbove b i) → ℂ
  | .inl p => pf (b.ιT p.2 p.1) (fT U v t (κ p.1) p.2)
  | .inr u => φ u
def quadraticSplitFactorEmbedding (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (k : Fin (m + 1)) : QuadraticLocalGLProduct n T →* GA L (Fin n) := b.eL.symm.toMulEquiv.toMonoidHom.comp
  ((MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => QuadraticLocalGLProduct n T) k)))
def j0 (b : QuadraticBaseChangeDatum₂ σ m n T N wI) : QuadraticLocalGLProduct n T →* GA F (Fin n) := b.eF.symm.toMulEquiv.toMonoidHom.comp
  ((MonoidHom.inl _ _).comp (MonoidHom.inl _ _))
def kv (n : ℕ) (u : Pl F) : ℝ := (mv n u).real (SymplecticTransfer.IntegralGLSubgroup u (Fin n))
def kS {S : Finset (Pl F)} (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) : ℝ := μ.real {g | one S g = 1}
end defs
def ForallQuadraticExtensions (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (L ≃ₐ[F] L) → ℕ → ∀ n : ℕ, (ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) → Prop) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyComplex L] [Algebra F L]
  [IsGalois F L] (σ : L ≃ₐ[F] L) (m n : ℕ) (wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n), m = 1 → Module.finrank F L = m + 1 → orderOf σ = m + 1 →
  0 < n → IsArchimedeanInclusion wI → P F L σ m n wI
def ExistsArchimedeanInclusion : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyComplex L]
  [Algebra F L], Module.finrank F L = 2 → ∀ n, ∃ wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n, IsArchimedeanInclusion wI
def LF : Prop := ForallQuadraticExtensions fun F L _ _ _ _ _ σ m n wI => (∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) ∧
  (∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u') ∧
  (∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι') ∧
  (∀ᶠ u : Pl F in cofinite, Unram L u) ∧
  (∀ (x : Pl L) (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι → Unram L u →
    SymplecticTransfer.qv x = if Splits L u then SymplecticTransfer.qv u else SymplecticTransfer.qv u ^ (m + 1)) ∧
  ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (QuadraticBaseChangeDatum₂ σ m n T N wI)
def QuadraticUnitFundamentalLemma : Prop := ForallQuadraticExtensions fun F L _ _ _ _ _ σ m n wI => ∀ (T N : Finset (Pl F)) (b : QuadraticBaseChangeDatum₂ σ m n T N wI), (∀ u ∉ T ∪ N, Unram L u) →
  TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _) ∧ ∀ (μ : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (μ' : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)), μ.IsHaarMeasure →
    μ'.IsHaarMeasure → 0 < kS μ ∧ 0 < kS μ' ∧
      OrbitalIntegralsMatch b.jS b.θS (m + 1) μ μ' (HasRegularRationalCharpoly _) (kS μ' / kS μ : ℝ) (one b.SL) (one (T ∪ N))
def QuadraticDescentAtOne : Prop := ForallQuadraticExtensions fun F L _ _ _ _ _ σ m n wI => TwistedCentraliserProperties wI (θM σ n) (m + 1) IsRegularSemisimpleArchimedean ∧
  ∃ U ∈ 𝓝 (1 : ArchimedeanGL₄ F n), ∀ f : ArchimedeanGL₄ F n → ℂ, SmI f → tsupport f ⊆ U →
    ∃ φ : ArchimedeanGL₄ L n → ℂ, SmI φ ∧ OrbitalIntegralsMatch wI (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 φ f
def QuadraticGeometricComparison : Prop := ForallQuadraticExtensions fun F L _ _ _ _ _ σ m n wI => ∃ C₀ : ℂ, C₀ ≠ 0 ∧ ∀ (T N : Finset (Pl F)) (b : QuadraticBaseChangeDatum₂ σ m n T N wI),
  (∀ u ∉ T ∪ N, Unram L u) → ∀ (c : ℝ) (μF : Measure (GA F (Fin n))) (μL : Measure (GA L (Fin n))) (DF DL)
    (m₀ : Measure (QuadraticLocalGLProduct n T)) (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u)))
    (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)), 0 < c → m₀.IsHaarMeasure → (∀ u, (mF u).IsHaarMeasure) →
    (∀ u, (mL u).IsHaarMeasure) → sF.IsHaarMeasure → sL.IsHaarMeasure →
    μF.map b.eF = (m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n)) →
    μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n)) →
    IsFundamentalDomain (Gam F n ((m + 1) * c)) DF μF → IsFundamentalDomain (Gam L n c) DL μL →
  ∀ (v : T) (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ)
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ),
    (∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k)) →
    (∀ y : Fin (m + 1) → QuadraticLocalGLProduct n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod v)) →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u)) →
    SmI A → SmI B → OrbitalIntegralsMatch wI (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 A B →
    ∫ x in DL, AutomorphicKernel (Gam L n c) (fun y => (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) *
        (one b.SL (b.eL y).2.1 * A y.1)) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μL =
      C₀ * (kS sL / kS sF : ℝ) * (∏ u, a u) * ∫ x in DF, AutomorphicKernel (Gam F n ((m + 1) * c))
        (fun y => cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B y.1)) x x ∂μF
end UnitaryWhittaker.M
end
end
section
open scoped NumberField Topology Classical
open NumberField NumberField.InfinitePlace Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison AutomorphicRepresentationsGL
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
def IsInclusionPlaceData {n : ℕ} (j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) (wI : RP F ⊕ CP F × Fin 2 ≃ CP L) (κ : CP F × Fin 2 → ℂ →+* ℂ) : Prop :=
  (∀ p, (∀ a : F, AutomorphicRepresentationsGL.coE (wI (.inl p)) (algebraMap F L a) = AutomorphicRepresentationsGL.reE p a) ∧
    ∀ g, (j g).2 (wI (.inl p)) = GeneralLinearGroup.map Complex.ofRealHom (g.1 p)) ∧
  ∀ p, (κ p = RingHom.id ℂ ∨ κ p = starRingEnd ℂ) ∧ (∀ a : F, AutomorphicRepresentationsGL.coE (wI (.inr p)) (algebraMap F L a) = κ p (AutomorphicRepresentationsGL.coE p.1 a)) ∧
    ∀ g, (j g).2 (wI (.inr p)) = GeneralLinearGroup.map (κ p) (g.2 p.1)
theorem isArchimedeanInclusion_iff {n : ℕ} {j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} : IsArchimedeanInclusion j ↔ ∃ wI κ, IsInclusionPlaceData j wI κ := Iff.rfl
theorem θM_snd (σ : L ≃ₐ[F] L) {n : ℕ} (x : ArchimedeanGL₄ L n) (w : CP L) :
    (θM σ n x).2 w = GeneralLinearGroup.map (AutomorphicRepresentationsGL.tau σ.toRingEquiv w) (x.2 (AutomorphicRepresentationsGL.cpE σ.toRingEquiv w)) := rfl
theorem θM_fst (σ : L ≃ₐ[F] L) {n : ℕ} (x : ArchimedeanGL₄ L n) (r : RP L) : (θM σ n x).1 r = x.1 (AutomorphicRepresentationsGL.rpE σ.toRingEquiv r) := rfl
theorem cjE_fst_eq_infinite_automorphism (σ : L ≃ₐ[F] L) {n : ℕ} (x : GA L (Fin n)) : (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x).1 = θM σ n x.1 := rfl
namespace QuadraticCompatibleDecompositions
theorem comap_inj {w w' : CP L} (h : w.1 = w'.1) : w = w' := Subtype.ext h
theorem isEmpty_realPlace_of_isTotallyComplex [IsTotallyComplex L] : IsEmpty (RP L) :=
  ⟨fun w => not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem norm_κ {κ : ℂ →+* ℂ} (h : κ = RingHom.id ℂ ∨ κ = starRingEnd ℂ) (z : ℂ) : ‖κ z‖ = ‖z‖ := by
  rcases h with h | h <;> simp [h]
theorem κ_real {κ : ℂ →+* ℂ} (h : κ = RingHom.id ℂ ∨ κ = starRingEnd ℂ) (x : ℝ) : κ x = x := by
  rcases h with h | h <;> simp [h]
theorem κ_cont {κ : ℂ →+* ℂ} (h : κ = RingHom.id ℂ ∨ κ = starRingEnd ℂ) : Continuous κ := by
  rcases h with h | h <;> rw [h]
  exacts [continuous_id, Complex.continuous_conj]
theorem κ_κ {κ : ℂ →+* ℂ} (h : κ = RingHom.id ℂ ∨ κ = starRingEnd ℂ) (z : ℂ) : κ (κ z) = z := by
  rcases h with h | h <;> simp [h]
theorem comap_inl {n : ℕ} {j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} {wI κ} (h : IsInclusionPlaceData j wI κ) (p : RP F) :
    (wI (.inl p)).1.comap (algebraMap F L) = p.1 := by
  refine InfinitePlace.ext _ _ fun a => ?_
  rw [comap_apply, ← norm_embedding_eq (wI (.inl p)).1]
  change ‖AutomorphicRepresentationsGL.coE (wI (.inl p)) (algebraMap F L a)‖ = _
  rw [(h.1 p).1 a, ← norm_embedding_eq p.1, AutomorphicRepresentationsGL.reE, embedding_of_isReal_apply]
theorem comap_inr {n : ℕ} {j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} {wI κ} (h : IsInclusionPlaceData j wI κ) (p : CP F × Fin 2) :
    (wI (.inr p)).1.comap (algebraMap F L) = p.1.1 := by
  refine InfinitePlace.ext _ _ fun a => ?_
  rw [comap_apply, ← norm_embedding_eq (wI (.inr p)).1]
  change ‖AutomorphicRepresentationsGL.coE (wI (.inr p)) (algebraMap F L a)‖ = _
  rw [(h.2 p).2.1 a, norm_κ (h.2 p).1, ← norm_embedding_eq p.1.1]
  rfl
theorem hom_eq (q : CP F) {a b : ℂ →+* ℂ} (ha : a = RingHom.id ℂ ∨ a = starRingEnd ℂ)
    (hb : b = RingHom.id ℂ ∨ b = starRingEnd ℂ) (h : ∀ x, a (AutomorphicRepresentationsGL.coE q x) = b (AutomorphicRepresentationsGL.coE q x)) : a = b := by
  have nr : ¬ ∀ x, starRingEnd ℂ (AutomorphicRepresentationsGL.coE q x) = AutomorphicRepresentationsGL.coE q x := fun hx =>
    not_isReal_iff_isComplex.2 q.2 (isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
      rw [ComplexEmbedding.conjugate_coe_eq]; exact hx x)))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd (fun x => (h x).symm) nr
  · exact absurd h nr
  · rfl
variable [IsGalois F L] {σ : L ≃ₐ[F] L}
theorem aut_eq (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (τ : L ≃ₐ[F] L) (h : τ ≠ 1) : τ = σ := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[F] L)).1 (by
    rw [IsGalois.card_aut_eq_finrank, hd])
  have hs : σ ≠ 1 := fun e => by rw [e, orderOf_one] at ho; omega
  rw [hy τ h, hy σ hs]
theorem cpE_val_eq_inv_smul (σ : L ≃ₐ[F] L) (w : CP L) : (AutomorphicRepresentationsGL.cpE σ.toRingEquiv w).1 = σ⁻¹ • w.1 := rfl
theorem comap_cpE (σ : L ≃ₐ[F] L) (w : CP L) :
    (AutomorphicRepresentationsGL.cpE σ.toRingEquiv w).1.comap (algebraMap F L) = w.1.comap (algebraMap F L) := by
  change (w.1.comap σ.toRingEquiv.toRingHom).comap _ = w.1.comap _
  rw [← comap_comp]
  congr 1; exact RingHom.ext fun a => σ.commutes a
theorem ne_one (ho : orderOf σ = 2) : σ ≠ 1 := fun e => by rw [e, orderOf_one] at ho; omega
theorem inv_eq (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) : σ⁻¹ = σ :=
  aut_eq hd ho _ (inv_ne_one.2 (ne_one ho))
theorem cpE_ne_self_of_isComplex (ho : orderOf σ = 2) (w : CP L) (hc : (w.1.comap (algebraMap F L)).IsComplex) :
    AutomorphicRepresentationsGL.cpE σ.toRingEquiv w ≠ w := fun e => by
  have hu : IsUnramified F w.1 := isUnramified_iff.2 (.inr hc)
  have hs := isUnramified_iff_stabilizer_eq_bot.1 hu
  have : σ⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[F] L) w.1 := MulAction.mem_stabilizer_iff.2 ((cpE_val_eq_inv_smul σ w).symm.trans (congrArg Subtype.val e))
  rw [hs, Subgroup.mem_bot, inv_eq_one] at this
  exact ne_one ho this
theorem cpE_eq_self_of_isReal (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (w : CP L) (hr : (w.1.comap (algebraMap F L)).IsReal) :
    AutomorphicRepresentationsGL.cpE σ.toRingEquiv w = w := by
  have hu : ¬ IsUnramified F w.1 := fun hu => by
    rcases isUnramified_iff.1 hu with h1 | h1
    · exact not_isReal_iff_isComplex.2 w.2 h1
    · exact not_isReal_iff_isComplex.2 h1 hr
  have hc := not_isUnramified_iff_card_stabilizer_eq_two.1 hu
  have htop : MulAction.stabilizer (L ≃ₐ[F] L) w.1 = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [hc, IsGalois.card_aut_eq_finrank, hd])
  have : σ⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[F] L) w.1 := htop ▸ Subgroup.mem_top _
  exact Subtype.ext ((cpE_val_eq_inv_smul σ w).trans (MulAction.mem_stabilizer_iff.1 this))
theorem tau_fix (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (w : CP L) (hr : (w.1.comap (algebraMap F L)).IsReal) :
    AutomorphicRepresentationsGL.tau σ.toRingEquiv w = starRingEnd ℂ := by
  rcases AutomorphicRepresentationsGL.tau_or σ.toRingEquiv w with h | h
  · exfalso
    refine ne_one ho (AlgEquiv.ext fun a => (AutomorphicRepresentationsGL.coE w).injective ?_)
    have := AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv w a
    rw [cpE_eq_self_of_isReal hd ho w hr, h] at this
    exact this.symm
  · exact h
end QuadraticCompatibleDecompositions
section coords
open QuadraticCompatibleDecompositions
variable [IsGalois F L] {σ : L ≃ₐ[F] L} {n : ℕ} {j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} {wI : RP F ⊕ CP F × Fin 2 ≃ CP L}
  {κ : CP F × Fin 2 → ℂ →+* ℂ}
theorem cpE_apply_inl_eq_self (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (p : RP F) :
    AutomorphicRepresentationsGL.cpE σ.toRingEquiv (wI (.inl p)) = wI (.inl p) :=
  cpE_eq_self_of_isReal hd ho _ (by rw [comap_inl h]; exact p.2)
theorem tau_inl (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (p : RP F) :
    AutomorphicRepresentationsGL.tau σ.toRingEquiv (wI (.inl p)) = starRingEnd ℂ :=
  tau_fix hd ho _ (by rw [comap_inl h]; exact p.2)
theorem cpE_apply_inr_eq_succ (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (q : CP F) (k : Fin 2) :
    AutomorphicRepresentationsGL.cpE σ.toRingEquiv (wI (.inr (q, k))) = wI (.inr (q, k + 1)) := by
  have h1 := comap_cpE σ (wI (.inr (q, k)))
  have hne := cpE_ne_self_of_isComplex ho (wI (.inr (q, k))) (by rw [comap_inr h]; exact q.2)
  obtain ⟨i, hi⟩ := wI.surjective (AutomorphicRepresentationsGL.cpE σ.toRingEquiv (wI (.inr (q, k))))
  rw [← hi] at h1 hne ⊢
  rcases i with p | ⟨q', k'⟩
  · rw [comap_inl h, comap_inr h] at h1
    exact absurd (h1 ▸ p.2) (not_isReal_iff_isComplex.2 q.2)
  · rw [comap_inr h, comap_inr h] at h1
    obtain rfl : q' = q := Subtype.ext h1
    have hk : k' ≠ k := fun e => hne (by rw [e])
    have aux : ∀ a b : Fin 2, b ≠ a → b = a + 1 := by decide
    rw [aux k k' hk]
theorem tau_inr (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (q : CP F) (k : Fin 2) :
    AutomorphicRepresentationsGL.tau σ.toRingEquiv (wI (.inr (q, k))) = (κ (q, k)).comp (κ (q, k + 1)) := by
  have or2 : ∀ {a b : ℂ →+* ℂ}, (a = RingHom.id ℂ ∨ a = starRingEnd ℂ) → (b = RingHom.id ℂ ∨ b = starRingEnd ℂ) →
      (a.comp b = RingHom.id ℂ ∨ a.comp b = starRingEnd ℂ) := fun ha hb => by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl (RingHom.ext fun z => by simp)
  have e : (AutomorphicRepresentationsGL.tau σ.toRingEquiv (wI (.inr (q, k)))).comp (κ (q, k + 1)) = κ (q, k) :=
    hom_eq q (or2 (AutomorphicRepresentationsGL.tau_or _ _) (h.2 _).1) (h.2 _).1 fun x => by
      have h1 := AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv (wI (.inr (q, k))) (algebraMap F L x)
      rw [cpE_apply_inr_eq_succ hd ho h, (h.2 _).2.1 x] at h1
      refine h1.trans ?_
      rw [show σ.toRingEquiv (algebraMap F L x) = algebraMap F L x from σ.commutes x, (h.2 _).2.1 x]
  rw [← e]
  exact RingHom.ext fun z => by simp [κ_κ (h.2 (q, k + 1)).1]
theorem map_map_gl {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B) (x : GL (Fin n) A) :
    GeneralLinearGroup.map f (GeneralLinearGroup.map g x) = GeneralLinearGroup.map (f.comp g) x := rfl
theorem θM_inl (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (x : ArchimedeanGL₄ L n) (p : RP F) :
    (θM σ n x).2 (wI (.inl p)) = GeneralLinearGroup.map (starRingEnd ℂ) (x.2 (wI (.inl p))) := by
  rw [θM_snd, cpE_apply_inl_eq_self hd ho h, tau_inl hd ho h]
theorem θM_inr (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (x : ArchimedeanGL₄ L n) (q : CP F) (k : Fin 2) :
    (θM σ n x).2 (wI (.inr (q, k))) =
      GeneralLinearGroup.map (κ (q, k)) (GeneralLinearGroup.map (κ (q, k + 1)) (x.2 (wI (.inr (q, k + 1))))) := by
  rw [θM_snd, cpE_apply_inr_eq_succ hd ho h, tau_inr hd ho h]; rfl
theorem map_κκ (h : IsInclusionPlaceData j wI κ) (p : CP F × Fin 2) (y : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (κ p) (GeneralLinearGroup.map (κ p) y) = y :=
  Units.ext (Matrix.ext fun _ _ => κ_κ (h.2 p).1 _)
theorem θM_inr' (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (x : ArchimedeanGL₄ L n) (q : CP F) (k : Fin 2) :
    GeneralLinearGroup.map (κ (q, k)) ((θM σ n x).2 (wI (.inr (q, k)))) =
      GeneralLinearGroup.map (κ (q, k + 1)) (x.2 (wI (.inr (q, k + 1)))) := by
  rw [θM_inr hd ho h, map_κκ h]
theorem GI_ext_of_isTotallyComplex [IsTotallyComplex L] {x y : ArchimedeanGL₄ L n} (e : ∀ i, x.2 (wI i) = y.2 (wI i)) : x = y := by
  have := isEmpty_realPlace_of_isTotallyComplex (L := L)
  refine Prod.ext (funext fun r => (IsEmpty.false r).elim) (funext fun w => ?_)
  obtain ⟨i, rfl⟩ := wI.surjective w
  exact e i
theorem θM_j [IsTotallyComplex L] (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (g : ArchimedeanGL₄ F n) :
    θM σ n (j g) = j g := by
  refine GI_ext_of_isTotallyComplex (wI := wI) fun i => ?_
  rcases i with p | ⟨q, k⟩
  · rw [θM_inl hd ho h, (h.1 p).2]
    exact Units.ext (Matrix.ext fun _ _ => Complex.conj_ofReal _)
  · rw [θM_inr hd ho h, (h.2 _).2.2, (h.2 _).2.2, map_κκ h]
theorem j_cont [IsTotallyComplex L] (h : IsInclusionPlaceData j wI κ) : Continuous j := by
  have := isEmpty_realPlace_of_isTotallyComplex (L := L)
  refine (continuous_pi fun r => (IsEmpty.false r).elim).prodMk (continuous_pi fun w => ?_)
  obtain ⟨i, rfl⟩ := wI.surjective w
  rcases i with p | p
  · exact ((AutomorphicRepresentationsGL.glmap_cont Complex.continuous_ofReal).comp ((continuous_apply p).comp continuous_fst)).congr
      fun g => ((h.1 p).2 g).symm
  · exact ((AutomorphicRepresentationsGL.glmap_cont (κ_cont (h.2 p).1)).comp ((continuous_apply p.1).comp continuous_snd)).congr
      fun g => ((h.2 p).2.2 g).symm
theorem j_inj (h : IsInclusionPlaceData j wI κ) : Function.Injective j := by
  intro g g' e
  refine Prod.ext (funext fun p => ?_) (funext fun q => ?_)
  · have h1 := congrArg (fun x : ArchimedeanGL₄ L n => x.2 (wI (.inl p))) e
    simp only [(h.1 p).2] at h1
    exact Units.ext (Matrix.ext fun a b => Complex.ofReal_injective
      (congrArg (fun y : GL (Fin n) ℂ => y.val a b) h1))
  · have h1 := congrArg (fun x : ArchimedeanGL₄ L n => x.2 (wI (.inr (q, 0)))) e
    simp only [(h.2 _).2.2] at h1
    have h2 := congrArg (GeneralLinearGroup.map (κ (q, 0))) h1
    rwa [map_κκ h, map_κκ h] at h2
def eI [IsTotallyComplex L] (h : IsInclusionPlaceData j wI κ) : ArchimedeanGL₄ L n ≃ₜ* (RP F → GL (Fin n) ℂ) × (CP F × Fin 2 → GL (Fin n) ℂ) where
  toFun x := (fun p => x.2 (wI (.inl p)), fun p => GeneralLinearGroup.map (κ p) (x.2 (wI (.inr p))))
  invFun y := (1, fun w => Sum.elim y.1 (fun p => GeneralLinearGroup.map (κ p) (y.2 p)) (wI.symm w))
  left_inv x := GI_ext_of_isTotallyComplex (wI := wI) fun i => by
    rcases i with p | p
    · simp
    · simp [map_κκ h]
  right_inv y := Prod.ext (funext fun p => by simp) (funext fun p => by simp [map_κκ h])
  map_mul' x y := Prod.ext rfl (funext fun p => map_mul (GeneralLinearGroup.map (κ p)) _ _)
  continuous_toFun := (continuous_pi fun p => (continuous_apply _).comp continuous_snd).prodMk
    (continuous_pi fun p => (AutomorphicRepresentationsGL.glmap_cont (κ_cont (h.2 p).1)).comp ((continuous_apply _).comp continuous_snd))
  continuous_invFun := by
    have := isEmpty_realPlace_of_isTotallyComplex (L := L)
    refine (continuous_pi fun r => (IsEmpty.false r).elim).prodMk (continuous_pi fun w => ?_)
    obtain ⟨i, rfl⟩ := wI.surjective w
    rcases i with p | p
    · simpa [Function.comp_def] using (continuous_apply p).comp continuous_fst
    · simpa [Function.comp_def] using (AutomorphicRepresentationsGL.glmap_cont (κ_cont (h.2 p).1)).comp ((continuous_apply p).comp continuous_snd)
theorem archimedeanEquiv_apply [IsTotallyComplex L] (h : IsInclusionPlaceData j wI κ) (x : ArchimedeanGL₄ L n) :
    eI h x = (fun p => x.2 (wI (.inl p)), fun p => GeneralLinearGroup.map (κ p) (x.2 (wI (.inr p)))) := rfl
theorem eI_embedding_eq_diagonal [IsTotallyComplex L] (h : IsInclusionPlaceData j wI κ) (g : ArchimedeanGL₄ F n) :
    eI h (j g) = (fun p => GeneralLinearGroup.map Complex.ofRealHom (g.1 p), fun p => g.2 p.1) :=
  Prod.ext (funext fun p => (h.1 p).2 g) (funext fun p => by
    change GeneralLinearGroup.map (κ p) ((j g).2 (wI (.inr p))) = _
    rw [(h.2 p).2.2, map_κκ h])
theorem eI_theta_eq_conj_swap [IsTotallyComplex L] (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) (h : IsInclusionPlaceData j wI κ) (x : ArchimedeanGL₄ L n) :
    eI h (θM σ n x) = (fun p => GeneralLinearGroup.map (starRingEnd ℂ) ((eI h x).1 p),
      fun p => (eI h x).2 (p.1, p.2 + 1)) :=
  Prod.ext (funext fun p => θM_inl hd ho h x p) (funext fun p => θM_inr' hd ho h x p.1 p.2)
end coords
end UnitaryWhittaker.M
end
end
section
open scoped NumberField Topology Classical
open NumberField NumberField.InfinitePlace Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticCompatibleDecompositions
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison AutomorphicRepresentationsGL
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem exists_κ (w : CP L) (q : CP F) (h : w.1.comap (algebraMap F L) = q.1) :
    ∃ κ : ℂ →+* ℂ, (κ = RingHom.id ℂ ∨ κ = starRingEnd ℂ) ∧ ∀ a, AutomorphicRepresentationsGL.coE w (algebraMap F L a) = κ (AutomorphicRepresentationsGL.coE q a) := by
  have e : mk (AutomorphicRepresentationsGL.coE q) = mk ((AutomorphicRepresentationsGL.coE w).comp (algebraMap F L)) := by
    rw [← comap_mk, AutomorphicRepresentationsGL.coE, AutomorphicRepresentationsGL.coE, mk_embedding, mk_embedding, h]
  rcases mk_eq_iff.1 e with e | e
  · exact ⟨_, .inl rfl, fun a => (RingHom.congr_fun e a).symm⟩
  · refine ⟨_, .inr rfl, fun a => ?_⟩
    have := RingHom.congr_fun e a
    rw [ComplexEmbedding.conjugate_coe_eq] at this
    exact this.symm
theorem coE_algebraMap_eq_reE (w : CP L) (p : RP F) (h : w.1.comap (algebraMap F L) = p.1) (a : F) :
    AutomorphicRepresentationsGL.coE w (algebraMap F L a) = (AutomorphicRepresentationsGL.reE p a : ℂ) := by
  have e : mk ((AutomorphicRepresentationsGL.coE w).comp (algebraMap F L)) = mk p.1.embedding := by
    rw [← comap_mk, AutomorphicRepresentationsGL.coE, mk_embedding, mk_embedding, h]
  have hr : ComplexEmbedding.conjugate p.1.embedding = p.1.embedding :=
    ComplexEmbedding.isReal_iff.1 (isReal_iff.1 p.2)
  rw [AutomorphicRepresentationsGL.reE, embedding_of_isReal_apply]
  rcases mk_eq_iff.1 e with e | e
  · exact RingHom.congr_fun e a
  · have h2 := RingHom.congr_fun e a
    have h3 := RingHom.congr_fun hr a
    rw [ComplexEmbedding.conjugate_coe_eq] at h2 h3
    rw [← h3, ← h2, Complex.conj_conj]; rfl
variable [IsGalois F L]
theorem fibre {σ : L ≃ₐ[F] L} (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) {w w' : CP L}
    (h : w.1.comap (algebraMap F L) = w'.1.comap (algebraMap F L)) : w' = w ∨ w' = AutomorphicRepresentationsGL.cpE σ.toRingEquiv w := by
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_comap_eq (k := F) (w := w.1) (w' := w'.1) h
  by_cases h1 : τ = 1
  · rw [h1, one_smul] at hτ
    exact .inl (Subtype.ext hτ.symm)
  · refine .inr (Subtype.ext ?_)
    rw [cpE_val_eq_inv_smul, inv_eq hd ho, ← aut_eq hd ho τ h1, hτ]
variable [IsTotallyComplex L]
theorem exists_up (v : InfinitePlace F) : ∃ w : CP L, w.1.comap (algebraMap F L) = v := by
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace L, w.comap (algebraMap F L) = v := comap_surjective v
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩, hw⟩
def up (v : InfinitePlace F) : CP L := (exists_up v).choose
theorem up_spec (v : InfinitePlace F) : (up (L := L) v).1.comap (algebraMap F L) = v := (exists_up v).choose_spec
def fW (σ : L ≃ₐ[F] L) : RP F ⊕ CP F × Fin 2 → CP L
  | .inl p => up p.1
  | .inr (q, k) => if k = 0 then up q.1 else AutomorphicRepresentationsGL.cpE σ.toRingEquiv (up q.1)
theorem comap_placeAbove_inl (σ : L ≃ₐ[F] L) (p : RP F) : (fW σ (.inl p)).1.comap (algebraMap F L) = p.1 := up_spec _
theorem comap_placeAbove_inr (σ : L ≃ₐ[F] L) (p : CP F × Fin 2) : (fW σ (.inr p)).1.comap (algebraMap F L) = p.1.1 := by
  obtain ⟨q, k⟩ := p
  change (if k = 0 then up q.1 else AutomorphicRepresentationsGL.cpE σ.toRingEquiv (up q.1)).1.comap _ = _
  split_ifs
  · exact up_spec _
  · rw [comap_cpE, up_spec]
theorem fW_inr_one_eq_cpE (σ : L ≃ₐ[F] L) (q : CP F) : fW σ (.inr (q, 1)) = AutomorphicRepresentationsGL.cpE σ.toRingEquiv (fW σ (.inr (q, 0))) := by
  change (if (1 : Fin 2) = 0 then up q.1 else AutomorphicRepresentationsGL.cpE σ.toRingEquiv (up q.1)) =
    AutomorphicRepresentationsGL.cpE σ.toRingEquiv (if (0 : Fin 2) = 0 then up q.1 else AutomorphicRepresentationsGL.cpE σ.toRingEquiv (up q.1))
  rw [if_neg (by decide), if_pos rfl]
theorem fW_bijective {σ : L ≃ₐ[F] L} (hd : Module.finrank F L = 2) (ho : orderOf σ = 2) : Function.Bijective (fW σ) := by
  constructor
  · rintro (p | ⟨q, k⟩) (p' | ⟨q', k'⟩) e
    · have := (comap_placeAbove_inl σ p).symm.trans ((congrArg (fun w : CP L => w.1.comap (algebraMap F L)) e).trans (comap_placeAbove_inl σ p'))
      rw [Subtype.ext this]
    · have := (comap_placeAbove_inl σ p).symm.trans ((congrArg (fun w : CP L => w.1.comap (algebraMap F L)) e).trans (comap_placeAbove_inr σ (q', k')))
      exact absurd (this ▸ p.2) (not_isReal_iff_isComplex.2 q'.2)
    · have := (comap_placeAbove_inr σ (q, k)).symm.trans ((congrArg (fun w : CP L => w.1.comap (algebraMap F L)) e).trans (comap_placeAbove_inl σ p'))
      exact absurd (this ▸ p'.2) (not_isReal_iff_isComplex.2 q.2)
    · have hq := (comap_placeAbove_inr σ (q, k)).symm.trans ((congrArg (fun w : CP L => w.1.comap (algebraMap F L)) e).trans (comap_placeAbove_inr σ (q', k')))
      obtain rfl : q = q' := Subtype.ext hq
      have hne := cpE_ne_self_of_isComplex ho (up (L := L) q.1) (by rw [up_spec]; exact q.2)
      have aux : ∀ a b : Fin 2, a = b ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by decide
      rcases aux k k' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h]
      · change (if k = 0 then up q.1 else _) = (if k' = 0 then _ else _) at e
        rw [if_pos h1, if_neg h2] at e
        exact absurd e.symm hne
      · change (if k = 0 then up q.1 else _) = (if k' = 0 then _ else _) at e
        rw [if_neg h1, if_pos h2] at e
        exact absurd e hne
  · intro w
    rcases isReal_or_isComplex (w.1.comap (algebraMap F L)) with h | h
    · refine ⟨.inl ⟨_, h⟩, ?_⟩
      rcases fibre hd ho (comap_placeAbove_inl σ ⟨_, h⟩) with e | e
      · exact e.symm
      · exact (cpE_eq_self_of_isReal hd ho _ (by rw [comap_placeAbove_inl]; exact h)).symm.trans e.symm
    · have e0 : (fW σ (.inr (⟨_, h⟩, 0))).1.comap (algebraMap F L) = w.1.comap (algebraMap F L) := comap_placeAbove_inr σ (⟨_, h⟩, 0)
      rcases fibre hd ho e0 with e | e
      · exact ⟨_, e.symm⟩
      · refine ⟨.inr (⟨_, h⟩, 1), ?_⟩
        refine Eq.trans ?_ e.symm
        exact fW_inr_one_eq_cpE σ _
end UnitaryWhittaker.M.QuadraticCompatibleDecompositions
namespace UnitaryWhittaker.M
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison AutomorphicRepresentationsGL QuadraticCompatibleDecompositions
theorem existsArchimedeanInclusion_holds : ExistsArchimedeanInclusion := by
  intro F L _ _ _ _ _ _ hd n
  have : IsGalois F L := by
    have : Algebra.IsQuadraticExtension F L := ⟨hd⟩
    infer_instance
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[F] L, σ ≠ 1 := by
    obtain ⟨y, hy, -⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[F] L)).1 (by rw [IsGalois.card_aut_eq_finrank, hd])
    exact ⟨y, hy⟩
  have ho : orderOf σ = 2 := by
    have h2 := orderOf_dvd_natCard σ
    rw [IsGalois.card_aut_eq_finrank, hd] at h2
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hσ
    · exact h
  let wE : RP F ⊕ CP F × Fin 2 ≃ CP L := Equiv.ofBijective _ (fW_bijective hd ho)
  have hκ : ∀ p : CP F × Fin 2, ∃ κ : ℂ →+* ℂ, (κ = RingHom.id ℂ ∨ κ = starRingEnd ℂ) ∧
      ∀ a, AutomorphicRepresentationsGL.coE (wE (.inr p)) (algebraMap F L a) = κ (AutomorphicRepresentationsGL.coE p.1 a) := fun p => exists_κ _ p.1 (comap_placeAbove_inr σ p)
  choose κ κ1 κ2 using hκ
  let jj : CP L → (ArchimedeanGL₄ F n →* GL (Fin n) ℂ) := fun w => Sum.elim
    (fun p => (GeneralLinearGroup.map Complex.ofRealHom).comp ((Pi.evalMonoidHom _ p).comp (MonoidHom.fst _ _)))
    (fun p => (GeneralLinearGroup.map (κ p)).comp ((Pi.evalMonoidHom _ p.1).comp (MonoidHom.snd _ _))) (wE.symm w)
  refine ⟨MonoidHom.prod 1 (MonoidHom.pi jj), wE, κ, fun p => ⟨fun a => coE_algebraMap_eq_reE _ p (comap_placeAbove_inl σ p) a, fun g => ?_⟩,
    fun p => ⟨κ1 p, κ2 p, fun g => ?_⟩⟩
  · change jj (wE (.inl p)) g = _
    simp only [jj, Equiv.symm_apply_apply]; rfl
  · change jj (wE (.inr p)) g = _
    simp only [jj, Equiv.symm_apply_apply]; rfl
end UnitaryWhittaker.M
end
end
section
open scoped NumberField Topology Classical ENNReal ComplexConjugate
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicRepresentationsGL (GA RP CP coE reE cpE tau)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
section pl
variable {F : Type} [Field F] [NumberField F]
theorem not_forall_conj_coE_eq (q : CP F) : ¬ ∀ a, conj (coE q a) = coE q a := fun h =>
  InfinitePlace.not_isReal_iff_isComplex.2 q.2 (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext h)))
theorem re_inj (p p' : RP F) (h : ∀ a, reE p' a = reE p a) : p' = p := by
  have e : p'.1.embedding = p.1.embedding := RingHom.ext fun a => by
    rw [← InfinitePlace.embedding_of_isReal_apply p'.2, ← InfinitePlace.embedding_of_isReal_apply p.2]
    exact congrArg _ (h a)
  exact Subtype.ext (by rw [← InfinitePlace.mk_embedding p'.1, ← InfinitePlace.mk_embedding p.1, e])
abbrev IsIdOrConj₂ (A : ℂ →+* ℂ) : Prop := A = RingHom.id ℂ ∨ A = starRingEnd ℂ
theorem isIdOrConj_comp {A B : ℂ →+* ℂ} (hA : IsIdOrConj₂ A) (hB : IsIdOrConj₂ B) : IsIdOrConj₂ (A.comp B) := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (RingHom.ext fun z => Complex.conj_conj z)
theorem isIdOrConj_apply_ofReal {A : ℂ →+* ℂ} (hA : IsIdOrConj₂ A) (x : ℝ) : A x = x := by rcases hA with rfl | rfl <;> simp
theorem conj_eq_self_of_isIdOrConj_eq_ofReal {A : ℂ →+* ℂ} (hA : IsIdOrConj₂ A) (z : ℂ) (x : ℝ) (h : A z = x) : conj z = z := by
  rcases hA with rfl | rfl
  · have : z = x := h
    rw [this, Complex.conj_ofReal]
  · have : conj z = x := h
    rw [this, ← Complex.conj_ofReal, ← this, Complex.conj_conj]
theorem isIdOrConj_ext_coE {A B : ℂ →+* ℂ} (hA : IsIdOrConj₂ A) (hB : IsIdOrConj₂ B) (q : CP F) (h : ∀ a, A (coE q a) = B (coE q a)) : A = B := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · rfl
  · exact absurd (fun a => (h a).symm) (not_forall_conj_coE_eq q)
  · exact absurd h (not_forall_conj_coE_eq q)
  · rfl
theorem place_eq_of_isIdOrConj_coE_eq {A B : ℂ →+* ℂ} (hA : IsIdOrConj₂ A) (hB : IsIdOrConj₂ B) (q q' : CP F) (h : ∀ a, A (coE q' a) = B (coE q a)) : q' = q := by
  have e : InfinitePlace.mk (coE q') = InfinitePlace.mk (coE q) := by
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact congrArg _ (RingHom.ext h)
    · refine InfinitePlace.mk_eq_iff.2 (.inr (RingHom.ext fun a => ?_))
      have : coE q' a = conj (coE q a) := h a
      change conj (coE q' a) = _
      rw [this, Complex.conj_conj]
    · exact InfinitePlace.mk_eq_iff.2 (.inr (RingHom.ext h))
    · refine congrArg _ (RingHom.ext fun a => ?_)
      have := congrArg (starRingEnd ℂ) (h a)
      simpa using this
  exact Subtype.ext (by rwa [coE, coE, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding] at e)
end pl
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (σ : L ≃ₐ[F] L) {n : ℕ}
theorem θM_cont (n : ℕ) : Continuous (θM σ n) :=
  continuous_fst.comp ((AutomorphicRepresentationsGL.cjE σ.toRingEquiv : GA L (Fin n) ≃ₜ* GA L (Fin n)).continuous.comp
    (continuous_id.prodMk continuous_const))
theorem θM_snd (y : ArchimedeanGL₄ L n) (w : CP L) : (θM σ n y).2 w =
    GeneralLinearGroup.map (tau σ.toRingEquiv w) (y.2 (cpE σ.toRingEquiv w)) := rfl
theorem over_eq (w : CP L) (a : F) : tau σ.toRingEquiv w (coE (cpE σ.toRingEquiv w) (algebraMap F L a)) =
    coE w (algebraMap F L a) :=
  (AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv w _).trans (congrArg _ (σ.commutes a))
section J
variable {σ} (W : RP F ⊕ CP F × Fin 2 ≃ CP L) (κ : CP F × Fin 2 → ℂ →+* ℂ)
  (h1 : ∀ p (a : F), coE (W (.inl p)) (algebraMap F L a) = reE p a)
  (h2 : ∀ p, IsIdOrConj₂ (κ p) ∧ ∀ a : F, coE (W (.inr p)) (algebraMap F L a) = κ p (coE p.1 a))
include h1 h2
theorem real_fix (p : RP F) : cpE σ.toRingEquiv (W (.inl p)) = W (.inl p) := by
  obtain ⟨x, hx⟩ := W.surjective (cpE σ.toRingEquiv (W (.inl p)))
  have t := AutomorphicRepresentationsGL.tau_or σ.toRingEquiv (W (.inl p))
  have e := over_eq σ (W (.inl p))
  rw [← hx] at e
  rcases x with p' | y
  · have : p' = p := re_inj _ _ fun a => Complex.ofReal_injective (by
      have := e a
      rwa [h1, h1, isIdOrConj_apply_ofReal t] at this)
    rw [← hx, this]
  · exact absurd (fun a => conj_eq_self_of_isIdOrConj_eq_ofReal (isIdOrConj_comp t (h2 y).1) _ (reE p a) (by
      have := e a
      rwa [(h2 y).2, h1] at this)) (not_forall_conj_coE_eq y.1)
theorem tau_conj (hσ : σ ≠ 1) (p : RP F) : tau σ.toRingEquiv (W (.inl p)) = starRingEnd ℂ := by
  rcases AutomorphicRepresentationsGL.tau_or σ.toRingEquiv (W (.inl p)) with h | h
  · refine absurd (AlgEquiv.ext fun a => (coE (W (.inl p))).injective ?_) hσ
    have := AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv (W (.inl p)) a
    rw [real_fix W κ h1 h2, h] at this
    exact this.symm
  · exact h
theorem thetaM_apply_inclusion_of_components [IsTotallyComplex L] (j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n)
    (h3 : ∀ p g, (j g).2 (W (.inl p)) = GeneralLinearGroup.map Complex.ofRealHom (g.1 p))
    (h4 : ∀ p g, (j g).2 (W (.inr p)) = GeneralLinearGroup.map (κ p) (g.2 p.1)) (g : ArchimedeanGL₄ F n) :
    θM σ n (j g) = j g := by
  refine Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun w => ?_)
  rw [θM_snd]
  obtain ⟨x, rfl⟩ := W.surjective w
  rcases x with p | y
  · rw [real_fix W κ h1 h2, h3]
    exact Units.ext (Matrix.ext fun i j => isIdOrConj_apply_ofReal (AutomorphicRepresentationsGL.tau_or _ _) _)
  obtain ⟨x, hx⟩ := W.surjective (cpE σ.toRingEquiv (W (.inr y)))
  have t := AutomorphicRepresentationsGL.tau_or σ.toRingEquiv (W (.inr y))
  have e := over_eq σ (W (.inr y))
  rw [← hx] at e
  rcases x with p' | y'
  · refine absurd (fun a => ?_) (not_forall_conj_coE_eq y.1)
    have := e a
    rw [(h2 y).2, h1, isIdOrConj_apply_ofReal t] at this
    exact conj_eq_self_of_isIdOrConj_eq_ofReal (h2 y).1 _ _ this.symm
  have tc := isIdOrConj_comp t (h2 y').1
  have e' : ∀ a, (tau σ.toRingEquiv (W (.inr y))).comp (κ y') (coE y'.1 a) = κ y (coE y.1 a) := fun a => by
    have := e a
    rwa [(h2 y).2, (h2 y').2] at this
  have hq := place_eq_of_isIdOrConj_coE_eq tc (h2 y).1 _ _ e'
  rw [hq] at e'
  have hA := isIdOrConj_ext_coE tc (h2 y).1 y.1 e'
  rw [← hx, h4, h4, hq, ← hA]
  exact Units.ext (Matrix.ext fun i j => rfl)
end J
def ReP (σ : L ≃ₐ[F] L) (wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) : Prop := ∀ p : RP F, ∃ π : ArchimedeanGL₄ L n →* GL (Fin n) ℂ,
  (∀ g, π (wI g) = GeneralLinearGroup.map Complex.ofRealHom (g.1 p)) ∧
  ∀ y, π (θM σ n y) = GeneralLinearGroup.map (starRingEnd ℂ) (π y)
variable {σ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
theorem thetaM_apply_of_isArchimedeanInclusion [IsTotallyComplex L] (h : IsArchimedeanInclusion wI) (g : ArchimedeanGL₄ F n) : θM σ n (wI g) = wI g := by
  obtain ⟨W, κ, a, b⟩ := h
  exact thetaM_apply_inclusion_of_components W κ (fun p => (a p).1) (fun p => ⟨(b p).1, (b p).2.1⟩) wI (fun p => (a p).2) (fun p => (b p).2.2) g
theorem reP_of_isArchimedeanInclusion (hσ : σ ≠ 1) (h : IsArchimedeanInclusion wI) : ReP σ wI := fun p => by
  obtain ⟨W, κ, a, b⟩ := h
  have h1 := fun p => (a p).1
  have h2 : ∀ p, IsIdOrConj₂ (κ p) ∧ _ := fun p => (⟨(b p).1, (b p).2.1⟩ : IsIdOrConj₂ (κ p) ∧ ∀ a : F, coE (W (.inr p)) (algebraMap F L a) = κ p (coE p.1 a))
  refine ⟨(Pi.evalMonoidHom _ (W (.inl p))).comp (MonoidHom.snd _ _), fun g => (a p).2 g, fun y => ?_⟩
  change (θM σ n y).2 _ = GeneralLinearGroup.map _ (y.2 _)
  rw [θM_snd, real_fix W κ h1 h2, tau_conj W κ h1 h2 hσ]
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
end
end
section
open scoped NumberField Topology ENNReal Classical ComplexConjugate
open MeasureTheory Matrix NumberField
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M.MatrixAlgebraDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
def IC (τ : ℂ →+* ℂ) : Prop := τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ
theorem IC.inv {τ : ℂ →+* ℂ} (h : IC τ) (z : ℂ) : τ (τ z) = z := by rcases h with rfl | rfl <;> simp
theorem IC.comp {τ τ' : ℂ →+* ℂ} (h : IC τ) (h' : IC τ') : IC (τ.comp τ') := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (RingHom.ext fun z => by simp)
theorem IC.real {τ : ℂ →+* ℂ} (h : IC τ) (x : ℝ) : τ x = x := by rcases h with rfl | rfl <;> simp
section
variable {F : Type} [Field F] [NumberField F]
theorem not_real (p : CP F) {τ : ℂ →+* ℂ} (h : IC τ) (r : F → ℝ) (e : ∀ a, τ (AutomorphicRepresentationsGL.coE p a) = r a) : False := by
  have h1 : ∀ a, AutomorphicRepresentationsGL.coE p a = r a := fun a => by rw [← h.inv (AutomorphicRepresentationsGL.coE p a), e, h.real]
  have h2 : ComplexEmbedding.IsReal (AutomorphicRepresentationsGL.coE p) := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => by
    simp [ComplexEmbedding.conjugate_coe_eq, h1 a])
  exact InfinitePlace.not_isReal_iff_isComplex.2 p.2 (InfinitePlace.isReal_iff.2 h2)
theorem re_inj {p p' : RP F} (e : ∀ a, AutomorphicRepresentationsGL.reE p a = AutomorphicRepresentationsGL.reE p' a) : p = p' := by
  have h : p.1.embedding = p'.1.embedding := RingHom.ext fun a => by
    have := e a
    rw [AutomorphicRepresentationsGL.reE, AutomorphicRepresentationsGL.reE] at this
    rw [← InfinitePlace.embedding_of_isReal_apply p.2, ← InfinitePlace.embedding_of_isReal_apply p'.2, this]
  exact Subtype.ext (by rw [← InfinitePlace.mk_embedding p.1, h, InfinitePlace.mk_embedding])
theorem co_inj {p p' : CP F} {τ : ℂ →+* ℂ} (h : IC τ) (e : ∀ a, τ (AutomorphicRepresentationsGL.coE p a) = AutomorphicRepresentationsGL.coE p' a) : p = p' := by
  refine Subtype.ext ?_
  rw [← InfinitePlace.mk_embedding p.1, ← InfinitePlace.mk_embedding p'.1]
  rcases h with rfl | rfl
  · congr 1; exact RingHom.ext e
  · rw [← InfinitePlace.mk_conjugate_eq p.1.embedding]
    congr 1
    exact RingHom.ext fun a => by simpa [ComplexEmbedding.conjugate_coe_eq, AutomorphicRepresentationsGL.coE] using e a
theorem co_id {p : CP F} {τ : ℂ →+* ℂ} (h : IC τ) (e : ∀ a, τ (AutomorphicRepresentationsGL.coE p a) = AutomorphicRepresentationsGL.coE p a) : τ = RingHom.id ℂ := by
  rcases h with h | rfl
  · exact h
  · have h2 : ComplexEmbedding.IsReal (AutomorphicRepresentationsGL.coE p) := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => by
      simpa [ComplexEmbedding.conjugate_coe_eq] using e a)
    exact (InfinitePlace.not_isReal_iff_isComplex.2 p.2 (InfinitePlace.isReal_iff.2 h2)).elim
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L}
  {w : RP F ⊕ CP F × Fin 2 ≃ CP L} {κ : CP F × Fin 2 → ℂ →+* ℂ}
structure FieldPlaceMatching (σ : L ≃ₐ[F] L) (w : RP F ⊕ CP F × Fin 2 ≃ CP L) (κ : CP F × Fin 2 → ℂ →+* ℂ) : Prop where
  ne : σ ≠ 1
  r : ∀ p (a : F), AutomorphicRepresentationsGL.coE (w (.inl p)) (algebraMap F L a) = AutomorphicRepresentationsGL.reE p a
  k : ∀ p, IC (κ p)
  c : ∀ p (a : F), AutomorphicRepresentationsGL.coE (w (.inr p)) (algebraMap F L a) = κ p (AutomorphicRepresentationsGL.coE p.1 a)
abbrev τs (σ : L ≃ₐ[F] L) (x : CP L) : ℂ →+* ℂ := AutomorphicRepresentationsGL.tau σ.toRingEquiv x
abbrev cs (σ : L ≃ₐ[F] L) (x : CP L) : CP L := AutomorphicRepresentationsGL.cpE σ.toRingEquiv x
theorem localAutomorphism_isIdOrConj (σ : L ≃ₐ[F] L) (x : CP L) : IC (τs σ x) := AutomorphicRepresentationsGL.tau_or _ x
theorem τs_F (x : CP L) (a : F) : τs σ x (AutomorphicRepresentationsGL.coE (cs σ x) (algebraMap F L a)) = AutomorphicRepresentationsGL.coE x (algebraMap F L a) := by
  have := AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv x (algebraMap F L a)
  rw [this]
  congr 1
  exact σ.commutes a
variable (W : FieldPlaceMatching σ w κ)
include W
theorem FieldPlaceMatching.no_fix {x : CP L} (h1 : cs σ x = x) (h2 : τs σ x = RingHom.id ℂ) : False := by
  refine W.ne (AlgEquiv.ext fun a => ?_)
  have := AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv x a
  have h3 : τs σ x = RingHom.id ℂ := h2
  rw [show AutomorphicRepresentationsGL.tau σ.toRingEquiv x = RingHom.id ℂ from h2, show AutomorphicRepresentationsGL.cpE σ.toRingEquiv x = x from h1] at this
  exact (AutomorphicRepresentationsGL.coE x).injective this.symm
theorem FieldPlaceMatching.ram (p : RP F) : cs σ (w (.inl p)) = w (.inl p) ∧ τs σ (w (.inl p)) = starRingEnd ℂ := by
  have h : cs σ (w (.inl p)) = w (.inl p) := by
    obtain ⟨q, hq⟩ := w.surjective (cs σ (w (.inl p)))
    have e := fun a : F => τs_F (σ := σ) (w (.inl p)) a
    rw [← hq] at e
    rcases q with p' | P
    · have : p' = p := re_inj fun a => by
        have := e a
        rw [W.r, W.r, (localAutomorphism_isIdOrConj σ _).real] at this
        exact_mod_cast this
      rw [← hq, this]
    · refine (not_real P.1 ((localAutomorphism_isIdOrConj σ (w (.inl p))).comp (W.k P)) (fun a => AutomorphicRepresentationsGL.reE p a) fun a => ?_).elim
      have := e a
      rw [W.c, W.r] at this
      exact this
  exact ⟨h, (localAutomorphism_isIdOrConj σ _).resolve_left (W.no_fix h)⟩
theorem FieldPlaceMatching.spl (P : CP F × Fin 2) : cs σ (w (.inr P)) = w (.inr (P.1, P.2 + 1)) ∧
    ∀ z, κ P (τs σ (w (.inr P)) z) = κ (P.1, P.2 + 1) z := by
  obtain ⟨q, hq⟩ := w.surjective (cs σ (w (.inr P)))
  have e := fun a : F => τs_F (σ := σ) (w (.inr P)) a
  rw [← hq] at e
  rcases q with p' | ⟨P', k'⟩
  · refine (not_real P.1 (W.k P) (fun a => AutomorphicRepresentationsGL.reE p' a) fun a => ?_).elim
    have := e a
    rw [W.c, W.r, (localAutomorphism_isIdOrConj σ _).real] at this
    exact this.symm
  · set ρ := (κ P).comp ((τs σ (w (.inr P))).comp (κ (P', k'))) with hρ
    have iρ : IC ρ := (W.k P).comp ((localAutomorphism_isIdOrConj σ _).comp (W.k _))
    have e1 : ∀ a, ρ (AutomorphicRepresentationsGL.coE P' a) = AutomorphicRepresentationsGL.coE P.1 a := fun a => by
      have := e a
      rw [W.c, W.c] at this
      simp only [hρ, RingHom.comp_apply]
      rw [this, (W.k P).inv]
    have e2 : P' = P.1 := co_inj iρ e1
    subst e2
    have e3 : ρ = RingHom.id ℂ := co_id iρ e1
    have e4 : ∀ z, κ P (τs σ (w (.inr P)) z) = κ (P.1, k') z := fun z => by
      have := RingHom.congr_fun e3 (κ (P.1, k') z)
      simp only [hρ, RingHom.comp_apply, RingHom.id_apply] at this
      rw [(W.k _).inv] at this
      exact this
    have e5 : k' = P.2 + 1 := by
      by_contra hk
      have e6 : k' = P.2 := by
        have key : ∀ a b : Fin 2, a ≠ b + 1 → a = b := by decide
        exact key _ _ hk
      have h1 : cs σ (w (.inr P)) = w (.inr P) := by rw [← hq, e6]
      refine W.no_fix h1 (RingHom.ext fun z => ?_)
      have := e4 z
      rw [e6] at this
      exact (κ P).injective this
    subst e5
    exact ⟨hq.symm, e4⟩
variable {n : ℕ}
theorem θ_l (y : ArchimedeanGL₄ L n) (p : RP F) : (θM σ n y).2 (w (.inl p)) = GeneralLinearGroup.map (starRingEnd ℂ) (y.2 (w (.inl p))) := by
  have e : (θM σ n y).2 (w (.inl p)) = GeneralLinearGroup.map (τs σ (w (.inl p))) (y.2 (cs σ (w (.inl p)))) := rfl
  rw [e, (W.ram p).1, (W.ram p).2]
theorem θ_r (y : ArchimedeanGL₄ L n) (P : CP F × Fin 2) : GeneralLinearGroup.map (κ P) ((θM σ n y).2 (w (.inr P))) =
    GeneralLinearGroup.map (κ (P.1, P.2 + 1)) (y.2 (w (.inr (P.1, P.2 + 1)))) := by
  have e : (θM σ n y).2 (w (.inr P)) = GeneralLinearGroup.map (τs σ (w (.inr P))) (y.2 (cs σ (w (.inr P)))) := rfl
  rw [e, (W.spl P).1]
  exact Units.ext (Matrix.ext fun i l => (W.spl P).2 _)
end
end UnitaryWhittaker.M.MatrixAlgebraDescent
end
end
