import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section gen
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
def nrm (θ : G' → G') (d : ℕ) (δ : G') : G' := (List.ofFn fun k : Fin d => θ^[k] δ).reverse.prod
def OrbitalIntegralsMatch (j : G →* G') (θ : G' → G') (d : ℕ) (μ : Measure G) (μ' : Measure G') (R : G → Prop) (c : ℂ) (φ : G' → ℂ)
    (f : G → ℂ) : Prop := ∀ γ, R γ → (∀ δ, Commute δ (j γ) → nrm θ d δ = j γ → ∀ ν : Measure (ElementCentralizer γ), ν.IsHaarMeasure →
      TwistedOrbitalIntegral₂ (j.comp (ElementCentralizer γ).subtype) ν μ' θ δ φ = c * TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ f) ∧
    ((∃ g, f (g⁻¹ * γ * g) ≠ 0) → ∃ δ, Commute δ (j γ) ∧ nrm θ d δ = j γ)
def TwistedCentraliserProperties (j : G →* G') (θ : G' → G') (d : ℕ) (R : G → Prop) : Prop := Topology.IsClosedEmbedding j ∧ ∀ γ, R γ → ∀ δ,
  Commute δ (j γ) → nrm θ d δ = j γ → IsTwistedConjProperMod (j.comp (ElementCentralizer γ).subtype) θ δ ∧ (∀ t ∈ ElementCentralizer γ, Commute δ (j t)) ∧
    ∀ δ', Commute δ' (j γ) → nrm θ d δ' = j γ → ∃ k, Commute k (j γ) ∧ δ' = (θ k)⁻¹ * δ * k
end gen
section loc
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
structure LocalCyclicExtension (u : Pl F) (w : Pl L) (d : ℕ) where
  ι : Fv F u →+* Fv L w
  s : Fv L w ≃+* Fv L w
  nι : ∀ x, ‖ι x‖ = ‖x‖ ^ d
  ns : ∀ x, ‖s x‖ = ‖x‖
  fix : ∀ x, s x = x ↔ x ∈ ι.range
  ord : orderOf s = d
variable {u : Pl F} {w : Pl L} {d : ℕ}
abbrev LocalCyclicExtension.j (e : LocalCyclicExtension u w d) (n : ℕ) : GLv (Fin n) u →* GLv (Fin n) w := GeneralLinearGroup.map e.ι
abbrev LocalCyclicExtension.θ (e : LocalCyclicExtension u w d) (n : ℕ) : GLv (Fin n) w →* GLv (Fin n) w := GeneralLinearGroup.map e.s.toRingHom
def Sep {n : ℕ} (g : GLv (Fin n) u) : Prop := g.val.charpoly.Separable
variable [Algebra F L]
def IsExt (ι : Fv F u →+* Fv L w) : Prop := Continuous ι ∧ ∀ a : F, ι (algebraMap F _ a) = algebraMap L _ (algebraMap F L a)
end loc
def ForAllLocalCyclicExtensions (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (u : Pl F) (w : Pl L) (d : ℕ)
    (_ : LocalCyclicExtension u w d) (n : ℕ), Measure (GLv (Fin n) u) → Measure (GLv (Fin n) w) → Prop) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (u : Pl F) (w : Pl L) (d : ℕ) (e : LocalCyclicExtension u w d) (n : ℕ)
    (μ : Measure (GLv (Fin n) u)) (μ' : Measure (GLv (Fin n) w)), 0 < n → 0 < d → μ.IsHaarMeasure → μ'.IsHaarMeasure →
    P F L u w d e n μ μ'
def LocalTwistedCentraliserProperties : Prop := ForAllLocalCyclicExtensions fun _ _ _ _ _ _ _ _ d e n _ _ => TwistedCentraliserProperties (e.j n) (e.θ n) d Sep
def BaseChangeDescentAtOne : Prop := ForAllLocalCyclicExtensions fun _ _ _ _ _ _ u w d e n μ μ' => ∀ U ∈ 𝓝 (1 : GLv (Fin n) u), ∃ (J : Subgroup (GLv (Fin n) u))
  (φ : GLv (Fin n) w → ℂ), IsOpen (J : Set (GLv (Fin n) u)) ∧ IsCompact (J : Set (GLv (Fin n) u)) ∧ (J : Set _) ⊆ U ∧
  IsLocallyConstantCompactSupport₂ φ ∧ OrbitalIntegralsMatch (e.j n) (e.θ n) d μ μ' Sep 1 φ (doubleCosetIndicator₄ J 1)
def Elem : Prop := ForAllLocalCyclicExtensions fun _ _ _ _ _ _ u w d e n μ μ' => SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d →
  (∀ x, doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw w n) x (e.θ n x) = 1) ∧ ∀ a : Fin n → ℤ, StrictAnti a →
    OrbitalIntegralsMatch (e.j n) (e.θ n) d μ μ' Sep (μ'.real (AutomorphicRepresentationsGL.Iw w n) / μ.real (AutomorphicRepresentationsGL.Iw u n) : ℝ) (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw w n) (SymplecticTransfer.tμ n w a))
      (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u n) (SymplecticTransfer.tμ n u fun i => d * a i))
section glob
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
abbrev G0 (n : ℕ) (T : Finset (Pl F)) : Type := ArchimedeanGL₄ F n × ∀ u : T, GLv (Fin n) u.1
scoped instance (priority := high) mG0 (n : ℕ) (T : Finset (Pl F)) : MeasurableSpace (G0 n T) := borel _
structure BaseChangeDecomposition (σ : L ≃ₐ[F] L) (m n : ℕ) (T N : Finset (Pl F)) where
  SL : Finset (Pl L)
  w : N → Pl L
  le : ∀ u : N, LocalCyclicExtension u.1 (w u) (m + 1)
  wT : T → Fin (m + 1) → Pl L
  ιT : ∀ u k, Fv F u.1 ≃+* Fv L (wT u k)
  wI : CP F × Fin (m + 1) ≃ CP L
  κ : CP F × Fin (m + 1) → ℂ →+* ℂ
  eF : GA F (Fin n) ≃ₜ* (G0 n T × ∀ u : N, GLv (Fin n) u.1) × FiniteAdelicGLAwayFrom₂ n (T ∪ N)
  eL : GA L (Fin n) ≃ₜ* ((Fin (m + 1) → G0 n T) × ∀ u : N, GLv (Fin n) (w u)) × FiniteAdelicGLAwayFrom₂ n SL
  jS : FiniteAdelicGLAwayFrom₂ n (T ∪ N) →* FiniteAdelicGLAwayFrom₂ n SL
  θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL
  SL_iff : ∀ (u : Pl F) (x : Pl L) (ι : Fv F u →+* Fv L x), IsExt ι → (x ∈ SL ↔ u ∈ T ∪ N)
  le_ext : ∀ u, IsExt (le u).ι
  w_uniq : ∀ (u : N) (x : Pl L) (ι : Fv F u.1 →+* Fv L x), IsExt ι → x = w u
  ιT_ext : ∀ u k, IsExt (ιT u k).toRingHom ∧ (∀ a, ‖ιT u k a‖ = ‖a‖) ∧ SymplecticTransfer.qv (wT u k) = SymplecticTransfer.qv u.1
  wT_all : ∀ (u : T) (x : Pl L) (ι : Fv F u.1 →+* Fv L x), IsExt ι → ∃! k, x = wT u k
  κ_spec : ∀ p, (κ p = RingHom.id ℂ ∨ κ p = starRingEnd ℂ) ∧
    ∀ a : F, AutomorphicRepresentationsGL.coE (wI p) (algebraMap F L a) = κ p (AutomorphicRepresentationsGL.coE p.1 a)
  F_inf : ∀ g, (eF g).1.1.1 = g.1
  F_T : ∀ g u, (eF g).1.1.2 u = cp u.1 g.2
  F_N : ∀ g u, (eF g).1.2 u = cp u.1 g.2
  F_S : ∀ g, ∀ u ∉ T ∪ N, cp u (eF g).2.1 = cp u g.2
  L_inf : ∀ x p, x.1.2 (wI p) = GeneralLinearGroup.map (κ p) (((eL x).1.1 p.2).1.2 p.1)
  L_T : ∀ x u k, cp (wT u k) x.2 = GeneralLinearGroup.map (ιT u k).toRingHom (((eL x).1.1 k).2 u)
  L_N : ∀ x u, (eL x).1.2 u = cp (w u) x.2
  L_S : ∀ x, ∀ y ∉ SL, cp y (eL x).2.1 = cp y x.2
  j_S : ∀ g (u : Pl F) (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → cp y (jS g).1 = GeneralLinearGroup.map ι (cp u g.1)
  θ_S : ∀ g : FiniteAdelicGLAwayFrom₂ n SL, ((1, (θS g).1) : GA L (Fin n)) = AutomorphicRepresentationsGL.cjE σ.toRingEquiv (1, g.1)
  cj : ∀ x, eL (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) = ((fun k => (eL x).1.1 (k + 1), fun u => (le u).θ n ((eL x).1.2 u)), θS (eL x).2)
  rat : ∀ γ : GL (Fin n) F, eL (rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ)) =
    ((fun _ => (eF (rationalToAdelicGL₄ F _ γ)).1.1, fun u => (le u).j n ((eF (rationalToAdelicGL₄ F _ γ)).1.2 u)), jS (eF (rationalToAdelicGL₄ F _ γ)).2)
  cen : ∀ t, eL (scA (aI t)) = ((fun _ => (eF (scA (aI t))).1.1, 1), 1)
def Splits (L : Type) [Field L] [NumberField L] [Algebra F L] (u : Pl F) : Prop :=
  ∃ (x : Pl L) (ι : Fv F u →+* Fv L x), IsExt ι ∧ Function.Surjective ι
def Unram (L : Type) [Field L] [NumberField L] [Algebra F L] (u : Pl F) : Prop :=
  ∀ (x : Pl L) (ι : Fv F u →+* Fv L x), IsExt ι → ‖ι (SymplecticTransfer.unif u).val‖ = (SymplecticTransfer.qv x)⁻¹
end glob
def ForallPrimeCyclicExtension (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L], (L ≃ₐ[F] L) → ℕ → ℕ → Prop) :
    Prop := ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (σ : L ≃ₐ[F] L) (m n : ℕ), (m + 1).Prime → Module.finrank F L = m + 1 → orderOf σ = m + 1 → 0 < n →
  P F L σ m n
def LF : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => (∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) ∧
  (∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u') ∧
  (∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι') ∧
  (∀ᶠ u : Pl F in cofinite, Unram L u) ∧
  (∀ (x : Pl L) (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι → Unram L u →
    SymplecticTransfer.qv x = if Splits L u then SymplecticTransfer.qv u else SymplecticTransfer.qv u ^ (m + 1)) ∧
  ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (BaseChangeDecomposition σ m n T N)
def HasRegularRationalCharpoly {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Finset (Pl K)) (g : FiniteAdelicGLAwayFrom₂ n S) : Prop :=
  ∃ P : K[X], P.Separable ∧ P.eval 0 ≠ 0 ∧ HasCharpolyAwayFrom S g.1 P
def UnitFundamentalLemma : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N), (∀ u ∉ T ∪ N, Unram L u) →
  TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _) ∧ ∀ (μ : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (μ' : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)), μ.IsHaarMeasure →
    μ'.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧ OrbitalIntegralsMatch b.jS b.θS (m + 1) μ μ' (HasRegularRationalCharpoly _) c (one b.SL) (one (T ∪ N))
def GeometricSidesAgree : Prop := ForallPrimeCyclicExtension fun F L _ _ _ _ _ σ m n => ∀ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N), (∀ u ∉ T ∪ N, Unram L u) →
  ∀ (c : ℝ) (μF : Measure (GA F (Fin n))) (μL : Measure (GA L (Fin n))) (DF DL) (m₀ : Measure (G0 n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u)))
    (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)), 0 < c → m₀.IsHaarMeasure → (∀ u, (mF u).IsHaarMeasure) →
    (∀ u, (mL u).IsHaarMeasure) → sF.IsHaarMeasure → sL.IsHaarMeasure →
    μF.map b.eF = (m₀.prod (Measure.pi mF)).prod sF →
    μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod sL →
    IsFundamentalDomain (Gam F n ((m + 1) * c)) DF μF → IsFundamentalDomain (Gam L n c) DL μL →
  ∃ C : ℂ, C ≠ 0 ∧ ∀ (v : T) (φ₀ : Fin (m + 1) → G0 n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ)
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ), (∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k)) →
    (∀ y : Fin (m + 1) → G0 n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod.2 v)) →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u)) →
    ∫ x in DL, AutomorphicKernel (Gam L n c) (fun y => (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * one b.SL (b.eL y).2)
        (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μL =
      C * (∏ u, a u) * ∫ x in DF, AutomorphicKernel (Gam F n ((m + 1) * c))
        (fun y => cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * one (T ∪ N) (b.eF y).2) x x ∂μF
end SimpleTraceFormula
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
open Fin.NatCast
variable {G G' : Type} [Group G] [Group G']
theorem nrm_zero (θ : G → G) (δ : G) : nrm θ 0 δ = 1 := rfl
theorem nrm_succ (θ : G → G) (d : ℕ) (δ : G) : nrm θ (d + 1) δ = nrm θ d (θ δ) * δ := by
  simp only [nrm, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, Fin.val_zero,
    Function.iterate_zero, id, Fin.val_succ, Function.iterate_succ_apply]
theorem nrm_map (θ : G → G) (θ' : G' → G') (f : G →* G') (h : ∀ x, f (θ x) = θ' (f x)) (d : ℕ) (δ : G) :
    f (nrm θ d δ) = nrm θ' d (f δ) := by
  induction d generalizing δ with
  | zero => simp [nrm_zero]
  | succ d ih => rw [nrm_succ, nrm_succ, map_mul, ih, h]
theorem nrm_succ' (θ : G →* G) (d : ℕ) (δ : G) : nrm θ (d + 1) δ = θ (nrm θ d δ) * δ := by
  rw [nrm_succ, nrm_map θ θ θ (fun _ => rfl)]
theorem nrm_conj (θ : G →* G) (d : ℕ) (δ x : G) :
    nrm θ d ((θ x)⁻¹ * δ * x) = (θ^[d] x)⁻¹ * nrm θ d δ * x := by
  induction d with
  | zero => simp [nrm_zero]
  | succ d ih =>
    rw [nrm_succ', nrm_succ', ih, Function.iterate_succ_apply', map_mul, map_mul, map_inv]
    group
theorem nrm_conj' (θ : G →* G) (d : ℕ) (δ x : G) (hx : θ^[d] x = x) :
    nrm θ d ((θ x)⁻¹ * δ * x) = x⁻¹ * nrm θ d δ * x := by rw [nrm_conj, hx]
theorem nrm_mul_cen (θ : G →* G) (d : ℕ) (δ a : G) (ha : θ a = a) (hc : ∀ g, Commute a g) :
    nrm θ d (δ * a) = nrm θ d δ * a ^ d := by
  induction d with
  | zero => simp [nrm_zero]
  | succ d ih =>
    rw [nrm_succ', nrm_succ', ih, map_mul, map_pow, ha, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (a ^ d) δ, ((hc δ).pow_left d).eq, mul_assoc]
theorem nrm_fix (θ : G →* G) (d : ℕ) (a : G) (ha : θ a = a) : nrm θ d a = a ^ d := by
  induction d with
  | zero => simp [nrm_zero]
  | succ d ih => rw [nrm_succ', ih, map_pow, ha, pow_succ]
def shift (H : Type) [Group H] (m : ℕ) : (Fin (m + 1) → H) →* (Fin (m + 1) → H) where
  toFun x k := x (k + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] theorem shift_apply {H : Type} [Group H] (m : ℕ) (x : Fin (m + 1) → H) (k) : shift H m x k = x (k + 1) := rfl
theorem shift_iter {H : Type} [Group H] (m j : ℕ) (x : Fin (m + 1) → H) (k) : ((shift H m)^[j] x) k = x (k + (j : Fin (m + 1))) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']; change ((shift H m)^[j] x) (k + 1) = _; rw [ih]; congr 1
    rw [Nat.cast_succ, add_assoc, add_comm (1 : Fin (m + 1))]
theorem nrm_shift {H : Type} [Group H] (m : ℕ) (δ : Fin (m + 1) → H) :
    nrm (shift H m) (m + 1) δ 0 = (List.ofFn δ).reverse.prod := by
  simp only [nrm]
  rw [show ∀ l : List (Fin (m + 1) → H), l.prod 0 = Pi.evalMonoidHom (fun _ => H) 0 l.prod from fun _ => rfl,
    map_list_prod]
  simp [List.map_reverse, List.map_ofFn, Function.comp_def, shift_iter, Fin.coeSucc_eq_succ]
end SimpleTraceFormula.GeometricComparison
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GeometricComparison
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem generalLinearGroup_map_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (x : GL (Fin n) A) : GeneralLinearGroup.map g (GeneralLinearGroup.map f x) = GeneralLinearGroup.map (g.comp f) x :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem galoisConj_galoisConj (σ τ : K ≃+* K) (x : GA K (Fin n)) : AutomorphicRepresentationsGL.cjE σ (AutomorphicRepresentationsGL.cjE τ x) = AutomorphicRepresentationsGL.cjE (τ.trans σ) x := by
  have h : AutomorphicRepresentationsGL.Along (τ.trans σ) ((AutomorphicRepresentationsGL.cjE τ).trans (AutomorphicRepresentationsGL.cjE σ) : GA K (Fin n) ≃ₜ* GA K (Fin n)) := by
    refine ⟨fun γ => ?_, (AutomorphicRepresentationsGL.finiteAdeleRingEquiv τ).trans (AutomorphicRepresentationsGL.finiteAdeleRingEquiv σ), AutomorphicRepresentationsGL.continuous_finiteAdeleTransport.comp AutomorphicRepresentationsGL.continuous_finiteAdeleTransport, fun a => ?_, fun h => ?_⟩
    · change AutomorphicRepresentationsGL.cjG σ (AutomorphicRepresentationsGL.cjG τ _) = _
      rw [AutomorphicRepresentationsGL.adelicTransport_rational_infinite, AutomorphicRepresentationsGL.adelicTransport_rational_infinite, generalLinearGroup_map_map]; rfl
    · change AutomorphicRepresentationsGL.afH σ (AutomorphicRepresentationsGL.afH τ _) = _
      rw [AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap, AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap]; rfl
    · change AutomorphicRepresentationsGL.cjG σ (AutomorphicRepresentationsGL.cjG τ _) = _
      rw [AutomorphicRepresentationsGL.adelicTransport_finite, AutomorphicRepresentationsGL.adelicTransport_finite, generalLinearGroup_map_map]; rfl
  rw [← h.eq]; rfl
theorem galoisConj_refl (x : GA K (Fin n)) : AutomorphicRepresentationsGL.cjE (RingEquiv.refl K) x = x := by
  have h : AutomorphicRepresentationsGL.Along (RingEquiv.refl K) (ContinuousMulEquiv.refl (GA K (Fin n))) := by
    refine ⟨fun γ => ?_, RingEquiv.refl _, continuous_id, fun a => rfl, fun h => ?_⟩
    · change _ = ((rationalToAdelicGL₄ K _ (GeneralLinearGroup.map (RingHom.id K) γ)).1, 1); congr
    · change _ = (1, GeneralLinearGroup.map (RingHom.id _) h); congr
  rw [← h.eq]; rfl
variable {F : Type} [Field F] [NumberField F] [Algebra F K]
theorem galoisConj_iterate (σ : K ≃ₐ[F] K) (k : ℕ) (x : GA K (Fin n)) :
    (⇑(AutomorphicRepresentationsGL.cjE σ.toRingEquiv))^[k] x = AutomorphicRepresentationsGL.cjE (σ ^ k).toRingEquiv x := by
  induction k with
  | zero => rw [Function.iterate_zero, id, pow_zero]; exact (galoisConj_refl x).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, galoisConj_galoisConj, show (σ ^ k).toRingEquiv.trans σ.toRingEquiv =
      (σ ^ (k + 1)).toRingEquiv from by ext y; simp [pow_succ', AlgEquiv.mul_apply]]
theorem galoisConj_iterate_orderOf (σ : K ≃ₐ[F] K) {d : ℕ} (hd : orderOf σ = d) (x : GA K (Fin n)) :
    (⇑(AutomorphicRepresentationsGL.cjE σ.toRingEquiv))^[d] x = x := by
  rw [galoisConj_iterate, ← hd, pow_orderOf_eq_one]; exact galoisConj_refl x
theorem scalarIdele_natCast_mul (d : ℕ) (c : ℝ) : (scA (aI ((d : ℝ) * c) : AutomorphicRepresentationsGL.IdeleGroup₃ K) : GA K (Fin n)) = scA (aI c) ^ d := by
  induction d with
  | zero => simp [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
  | succ d ih => rw [Nat.cast_succ, add_mul, one_mul, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul, ih, pow_succ]
theorem scalarIdele_archimedean_snd (t : ℝ) : (scA (aI t : AutomorphicRepresentationsGL.IdeleGroup₃ K) : GA K (Fin n)).2 = 1 := by
  ext; simp [scA, aI]
theorem scal_comm {R : Type} [CommRing R] (u : Rˣ) (g : GL (Fin n) R) :
    Commute (GeneralLinearGroup.scalar (Fin n) u) g :=
  Units.ext (by simpa using (Matrix.scalar_commute (n := Fin n) (u : R) (fun r => Commute.all _ r) g.val).eq)
theorem commute_scalarIdele (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (g : GA K (Fin n)) : Commute (scA z) g :=
  Prod.ext (Prod.ext (funext fun _ => (scal_comm _ _).eq) (funext fun _ => (scal_comm _ _).eq)) (scal_comm _ _).eq
theorem galoisConj_scalarIdele (σ : K ≃+* K) (t : ℝ) : AutomorphicRepresentationsGL.cjE σ (scA (aI t) : GA K (Fin n)) = scA (aI t) := by
  change AutomorphicRepresentationsGL.cjG σ _ = _; rw [AutomorphicRepresentationsGL.adelicTransport_adelicScalar, AutomorphicRepresentationsGL.ideleTransport_archIdele]
theorem galoisConj_rationalPoint (σ : K ≃+* K) (γ : GL (Fin n) K) :
    AutomorphicRepresentationsGL.cjE σ (rationalToAdelicGL₄ K _ γ) = rationalToAdelicGL₄ K _ (GeneralLinearGroup.map σ.toRingHom γ) := AutomorphicRepresentationsGL.adelicTransport_rational σ γ
end SimpleTraceFormula.GeometricComparison
end
end
