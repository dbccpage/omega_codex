import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Smoothing
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SphericalEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.FinitePart
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
abbrev GLFiniteAdeles (K : Type) [Field K] [NumberField K] (n : ℕ) := GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)
abbrev GLAdeles (K : Type) [Field K] [NumberField K] (n : ℕ) := AutomorphicRepresentationsGL.GA K (Fin n)
abbrev LocalFunctionSpaces (S : Finset (Pl K)) (n : ℕ) := ∀ v : SymplecticTransfer.Pf K S, Submodule ℂ (GL (Fin n) (Fv K v.1) → ℂ)
def productOutside (W : ∀ v : SymplecticTransfer.Pf K S, GL (Fin n) (Fv K v.1) → ℂ) (a : GLFiniteAdeles K n) : ℂ :=
  ∏ᶠ v, W v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v.1) a)
def Pure (P : LocalFunctionSpaces S n) (W : ∀ v : SymplecticTransfer.Pf K S, GL (Fin n) (Fv K v.1) → ℂ) : Prop :=
  (∀ v, W v ∈ P v) ∧ ∀ᶠ v in cofinite, SymplecticTransfer.IsNormalizedSphericalGL (W v)
def Pif (P : LocalFunctionSpaces S n) : Submodule ℂ (GLFiniteAdeles K n → ℂ) := Submodule.span ℂ (productOutside '' {W | Pure P W})
def IsSphericalGenerator {v : Pl K} (P : Submodule ℂ (GL (Fin n) (Fv K v) → ℂ)) (W : GL (Fin n) (Fv K v) → ℂ) : Prop :=
  W ∈ P ∧ W ≠ 0 ∧ (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt k W = W) ∧
    (∀ W' ∈ P, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt k W' = W') → ∃ c : ℂ, W' = c • W) ∧
    Submodule.span ℂ (Set.range fun g => SymplecticTransfer.rt g W) = P
structure LocFam (P : LocalFunctionSpaces S n) : Prop where
  rinv : ∀ v, SymplecticTransfer.IsRightInvariantSpace (P v)
  smooth : ∀ v, ∀ W ∈ P v, SymplecticTransfer.FSmooth W
  ne : ∀ v, ∃ W ∈ P v, W 1 ≠ 0
  sph : ∀ᶠ v in cofinite, ∃ W, IsSphericalGenerator (P v) W ∧ W 1 = 1
def nI (a : GLAdeles K n) : ℝ := ‖fun i j : Fin n => (((jG a).val i j).1 : ArchimedeanCompletionProduct K)‖
def hI (a : GLAdeles K n) : ℝ := 1 + nI a + nI a⁻¹
def HasLocallyUniformModerateGrowth (f : GLAdeles K n → ℂ) : Prop := ∀ Ω : Set (GLFiniteAdeles K n), IsCompact Ω → ∃ C A : ℝ, ∀ a : GLAdeles K n, a.2 ∈ Ω →
  ‖f a‖ ≤ C * hI a ^ A
def AutFam (P : LocalFunctionSpaces S n) (Ψ : (GLFiniteAdeles K n → ℂ) →ₗ[ℂ] (GLAdeles K n → ℂ)) : Prop :=
  (∀ ξ ∈ Pif P, Continuous (Ψ ξ) ∧ HasLocallyUniformModerateGrowth (Ψ ξ) ∧ (∀ γ a, Ψ ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * a) = Ψ ξ a) ∧
    ∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, Ψ (SymplecticTransfer.rt h ξ) = SymplecticTransfer.rt ((1, h) : GLAdeles K n) (Ψ ξ)) ∧ ∃ ξ ∈ Pif P, Ψ ξ ≠ 0
structure Lev (n : ℕ) where
  β : SymplecticTransfer.Blocks n
  m : Fin β.r → ℕ
  e : ∀ i, β.B i ≃o Fin (m i)
def Lev.I (l : Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (z : Fin l.β.r → ℂ) (v : Pl K) :=
  AutomorphicComparison.ParabolicInducedSpace l.β (fun i => AutomorphicRepresentationsGL.reidx (l.e i).toEquiv ((ρ i).loc v)) z
def Concl (P : LocalFunctionSpaces S n) : Prop := ∃ (l : Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (z : Fin l.β.r → ℂ),
  (∀ i, (ρ i).Unitary) ∧ ∀ v : SymplecticTransfer.Pf K S, ∃ T, SymplecticTransfer.NzMap (P v) (SetLike.coe (l.I ρ z v.1)) T
abbrev L1 (K : Type) [Field K] [NumberField K] (l : Lev n) := ∀ i, AutomorphicRepresentationsGL.G1 K (Fin (l.m i))
def Lev.r (l : Lev n) (A : Type) [CommRing A] (i : Fin l.β.r) : GL (Fin (l.m i)) A →* GL (l.β.B i) A :=
  Units.map (Matrix.reindexAlgEquiv A A (l.e i).toEquiv.symm).toMulEquiv.toMonoidHom
def HasLeviComponent₂ (l : Lev n) (y : L1 K l) (p : GLAdeles K n) : Prop := l.β.HasLeviComponent (fun i => l.r _ i (jG (y i).1)) (jG p)
def IsBoundedLeviCuspForm₂ (l : Lev n) (f : L1 K l → ℂ) : Prop := Continuous f ∧ (∃ M, ∀ y, ‖f y‖ ≤ M) ∧
  ∀ i y, (∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K _, f (Function.update y i (γ * y i)) = f y) ∧
    SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 K _) (AutomorphicRepresentationsGL.𝒩 K _) fun g => f (Function.update y i g)
def leviLocalToNormOne (l : Lev n) (v : Pl K) (g : ∀ i, GL (Fin (l.m i)) (Fv K v)) : L1 K l := fun i => AutomorphicRepresentationsGL.pj (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (g i))
structure LeviCuspRealisation (l : Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) where
  cen : ∀ i, AutomorphicRepresentationsGL.Cen (ρ i).1 0
  B : SymplecticTransfer.URep (L1 K l)
  pr : (L1 K l → ℂ) →ₗ[ℂ] B.E
  dct : ∀ (f : ℕ → L1 K l → ℂ) (g : L1 K l → ℂ) (M : ℝ), (∀ k, IsBoundedLeviCuspForm₂ l (f k)) → IsBoundedLeviCuspForm₂ l g →
    (∀ k y, ‖f k y‖ ≤ M) → (∀ y, Tendsto (fun k => f k y) atTop (nhds (g y))) →
    Tendsto (fun k => pr (f k)) atTop (nhds (pr g))
  eqv : ∀ f y, IsBoundedLeviCuspForm₂ l f → pr (SymplecticTransfer.rt y f) = B.ρ y (pr f)
  schur : ∀ y ∈ Subgroup.center (L1 K l), ∃ c : ℂ, ∀ x, B.ρ y x = c • x
  loc : ∀ v x, x ≠ 0 → IsOpen {g | B.ρ (leviLocalToNormOne l v g) x = x} →
    ∃ q : B.E →ₗ[ℂ] ⨂[ℂ] i, ((ρ i).loc v).Y, q x ≠ 0 ∧ ∀ x' g, IsOpen {g | B.ρ (leviLocalToNormOne l v g) x' = x'} →
      q (B.ρ (leviLocalToNormOne l v g) x') = PiTensorProduct.map (fun i => ((ρ i).loc v).π (g i)) (q x')
def IsEquivariantAutomorphicFamily (P : LocalFunctionSpaces S n) {l : Lev n} (B : SymplecticTransfer.URep (L1 K l)) (H : (GLFiniteAdeles K n → ℂ) →ₗ[ℂ] (GLAdeles K n → B.E)) : Prop :=
  (∀ ξ ∈ Pif P, Continuous (H ξ) ∧ (∀ y p a, HasLeviComponent₂ l y p → H ξ (p * a) = B.ρ y (H ξ a)) ∧
    ∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, H (SymplecticTransfer.rt h ξ) = SymplecticTransfer.rt ((1, h) : GLAdeles K n) (H ξ)) ∧ ∃ ξ ∈ Pif P, H ξ ≠ 0
def dS (S : Finset (Pl K)) (γ : GL (Fin n) K) : ℝ := ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 γ.val.det‖
def IsReps (Rep : (Fin n → K) → Set (GL (Fin n) K)) : Prop := ∀ y,
  (∀ a ∈ Rep y, SymplecticTransfer.eA n K ᵥ* a.val = y) ∧ ∀ a : GL (Fin n) K, SymplecticTransfer.eA n K ᵥ* a.val = y →
    ∃! a', a' ∈ Rep y ∧ ∃ ν, SymplecticTransfer.UniT ν ∧ a = ν * a'
def term (S : Finset (Pl K)) (w : GLAdeles K n → ℂ) (k : ℝ → ℂ) (ξ : GLFiniteAdeles K n → ℂ) (a : GLAdeles K n) (u : ℝ)
    (γ : GL (Fin n) K) : ℂ := w (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * a) * (dS S γ ^ (1 + n / 2 : ℝ) : ℝ) * k (u * dS S γ) *
  ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ).2
def EqR (S : Finset (Pl K)) (x x' : AdeleRingProduct K) : Prop := x.1 = x'.1 ∧ ∀ v ∈ S, AutomorphicRepresentationsGL.ev v x.2 = AutomorphicRepresentationsGL.ev v x'.2
structure SemilocalWhittakerData (P : LocalFunctionSpaces S n) (χ : AddChar (AdeleRingProduct K) ℂ) (w : GLAdeles K n → ℂ) : Prop where
  ps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ
  P_N : ∀ v, ∀ W ∈ P v, ∀ u, SymplecticTransfer.UniT u → ∀ a, W (u * a) = χ (0, AutomorphicRepresentationsGL.upd v.1 0 (SymplecticTransfer.supA u.val)) * W a
  w_cont : Continuous w
  w_R : ∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n, ∀ a, w (a * (1, h)) = w a
  w_N : ∀ u ∈ LocalHarmonicAnalysis.NumberFieldFlath.SupportedAtSubgroup S n, SymplecticTransfer.UniT (jG u) → ∀ a, w (u * a) = χ (SymplecticTransfer.supA (jG u).val) * w a
def LocallyUniformAbsConv {ι X : Type} [TopologicalSpace X] (f : ι → X → ℂ) : Prop := ∃ s : X → ℝ,
  TendstoLocallyUniformly (fun (t : Finset ι) x => ∑ i ∈ t, ‖f i x‖) s atTop
structure SemilocalConverseData (P : LocalFunctionSpaces S n) where
  χ : AddChar (AdeleRingProduct K) ℂ
  w : GLAdeles K n → ℂ
  semilocalWhittakerData₂ : SemilocalWhittakerData P χ w
  w_one : w 1 ≠ 0
  k : ℝ → ℂ
  k_ne : ∃ u, 0 < u ∧ k u ≠ 0
  Rep : (Fin n → K) → Set (GL (Fin n) K)
  hRep : IsReps Rep
  𝔛 : Set (GLFiniteAdeles K n → ℂ)
  span : Submodule.span ℂ 𝔛 = Pif P
  conv : ∀ ξ ∈ 𝔛, ∀ r, ∀ u > 0, LocallyUniformAbsConv fun (γ : Rep r) a => term S w k ξ a u γ
  ext : ∀ ξ ∈ 𝔛, ∀ Ω : Set (GLFiniteAdeles K n), IsCompact Ω → ∃ (Cf : (Fin n → AdeleRingProduct K) → GLAdeles K n → ℝ → ℂ) (C M : ℝ),
    ContinuousOn (fun p : (Fin n → AdeleRingProduct K) × GLAdeles K n × ℝ => Cf p.1 p.2.1 p.2.2) {p | p.2.1.2 ∈ Ω ∧ 0 < p.2.2} ∧
    (∀ x x', (∀ i, EqR S (x i) (x' i)) → Cf x = Cf x') ∧
    (∀ r a u, r ≠ 0 → a.2 ∈ Ω → 0 < u → Cf (fun i => φK K (r i)) a u = ∑' γ : Rep r, term S w k ξ a u γ) ∧
    ∀ x a u, a.2 ∈ Ω → 0 < u → ‖Cf x a u‖ ≤ C * (‖fun i => (x i).1‖ + hI a + u + u⁻¹) ^ M
def All (Q : ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)) (n : ℕ), LocalFunctionSpaces S n → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)) (n : ℕ) (P : LocalFunctionSpaces S n), 1 ≤ n → LocFam P → Q K S n P
def ExistsAutomorphicFamily : Prop := All fun _ _ _ _ _ P => SemilocalConverseData P → ∃ Ψ, AutFam P Ψ
def WhittakerCoefficientFormula : Prop := All fun K _ _ S n P => ∀ χ w (Rep : (Fin n → K) → Set (GL (Fin n) K)) (𝔛 : Set (GLFiniteAdeles K n → ℂ))
  (k : ℝ → ℂ), SemilocalWhittakerData P χ w → IsReps Rep → Submodule.span ℂ 𝔛 = Pif P → k 1 ≠ 0 →
  (∀ ξ ∈ 𝔛, (LocallyUniformAbsConv fun (γ : Rep (SymplecticTransfer.eA n K)) a => term S w k ξ a 1 γ) ∧
    ∀ a, ∑' γ : Rep (SymplecticTransfer.eA n K), term S w k ξ a 1 γ = 0) → w 1 = 0
def LeviDiscreteSpectrumComponents : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (l : Lev n) (f : L1 K l → ℂ), IsBoundedLeviCuspForm₂ l f → f ≠ 0 →
  ∃ ρ, ∃ R : LeviCuspRealisation l ρ, R.pr f ≠ 0
def ExistsCuspidalRealisation₂ : Prop := LeviDiscreteSpectrumComponents → All fun K _ _ _ n P => ∀ Ψ, AutFam P Ψ →
  ∃ (l : Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : LeviCuspRealisation l ρ) (H : _), IsEquivariantAutomorphicFamily P R.B H
def HeckeRelationsLocalMaps₂ : Prop := All fun K _ _ S n P => ∀ (l : Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : LeviCuspRealisation l ρ) H,
  IsEquivariantAutomorphicFamily P R.B H → ∃ z, ∀ v : SymplecticTransfer.Pf K S, ∃ T, SymplecticTransfer.NzMap (P v) (SetLike.coe (l.I ρ z v.1)) T
def SemilocalConverseTheorem : Prop := All fun _ _ _ _ _ P => SemilocalConverseData P → Concl P
theorem semilocalConverseTheorem_of_realisation (h1 : ExistsAutomorphicFamily) (hs : LeviDiscreteSpectrumComponents) (ha : ExistsCuspidalRealisation₂) (hb : HeckeRelationsLocalMaps₂) : SemilocalConverseTheorem := fun K _ _ S n P hn hP H => by
  obtain ⟨Ψ, hΨ⟩ := h1 K S n P hn hP H
  obtain ⟨l, ρ, R, H', hH⟩ := ha hs K S n P hn hP Ψ hΨ
  obtain ⟨z, hz⟩ := hb K S n P hn hP l ρ R H' hH
  exact ⟨l, ρ, z, fun i => ⟨0, rfl, R.cen i⟩, hz⟩
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth IsNormalizedSphericalGL IntegralGLSubgroup IsRightInvariantSpace UniT supA)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
abbrev LocalFunctionFamily₃ (S : Finset (Pl K)) (n : ℕ) := (v : SymplecticTransfer.Pf K S) → GL (Fin n) (Fv K v.1) → ℂ
theorem productOutside_def (W : LocalFunctionFamily₃ S n) (a) : productOutside W a = ∏ᶠ v, W v (cp v.1 a) := rfl
theorem sph_K {v : Pl K} {W : GL (Fin n) (Fv K v) → ℂ} (h : IsNormalizedSphericalGL W) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  rw [rightTranslate_apply₂, one_mul] at this
  exact this.trans h.1
theorem eventually_component_mem_integralGL (a : GLFiniteAdeles K n) : ∀ᶠ v : SymplecticTransfer.Pf K S in cofinite, cp v.1 a ∈ IntegralGLSubgroup v.1 (Fin n) :=
  Subtype.val_injective.tendsto_cofinite.eventually (eventually_localComponent_mem_integral₂ a)
theorem eventually_local_factor_eq_one {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (a : GLFiniteAdeles K n) :
    ∀ᶠ v in cofinite, W v (cp v.1 a) = 1 := by
  filter_upwards [hW, eventually_component_mem_integralGL a] with v h1 h2 using sph_K h1 h2
theorem finite_mulSupport_local_factors {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (a : GLFiniteAdeles K n) :
    (Function.mulSupport fun v => W v (cp v.1 a)).Finite := eventually_local_factor_eq_one hW a
theorem rightTranslate_productOutside (h : GLFiniteAdeles K n) (W : LocalFunctionFamily₃ S n) : rt h (productOutside W) = productOutside fun v => rt (cp v.1 h) (W v) := by
  funext a; simp only [productOutside_def, rightTranslate_apply₂, map_mul]
theorem eventually_spherical_rightTranslate {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (h : GLFiniteAdeles K n) :
    ∀ᶠ v in cofinite, IsNormalizedSphericalGL (rt (cp v.1 h) (W v)) := by
  filter_upwards [hW, eventually_component_mem_integralGL h] with v h1 h2
  rw [h1.2 _ h2]; exact h1
variable {P : LocalFunctionSpaces S n}
theorem Pure.rt (hP : LocFam P) {W : LocalFunctionFamily₃ S n} (hW : Pure P W) (h : GLFiniteAdeles K n) :
    Pure P fun v => rt (cp v.1 h) (W v) := ⟨fun v => hP.rinv v _ _ (hW.1 v), eventually_spherical_rightTranslate hW.2 h⟩
theorem Pure.mem {W : LocalFunctionFamily₃ S n} (hW : Pure P W) : productOutside W ∈ Pif P := Submodule.subset_span ⟨W, hW, rfl⟩
theorem Pif_ind {p : (GLFiniteAdeles K n → ℂ) → Prop} (h1 : ∀ W, Pure P W → p (productOutside W)) (h0 : p 0)
    (ha : ∀ x ∈ Pif P, ∀ y ∈ Pif P, p x → p y → p (x + y))
    (hs : ∀ (c : ℂ), ∀ x ∈ Pif P, p x → p (c • x)) {ξ} (hξ : ξ ∈ Pif P) : p ξ := by
  induction hξ using Submodule.span_induction with
  | mem x hx => obtain ⟨W, a, rfl⟩ := hx; exact h1 W a
  | zero => exact h0
  | add x y hx hy a b => exact ha x hx y hy a b
  | smul c x hx a => exact hs c x hx a
theorem exists_pure {Z : Type} [AddCommGroup Z] [Module ℂ Z] (T : (GLFiniteAdeles K n → ℂ) →ₗ[ℂ] Z)
    (h : ∃ ξ ∈ Pif P, T ξ ≠ 0) : ∃ W, Pure P W ∧ T (productOutside W) ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨ξ, hξ, h⟩ := h
  exact h (Pif_ind (p := fun ξ => T ξ = 0) hc (map_zero T)
    (fun x _ y _ a b => by rw [map_add, a, b, add_zero]) (fun c x _ a => by rw [map_smul, a, smul_zero]) hξ)
theorem rInv_Pif_of_locFam (hP : LocFam P) : IsRightInvariantSpace (Pif P) := fun h _ hξ =>
  Pif_ind (p := fun ξ => rt h ξ ∈ Pif P) (fun W hW => by rw [rightTranslate_productOutside]; exact (hW.rt hP h).mem)
    (zero_mem _) (fun _ _ _ _ a b => add_mem a b) (fun c _ _ a => Submodule.smul_mem _ c a) hξ
theorem rt_congr_off_finset {ξ} (hξ : ξ ∈ Pif P) {h h' : GLFiniteAdeles K n} (e : ∀ v ∉ S, cp v h = cp v h') : rt h ξ = rt h' ξ :=
  Pif_ind (p := fun ξ => rt h ξ = rt h' ξ)
    (fun W _ => by rw [rightTranslate_productOutside, rightTranslate_productOutside]; congr 1; funext v; rw [e _ v.2]) rfl
    (fun x _ y _ a b => show rt h x + rt h y = rt h' x + rt h' y by rw [a, b])
    (fun c x _ a => show c • rt h x = c • rt h' x by rw [a]) hξ
theorem apply_congr {ξ} (hξ : ξ ∈ Pif P) {h h' : GLFiniteAdeles K n} (e : ∀ v ∉ S, cp v h = cp v h') : ξ h = ξ h' := by
  simpa only [rightTranslate_apply₂, one_mul] using congrFun (rt_congr_off_finset hξ e) 1
theorem fSmooth_productOutside {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (hs : ∀ v, FSmooth (W v)) :
    FSmooth (productOutside W) := by
  refine SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ?_
  have h1 : ∀ᶠ j in 𝓝 (1 : GLFiniteAdeles K n), j ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) := LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)
  have h2 : ∀ᶠ j in 𝓝 (1 : GLFiniteAdeles K n), ∀ v ∈ {v | ¬ IsNormalizedSphericalGL (W v)}, rt (cp v.1 j) (W v) = W v :=
    (eventually_all_finite hW).2 fun v _ => ((hs v).preimage (continuous_localComponent₂ v.1)).mem_nhds (by simp)
  filter_upwards [h1, h2] with j h1 h2
  rw [rightTranslate_productOutside]; congr 1; funext v
  by_cases h : IsNormalizedSphericalGL (W v)
  · exact h.2 _ (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h1 v.1)
  · exact h2 v h
theorem fsmooth_Pif (hP : LocFam P) {ξ} (hξ : ξ ∈ Pif P) : FSmooth ξ :=
  Pif_ind (fun W hW => fSmooth_productOutside hW.2 fun v => hP.smooth v _ (hW.1 v)) SymplecticTransfer.FSmooth.zero
    (fun _ _ _ _ a b => a.add b) (fun c _ _ a => a.smul c) hξ
section upd
open Classical
theorem sph_update {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : SymplecticTransfer.Pf K S) (ξ) :
    ∀ᶠ v' in cofinite, IsNormalizedSphericalGL (Function.update W v ξ v') := by
  filter_upwards [hW, (Set.finite_singleton v).eventually_cofinite_notMem] with v' h1 h2
  rwa [Function.update_of_ne h2]
theorem Pure.update {W : LocalFunctionFamily₃ S n} (hW : Pure P W) (v : SymplecticTransfer.Pf K S) {ξ} (hξ : ξ ∈ P v) :
    Pure P (Function.update W v ξ) := ⟨fun v' => by
  by_cases h : v' = v
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hW.1 v', sph_update hW.2 v ξ⟩
theorem productOutside_update {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : SymplecticTransfer.Pf K S) (ξ) (a) :
    productOutside (Function.update W v ξ) a = ξ (cp v.1 a) * productOutside (Function.update W v 1) a := by
  simp only [productOutside_def]
  rw [← mul_finprod_cond_ne v (finite_mulSupport_local_factors (sph_update hW v ξ) a),
    ← mul_finprod_cond_ne v (finite_mulSupport_local_factors (sph_update hW v 1) a)]
  simp only [Function.update_self, Pi.one_apply, one_mul]
  congr 1
  exact finprod_congr fun v' => finprod_congr fun h => by simp only [Function.update_of_ne h]
def tensorExtensionAt (W : LocalFunctionFamily₃ S n) (v : SymplecticTransfer.Pf K S) : (GL (Fin n) (Fv K v.1) → ℂ) →ₗ[ℂ] (GLFiniteAdeles K n → ℂ) where
  toFun ξ a := ξ (cp v.1 a) * productOutside (Function.update W v 1) a
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _
theorem tensorExtensionAt_eq_productOutside_update {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : SymplecticTransfer.Pf K S) (ξ) :
    tensorExtensionAt W v ξ = productOutside (Function.update W v ξ) := funext fun a => (productOutside_update hW v ξ a).symm
theorem tensorExtensionAt_self {W : LocalFunctionFamily₃ S n} (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)) (v : SymplecticTransfer.Pf K S) :
    tensorExtensionAt W v (W v) = productOutside W := by rw [tensorExtensionAt_eq_productOutside_update hW, Function.update_eq_self]
theorem Pure.tensorExtensionAt_mem_Pif {W : LocalFunctionFamily₃ S n} (hW : Pure P W) (v : SymplecticTransfer.Pf K S) {ξ} (hξ : ξ ∈ P v) :
    tensorExtensionAt W v ξ ∈ Pif P := by rw [tensorExtensionAt_eq_productOutside_update hW.2]; exact (hW.update v hξ).mem
theorem jF_snd_mem_GS (v : SymplecticTransfer.Pf K S) (g : GL (Fin n) (Fv K v.1)) : (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v.1 g).2 ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n :=
  LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.2 fun w hw => localComponent_finiteEmbedding_of_ne₂ (fun e : w = v.1 => v.2 (e ▸ hw)) g
theorem one_prod_finiteEmbedding_snd (v : Pl K) (g : GL (Fin n) (Fv K v)) : ((1, (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g).2) : GLAdeles K n) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g := rfl
theorem rt_jF_prodW_eq_update (W : LocalFunctionFamily₃ S n) (v : SymplecticTransfer.Pf K S) (g) :
    rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v.1 g).2 (productOutside W) = productOutside (Function.update W v (rt g (W v))) := by
  rw [rightTranslate_productOutside]; congr 1; funext v'
  by_cases h : v' = v
  · subst h; rw [Function.update_self, cp_jF_snd]
  · rw [Function.update_of_ne h, localComponent_finiteEmbedding_of_ne₂ (fun e => h (Subtype.ext e)), SymplecticTransfer.rightTranslate_one₃]
theorem rt_jF_extL_eq (W : LocalFunctionFamily₃ S n) (v : SymplecticTransfer.Pf K S) (g ξ) :
    rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v.1 g).2 (tensorExtensionAt W v ξ) = tensorExtensionAt W v (rt g ξ) := by
  funext a
  have := congrFun (rt_jF_prodW_eq_update (Function.update W v 1) v g) a
  rw [Function.update_self, Function.update_idem] at this
  show ξ _ * rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v.1 g).2 (productOutside _) a = ξ _ * _
  rw [this, map_mul, cp_jF_snd]; rfl
end upd
theorem exists_pure_one (hP : LocFam P) : ∃ W, Pure P W ∧ productOutside W 1 ≠ 0 := by
  have : ∀ v, ∃ W ∈ P v, W 1 ≠ 0 ∧ ((∃ W, IsSphericalGenerator (P v) W ∧ W 1 = 1) → IsNormalizedSphericalGL W) := fun v => by
    by_cases hu : ∃ W, IsSphericalGenerator (P v) W ∧ W 1 = 1
    · obtain ⟨W, h, e⟩ := hu
      exact ⟨W, h.1, by rw [e]; exact one_ne_zero, fun _ => ⟨e, h.2.2.1⟩⟩
    · obtain ⟨W, h, h'⟩ := hP.ne v
      exact ⟨W, h, h', fun a => absurd a hu⟩
  choose W h1 h2 h3 using this
  have hs : ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v) := hP.sph.mono h3
  refine ⟨W, ⟨h1, hs⟩, ?_⟩
  rw [productOutside_def, finprod_eq_prod _ (finite_mulSupport_local_factors hs 1)]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_one]; exact h2 v
theorem exists_one (hP : LocFam P) : ∃ ξ ∈ Pif P, ξ 1 ≠ 0 :=
  let ⟨_, h, h'⟩ := exists_pure_one hP; ⟨_, h.mem, h'⟩
end UnitaryConverseTheorem
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.A
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField WhittakerFunctionals EisensteinContinuation.K NumberField
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU)
open LocalHarmonicAnalysis.CuspFormDecay (Ker diff cv wc wc_lt_wc_iff conj_unif' comb)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ} {l : Lev n}
section ring
variable {A A' : Type} [CommRing A] [CommRing A']
def lev (l : Lev n) (A : Type) [CommRing A] : (∀ i, GL (Fin (l.m i)) A) →* GL (Fin n) A where
  toFun t := l.β.levi fun i => l.r A i (t i)
  map_one' := by simp only [Pi.one_apply, map_one]; exact l.β.levi.map_one
  map_mul' s t := by simp only [Pi.mul_apply, map_mul]; exact l.β.levi.map_mul _ _
theorem r_val (i) (x : GL (Fin (l.m i)) A) (a b) : (l.r A i x).val a b = x.val (l.e i a) (l.e i b) := rfl
theorem lev_ent (l : Lev n) (a b : Fin n) : (∀ (A : Type) [CommRing A] t, (lev l A t).val a b = 0) ∨
    ∃ i a' b', ∀ (A : Type) [CommRing A] t, (lev l A t).val a b = (t i).val a' b' := by
  by_cases h : l.β.blk b = l.β.blk a
  · exact .inr ⟨_, _, _, fun A _ t => (dif_pos h).trans (r_val _ _ _ _)⟩
  · exact .inl fun A _ t => dif_neg h
theorem lev_map (f : A →+* A') (t) : GeneralLinearGroup.map f (lev l A t) =
    lev l A' fun i => GeneralLinearGroup.map f (t i) := Units.ext (Matrix.ext fun a b => by
  show f ((lev l A t).val a b) = _
  rcases lev_ent l a b with h | ⟨i, a', b', h⟩ <;> simp [h])
theorem lev_map_one (f : A →+* A') {t} (h : ∀ i, GeneralLinearGroup.map f (t i) = 1) :
    GeneralLinearGroup.map f (lev l A t) = 1 := by
  rw [lev_map, funext h]; exact (lev l A').map_one
theorem lev_cont [TopologicalSpace A] : Continuous (lev l A) := by
  have k : ∀ a b, Continuous fun t => (lev l A t).val a b := fun a b => by
    rcases lev_ent l a b with h | ⟨i, a', b', h⟩ <;> simp only [h]
    exacts [continuous_const, (gl_entry_cont _ _).comp (continuous_apply _)]
  refine cont_gl k fun a b => ?_
  simp only [← map_inv]
  rcases lev_ent l a b with h | ⟨i, a', b', h⟩ <;> simp only [h]
  exacts [continuous_const, (gl_inv_entry_cont _ _).comp (continuous_apply _)]
def eB (l : Lev n) (A : Type) [CommRing A] (i) : GL (Fin (l.m i)) A →* GL (Fin n) A :=
  (lev l A).comp (MonoidHom.mulSingle (fun i => GL (Fin (l.m i)) A) i)
theorem conj_single {I : Type} [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] (y : ∀ i, G i) (i) (u : G i) :
    y⁻¹ * Pi.mulSingle i u * y = Pi.mulSingle i ((y i)⁻¹ * u * y i) := funext fun j => by
  by_cases e : j = i
  · subst e; simp
  · simp [Pi.mulSingle_eq_of_ne e]
theorem lev_conj_eB (y i Z) : (lev l A y)⁻¹ * eB l A i Z * lev l A y = eB l A i ((y i)⁻¹ * Z * y i) := by
  rw [← map_inv, eB, MonoidHom.comp_apply, ← map_mul, ← map_mul]
  exact congrArg _ (conj_single y i Z)
theorem lev_split (υ t k a) : lev l A (υ * t * k) * a = lev l A υ * lev l A t * (lev l A k * a) := by
  rw [map_mul, map_mul, mul_assoc]
theorem lev_mul_conj_eB (y a i Z) : (lev l A y * a)⁻¹ * eB l A i Z * (lev l A y * a) =
    a⁻¹ * eB l A i ((y i)⁻¹ * Z * y i) * a := by rw [← lev_conj_eB]; group
theorem single_all {I : Type} [DecidableEq I] {G : I → Type} [∀ i, One (G i)] {p : ∀ i, G i → Prop} {i} {u : G i}
    (h : p i u) (h1 : ∀ i, p i 1) (j) : p j (Pi.mulSingle i u j) := by
  by_cases e : j = i
  · subst e; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e]; exact h1 j
end ring
theorem ent_le {ι R : Type} [Fintype ι] [NormedAddCommGroup R] (M : ι → ι → R) (a b) : ‖M a b‖ ≤ ‖M‖ :=
  (norm_le_pi_norm (M a) b).trans (norm_le_pi_norm M a)
theorem lev_norm {t} {x : ℝ} (x0 : 0 ≤ x) (h : ∀ i, ‖matL (t i)‖ ≤ x) : ‖matL (lev l (AdeleRingProduct K) t)‖ ≤ x :=
  (pi_norm_le_iff_of_nonneg x0).2 fun a => (pi_norm_le_iff_of_nonneg x0).2 fun b => by
    rcases lev_ent l a b with e | ⟨i, a', b', e⟩ <;> simp only [matL, e]
    exacts [by simpa using x0, (ent_le (matL (t i)) a' b').trans (h i)]
theorem lev_d1 {t} {x : ℝ} (x0 : 0 ≤ x) (h : ∀ i, d1 (t i) ≤ x) : d1 (lev l (AdeleRingProduct K) t) ≤ x := by
  rw [d1, ← (lev l (AdeleRingProduct K)).map_one]
  refine (pi_norm_le_iff_of_nonneg x0).2 fun a => (pi_norm_le_iff_of_nonneg x0).2 fun b => ?_
  rcases lev_ent l a b with e | ⟨i, a', b', e⟩ <;> simp only [matL, e, Pi.sub_apply]
  exacts [by simpa using x0, (ent_le (matL (t i) - matL 1) a' b').trans (h i)]
theorem emb_eB_adelic (i) : Emb (eB l (AdeleRingProduct K) i) where
  cont := lev_cont.comp (continuous_mulSingle (A := fun i => GL (Fin (l.m i)) (AdeleRingProduct K)) i)
  hF Z h := lev_map_one _ (single_all (p := fun i x => pF x = 1) h fun _ => map_one _)
  hI Z h := lev_map_one _ (single_all (p := fun i x => pI x = 1) h fun _ => map_one _)
  d Z := lev_d1 (norm_nonneg _) (single_all (p := fun i x => d1 x ≤ d1 Z) le_rfl fun _ => by simp [d1])
abbrev jH (K : Type) [Field K] [NumberField K] (m : ℕ) : AutomorphicRepresentationsGL.G1 K (Fin m) →* GL (Fin m) (AdeleRingProduct K) :=
  jG.comp (AutomorphicRepresentationsGL.G1 K (Fin m)).subtype
theorem hdK (χ) (m : ℕ) : IsNormOneEmbedding (adK χ) (jH K m) (AutomorphicRepresentationsGL.Γ1 K (Fin m)) := by
  have ld : ∀ g : GLAdeles K m, (adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ AutomorphicRepresentationsGL.G1 K (Fin m) := fun g => by
    rw [AD.LogDet₂, det_jG_eq_vI_detA, AutomorphicRepresentationsGL.mem_normOneSubgroup]
    show LogIdeleNorm _ = 0 ↔ _
    rw [LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (AutomorphicRepresentationsGL.ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  exact ⟨isClosedEmbedding_jG.comp AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
    fun h => ⟨⟨tG g, (ld _).1 (by rwa [jG_tG_eq_self])⟩, jG_tG_eq_self g⟩⟩, fun h => AutomorphicRepresentationsGL.mem_Γ1.trans (exists_congr fun γ =>
    isClosedEmbedding_jG.injective.eq_iff.symm)⟩
theorem rad_eq {m : ℕ} (c : Fin m) :
    (AutomorphicRepresentationsGL.adelicUnipotentRadical K (Fin m) fun a => if a ≤ c then 1 else 0).subgroupOf _ = ComapUnipotentRadical (jH K m) c := Subgroup.ext fun u => by
  rw [Subgroup.mem_comap, SymplecticTransfer.mem_unipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  symm
  refine ⟨fun h => ⟨fun w => h.map (eR w), fun w => h.map (eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_) ((h.2.2 a b hab).trans ?_) <;>
    simp only [Matrix.one_apply] <;> split_ifs <;> rfl
def lA (l : Lev n) : L1 K l →* GL (Fin n) (AdeleRingProduct K) where
  toFun y := lev l (AdeleRingProduct K) fun i => jH K _ (y i)
  map_one' := by simp only [Pi.one_apply, map_one]; exact (lev l (AdeleRingProduct K)).map_one
  map_mul' s t := by simp only [Pi.mul_apply, map_mul]; exact (lev l (AdeleRingProduct K)).map_mul _ _
theorem continuous_lA : Continuous (lA l : L1 K l → _) := lev_cont.comp (continuous_pi fun i =>
  (isClosedEmbedding_jG.continuous.comp continuous_subtype_val).comp (continuous_apply i))
theorem lA_mulSingle (i) (u : AutomorphicRepresentationsGL.G1 K (Fin (l.m i))) : lA l (Pi.mulSingle i u) = eB l _ i (jH K _ u) :=
  congrArg (lev l (AdeleRingProduct K)) (funext (Pi.apply_mulSingle (fun i => jH K (l.m i)) (fun _ => map_one _) i u))
theorem sieg (K : Type) [Field K] [NumberField K] (m : ℕ) [NeZero m] : ∃ (ω Ω : Set (GL (Fin m) (AdeleRingProduct K))) (D : ℝ),
    IsCompact ω ∧ IsCompact Ω ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ 0 ≤ D ∧ ∀ g, ∃ γ ∈ AutomorphicRepresentationsGL.Γ1 K (Fin m), ∃ u ∈ ω, ∃ k ∈ Ω, ∃ τ s, 0 ≤ s ∧
      jH K m (γ * g) = u * aT τ * k ∧ (∀ a, |τ a| ≤ D + m * s) ∧
      (s = 0 ∨ ∃ c : Fin m, (∃ b, c < b) ∧ ∀ a b, a ≤ c → c < b → s ≤ τ a - τ b) := by
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin m)
  let P : KD (adK χ) (Fin m) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := (hdK χ m).sieg P
  refine ⟨ω, _, |r| + m * (2 * m * |c|), hω, (hE.image continuous_dU).mul P.cpt, hU, by positivity, fun g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  refine ⟨γ, hγ, υ, hυ, dU d * k, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, τ, ?_⟩
  rcases comb (OrderIso.refl (Fin m)) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact ⟨0, le_rfl, e1, by simpa using h, .inl rfl⟩
  · exact ⟨s, s0, e1, h3, .inr ⟨c0, hc0, h4⟩⟩
theorem decay (hn : 1 ≤ n) {f : GL (Fin n) (AdeleRingProduct K) → ℂ} (hf : Sm f)
    (hΓ : ∀ γ : L1 K l, (∀ i, γ i ∈ AutomorphicRepresentationsGL.Γ1 K _) → ∀ x, f (lA l γ * x) = f x)
    (h0 : ∀ i (c : Fin (l.m i)), (∃ b, c < b) → ∀ ν E, IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E →
      ∀ x, ∫ u in E, f (eB l _ i (jH K _ u.1) * x) ∂ν = 0) {Ω' : Set (GL (Fin n) (AdeleRingProduct K))} (hΩ' : IsCompact Ω') :
    ∃ C : ℝ, ∀ y : L1 K l, ∀ a ∈ Ω', ‖f (lA l y * a)‖ ≤ C := by
  have nz : ∀ i, NeZero (l.m i) := fun i => let ⟨a, h⟩ := l.β.surj i; ⟨(l.e i ⟨a, h⟩).pos.ne'⟩
  have : Nonempty (Fin l.β.r) := ⟨l.β.blk ⟨0, hn⟩⟩
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  choose ω Ω D hω hΩ hU D0 hS using fun i => sieg K (l.m i)
  choose! c3 c30 hc3 using fun i (c : Fin (l.m i)) (h : ∃ b, c < b) => dec1 (hdK χ _) (emb_eB_adelic (l := l) i) c (hω i) (hΩ i)
    hΩ' (hU i) hf.cont hf.fin (fun γ hγ x => by
      rw [← lA_mulSingle, hΓ _ (single_all (p := fun i x => x ∈ AutomorphicRepresentationsGL.Γ1 K _) hγ fun _ => one_mem _)]) (h0 i c h)
  obtain ⟨C, hC⟩ := hf.fin_bd ((isCompact_univ_pi hω).image (lev_cont (l := l)))
    (((isCompact_univ_pi hΩ).image (lev_cont (l := l))).mul hΩ') (D0 := ∑ i, D i) (M := ∑ i, (l.m i : ℝ))
    (c3 := ∑ i, ∑ c, |c3 i c|) (by positivity) (by positivity)
  refine ⟨C, fun y a ha => ?_⟩
  choose γ hγ υ hυ k hk τ s s0 e hτ hs using fun i => hS i (y i)
  obtain ⟨i, hi⟩ := Finite.exists_max s
  have e1 : lA l (γ * y) = lev l (AdeleRingProduct K) (υ * (fun i => aT (τ i)) * k) := by
    show lev l (AdeleRingProduct K) (fun i => jH K _ ((γ * y) i)) = _
    congr 1; funext i; simp only [Pi.mul_apply, e]
  have e2 : lA l (γ * y) * a = lev l (AdeleRingProduct K) υ * lev l (AdeleRingProduct K) (fun i => aT (τ i)) * (lev l (AdeleRingProduct K) k * a) := by
    rw [e1]; exact lev_split _ _ _ _
  have hτ' : ∀ j a, |τ j a| ≤ ∑ i, D i + (∑ i, (l.m i : ℝ)) * s i := fun j a => (hτ j a).trans (add_le_add
    (Finset.single_le_sum (fun i _ => D0 i) (Finset.mem_univ j)) (mul_le_mul (Finset.single_le_sum
      (f := fun i => (l.m i : ℝ)) (fun i _ => by positivity) (Finset.mem_univ j)) (hi j) (s0 j) (by positivity)))
  have hz : IsArchimedeanOfSize (lev l (AdeleRingProduct K) fun i => aT (τ i)) (∑ i, D i + (∑ i, (l.m i : ℝ)) * s i) := by
    refine ⟨lev_map_one _ fun i => aT_F _, add_nonneg (Finset.sum_nonneg fun i _ => D0 i)
      (mul_nonneg (by positivity) (s0 i)), lev_norm (Real.exp_pos _).le fun j => aT_norm (hτ' j), ?_⟩
    rw [← map_inv]
    exact lev_norm (Real.exp_pos _).le fun j => by
      rw [Pi.inv_apply, aT_inv]; exact aT_norm fun a => by simpa using hτ' j a
  have e3 : ∀ Z, (lA l (γ * y) * a)⁻¹ * eB l _ i Z * (lA l (γ * y) * a) =
      a⁻¹ * eB l _ i ((υ i * aT (τ i) * k i)⁻¹ * Z * (υ i * aT (τ i) * k i)) * a := fun Z => by
    rw [e1]
    exact lev_mul_conj_eB _ a i Z
  have m1 : lev l (AdeleRingProduct K) υ ∈ lev l (AdeleRingProduct K) '' univ.pi ω := ⟨υ, fun i _ => hυ i, rfl⟩
  have m2 : lev l (AdeleRingProduct K) k * a ∈ lev l (AdeleRingProduct K) '' univ.pi Ω * Ω' := ⟨_, ⟨k, fun i _ => hk i, rfl⟩, a, ha, rfl⟩
  have := hC _ m1 _ m2 _ (s i) (s0 i) hz
  rw [← e2] at this
  rw [← hΓ γ hγ, ← mul_assoc, ← (lA l).map_mul]
  refine this ((hs i).imp_right fun ⟨c, hc, h⟩ => ⟨c3 i c, c30 i c hc, ?_,
    hc3 i c hc _ _ (hυ i) _ (hk i) a ha (τ i) _ e3 h⟩)
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |c3 i c|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ c)).trans (Finset.single_le_sum (f := fun i => ∑ c, |c3 i c|) (fun _ _ => by positivity)
    (Finset.mem_univ i)))
end UnitaryConverseTheorem.A
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {β : Blocks n}
  {π : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) v)} {z : Fin β.r → ℂ} {P : Submodule ℂ (GL (Fin n) (Fv K v) → ℂ)}
theorem mem_IndS_iff_mem_Ind {f} : f ∈ AutomorphicComparison.ParabolicInducedSpace β π z ↔
    f ∈ Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z :=
  ⟨fun h => (Submodule.span_eq (SymplecticTransfer.IndS β (fun x : Fv K v => ‖x‖)
    (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z)).le h, fun h => Submodule.subset_span h⟩
theorem IsSphericalGenerator.map_ne {X : Type} [AddCommGroup X] [Module ℂ X] {I : Set (GL (Fin n) (Fv K v) → X)} {W T}
    (h : IsSphericalGenerator P W) (hT : NzMap P I T) : T W ≠ 0 := fun e => by
  obtain ⟨ξ, hξ, ne⟩ := hT.2.2
  have : P ≤ LinearMap.ker T := by
    rw [← h.2.2.2.2, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    show T (rt g W) = 0
    rw [hT.2.1 g _ h.1, e, rightTranslate_zero]
  exact ne (this hξ)
theorem ind_unr {f} (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace β π z) (h0 : f ≠ 0) (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f = f) (i) :
    ∃ y : (π i).Y, y ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (β.B i), (π i).π k y = y := by
  have hf := (mem_IndS_iff_mem_Ind.1 hf).2
  have fK : ∀ k ∈ IntegralGLSubgroup v (Fin n), f k = f 1 := fun k hk => by
    simpa only [rightTranslate_apply₂, one_mul] using congrFun (hK k hk) 1
  have n1 : f 1 ≠ 0 := fun h => h0 (funext fun g => by
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
    obtain ⟨l, hl⟩ := HeckeIntegralRelation.borel_exists_leviComponent_unitriangular_mul_diag (β := β) hu fun i => unif v ^ μ i
    rw [hf l (u * tμ n v μ) _ hl, fK k hk, h]; simp)
  obtain ⟨lam, hl⟩ := exists_contr n1 i
  refine ⟨_, hl, fun k hk => ?_⟩
  let l : ∀ j, GL (β.B j) (Fv K v) := Pi.mulSingle i k
  have lK : ∀ j, l j ∈ IntegralGLSubgroup v (β.B j) := fun j => by
    by_cases h : j = i
    · subst h; simpa [l] using hk
    · simp [l, Pi.mulSingle_eq_of_ne h]
  have := hf l _ 1 (Blocks.hasLeviComponent_levi l)
  rw [mul_one, fK _ (B.levi_mem_integralGLSubgroup lK)] at this
  simp only [norm_det_integralGLSubgroup (lK _), Complex.ofReal_one, Complex.one_cpow, Finset.prod_const_one, one_smul] at this
  have e := contr_map lam i (fun j => (π j).π (l j))
    (fun j h => by simp only [l, Pi.mulSingle_eq_of_ne h, map_one]; rfl) (f 1)
  rw [← this] at e
  simpa [l] using e.symm
theorem IsSphericalGenerator.loc_unr {W T} (h : IsSphericalGenerator P W) (hT : NzMap P (SetLike.coe (AutomorphicComparison.ParabolicInducedSpace β π z)) T) :
    T W ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (T W) = T W) ∧
      ∀ i, ∃ y : (π i).Y, y ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (β.B i), (π i).π k y = y := by
  have hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (T W) = T W := fun k hk => by rw [← hT.2.1 k _ h.1, h.2.2.1 k hk]
  exact ⟨h.map_ne hT, hK, ind_unr (hT.1 _ h.1) (h.map_ne hT) hK⟩
theorem map_onto {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → ℂ)}
    {I : Submodule ℂ (H → X)} {T} (hP : IsRightInvariantSpace P) (hT : NzMap P (SetLike.coe I) T)
    (hI : ∀ J ≤ I, IsRightInvariantSpace J → J = ⊥ ∨ J = I) : P.map T = I := by
  obtain ⟨ξ₀, h0, ne⟩ := hT.2.2
  refine (hI (P.map T) (by rintro _ ⟨ξ, hξ, rfl⟩; exact hT.1 ξ hξ)
    (by rintro h _ ⟨ξ, hξ, rfl⟩; exact ⟨rt h ξ, hP _ _ hξ, hT.2.1 h ξ hξ⟩)).resolve_left fun e => ne ?_
  exact (e ▸ Submodule.mem_map_of_mem h0 : T ξ₀ ∈ (⊥ : Submodule ℂ _))
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Spec
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.RestrictedProductFlath LocalHarmonicAnalysis.NumberFieldFlath EisensteinContinuation.N
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isLoc (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (v : Pl K) : π.IsLoc v (π.loc v) := by
  refine Classical.epsilon_spec (p := π.IsLoc v) ?_
  obtain ⟨φ, h1, h0⟩ := (flath π).ne
  obtain ⟨ρ, a, -, b⟩ := (flath π).fin v
  by_contra! c
  refine h0 ((Submodule.span_le (p := ⊥)).2 ?_ (b h1))
  rintro _ ⟨j, c1, c2, y, rfl⟩
  by_contra z
  exact c ρ ⟨a, j, by rintro rfl; exact z rfl, fun y => (c1 y).1, c2⟩
def j1 (v : Pl K) : (cA (n := n) v).ker →* AutomorphicRepresentationsGL.G1 K (Fin n) := pjH.comp (cA v).ker.subtype
def j2 (v : Pl K) : GL (Fin n) (Fv K v) →* AutomorphicRepresentationsGL.G1 K (Fin n) := pjH.comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v)
theorem fl (v : Pl K) : Fl (j1 (n := n) v) (j2 v) where
  c1 := AutomorphicRepresentationsGL.continuous_normOneProj.comp (isLocalProductRight_finitePlace v).c1
  c2 := AutomorphicRepresentationsGL.continuous_normOneProj.comp (isLocalProductRight_finitePlace v).c2
  comm a b := by
    have := congrArg pjH ((isLocalProductRight_finitePlace v).comm a b)
    rwa [map_mul, map_mul] at this
  surj h := by
    obtain ⟨a, b, e⟩ := (isLocalProductRight_finitePlace v).surj h.1
    exact ⟨a, b, (AutomorphicRepresentationsGL.normOneProj_coe h).symm.trans (e ▸ AutomorphicRepresentationsGL.normOneProj_mul _ _)⟩
  lg := (isLocalProductRight_finitePlace v).lg
  nb J hJ := mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds ((isLocalProductRight_finitePlace v).nb J hJ))
    fun h ⟨a, b, hb, e⟩ => ⟨a, b, hb, (AutomorphicRepresentationsGL.normOneProj_coe h).symm.trans (e ▸ AutomorphicRepresentationsGL.normOneProj_mul _ _)⟩
theorem exists_m1 (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (D : Set _),
    μ.IsHaarMeasure ∧ μ D = 1 ∧ MeasurableSet D ∧ ∀ ν, IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D ν := by
  obtain ⟨E, h1, h⟩ := exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin n))
  let μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n)) := Measure.haar
  have e0 : μ E ≠ 0 := (h _).measure_ne_zero (NeZero.ne _)
  have e1 : μ E ≠ ⊤ := (reductionTheoryStatement_numberField K n μ E inferInstance (h _)).1.ne
  exact ⟨(μ E)⁻¹ • μ, E, Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 e1) (ENNReal.inv_ne_top.2 e0),
    by simp [ENNReal.inv_mul_cancel e0 e1], h1, h⟩
def up (σ : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)) : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :=
  σ.map (LinearMap.funLeft ℂ ℂ AutomorphicRepresentationsGL.pj)
theorem projection_scalar_mul (t : ℝ) (g : AutomorphicRepresentationsGL.GA K (Fin n)) : AutomorphicRepresentationsGL.pj (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * g) = AutomorphicRepresentationsGL.pj g := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact Subtype.ext (Subsingleton.elim _ _)
  · rw [AutomorphicRepresentationsGL.normOneProj_mul, show AutomorphicRepresentationsGL.pj (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA K (Fin n)) = 1 from Subtype.ext (by
      show AutomorphicRepresentationsGL.scA _ * _ = 1
      rw [AutomorphicRepresentationsGL.tG_scA_aI, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, neg_add_cancel, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]), one_mul]
theorem up_cen (σ : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)) : AutomorphicRepresentationsGL.Cen (up σ) 0 := by
  rintro _ ⟨φ, -, rfl⟩ t g
  simp [LinearMap.funLeft_apply, projection_scalar_mul]
theorem up_res (σ : Submodule ℂ (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ)) : (up σ).map AutomorphicRepresentationsGL.res1 = σ := by
  rw [up, ← Submodule.map_comp, show AutomorphicRepresentationsGL.res1 ∘ₗ LinearMap.funLeft ℂ ℂ AutomorphicRepresentationsGL.pj = LinearMap.id from
    LinearMap.ext fun φ => funext fun g => congrArg φ (AutomorphicRepresentationsGL.normOneProj_coe g), Submodule.map_id]
theorem exists_smoothTensorDecomposition_iso {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H} {𝒩 : Set (Subgroup H)}
    {σ : Submodule ℂ (H → ℂ)} {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2]
    [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} (f : Fl j1 j2) (h : CuspRep Γ 𝒩 μ D σ)
    (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (r : μ D < ⊤ ∧ Smoother Γ 𝒩 μ D) (ρ : AutomorphicComparison.Rp G2)
    (e : ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] (H → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (ρ.π g y) = rt (j2 g) (j y)) :
    ∃ E ip, FlathSmoothTensorDecomposition f.toGen2 (ur (hsURep h hD hΓ)) E ip ∧ AreIsomorphicRepresentations ρ.π (UnitaryMultiplicityRepresentation f.toGen2 E (ur (hsURep h hD hΓ))) := by
  obtain ⟨E, ip, P⟩ := exists_flathSmoothTensorDecomposition (μ := μ) f (hsURep h hD hΓ) (compactApproximateIdentity_of_smoother h.1 hD hΓ r.1 r.2)
  obtain ⟨g, j, j0, m, je⟩ := e
  refine ⟨E, ip, P, P.iso _ _ g.1 g.2 (jH h.1 ∘ₗ j.codRestrict _ m) (fun z => j0 (LinearMap.ext fun y =>
    congrArg Subtype.val (hilbertEmbedding_injective h.1 hD ((LinearMap.congr_fun z y).trans (map_zero _).symm)))) fun k y => ?_⟩
  exact (congrArg (jH h.1) (Subtype.ext (je k y))).trans (π0_j h.1 hD _ _).symm
theorem loc_res {σ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : π.1 = up σ) (v : Pl K) : (π.loc v).Good ∧
    ∃ j : (π.loc v).Y →ₗ[ℂ] (AutomorphicRepresentationsGL.G1 K (Fin n) → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧
      ∀ g y, j ((π.loc v).π g y) = rt (j2 v g) (j y) := by
  obtain ⟨g, j, j0, jm, je⟩ := isLoc π v
  have c : AutomorphicRepresentationsGL.Cen π.1 0 := by rw [e]; exact up_cen σ
  refine ⟨g, AutomorphicRepresentationsGL.res1 ∘ₗ j, fun z => j0 (LinearMap.ext fun y => funext fun x => ?_), fun y => ?_,
    fun k y => funext fun x => ?_⟩
  · rw [c.eq (jm y), show j y (AutomorphicRepresentationsGL.pj x).1 = 0 from congrFun (LinearMap.congr_fun z y) (AutomorphicRepresentationsGL.pj x), mul_zero]; rfl
  · rw [← up_res σ, ← e]; exact Submodule.mem_map_of_mem (jm y)
  · show j _ x.1 = j y (x * AutomorphicRepresentationsGL.pj (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k)).1
    rw [je, rightTranslate_apply₂, c.eq (jm y), AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe]; simp
end UnitaryConverseTheorem.Spec
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.RestrictedProductFlath LocalHarmonicAnalysis.NumberFieldFlath UnitaryConverseTheorem.Spec in
theorem UnitaryConverseTheorem.tSpec : UnitaryConverseTheorem.LeviDiscreteSpectrumComponents := fun K _ _ n l f hf h0 => by
  choose μ D hμ m1 m2 m3 using fun i => exists_m1 K (l.m i)
  have r := fun i => reductionTheoryStatement_numberField K _ (μ i) (D i) (hμ i) (m3 i _)
  have := fun i => WhittakerFunctionals.right_of_lattice (μ i) (m3 i _) (r i).1
  obtain ⟨φ, p1, p2⟩ := find (Γ := fun i => AutomorphicRepresentationsGL.Γ1 K (Fin (l.m i))) (𝒩 := fun i => AutomorphicRepresentationsGL.𝒩 K _) m1
    (fun i => specAbs (m3 i _) Γ1_fin (r i).1 (r i).2) hf h0
  choose σ s1 s2 using p1
  obtain ⟨B, M, pr, T, a1, a2, a3⟩ := realise m1 (fun i => m3 i _) (fd_pi m2 m3 _) (fun i => Γ1_fin) s1
  let ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)) := fun i =>
    ⟨up (σ i), ⟨0, up_cen _⟩, μ i, D i, hμ i, m3 i _, (up_res (σ i)).symm ▸ s1 i⟩
  refine ⟨ρ, ⟨fun i => up_cen _, B.toURep T.nontriv T.irr, pr, a1, a2, central _, fun v x hx s => ?_⟩,
    fun z => p2 (a3 f (fun i => ⟨φ i, s2 i⟩) hf z)⟩
  have sm : ∀ x, IsOpen {g | B.ρ (leviLocalToNormOne l v g) x = x} → x ∈ OpenFixedVectors B (piJ fun i => j2 v) := fun x hx =>
    hx.mem_nhds (show B.ρ (piJ (fun i => j2 v) 1) x = x by rw [map_one, B.one])
  obtain ⟨q, q1, q2⟩ := T.fin2 (fun i => (fl v).lg) (fun i => ((ρ i).loc v).π)
    (fun i => exists_smoothTensorDecomposition_iso (fl v) (s1 i) (m3 i _) Γ1_fin (r i) _ (loc_res (ρ i) rfl v)) hx (sm x s)
  exact ⟨q, q1, fun x' g s' => q2 x' (sm x' s') g⟩
end
end
