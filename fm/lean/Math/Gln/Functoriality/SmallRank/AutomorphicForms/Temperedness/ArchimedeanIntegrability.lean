import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiBound
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.RealGroups.Capelli.AdjointVector
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.StandardModuleCoefficientBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr.F RamanujanSelberg.HarishChandraXiIntegrability CapelliAdjointVector
open LocalHarmonicAnalysis.Lr (MaximalCompactGL Adm)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {K : Type} [Field K] [NumberField K] {φ : GK K n → ℂ} {π : Cusp K (Fin n)}
  {B : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) →ₗ⋆[ℂ] ℂ} {j : GLFin n 𝕜 →* GK K n}
def PeterssonSpace (hS : PeterssonProductProperties φ π B) : Type := π.1
variable (hS : PeterssonProductProperties φ π B)
instance : AddCommGroup (PeterssonSpace hS) := inferInstanceAs (AddCommGroup π.1)
instance : Module ℂ (PeterssonSpace hS) := inferInstanceAs (Module ℂ π.1)
def core : InnerProductSpace.Core ℂ (PeterssonSpace hS) where
  inner x y := B y.1 x.1
  conj_inner_symm x y := (hS.herm _ y.2 _ x.2).symm
  re_inner_nonneg x := by
    by_cases e : x.1 = 0
    · simp [e]
    · exact (hS.pos _ x.2 e).le
  add_left x y z := map_add (B z.1) x.1 y.1
  smul_left x y r := map_smulₛₗ (B y.1) r x.1
  definite x e := Subtype.ext (by
    by_contra h
    have := hS.pos _ x.2 h
    rw [show B x.1 x.1 = 0 from e] at this
    simp at this)
instance : NormedAddCommGroup (PeterssonSpace hS) := @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (core hS)
instance : InnerProductSpace ℂ (PeterssonSpace hS) := InnerProductSpace.ofCore _
def ρE (j : GLFin n 𝕜 →* GK K n) : GLFin n 𝕜 →* Module.End ℂ (PeterssonSpace hS) where
  toFun g := (rtL (j g)).restrict (p := π.1) (q := π.1) fun _ h => rπ _ h
  map_one' := LinearMap.ext fun x => Subtype.ext (by rw [map_one]; exact r1 _)
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (by rw [map_mul]; exact rightTranslate_mul_eq _ _ _)
include hS
theorem co (cj : Continuous j) {χ P S T} (A : Adm χ 0 P S) (hT : IsGKModuleMap j P π.1 T) (jK : ∀ k ∈ MaximalCompactGL 𝕜 n, j k ∈ StandardMaximalCompactAdelic K n) {ψ}
    (hψ : ψ ∈ π.fin) {f} (hf : f ∈ P) : ∃ C, ∀ g, ‖B (rt (j g) (T f)) ψ‖ ≤ C * HarishChandraXi₃ g := by
  have h : Gd χ P := ⟨A.le, A.gk⟩
  let T₀ : PrincipalSubmoduleCarrier h →ₗ[ℂ] PeterssonSpace hS := LinearMap.codRestrict π.1 (T ∘ₗ vl h) fun f => (hT _ f.2).1
  have sv : ∀ a : PeterssonSpace hS, a.1 ∈ TranslateSpanSup φ π := fun a => Submodule.mem_sup_right a.2
  obtain ⟨f₀, h0⟩ := exists_inner_eq_standardModule_pairing h A.qc (ρE hS j) (fun g a b => by
      show B b.1 (rt (j g) a.1) = B (rt (j g⁻¹) b.1) a.1
      rw [CapelliAdjointVector.mv hS _ (sv b) a.2, map_inv, inv_inv]) T₀
    (fun k f => Subtype.ext ((hT _ f.2).2.1 k k.2)) (fun X a f => by
      have := (hS.der 𝕜 j P T cj A.gk hT f.1 f.2 X a.1 (sv a)).star
      simp only [hS.herm _ a.2 _ (rπ _ (hT _ f.2).1), hS.herm _ a.2 _ (hT _ ((A.gk _ f.2).2.2.2 X)).1, RCLike.star_def,
        Complex.conj_conj] at this
      exact this) ⟨ψ, hψ.1⟩ (by
      have : FiniteDimensional ℂ _ := hψ.2
      let W := Submodule.span ℂ ((fun k => rt k ψ) '' (StandardMaximalCompactAdelic K n : Set _))
      have : FiniteDimensional ℂ (W.comap π.1.subtype) := Module.Finite.of_injective
        (π.1.subtype.restrict (p := W.comap π.1.subtype) (q := W) fun x hx => hx)
        fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e))
      refine @Submodule.finiteDimensional_of_le ℂ (PeterssonSpace hS) _ _ _ _ (W.comap π.1.subtype) this (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨j k, jK _ k.2, rfl⟩)
  obtain ⟨C, -, hC⟩ := tbA A f hf f₀.1 f₀.2
  exact ⟨C, fun g => (congrArg Norm.norm (h0 g ⟨f, hf⟩)).trans_le (hC g)⟩
theorem fin' (hX : XiL 𝕜) (cj : Continuous j) (jK : ∀ k ∈ MaximalCompactGL 𝕜 n, j k ∈ StandardMaximalCompactAdelic K n) {U : Set (GK K n → ℂ)}
    (s : π.fin ⊆ Submodule.span ℂ U) (hU : ∀ a ∈ U, ∃ χ P S T, Adm χ 0 P S ∧ IsGKModuleMap j P π.1 T ∧ a ∈ P.map T) :
    ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ L2e fun h => B (rt (j h) ψ) ψ := by
  obtain ⟨ψ, hψ, h0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  have x0 : ∀ g : GLFin n 𝕜, 0 ≤ HarishChandraXi₃ g := fun g => integral_nonneg fun k => (zero_lt_sphericalFunction _ _).le
  have bd : ∀ a ∈ Submodule.span ℂ U, ∃ C, ∀ g, ‖B (rt (j g) a) ψ‖ ≤ C * HarishChandraXi₃ g := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨χ, P, S, T, A, hT, f, hf, rfl⟩ := hU a ha
      exact co hS cj A hT jK hψ hf
    | zero => exact ⟨0, fun g => by rw [show rt (j g) (0 : GK K n → ℂ) = 0 from rfl]; simp⟩
    | add a b _ _ p q =>
      obtain ⟨C, p⟩ := p; obtain ⟨D, q⟩ := q
      refine ⟨C + D, fun g => ?_⟩
      rw [show rt (j g) (a + b) = rt (j g) a + rt (j g) b from rfl, map_add, LinearMap.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (p g) (q g))
    | smul c a _ p =>
      obtain ⟨C, p⟩ := p
      refine ⟨‖c‖ * C, fun g => ?_⟩
      rw [show rt (j g) (c • a) = c • rt (j g) a from rfl, map_smul, LinearMap.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (p g) (norm_nonneg _)
  obtain ⟨C, hC⟩ := bd ψ (s hψ)
  refine ⟨ψ, hψ, h0, ?_⟩
  have hx := hX n
  unfold L2e at hx ⊢
  intro ν hν p hp
  let : MeasurableSpace (GeneralLinearGroup.det : GLFin n 𝕜 →* 𝕜ˣ).ker := borel _
  have : BorelSpace (GeneralLinearGroup.det : GLFin n 𝕜 →* 𝕜ˣ).ker := ⟨rfl⟩
  refine (hx ν hν p hp).of_le_mul (c := C) (Continuous.aestronglyMeasurable
    (((hS.cont ψ (Submodule.mem_sup_right hψ.1) ψ hψ.1).comp cj).comp continuous_subtype_val)) (.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (x0 _)]; exact hC _
omit hS
theorem jRK (w : RP K) : ∀ k ∈ MaximalCompactGL ℝ n, jR w k ∈ StandardMaximalCompactAdelic K n := fun k hk => Subgroup.subset_closure ⟨fun w' => by
    classical
    show (Pi.mulSingle w k : RP K → GLFin n ℝ) w' ∈ _
    by_cases e : w' = w
    · subst e; simpa using hk
    · simp [e, one_mem], fun w' => one_mem _, fun v => by
    show GeneralLinearGroup.map _ 1 ∈ _
    rw [map_one]; exact one_mem _⟩
theorem jCK (w : CP K) : ∀ k ∈ MaximalCompactGL ℂ n, jC w k ∈ StandardMaximalCompactAdelic K n := fun k hk => Subgroup.subset_closure ⟨fun w' => one_mem _, fun w' => by
    classical
    show (Pi.mulSingle w k : CP K → GLFin n ℂ) w' ∈ _
    by_cases e : w' = w
    · subst e; simpa using hk
    · simp [e, one_mem], fun v => by
    show GeneralLinearGroup.map _ 1 ∈ _
    rw [map_one]; exact one_mem _⟩
theorem archimedeanAlmostSquareIntegrable_of_xi (hR : XiL ℝ) (hC : XiL ℂ) : L2I := fun K _ _ n φ π B hS => by
  obtain ⟨sR, sC⟩ := stdS K n π
  refine ⟨fun w h => fin' hS hR (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) (jRK w) (sR w) ?_, fun w h => fin' hS hC (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) (jCK w) (sC w) ?_⟩
  · rintro _ ⟨β, a, ε, T, d, e, -, hT, m⟩
    have z : ∀ i, (a i).2 = 0 := fun i => h _ (e ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    obtain ⟨S, A⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n β a ε d fun i j _ => by simp [z]
    simp only [z] at A
    exact ⟨_, _, S, T, A, hT, m⟩
  · rintro _ ⟨a, T, e, -, hT, m⟩
    have z : ∀ i, (a i).2.re = 0 := fun i => h _ (e ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    have A := LocalHarmonicAnalysis.Lr.admissible_principalSeries_complex (fun i => (a i).1) (fun i => (a i).2) fun i j _ => by simp [z]
    simp only [z] at A
    rw [span_principalSeriesKFinite] at hT m
    exact ⟨_, _, _, T, A, hT, m⟩
end RamanujanSelberg.StandardModuleCoefficientBound
end
end
section
namespace RamanujanSelberg.StandardModuleCoefficientBound
open RamanujanSelberg.HarishChandraXiIntegrability
def Sub (𝕜 : Type) [RCLike 𝕜] : Prop :=
  KAKDecomposition 𝕜 ∧ Ser 𝕜 ∧ Sph 𝕜 ∧ MinorBoundOfSpherical 𝕜 ∧ XiI 𝕜 ∧ Cov 𝕜 ∧ Lat 𝕜 ∧ VolumeBoundOfCoveringAndLattice 𝕜 ∧ XiIntegrabilityOfKAK 𝕜
theorem xiL {𝕜 : Type} [RCLike 𝕜] (h : Sub 𝕜) : XiL 𝕜 := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h
  exact j a (e (d c)) (i f g) b
theorem archimedeanAlmostSquareIntegrable_of_sub (h : ∀ (𝕜 : Type) [RCLike 𝕜], Sub 𝕜) : L2I := archimedeanAlmostSquareIntegrable_of_xi (xiL (h ℝ)) (xiL (h ℂ))
end RamanujanSelberg.StandardModuleCoefficientBound
end
