import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.InvariantForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
set_option linter.unusedSectionVars false

def sh_c (hN : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (v : W) : ContinuousPadicComplexHoms p M →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p M where
  toFun φ := ⟨fun x => (φ : M → ℂ_[p]) ⟨v * x * (v : F)⁻¹, hN v v.2 x x.2⟩,
    (φ.2 : isContinuousHomToCp p M _).1.comp (Continuous.subtype_mk (by fun_prop) _), fun x y => by
      rw [← (φ.2 : isContinuousHomToCp p M _).2]
      exact congrArg (φ : M → ℂ_[p]) (Subtype.ext (by simp [mul_assoc]))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hN : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M)

theorem sh_c_apply (v : W) (φ : ContinuousPadicComplexHoms p M) (x : M) :
    (sh_c hN v φ : M → ℂ_[p]) x = (φ : M → ℂ_[p]) ⟨v * x * (v : F)⁻¹, hN v v.2 x x.2⟩ := rfl
theorem sh_c_mul (v w : W) (φ : ContinuousPadicComplexHoms p M) : sh_c hN w (sh_c hN v φ) = sh_c hN (v * w) φ := by
  ext x
  exact congrArg (φ : M → ℂ_[p]) (Subtype.ext (by simp [mul_assoc]))
theorem sh_c_M (m : W) (hm : m ∈ M.subgroupOf W) (φ : ContinuousPadicComplexHoms p M) : sh_c hN m φ = φ := by
  ext x
  have hm' : (m : F) ∈ M := Subgroup.mem_subgroupOf.1 hm
  have h2 := (φ.2 : isContinuousHomToCp p M _).2
  have e : (⟨m * x * (m : F)⁻¹, hN m m.2 x x.2⟩ : M) * ⟨m, hm'⟩ = ⟨m, hm'⟩ * x := Subtype.ext (by simp)
  have := h2 (⟨m * x * (m : F)⁻¹, hN m m.2 x x.2⟩ : M) ⟨m, hm'⟩
  rw [e, h2] at this
  rw [sh_c_apply]
  linear_combination -this

theorem mem_formsVanishingOn_iff (φ : ContinuousPadicComplexHoms p M) : φ ∈ FormsVanishingOn p M N ↔ ∀ y : M, (y : F) ∈ N → (φ : M → ℂ_[p]) y = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun _ _ => rfl
  | add x z _ _ hx hz => exact fun y hy => by simp [hx y hy, hz y hy]
  | smul c x _ hx => exact fun y hy => by simp [hx y hy]
theorem sh_mem_Rad (φ : ContinuousPadicComplexHoms p M) : φ ∈ Rad p M N ↔ φ ∈ FormsVanishingOn p M N ∧ ∀ φ' ∈ FormsVanishingOn p M N, ∀ (g : ℕ) (a b : Fin g → M),
    SurfSys p M g a b → intersectionBilinCp p a b φ φ' = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun _ _ _ _ _ _ => by simp⟩
  | add x z _ _ hx hz =>
    exact ⟨add_mem hx.1 hz.1, fun φ' h' g a b hS => by simp [hx.2 φ' h' g a b hS, hz.2 φ' h' g a b hS]⟩
  | smul c x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, fun φ' h' g a b hS => by simp [hx.2 φ' h' g a b hS]⟩

theorem conj_mem_formsVanishingOn (hNn : ∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N) (v : W) : ∀ φ ∈ FormsVanishingOn p M N, sh_c hN v φ ∈ FormsVanishingOn p M N :=
  fun φ hφ => (mem_formsVanishingOn_iff _).2 fun y hy => (mem_formsVanishingOn_iff _).1 hφ _ (hNn v v.2 y hy)

theorem sh_c_sys (v : W) {a b : Fin g → M} (hS : SurfSys p M g a b) :
    SurfSys p M g (fun i => ⟨v * a i * (v : F)⁻¹, hN v v.2 _ (a i).2⟩) (fun i => ⟨v * b i * (v : F)⁻¹, hN v v.2 _ (b i).2⟩) :=
  Sub.sys_aut p hS (MulAut.conj (v : F)) (by change Continuous fun x => (v : F) * x * (v : F)⁻¹; fun_prop)
    (by rw [← map_inv]; change Continuous fun x => (v : F)⁻¹ * x * (v : F)⁻¹⁻¹; fun_prop) fun u =>
    ⟨fun hu => by simpa [mul_assoc] using hN _ (inv_mem v.2) _ hu, hN v v.2 u⟩

theorem sh_c_Rad (hNn : ∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N) (v : W) : ∀ φ ∈ Rad p M N, sh_c hN v φ ∈ Rad p M N := by
  intro φ hφ
  rw [sh_mem_Rad] at hφ ⊢
  refine ⟨conj_mem_formsVanishingOn hN hNn v φ hφ.1, fun φ' h' g a b hS => ?_⟩
  have e : φ' = sh_c hN v (sh_c hN v⁻¹ φ') := by rw [sh_c_mul, inv_mul_cancel, sh_c_M _ _ (one_mem _)]
  rw [e]
  exact hφ.2 _ (conj_mem_formsVanishingOn hN hNn v⁻¹ φ' h') g _ _ (sh_c_sys hN v hS)

theorem cupForm_conj_conj (hP : ProP p F) (hW : IsOpen (W : Set F)) (hM : IsOpen (M : Set F)) (hMW : M ≤ W)
    {a b : Fin g → W} (hS : SurfSys p W g a b) {g' : ℕ} {a' b' : Fin g' → M} (hS' : SurfSys p M g' a' b') (v : W)
    (φ φ' : ContinuousPadicComplexHoms p M) : intersectionBilinCp p a' b' (sh_c hN v φ) (sh_c hN v φ') = intersectionBilinCp p a' b' φ φ' := by
  refine sh_invar hP hW hM hMW hS hS' (sh_c_sys hN v hS') (fun l l' hl hl' => ?_) φ φ'
  have : ∀ {l}, IsHom p W l → ∀ x : M, l (v * x * (v : F)⁻¹) = l x := fun {l} hl x => by
    have := hl.2 _ (hMW (hN v v.2 x x.2)) _ v.2
    rw [inv_mul_cancel_right, hl.2 _ v.2 _ (hMW x.2)] at this
    linear_combination -this
  simp only [SecondMomentModules.om, this hl, this hl']

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
