import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.SplittingConclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.CharacterOnH2

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_rat_core {n : ℕ} (S : Set (Fin n → ℤ_[p])) (c : Fin n → ℂ_[p]) (hc : ∀ a ∈ S, form c a = 0) :
    c ∈ Submodule.span ℂ_[p] {c' : Fin n → ℂ_[p] | (∀ a ∈ S, form c' a = 0) ∧
      ∃ l : Fin n → ℤ_[p], c' = fun j => GaussFieldAbelConverse.zc p (l j)} := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ_[p] ℂ_[p]
  let t := Finset.univ.biUnion fun j : Fin n => (B.repr (c j)).support
  have hz : ∀ x : ℤ_[p], GaussFieldAbelConverse.zc p x = algebraMap ℚ_[p] ℂ_[p] x := fun _ => rfl
  have e : c = ∑ i ∈ t, B i • fun j => algebraMap ℚ_[p] ℂ_[p] (B.repr (c j) i) := by
    funext j
    rw [Finset.sum_apply]
    conv_lhs => rw [← B.linearCombination_repr (c j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := t) (Finset.subset_biUnion_of_mem (fun j : Fin n => (B.repr (c j)).support)
        (Finset.mem_univ j)) _ (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p])
    (fun j => B.repr (c j) i)
  choose l hl using hd
  have hd0 : GaussFieldAbelConverse.zc p d ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero d (SplittingTower₂.padicInt_eq_zero_of_coe_complex_eq_zero h)
  have hl' : ∀ j, GaussFieldAbelConverse.zc p (l j) = GaussFieldAbelConverse.zc p d * algebraMap ℚ_[p] ℂ_[p] (B.repr (c j) i) := by
    intro j
    rw [hz, hz, ← map_mul]
    congr 1
    exact (hl j).trans (by rw [Algebra.smul_def]; rfl)
  have : (fun j => algebraMap ℚ_[p] ℂ_[p] (B.repr (c j) i)) = (GaussFieldAbelConverse.zc p d)⁻¹ • fun j => GaussFieldAbelConverse.zc p (l j) := by
    funext j
    simp [hl', hd0]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun a ha => ?_, l, rfl⟩)
  have h1 := congrArg (fun x => B.repr x i) (hc a ha)
  simp only [form, hz, ← Algebra.smul_def, map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h1
  have h2 := congrArg (algebraMap ℚ_[p] ℂ_[p]) h1
  rw [map_sum, map_zero] at h2
  simp only [form, hl']
  have : ∑ j, GaussFieldAbelConverse.zc p (a j) * (GaussFieldAbelConverse.zc p d * algebraMap ℚ_[p] ℂ_[p] (B.repr (c j) i)) =
      GaussFieldAbelConverse.zc p d * ∑ j, algebraMap ℚ_[p] ℂ_[p] ((a j : ℚ_[p]) * B.repr (c j) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ← hz]; ring
  rw [this, h2, mul_zero]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W N : Subgroup F}

def intersectionFormOnFunctions {g : ℕ} (a b : Fin g → W) (φ φ' : W → ℂ_[p]) : ℂ_[p] := ∑ i, (φ (a i) * φ' (b i) - φ (b i) * φ' (a i))

theorem mem_formsVanishingOn (φ : ContinuousPadicComplexHoms p W) : φ ∈ FormsVanishingOn p W N ↔ ∀ y : W, (y : F) ∈ N → (φ : W → ℂ_[p]) y = 0 := by
  refine ⟨fun h y hy => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx y hy
  | zero => rfl
  | add x z _ _ hx hz => simp [hx, hz]
  | smul c x _ hx => simp [hx]

theorem as_mem_Rad (φ : ContinuousPadicComplexHoms p W) : φ ∈ Rad p W N ↔ φ ∈ FormsVanishingOn p W N ∧ ∀ φ' ∈ FormsVanishingOn p W N, ∀ (g : ℕ) (a b : Fin g → W),
    SurfSys p W g a b → intersectionFormOnFunctions a b (φ : W → ℂ_[p]) φ' = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun φ' _ g a b _ => by simp [intersectionFormOnFunctions]⟩
  | add x z _ _ hx hz =>
    refine ⟨add_mem hx.1 hz.1, fun φ' h' g a b hS => ?_⟩
    have := congrArg₂ (· + ·) (hx.2 φ' h' g a b hS) (hz.2 φ' h' g a b hS)
    simp only [intersectionFormOnFunctions, ← Finset.sum_add_distrib, add_zero] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  | smul c x _ hx =>
    refine ⟨Submodule.smul_mem _ _ hx.1, fun φ' h' g a b hS => ?_⟩
    have := congrArg (c * ·) (hx.2 φ' h' g a b hS)
    simp only [intersectionFormOnFunctions, Finset.mul_sum, mul_zero] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp; ring

def as_R (Y : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W)) : Set (ContinuousPadicComplexHoms p W) :=
  {φ | φ ∈ Y ∧ ∃ l, IsHom p W l ∧ ∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)}

theorem as_rat (hG : GalHypS p H0 F ρ) (hW : IsOpen (W : Set F)) (Y : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W))
    (hY : ∀ (n : ℕ) (π : F → Fin n → ℤ_[p]) (hπ : ∀ i, IsHom p W fun y => π y i), ∃ S : Set (Fin n → ℤ_[p]),
      ∀ c, (⟨_, OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom hπ c⟩ : ContinuousPadicComplexHoms p W) ∈ Y ↔ ∀ a ∈ S, form c a = 0) :
    Y ≤ Submodule.span ℂ_[p] (as_R Y) := by
  obtain ⟨n, gg, π, hπ, -, -, -, hz⟩ := OpenSubgroupModule.OpenSubgroupAbelianisation.ab_dual hG hW
  obtain ⟨S, hS⟩ := hY n π hπ
  let Φ : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p W :=
    { toFun := fun c => ⟨_, OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom hπ c⟩
      map_add' := fun c c' => Subtype.ext (funext fun v => by simp [form, mul_add, Finset.sum_add_distrib])
      map_smul' := fun t c => Subtype.ext (funext fun v => by simp [form, Finset.mul_sum, mul_left_comm]) }
  intro φ hφ
  have e : φ = Φ fun i => (φ : W → ℂ_[p]) (gg i) := Subtype.ext (hz _ φ.2)
  have h1 := Submodule.mem_map_of_mem (f := Φ) (as_rat_core S _ ((hS _).1 (e ▸ hφ : Φ _ ∈ Y)))
  rw [Submodule.map_span, ← e] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨c, ⟨hc, l, rfl⟩, rfl⟩
  refine ⟨(hS _).2 hc, fun y => ∑ j, π y j * l j, ⟨continuousOn_finsetSum _ fun j _ =>
    (hπ j).1.mul continuousOn_const, fun x hx y hy => ?_⟩, fun v => by simp [Φ, form]⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (hπ j).2 x hx y hy
  simp only at this
  rw [this, add_mul]

theorem formsVanishingOn_le_span_rational (hG : GalHypS p H0 F ρ) (hW : IsOpen (W : Set F)) :
    FormsVanishingOn p W N ≤ Submodule.span ℂ_[p] (as_R (FormsVanishingOn p W N)) :=
  as_rat hG hW _ fun n π hπ => ⟨{a | ∃ y : W, (y : F) ∈ N ∧ a = π y}, fun c => by
    rw [mem_formsVanishingOn]
    exact ⟨fun h a ⟨y, hy, e⟩ => e ▸ h y hy, fun h y hy => h _ ⟨y, hy, rfl⟩⟩⟩

theorem intersectionForm_eq_zero_of_rational (hG : GalHypS p H0 F ρ) (hW : IsOpen (W : Set F)) {g : ℕ} (a b : Fin g → W) (φ : W → ℂ_[p])
    (h : ∀ φ' ∈ as_R (FormsVanishingOn p W N), intersectionFormOnFunctions a b φ φ' = 0) : ∀ φ' ∈ FormsVanishingOn p W N, intersectionFormOnFunctions a b φ φ' = 0 := by
  intro φ' h'
  have h2 := formsVanishingOn_le_span_rational hG hW h'
  clear h'
  induction h2 using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [intersectionFormOnFunctions]
  | add x z _ _ hx hz =>
    have := congrArg₂ (· + ·) hx hz
    simp only [intersectionFormOnFunctions, ← Finset.sum_add_distrib, add_zero] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  | smul c x _ hx =>
    have := congrArg (c * ·) hx
    simp only [intersectionFormOnFunctions, Finset.mul_sum, mul_zero] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem as_Rad_rat (hG : GalHypS p H0 F ρ) (hW : IsOpen (W : Set F)) :
    Rad p W N ≤ Submodule.span ℂ_[p] (as_R (Rad p W N)) := by
  refine as_rat hG hW _ fun n π hπ => ⟨{a | ∃ y : W, (y : F) ∈ N ∧ a = π y} ∪
    {x | ∃ (g : ℕ) (a b : Fin g → W) (φ' : ContinuousPadicComplexHoms p W) (l : F → ℤ_[p]), SurfSys p W g a b ∧ φ' ∈ FormsVanishingOn p W N ∧
      (∀ v : W, (φ' : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) ∧ x = ∑ i, (l (b i) • π (a i) - l (a i) • π (b i))}, fun c => ?_⟩
  have key : ∀ (g : ℕ) (a b : Fin g → W) (φ' : ContinuousPadicComplexHoms p W) (l : F → ℤ_[p]),
      (∀ v : W, (φ' : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) → intersectionFormOnFunctions a b (fun v : W => form c (π v)) φ' =
        form c (∑ i, (l (b i) • π (a i) - l (a i) • π (b i))) := by
    intro g a b φ' l hl
    simp only [intersectionFormOnFunctions, form, hl, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_sub, map_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [as_mem_Rad, mem_formsVanishingOn]
  constructor
  · rintro ⟨h1, h2⟩ x (⟨y, hy, rfl⟩ | ⟨g, a, b, φ', l, hS, hq, hl, rfl⟩)
    · exact h1 y hy
    · rw [← key g a b φ' l hl]; exact h2 φ' hq g a b hS
  · intro h
    refine ⟨fun y hy => h _ (Or.inl ⟨y, hy, rfl⟩), fun φ' hq g a b hS => intersectionForm_eq_zero_of_rational hG hW a b _ ?_ φ' hq⟩
    rintro φ'' ⟨hq', l, -, hl⟩
    exact (key g a b φ'' l hl).trans (h _ (Or.inr ⟨g, a, b, φ'', l, hS, hq', hl, rfl⟩))

theorem as_Rad_stab (hG : GalHypS p H0 F ρ) (hW : IsOpen (W : Set F)) (σ : H0) (hk : ∀ u, ρ σ u ∈ W ↔ u ∈ W)
    (hn : ∀ u, ρ σ u ∈ N ↔ u ∈ N) (l : F → ℤ_[p]) (φ φ' : ContinuousPadicComplexHoms p W)
    (e : ∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) (e' : ∀ v : W, (φ' : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l (ρ σ v)))
    (hφ : φ ∈ Rad p W N) : φ' ∈ Rad p W N := by
  have hc : ∀ τ : H0, Continuous (ρ τ) := fun τ => hG.2.2.2.2.1.comp (Continuous.prodMk_right τ)
  rw [as_mem_Rad, mem_formsVanishingOn] at hφ ⊢
  have ee : ∀ v : W, (φ' : W → ℂ_[p]) v = (φ : W → ℂ_[p]) ⟨ρ σ v, (hk v).2 v.2⟩ := fun v => by rw [e, e']
  refine ⟨fun y hy => by rw [ee]; exact hφ.1 _ ((hn y).2 hy), fun ψ hψ g a b hS => ?_⟩
  have hi : ∀ u : W, ρ σ⁻¹ u ∈ W := fun u => (hk _).1 (by rw [map_inv]; simp)
  have hψ' : (fun v : W => (ψ : W → ℂ_[p]) ⟨ρ σ⁻¹ v, hi v⟩) ∈ ContinuousPadicComplexHoms p W :=
    ⟨ψ.2.1.comp (((hc _).comp continuous_subtype_val).subtype_mk _), fun u v => by
      rw [← ψ.2.2]; exact congrArg (ψ : W → ℂ_[p]) (Subtype.ext (map_mul (ρ σ⁻¹) (u : F) v))⟩
  have := hφ.2 ⟨_, hψ'⟩ ((mem_formsVanishingOn _).2 fun y hy => (mem_formsVanishingOn ψ).1 hψ _ ((hn _).1 (by simpa using hy)))
    g _ _ (Sub.sys_aut p hS (ρ σ) (hc σ) (by rw [← map_inv]; exact hc _) hk)
  rw [← this]
  simp [intersectionFormOnFunctions, ee]

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
