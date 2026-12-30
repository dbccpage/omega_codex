import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RowsKillingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.TwistedClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.L0 (chi)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {ζ : Fin h → ℂ_[p]}
variable {N : Subgroup F} {χ : W →* ℂ_[p]ˣ} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {act : OpenInertiaAction p h}
variable {M : Subgroup F}

def restrictFunToSubgroup (hMW : M ≤ W) (φ : W → ℂ_[p]) : M → ℂ_[p] := fun u => φ ⟨u, hMW u.2⟩
def isotypicFormsAsFunctions (M W : Subgroup F) (χ : W →* ℂ_[p]ˣ) : Submodule ℂ_[p] (M → ℂ_[p]) := (Iso p M W χ).map (ContinuousPadicComplexHoms p M).subtype

theorem mem_isotypicFormsAsFunctions {f : M → ℂ_[p]} : f ∈ isotypicFormsAsFunctions M W χ ↔ isContinuousHomToCp p M f ∧
    ∀ (v : W) (x y : M), (y : F) = v * x * (v : F)⁻¹ → f y = (χ v : ℂ_[p]) * f x :=
  ⟨by rintro ⟨φ, h1, rfl⟩; exact ⟨φ.2, h1⟩, fun h1 => ⟨⟨f, h1.1⟩, h1.2, rfl⟩⟩

theorem restriction_mem_E_of_isCoc (hMW : M ≤ W) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) {φ : W → ℂ_[p]} (hφ : ProPSurfaceGroupDuality.IsCoc χ φ) :
    restrictFunToSubgroup hMW φ ∈ isotypicFormsAsFunctions M W χ := by
  refine mem_isotypicFormsAsFunctions.2 ⟨⟨hφ.1.comp (Continuous.subtype_mk continuous_subtype_val _), fun u v => ?_⟩, fun v x y hxy => ?_⟩
  · have := hφ.2 ⟨u, hMW u.2⟩ ⟨v, hMW v.2⟩
    rw [hχM u, Units.val_one, one_mul] at this
    exact this
  · show φ ⟨y, hMW y.2⟩ = (χ v : ℂ_[p]) * φ ⟨x, hMW x.2⟩
    have e : (⟨y, hMW y.2⟩ : W) = v * (⟨x, hMW x.2⟩ * v⁻¹) := Subtype.ext (by rw [hxy]; simp [mul_assoc])
    have h0 : φ 1 = 0 := by simpa using hφ.2 1 1
    have h1 := hφ.2 v v⁻¹
    rw [mul_inv_cancel, h0] at h1
    rw [e, hφ.2, hφ.2, hχM x, Units.val_one, one_mul]
    linear_combination -h1

theorem exists_isCoc_restriction_eq (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (hMW : M ≤ W) (hMo : IsOpen (M : Set F))
    (hMn : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) {f : M → ℂ_[p]}
    (hf : f ∈ isotypicFormsAsFunctions M W χ) : ∃ φ, ProPSurfaceGroupDuality.IsCoc χ φ ∧ restrictFunToSubgroup hMW φ = f := by
  obtain ⟨φ, h1, h2⟩ := (crossedHom_restriction_iso_psiPart p F W M hMW D.o hMo hMn χ (isPPowerOrderChar_of_eval_torsion_point D.chr D.tor.choose_spec χ D.chi) hχM).2 f
    (mem_isotypicFormsAsFunctions.1 hf).1 fun v u => (mem_isotypicFormsAsFunctions.1 hf).2 v u _ rfl
  exact ⟨φ, h1, funext h2⟩

theorem restriction_eq_sum_iff_row_eq_sum_add (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (hMW : M ≤ W) (hMo : IsOpen (M : Set F))
    (hMn : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) {m : ℕ}
    {φ : Fin m → W → ℂ_[p]} (hφ : ∀ i, ProPSurfaceGroupDuality.IsCoc χ (φ i)) {φ' : W → ℂ_[p]} (hφ' : ProPSurfaceGroupDuality.IsCoc χ φ')
    (c : Fin m → ℂ_[p]) : restrictFunToSubgroup hMW φ' = ∑ i, c i • restrictFunToSubgroup hMW (φ i) ↔
      ∃ e : ℂ_[p], generatorValueRow s φ' = ∑ i, c i • generatorValueRow s (φ i) + e • generatorValueRow s fun v => (χ v : ℂ_[p]) - 1 := by
  have hS : ∑ i, c i • φ i ∈ crossedHomSubmodule p W χ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i)
  constructor
  · intro h1
    obtain ⟨e, he⟩ := generatorValueRow_eq_smul_boundary_of_restrict_zero D hMW hMo hMn hχM (φ := φ' - ∑ i, c i • φ i) ((crossedHomSubmodule p W χ).sub_mem hφ' hS) fun u => by
      have := congrFun h1 u
      simp only [restrictFunToSubgroup, Finset.sum_apply, Pi.smul_apply] at this
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, this, sub_self]
    rw [dz_eq_row_character_sub_one D] at he
    refine ⟨e, funext fun r => ?_⟩
    have : generatorValueRow s (φ' - ∑ i, c i • φ i) r = e • generatorValueRow s (fun v => (χ v : ℂ_[p]) - 1) r := congrFun he r
    simp only [generatorValueRow, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply] at this ⊢
    rw [← this]
    ring
  · rintro ⟨e, he⟩
    have := isCoc_eq_of_eq_on_generators₂ D.o D.pro D.sys D.chr D.tor.choose_spec χ D.chi hφ' ((crossedHomSubmodule p W χ).add_mem hS
      ((crossedHomSubmodule p W χ).smul_mem e (isCocycle_character_sub_one D.chr D.tor.choose_spec χ D.chi))) fun j => by
        simpa [generatorValueRow, Finset.sum_apply] using congrFun he (eG g j)
    funext u
    simp [restrictFunToSubgroup, this, Finset.sum_apply, hχM u]

open Classical in
theorem card_weights_eq_index_mul_add (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (hG : SenOperatorClosedSurface.GalHypS p H0 F ρ) {t : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ t)
    (hMW : M ≤ W) (hMo : IsOpen (M : Set F)) (hMn : M.Normal) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) {m : ℕ}
    {φ : Fin m → W → ℂ_[p]} (hφ : ∀ i, ProPSurfaceGroupDuality.IsCoc χ (φ i)) {k : Fin m → ℤ}
    (hk : ∀ i, restrictFunToSubgroup hMW (φ i) ∈ HomsOfWeight₂ p ρ M (k i)) (li : LinearIndependent ℂ_[p] fun i => restrictFunToSubgroup hMW (φ i))
    (sp : ∀ φ', ProPSurfaceGroupDuality.IsCoc χ φ' → ∃ c : Fin m → ℂ_[p], restrictFunToSubgroup hMW φ' = ∑ i, c i • restrictFunToSubgroup hMW (φ i)) (w : ℤ) :
    (Finset.univ.filter fun i => k i = w).card =
      W.index * t w + if ζ = 1 then (if w = 0 then 1 else 0) + (if w = 1 then 1 else 0) else 0 := by
  obtain ⟨Th, hTh⟩ := SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p hG M hMo
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG M hMo
  obtain ⟨HK, hKo, hK0, hK, -⟩ := hG.2.2.2.2.2 M hMo
  let f : Fin m → ContinuousPadicComplexHoms p M := fun i => ⟨restrictFunToSubgroup hMW (φ i), (mem_isotypicFormsAsFunctions.1 (restriction_mem_E_of_isCoc hMW hχM (hφ i))).1⟩
  have lif : LinearIndependent ℂ_[p] f := LinearIndependent.of_comp (ContinuousPadicComplexHoms p M).subtype li
  have hf : ∀ i, Th (f i) = (k i : ℂ_[p]) • f i := fun i => by
    obtain ⟨H, h1, -, h3⟩ := hk i
    exact hTh (H ⊓ HK) (k i) _ (h1.inter hKo) (fun σ hσ => hK0 hσ.2) (fun σ hσ => hK σ hσ.2)
      ⟨h3.1, fun σ hσ => h3.2 σ hσ.1⟩
  have h1 := hU W M D.o hMo hMn hMW χ (fun u hu => hχM ⟨u, hu⟩) Th hTh w
  rw [character_eq_one_iff_point_eq_one D.chr D.tor χ D.chi] at h1
  have h2 := GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.link_eig_span Th f k hf lif (Iso p M W χ) (fun φ0 h0 => by
    obtain ⟨φ', h3, h4⟩ := exists_isCoc_restriction_eq D hMW hMo (fun v _ u hu => hMn.conj_mem u hu v) hχM ⟨φ0, h0, rfl⟩
    obtain ⟨c, hc⟩ := sp φ' h3
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact hc.symm.trans h4) w
  have li2 : LinearIndependent ℂ_[p] (fun i : {i // k i = w} => f i) := lif.comp _ Subtype.val_injective
  have h3 : Submodule.span ℂ_[p] (Set.range fun i : {i // k i = w} => f i) ≤
      Module.End.eigenspace Th (w : ℂ_[p]) ⊓ Iso p M W χ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [hf i, i.2]), (mem_isotypicFormsAsFunctions.1 (restriction_mem_E_of_isCoc hMW hχM (hφ i))).2⟩
  have h4 := Submodule.finrank_mono h3
  rw [finrank_span_eq_card li2] at h4
  rw [← Fintype.card_subtype, le_antisymm h4 h2]
  convert h1

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
