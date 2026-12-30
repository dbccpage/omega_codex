import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.MonomialDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem bidegreeSpan_mono (V : Subgroup F) {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') : BidegreeSpan p ρ V D ≤ BidegreeSpan p ρ V D' :=
  Submodule.span_mono (fun _ ⟨d, hd, hg⟩ => ⟨d, h hd, hg⟩)

theorem monomial_mem_bidegreeSpan (V : Subgroup F) {D : Set (ℕ × ℕ)} {d : ℕ × ℕ} (hd : d ∈ D) {g : V → ℂ_[p]}
    (hg : g ∈ Mon p ρ V d) : g ∈ BidegreeSpan p ρ V D :=
  Submodule.subset_span ⟨d, hd, hg⟩

theorem isHom_of_mem_weightHomsKillingCusps (V : Subgroup F) {k : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ WeightHomsKillingCusps p ρ V k) : isContinuousHomToCp p V φ := by
  obtain ⟨⟨H, -, -, hE⟩, -⟩ := h; exact hE.1

theorem weightZero_mul_mem_bidegreeSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomsKillingCusps p ρ V 0) {g : V → ℂ_[p]}
    (hg : g ∈ BidegreeSpan p ρ V D) : φ * g ∈ BidegreeSpan p ρ V {d | ∃ e ∈ D, d = (e.1 + 1, e.2)} := by
  have : BidegreeSpan p ρ V D ≤ (BidegreeSpan p ρ V {d | ∃ e ∈ D, d = (e.1 + 1, e.2)}).comap (LinearMap.mulLeft ℂ_[p] φ) := by
    refine Submodule.span_le.2 ?_
    rintro h ⟨e, he, l0, l1, h0, h1, hl0, hl1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    refine Submodule.subset_span ⟨(e.1 + 1, e.2), ⟨e, he, rfl⟩, φ :: l0, l1, by simp [h0], h1, ?_, hl1, ?_⟩
    · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ; exacts [hφ, hl0 ψ hψ]
    · simp [List.prod_cons, mul_assoc]
  exact this hg

theorem weightOne_mul_mem_bidegreeSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomsKillingCusps p ρ V 1) {g : V → ℂ_[p]}
    (hg : g ∈ BidegreeSpan p ρ V D) : φ * g ∈ BidegreeSpan p ρ V {d | ∃ e ∈ D, d = (e.1, e.2 + 1)} := by
  have : BidegreeSpan p ρ V D ≤ (BidegreeSpan p ρ V {d | ∃ e ∈ D, d = (e.1, e.2 + 1)}).comap (LinearMap.mulLeft ℂ_[p] φ) := by
    refine Submodule.span_le.2 ?_
    rintro h ⟨e, he, l0, l1, h0, h1, hl0, hl1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    refine Submodule.subset_span ⟨(e.1, e.2 + 1), ⟨e, he, rfl⟩, l0, φ :: l1, h0, by simp [h1], hl0, ?_, ?_⟩
    · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ; exacts [hφ, hl1 ψ hψ]
    · simp [List.prod_cons, mul_left_comm]
  exact this hg

theorem poly_step (V : Subgroup F) (E : Set (ℕ × ℕ)) {φ g : V → ℂ_[p]} (hφ : ∀ a b : V, φ (a * b) = φ a + φ b)
    (u : V) (h1 : φ * (fun v => g (v * u) - g v) ∈ BidegreeSpan p ρ V E) (h2 : g ∈ BidegreeSpan p ρ V E)
    (h3 : (fun v => g (v * u) - g v) ∈ BidegreeSpan p ρ V E) :
    (fun v => (φ * g) (v * u) - (φ * g) v) ∈ BidegreeSpan p ρ V E := by
  have e : (fun v => (φ * g) (v * u) - (φ * g) v) =
      φ * (fun v => g (v * u) - g v) + φ u • g + φ u • (fun v => g (v * u) - g v) := by
    funext v; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hφ]; ring
  rw [e]; exact add_mem (add_mem h1 (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)

theorem poly_mon_diff (V : Subgroup F) (l0 l1 : List (V → ℂ_[p])) (hl0 : ∀ φ ∈ l0, φ ∈ WeightHomsKillingCusps p ρ V 0)
    (hl1 : ∀ ψ ∈ l1, ψ ∈ WeightHomsKillingCusps p ρ V 1) (u : V) :
    (fun v => (l0.prod * l1.prod) (v * u) - (l0.prod * l1.prod) v) ∈
      BidegreeSpan p ρ V {d' | d' < (l0.length, l1.length)} := by
  induction l1 with
  | nil =>
    induction l0 with
    | nil =>
      have e : (fun v : V => (([] : List (V → ℂ_[p])).prod * ([] : List (V → ℂ_[p])).prod) (v * u) -
          (([] : List (V → ℂ_[p])).prod * ([] : List (V → ℂ_[p])).prod) v) = 0 := by funext v; simp
      rw [e]; exact zero_mem _
    | cons φ l0 ih =>
      have hφ := hl0 φ (by simp)
      have hl0' : ∀ ψ ∈ l0, ψ ∈ WeightHomsKillingCusps p ρ V 0 := fun ψ h => hl0 ψ (List.mem_cons_of_mem _ h)
      have ih' := ih hl0'
      have e : (φ :: l0).prod * ([] : List (V → ℂ_[p])).prod = φ * (l0.prod * ([] : List (V → ℂ_[p])).prod) := by
        simp [mul_assoc]
      rw [e, List.length_cons]
      refine poly_step p ρ V _ (isHom_of_mem_weightHomsKillingCusps p ρ V hφ).2 u ?_ ?_ ?_
      · exact bidegreeSpan_mono p ρ V (image_fst_succ_subset_lt _ _) (weightZero_mul_mem_bidegreeSpan p ρ V _ hφ ih')
      · exact monomial_mem_bidegreeSpan p ρ V (d := (l0.length, 0)) (by simp [Prod.lt_iff])
          ⟨l0, [], rfl, rfl, hl0', by simp, rfl⟩
      · exact bidegreeSpan_mono p ρ V (lt_subset_lt_fst_succ _ _) ih'
  | cons ψ l1 ih =>
    have hψ := hl1 ψ (by simp)
    have hl1' : ∀ φ ∈ l1, φ ∈ WeightHomsKillingCusps p ρ V 1 := fun φ h => hl1 φ (List.mem_cons_of_mem _ h)
    have ih' := ih hl1'
    have e : l0.prod * (ψ :: l1).prod = ψ * (l0.prod * l1.prod) := by simp [mul_left_comm]
    rw [e, List.length_cons]
    refine poly_step p ρ V _ (isHom_of_mem_weightHomsKillingCusps p ρ V hψ).2 u ?_ ?_ ?_
    · exact bidegreeSpan_mono p ρ V (image_snd_succ_subset_lt _ _) (weightOne_mul_mem_bidegreeSpan p ρ V _ hψ ih')
    · exact monomial_mem_bidegreeSpan p ρ V (d := (l0.length, l1.length)) (by simp [Prod.lt_iff])
        ⟨l0, l1, rfl, rfl, hl0, hl1', rfl⟩
    · exact bidegreeSpan_mono p ρ V (lt_subset_lt_snd_succ _ _) ih'

end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
