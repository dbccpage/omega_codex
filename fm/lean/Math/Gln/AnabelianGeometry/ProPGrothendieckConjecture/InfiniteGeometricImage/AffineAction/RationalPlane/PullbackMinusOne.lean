import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.ExactWeightStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.FiniteOrderCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.RootDifferences

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F Polynomial Module Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime]
abbrev orE {V : Type} (κ : V → V) : End ℂ_[p] (V → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] κ - 1
theorem pullbackSubOne_pow_comp {V V' : Type} (j : V' → V) {κ : V → V} {κ' : V' → V'} (cm : ∀ y, j (κ' y) = κ (j y)) (n : ℕ) :
    ∀ f : V → ℂ_[p], ((orE κ ^ n) f) ∘ j = (orE κ' ^ n) (f ∘ j) := by
  induction n with
  | zero => exact fun f => rfl
  | succ n ih =>
    intro f
    rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]
    congr 1
    funext y
    simp [LinearMap.funLeft_apply, cm]
section
variable {V : Type} [Group V] [TopologicalSpace V] {θ : V →* ℂ_[p]} {κ : V → V}
theorem comp_mem_cocycles (cκ : Continuous κ) (mκ : ∀ u v, κ (u * v) = κ u * κ v) (kθ : ∀ u, θ (κ u) = θ u) : ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ κ ∈ ContinuousTwistedCocycles θ := fun c m => by
  obtain ⟨a, b⟩ := mem_Zc_iff_continuous_cocycle.1 m
  exact mem_Zc_iff_continuous_cocycle.2 ⟨a.comp cκ, fun u v => by simp only [Function.comp_apply, mκ, b, kθ]⟩
theorem pullbackSubOne_pow_cocycle_eq_zero_of_roots_one {I : Type} [Fintype I] {x : I → V} (inj : ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ x = 0 → c = 0) (hZ : ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ κ ∈ ContinuousTwistedCocycles θ) (kθ : ∀ u, θ (κ u) = θ u)
    {r : ℕ} {z : Fin r → ℂ_[p]} (H : ∀ A, IsActionOnCohomology θ κ A → ∀ a : ℂ_[p], LinearMap.det (a • 1 - A) = ∏ i, (a - z i)) (z1 : ∀ i, z i = 1) :
    ∀ c ∈ ContinuousTwistedCocycles θ, (orE κ ^ (Fintype.card I + 1)) c = 0 := by
  obtain ⟨f1, f2⟩ := finite_cocycles_and_finrank_le_card inj
  have f3 : Module.Finite ℂ_[p] (IR.TwistedFirstCohomology θ) := inferInstance
  obtain ⟨A, on⟩ := exists_induced_cohomology_operator hZ kθ
  obtain ⟨S, hS, ev, an⟩ := exists_eigenvalues_aeval_mem_Bc on
  have S1 : ∀ μ ∈ S, μ = 1 := fun μ m => by
    obtain ⟨i, e⟩ := (hasEigenvalue_iff_of_det_eq_prod (H A on) μ).1 ((isCohomologyEigenvalue_iff_hasEigenvalue on).1 (ev μ m))
    rw [e, z1]
  obtain ⟨d, rfl⟩ : ∃ d, S = Multiset.replicate d 1 := ⟨_, Multiset.eq_replicate.2 ⟨rfl, S1⟩⟩
  rw [Multiset.card_replicate] at hS
  intro c hc
  have a1 := an c hc
  rw [Multiset.map_replicate, Multiset.prod_replicate, map_pow, map_sub, aeval_X, map_one, map_one] at a1
  have k1 : (orE κ ^ (d + 1)) c = 0 := by
    rw [pow_succ', End.mul_apply]
    show ((orE κ ^ d) c) ∘ κ - (orE κ ^ d) c = 0
    rw [comp_eq_of_mem_Bc kθ a1, sub_self]
  have le : d + 1 ≤ Fintype.card I + 1 := by omega
  rw [← Nat.sub_add_cancel le, pow_add, End.mul_apply, k1, map_zero]
end
theorem or_up {Q : Type} [Group Q] [TopologicalSpace Q] {W U : Subgroup Q} (le : W ≤ U) {χ : U →* ℂ_[p]} {κ : U → U} {κ' : W → W}
    (cm : ∀ y, Subgroup.inclusion le (κ' y) = κ (Subgroup.inclusion le y)) (cκ : Continuous κ) (mκ : ∀ u v, κ (u * v) = κ u * κ v)
    (kχ : ∀ u, χ (κ u) = χ u) (kW : ∀ u : U, (κ u * u⁻¹).1 ∈ W) {N : ℕ}
    (h : ∀ b ∈ ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion le)), (orE κ' ^ N) b = 0) : ∀ c ∈ ContinuousTwistedCocycles χ, (orE κ ^ (N + 1)) c = 0 := by
  intro c hc
  obtain ⟨c0, c1⟩ := mem_Zc_iff_continuous_cocycle.1 hc
  have hr : c ∘ Subgroup.inclusion le ∈ ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion le)) :=
    mem_Zc_iff_continuous_cocycle.2 ⟨c0.comp (continuous_id.subtype_val.subtype_mk _), fun u v => by simp only [Function.comp_apply, map_mul, c1, MonoidHom.comp_apply]⟩
  obtain ⟨-, co⟩ := mem_Zc_iff_continuous_cocycle.1 (t1_in (T := LinearMap.funLeft ℂ_[p] ℂ_[p] κ) (ContinuousTwistedCocycles χ) (comp_mem_cocycles cκ mκ kχ) N c hc)
  have z : ∀ w : W, (orE κ ^ N) c (Subgroup.inclusion le w) = 0 := fun w => congrFun ((pullbackSubOne_pow_comp _ cm N c).trans (h _ hr)) w
  rw [pow_succ', End.mul_apply]
  funext y
  show (orE κ ^ N) c (κ y) - (orE κ ^ N) c y = 0
  have χw : χ (κ y * y⁻¹) = 1 := by rw [map_mul, kχ, ← map_mul, mul_inv_cancel, map_one]
  have e : (orE κ ^ N) c (κ y) = (orE κ ^ N) c y := by
    calc (orE κ ^ N) c (κ y) = (orE κ ^ N) c ((κ y * y⁻¹) * y) := by rw [inv_mul_cancel_right]
      _ = (orE κ ^ N) c (κ y * y⁻¹) + χ (κ y * y⁻¹) * (orE κ ^ N) c y := co _ _
      _ = (orE κ ^ N) c y := by rw [χw, one_mul, show κ y * y⁻¹ = Subgroup.inclusion le ⟨_, kW y⟩ from rfl, z, zero_add]
  rw [e, sub_self]
theorem or_ext {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {W : Subgroup Q} (o : IsOpen (W : Set Q)) {b : W → ℂ_[p]} (cb : Continuous b)
    (ab : ∀ u v, b (u * v) = b u + b v) [∀ y, Decidable (y ∈ W)] : IsZeroExtendedHom W fun y => if h : y ∈ W then b ⟨y, h⟩ else 0 := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y h => dif_neg h, fun x hx y hy => ?_⟩
  · by_cases h : y ∈ W
    · refine (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, h⟩)).1 ?_
      refine cb.continuousAt.congr (Eventually.of_forall fun z => ?_)
      show b z = if h : (z : Q) ∈ W then b ⟨z, h⟩ else 0
      rw [dif_pos z.2]
    · refine (continuousAt_const (y := (0 : ℂ_[p]))).congr (Filter.eventually_of_mem ((W.isClosed_of_isOpen o).isOpen_compl.mem_nhds h) fun z hz => ?_)
      show (0 : ℂ_[p]) = if h : z ∈ W then b ⟨z, h⟩ else 0
      rw [dif_neg (show z ∉ W from hz)]
  · simp only [dif_pos hx, dif_pos hy, dif_pos (W.mul_mem hx hy)]
    exact ab ⟨x, hx⟩ ⟨y, hy⟩
theorem or_l1 {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {W : Subgroup Y.Q} (o : IsOpen (W : Set Y.Q)) {v : MulAut Y.Q} {κ' : W → W} (hk : ∀ y, (κ' y : Y.Q) = v y) {m : ℕ}
    (h : EqOnHomology W ((pb v - 1) ^ m) 0) : ∀ b ∈ ContinuousTwistedCocycles (1 : W →* ℂ_[p]), (orE κ' ^ m) b = 0 := by
  classical
  intro b hb
  obtain ⟨cb, ab⟩ := mem_Zc_iff_continuous_cocycle.1 hb
  have hl := or_ext o cb (by simpa using ab)
  have e : (fun y => if h : y ∈ W then b ⟨y, h⟩ else 0) ∘ Subtype.val = b := funext fun y => dif_pos y.2
  rw [← e, ← pullbackSubOne_pow_comp Subtype.val hk m]
  have := h _ hl
  exact congrArg (· ∘ Subtype.val) this
theorem or_hi {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : MulAut Y.Q} (a : HasMultiplier₂ k 1) : HasMultiplier₂ k⁻¹ 1 := ⟨continuous_inv_mulAut_of_t2 a.1, fun l m c d => by
  have := a.2 (l.comp (k⁻¹).toMonoidHom) (m.comp (k⁻¹).toMonoidHom) (c.comp (continuous_inv_mulAut_of_t2 a.1)) (d.comp (continuous_inv_mulAut_of_t2 a.1))
  simpa [om] using this.symm⟩
end ProPGrothendieck.SO.A
