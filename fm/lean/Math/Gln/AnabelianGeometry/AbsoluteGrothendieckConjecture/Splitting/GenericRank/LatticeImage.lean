import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.RankBound

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly Module
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem continuous_padicInt_pi_linearMap {h : ℕ} (T : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) : Continuous T := by
  have e : ⇑T = fun x => ∑ j, x j • T (fun k => if j = k then 1 else 0) :=
    funext fun x => LinearMap.pi_apply_eq_sum_univ T x
  rw [e]
  fun_prop

theorem exists_lattice_coordinates_on_open_subgroup [CompactSpace F] {V W : Subgroup F} (hW : IsOpen (W : Set F)) (hWV : W ≤ V) {h : ℕ}
    {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i) (ho : ∀ a, ∃ v ∈ V, ab v = a) :
    ∃ (ab' : F → Fin h → ℤ_[p]) (ψ : W →* (padicIntMvPowerSeries p h)ˣ) (T : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])),
      Chr p W ab' ψ ∧ Function.Injective T ∧ ∀ v ∈ W, ab v = T (ab' v) := by
  classical
  have hm : ∀ x ∈ V, ∀ y ∈ V, ab (x * y) = ab x + ab y := fun x hx y hy => funext fun i => (hab i).2 x hx y hy
  have hpw : ∀ x ∈ V, ∀ n : ℕ, ab (x ^ n) = (n : ℤ_[p]) • ab x := fun x hx n => funext fun i => by
    simpa using SplittingTower₂.tw_lhom_pow (hab i) hx n
  have hidx : W.index ≠ 0 := by
    have : Finite (F ⧸ W) := Subgroup.quotient_finite_of_isOpen _ hW
    exact Subgroup.index_ne_zero_of_finite
  set n := W.index.factorial with hn
  have hn0 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hnS : ∀ x : Fin h → ℤ_[p], ∃ v ∈ W, ab v = (n : ℤ_[p]) • x := fun x => by
    obtain ⟨v, hv, rfl⟩ := ho x
    exact ⟨v ^ n, Subgroup.pow_mem_of_index_ne_zero_of_dvd hidx v fun m h0 h1 => Nat.dvd_factorial h0 h1,
      hpw v hv n⟩
  let S : Submodule ℤ_[p] (Fin h → ℤ_[p]) :=
    { carrier := {x | ∃ v ∈ W, ab v = x}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, W.mul_mem hx hy, hm x (hWV hx) y (hWV hy)⟩
      zero_mem' := ⟨1, W.one_mem, funext fun i => SplittingTower₂.tw_hom_one (hab i)⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        have h1 := PadicInt.appr_spec (n : ℤ_[p]).valuation c
        rw [Ideal.mem_span_singleton] at h1
        have h2 : (n : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (n : ℤ_[p]).valuation := by
          conv_lhs => rw [PadicInt.unitCoeff_spec hn0]
          exact Units.mul_left_dvd.2 dvd_rfl
        obtain ⟨d, hd⟩ := h2.trans h1
        obtain ⟨y, hy, ey⟩ := hnS (d • ab x)
        refine ⟨x ^ (c.appr (n : ℤ_[p]).valuation) * y, W.mul_mem (W.pow_mem hx _) hy, ?_⟩
        rw [hm _ (hWV (W.pow_mem hx _)) y (hWV hy), hpw x (hWV hx), ey, smul_smul, ← hd, ← add_smul]
        congr 1; ring }
  have hrk : finrank ℤ_[p] S = h := by
    refine le_antisymm ((Submodule.finrank_le S).trans (by simp)) ?_
    let f : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] S := LinearMap.codRestrict S ((n : ℤ_[p]) • LinearMap.id) hnS
    have hf : Function.Injective f := fun x y e => by
      have := congrArg Subtype.val e
      exact smul_right_injective _ hn0 this
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let e : S ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := (Module.finBasisOfFinrankEq ℤ_[p] S hrk).equivFun
  let T : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := S.subtype ∘ₗ e.symm.toLinearMap
  have hT : Function.Injective T := S.subtype_injective.comp e.symm.injective
  let ab' : F → Fin h → ℤ_[p] := fun v => if hv : v ∈ W then e ⟨ab v, v, hv, rfl⟩ else 0
  have hrel : ∀ v ∈ W, ab v = T (ab' v) := fun v hv => by simp [T, ab', hv]
  have hm' : ∀ x ∈ W, ∀ y ∈ W, ab' (x * y) = ab' x + ab' y := fun x hx y hy => hT (by
    rw [map_add, ← hrel _ (W.mul_mem hx hy), ← hrel x hx, ← hrel y hy, hm x (hWV hx) y (hWV hy)])
  have hc : ContinuousOn ab' W := by
    rw [((continuous_padicInt_pi_linearMap T).isClosedEmbedding hT).isInducing.continuousOn_iff]
    exact ((continuousOn_pi.2 fun i => (hab i).1).mono hWV).congr fun v hv => (hrel v hv).symm
  obtain ⟨ψ, hψ⟩ := SplittingTower₂.tw_psi ab' hm'
  refine ⟨ab', ψ, T, ⟨fun i => ⟨continuousOn_pi.1 hc i, fun x hx y hy => congrFun (hm' x hx y hy) i⟩,
    fun a => ?_, hψ⟩, hT, hrel⟩
  obtain ⟨v, hv, ev⟩ := (e.symm a).2
  exact ⟨v, hv, hT (by rw [← hrel v hv, ev]; rfl)⟩

theorem exists_level_le_of_ker_le_open [CompactSpace F] {W M : Subgroup F} (hW : IsOpen (W : Set F)) (hM : IsOpen (M : Set F)) {h : ℕ}
    {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p W fun y => ab y i) (hk : ∀ v ∈ W, ab v = 0 → v ∈ M) :
    ∃ k, divisibleClassSubgroup hab k ≤ M := by
  by_contra hcon
  push Not at hcon
  have hcl : ∀ i, IsClosed (divisibleClassSubgroup hab i : Set F) := fun i => Subgroup.isClosed_of_isOpen _ (isOpen_divisibleClassSubgroup hW hab i)
  have hne : ∀ i, ((divisibleClassSubgroup hab i : Set F) \ M).Nonempty := fun i => by
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 (hcon i)
    exact ⟨x, hx, hxU⟩
  have hmono : ∀ i j, i ≤ j → (divisibleClassSubgroup hab j : Set F) ⊆ divisibleClassSubgroup hab i := fun i j hij v hv =>
    ⟨hv.1, fun l => (pow_dvd_pow _ hij).trans (hv.2 l)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => (divisibleClassSubgroup hab i : Set F) \ M)
    (fun i j => ⟨max i j, Set.sdiff_subset_sdiff_left (hmono _ _ (le_max_left i j)),
      Set.sdiff_subset_sdiff_left (hmono _ _ (le_max_right i j))⟩) hne
    (fun i => ((hcl i).sdiff hM).isCompact) (fun i => (hcl i).sdiff hM)
  rw [Set.mem_iInter] at hx
  exact (hx 0).2 (hk x (hx 0).1.1 (funext fun l => SplittingTower₂.tw_zero_of_dvd fun k => (hx k).1.2 l))

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
