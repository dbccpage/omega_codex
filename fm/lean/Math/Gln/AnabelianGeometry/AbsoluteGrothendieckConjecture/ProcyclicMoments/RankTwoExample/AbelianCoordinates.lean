import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.Linearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeOrbitBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem hom_ofAdd_sum (V : Subgroup (MultiplicativePadicPlane p)) {lam : MultiplicativePadicPlane p → ℤ_[p]}
    (hlam : ∀ x ∈ V, ∀ y ∈ V, lam (x * y) = lam x + lam y) {n : ℕ}
    (u : Fin n → AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) (hu : ∀ i, Multiplicative.ofAdd (u i) ∈ V) :
    ∀ s : Finset (Fin n), Multiplicative.ofAdd (∑ i ∈ s, u i) ∈ V ∧
      lam (Multiplicative.ofAdd (∑ i ∈ s, u i)) = ∑ i ∈ s, lam (Multiplicative.ofAdd (u i)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using V.one_mem, ?_⟩
    have := hlam 1 V.one_mem 1 V.one_mem
    simp only [Finset.sum_empty, ofAdd_zero]
    simp only [mul_one] at this
    linear_combination -this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ofAdd_add, Finset.sum_insert ha]
    exact ⟨V.mul_mem (hu a) ih.1, by rw [hlam _ (hu a) _ ih.1, ih.2]⟩

theorem abelian_coordinates_of_isOpen (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) : AbsoluteGrothendieck.SecondMomentDistributions.HasAbelianisationCoordinates p V := by
  classical
  set M := plM V hV
  have hmem : ∀ x : MultiplicativePadicPlane p, x ∈ V → Multiplicative.toAdd x ∈ M := fun x hx => by
    rw [mem_plM]; simpa using hx
  obtain ⟨n, bV⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[p] (Fin 2)) M
  let π : Fin n → MultiplicativePadicPlane p → ℤ_[p] := fun i x =>
    if h : Multiplicative.toAdd x ∈ M then bV.repr ⟨_, h⟩ i else 0
  have hπv : ∀ i (v : M), π i (Multiplicative.ofAdd (v : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))) = bV.repr v i := by
    intro i v
    simp only [π, toAdd_ofAdd, dif_pos v.2]
  have hπx : ∀ i x (hx : x ∈ V), π i x = bV.repr ⟨_, hmem x hx⟩ i := by
    intro i x hx
    simp only [π, dif_pos (hmem x hx)]
  have hadd : ∀ i, ∀ x ∈ V, ∀ y ∈ V, π i (x * y) = π i x + π i y := by
    intro i x hx y hy
    rw [hπx i _ (V.mul_mem hx hy), hπx i x hx, hπx i y hy, ← Finsupp.add_apply, ← map_add]
    rfl
  obtain ⟨N, hN⟩ := exists_ball_subset_of_isOpen V hV
  have hcont : ∀ i, ContinuousOn (π i) V := by
    intro i x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    have hO : ∀ᶠ y in nhds x, ∀ j, ‖(Multiplicative.toAdd (x⁻¹ * y : MultiplicativePadicPlane p) : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) j‖ ≤
        AbsoluteGrothendieck.SecondMomentDistributions.InvPrimePow₂ p (N + m) := by
      have hc : Continuous fun y : MultiplicativePadicPlane p => Multiplicative.toAdd (x⁻¹ * y) :=
        continuous_toAdd.comp (continuous_const.mul continuous_id)
      have h0 : Multiplicative.toAdd (x⁻¹ * x) = 0 := by simp
      have hcell : AbsoluteGrothendieck.SecondMomentDistributions.cell p (N + m) (0 : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) ∈ nhds (Multiplicative.toAdd (x⁻¹ * x)) := by
        rw [h0]
        exact (AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_cell_clopen p (N + m) 0).isOpen.mem_nhds (fun j => by
          rw [sub_self, norm_zero]; exact (Pn_pos_rankTwo _).le)
      filter_upwards [hc.continuousAt.preimage_mem_nhds hcell] with y hy j
      have := hy j
      rwa [Pi.zero_apply, sub_zero] at this
    filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with y hy hyV
    have huV : x⁻¹ * y ∈ V := V.mul_mem (V.inv_mem hx) hyV
    choose w hw using fun j => exists_eq_pow_mul_of_norm_le₂ (hy j)
    set w' : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2) := fun j => (p : ℤ_[p]) ^ N * w j
    have hw'V : Multiplicative.ofAdd w' ∈ V := hN _ fun j => by
      rw [toAdd_ofAdd]
      exact norm_pmul N (w j)
    have hu : x⁻¹ * y = Multiplicative.ofAdd (((p : ℤ_[p]) ^ m) • w') := by
      apply Multiplicative.toAdd.injective
      funext j
      rw [toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, hw j]
      simp only [w']
      ring
    have hyx : y = x * (x⁻¹ * y) := by group
    rw [dist_eq_norm, hyx, hadd i x hx _ huV, add_sub_cancel_left, hu]
    have hsm : π i (Multiplicative.ofAdd (((p : ℤ_[p]) ^ m) • w')) =
        (p : ℤ_[p]) ^ m * π i (Multiplicative.ofAdd w') := by
      have h1 := hπv i (((p : ℤ_[p]) ^ m) • (⟨w', (mem_plM).2 hw'V⟩ : M))
      have h2 := hπv i (⟨w', (mem_plM).2 hw'V⟩ : M)
      simp only [Submodule.coe_smul] at h1 h2
      rw [h1, h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hsm]
    exact lt_of_le_of_lt (norm_pmul m _) hm
  have hπ : ∀ i, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p V (π i) := fun i => ⟨hcont i, hadd i⟩
  refine ⟨⟨n, π, hπ, fun a => ?_, fun lam hlam => ?_⟩, fun n' t _ x hx => ?_⟩
  · refine ⟨Multiplicative.ofAdd ((∑ i, a i • bV i : M) : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)),
      (mem_plM).1 (Submodule.coe_mem _), fun i => ?_⟩
    rw [hπv, Module.Basis.repr_sum_self]
  · refine ⟨fun i => lam (Multiplicative.ofAdd (bV i : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))), fun x hx => ?_⟩
    set vx : M := ⟨_, hmem x hx⟩
    have hsum := bV.sum_repr vx
    have hxe : x = Multiplicative.ofAdd (∑ i, (bV.repr vx i • (bV i : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)))) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      have := congrArg Subtype.val hsum
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      rw [this]
    have hbV : ∀ i, Multiplicative.ofAdd (bV.repr vx i • (bV i : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))) ∈ V :=
      fun i => (mem_plM).1 (M.smul_mem _ (bV i).2)
    rw [hxe, (hom_ofAdd_sum V hlam.2 _ hbV Finset.univ).2, ← hxe]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : Multiplicative.ofAdd (bV i : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) ∈ V := (mem_plM).1 (bV i).2
    have := plane_isHom_map_smul V hV hlam hbi (bV.repr vx i)
    rw [toAdd_ofAdd] at this
    rw [this, hπx i x hx, mul_comm]
  ·
    have hxV : (x : MultiplicativePadicPlane p) ∈ V := x.2
    choose d hd using fun i => exists_eq_pow_mul_of_norm_le₂ (p := p) (m := n') ((hx.2 (π i) (hπ i)))
    set vx : M := ⟨_, hmem x hxV⟩
    set w : M := ∑ i, d i • bV i
    have hvx : vx = ((p : ℤ_[p]) ^ n') • w := by
      rw [← bV.sum_repr vx]
      simp only [w, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hπx i x hxV, hd i]
    have hwV : Multiplicative.ofAdd (w : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) ∈ V := (mem_plM).1 w.2
    have hx' : x = (⟨_, hwV⟩ : V) ^ (p ^ n') := by
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      rw [Subgroup.coe_pow, toAdd_pow, toAdd_ofAdd]
      have := congrArg Subtype.val hvx
      rw [Submodule.coe_smul] at this
      rw [show Multiplicative.toAdd (x : MultiplicativePadicPlane p) = (vx : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) from rfl, this,
        ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    rw [hx', map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
