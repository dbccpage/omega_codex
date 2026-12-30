import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.RadonBound.AdditiveFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.RadonLatticeBounds

namespace AbsoluteGrothendieck.SecondMomentDistributions.RadonBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rad_norm_alg (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  exact PadicComplex.norm_extends' p x

theorem rad_sum_apply {X : Type} [TopologicalSpace X] {A : Type} (s : Finset A)
    (F : A → LocallyConstant X (ZMod p)) (y : X) : (∑ a ∈ s, F a) y = ∑ a ∈ s, F a y := by
  have := congrFun (map_sum (LocallyConstant.coeFnAddMonoidHom (X := X) (Y := ZMod p)) F s) y
  simpa using this

theorem radonProductBound_of_reduction_of_merge (hR : DistributionReductionModP p) (hM : MergeTwoCoordinatesModP p) : RadonProductBound p := by
  classical
  intro ι ι' _ _ ν R₀ R hRat hBdd hyp f0 S0 hf0
  by_contra hlt
  push Not at hlt
  have hR0 : 0 ≤ R := by
    have := hyp 0 0 0 0 ∅ (fun x => ⟨fun h => h.elim, fun _ => rfl⟩) (fun y => rfl)
    simpa using this
  have hν : ν ≠ 0 := by
    rintro rfl
    simp at hlt
    linarith
  obtain ⟨c, nub, hc, hnub, -, hint⟩ := hR _ ν R₀ hRat hBdd hν
  let ι0 : ℤ_[p] → ℂ_[p] := fun t => algebraMap ℚ_[p] ℂ_[p] (t : ℚ_[p])
  let F0 : LocallyConstant (Lat p ι × Lat p ι') ℤ_[p] := f0.map fun z => if z = 1 then 1 else 0
  have hF0 : F0.map ι0 = f0 := by
    ext y
    obtain ⟨h1, h2⟩ := hf0 y
    by_cases hy : y ∈ S0
    · simp [F0, ι0, h1 hy]
    · simp [F0, ι0, h2 hy]
  obtain ⟨z0, hz0, -⟩ := hint F0
  rw [hF0] at hz0
  have hb : ‖c‖ * ‖ν f0‖ ≤ 1 := by
    have := congrArg norm hz0
    rw [norm_mul, rad_norm_alg, rad_norm_alg] at this
    rw [this, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one z0
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have key : ∀ F : LocallyConstant (Lat p ι × Lat p ι') ℤ_[p], ‖ν (F.map ι0)‖ ≤ R →
      nub (F.map PadicInt.toZMod) = 0 := by
    intro F hF
    obtain ⟨z, hz, hz'⟩ := hint F
    rw [hz']
    have hzn : ‖z‖ < 1 := by
      have := congrArg norm hz
      rw [norm_mul, rad_norm_alg, rad_norm_alg] at this
      rw [PadicInt.norm_def, ← this]
      calc ‖c‖ * ‖ν (F.map ι0)‖ ≤ ‖c‖ * R := mul_le_mul_of_nonneg_left hF hcpos.le
        _ < ‖c‖ * ‖ν f0‖ := mul_lt_mul_of_pos_left hlt hcpos
        _ ≤ 1 := hb
    have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hzn
    rw [← PadicInt.ker_toZMod] at hm
    exact RingHom.mem_ker.mp hm
  refine hnub (rad_B p hM nub (fun l l' h => ?_))
  let G : ZMod p → LocallyConstant (ℤ_[p] × ℤ_[p]) ℤ_[p] :=
    fun c' => h.map fun t => if t = c' then 1 else 0
  have hterm : ∀ c', nub (((G c').comap (linearFormProdMap p l l')).map PadicInt.toZMod) = 0 := by
    intro c'
    apply key
    refine hyp l l' _ ((G c').map ι0) {x | h x = c'} (fun x => ?_) (fun y => rfl)
    by_cases hx : h x = c'
    · simp [G, ι0, hx]
    · simp [G, ι0, hx]
  have hsum : h.comap (linearFormProdMap p l l') =
      ∑ c' : ZMod p, c'.val • (((G c').comap (linearFormProdMap p l l')).map PadicInt.toZMod) := by
    ext y
    rw [rad_sum_apply]
    have e3 : ∀ c' : ZMod p, (c'.val • (((G c').comap (linearFormProdMap p l l')).map PadicInt.toZMod)) y =
        if h (linearFormProdMap p l l' y) = c' then c' else 0 := by
      intro c'
      change c'.val • (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (if h (linearFormProdMap p l l' y) = c' then 1 else 0) = _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c' _ => e3 c']
    simp
  rw [hsum, map_sum]
  exact Finset.sum_eq_zero fun c' _ => by rw [map_nsmul, hterm c', smul_zero]

end
end AbsoluteGrothendieck.SecondMomentDistributions.RadonBound
