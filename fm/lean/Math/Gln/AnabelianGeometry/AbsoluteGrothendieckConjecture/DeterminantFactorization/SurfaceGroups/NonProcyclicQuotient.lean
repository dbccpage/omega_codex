import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.Retract
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gr_unit_of_toZMod {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  by_contra hz
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).2 hz
  rw [← PadicInt.ker_toZMod] at hm
  exact h (RingHom.mem_ker.1 hm)

theorem gr_Gii : AbsoluteGrothendieck.DeterminantFactorization.SurjectsOntoZModPSqSquared p := by
  intro F _ _ _ _ _ _ hSG N hN hnc
  obtain ⟨D, _, _, _, _, _, _, G, A, B, i, r, hP, hS, hi, hr, hri⟩ := exists_retract_closed_surfaceGroup p F hSG
  have hN'c : IsClosed ((N.map i : Subgroup D) : Set D) := by
    rw [Subgroup.coe_map]
    exact (hN.isCompact.image hi).isClosed
  have hN'nc : ¬ ∃ c : D, N.map i ≤ Cyc c := by
    rintro ⟨c, hc⟩
    apply hnc
    refine ⟨r c, fun n hn => ?_⟩
    have := grp_map_mem r hr (hc (Subgroup.mem_map_of_mem i hn))
    rwa [hri] at this
  obtain ⟨U, M, M', x, w, hUo, hNU, hM, hM', hx, hw, hdet⟩ := exists_independent_homs_of_subgroup_not_procyclic p hP hS _ hN'c hN'nc
  obtain ⟨x0, hx0, rfl⟩ := Subgroup.mem_map.1 hx
  obtain ⟨w0, hw0, rfl⟩ := Subgroup.mem_map.1 hw
  set V := U.comap i with hV
  have hNV : N ≤ V := fun n hn => hNU (Subgroup.mem_map_of_mem i hn)
  let L : F → ℤ_[p] := fun v => M (i v)
  let L' : F → ℤ_[p] := fun v => M' (i v)
  have hL : IsHom p V L := gr_hom_comap p i hi hM
  have hL' : IsHom p V L' := gr_hom_comap p i hi hM'
  let z2 : ℤ_[p] →+* ZMod (p ^ 2) := PadicInt.toZModPow 2
  let t : N →* Multiplicative (ZMod (p ^ 2) × ZMod (p ^ 2)) :=
    { toFun := fun n => Multiplicative.ofAdd (z2 (L n), z2 (L' n))
      map_one' := by
        simp only [OneMemClass.coe_one, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hL, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hL',
          map_zero]
        rfl
      map_mul' := fun n n' => by
        simp only [Subgroup.coe_mul, hL.2 _ (hNV n.2) _ (hNV n'.2), hL'.2 _ (hNV n.2) _ (hNV n'.2),
          map_add, ← ofAdd_add]
        rfl }
  have hcL : Continuous fun n : N => L n := hL.1.comp_continuous continuous_subtype_val
    (fun n => hNV n.2)
  have hcL' : Continuous fun n : N => L' n := hL'.1.comp_continuous continuous_subtype_val
    (fun n => hNV n.2)
  have hlc : IsLocallyConstant t := by
    have h1 : IsLocallyConstant fun n : N => z2 (L n) :=
      (AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p 2).comp_continuous hcL
    have h2 : IsLocallyConstant fun n : N => z2 (L' n) :=
      (AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p 2).comp_continuous hcL'
    exact IsLocallyConstant.comp₂ h1 h2 fun u v => Multiplicative.ofAdd (u, v)
  refine ⟨t, hlc, ?_⟩
  intro q
  obtain ⟨hu, -⟩ : IsUnit (L x0 * L' w0 - L w0 * L' x0) ∧ True := ⟨gr_unit_of_toZMod p hdet, trivial⟩
  set Δ := L x0 * L' w0 - L w0 * L' x0 with hΔ
  let A1 : ℤ_[p] := ((Multiplicative.toAdd q).1.val : ℤ_[p])
  let A2 : ℤ_[p] := ((Multiplicative.toAdd q).2.val : ℤ_[p])
  let a : ℤ_[p] := (hu.unit⁻¹ : ℤ_[p]ˣ) * (A1 * L' w0 - A2 * L w0)
  let b : ℤ_[p] := (hu.unit⁻¹ : ℤ_[p]ˣ) * (A2 * L x0 - A1 * L' x0)
  have hinv : ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Δ = 1 := hu.val_inv_mul
  have ea : a * L x0 + b * L w0 = A1 := by
    have : a * L x0 + b * L w0 = ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Δ * A1 := by
      simp only [a, b, hΔ]
      ring
    rw [this, hinv, one_mul]
  have eb : a * L' x0 + b * L' w0 = A2 := by
    have : a * L' x0 + b * L' w0 = ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Δ * A2 := by
      simp only [a, b, hΔ]
      ring
    rw [this, hinv, one_mul]
  set α : ℕ := (z2 a).val
  set β : ℕ := (z2 b).val
  have hn : x0 ^ α * w0 ^ β ∈ N := N.mul_mem (N.pow_mem hx0 _) (N.pow_mem hw0 _)
  refine ⟨⟨_, hn⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  show (z2 (L (x0 ^ α * w0 ^ β)), z2 (L' (x0 ^ α * w0 ^ β))) = Multiplicative.toAdd q
  have hxV := hNV hx0
  have hwV := hNV hw0
  rw [hL.2 _ (V.pow_mem hxV _) _ (V.pow_mem hwV _), hL'.2 _ (V.pow_mem hxV _) _ (V.pow_mem hwV _),
    AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hL hxV, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hL hwV,
    AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hL' hxV, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hL' hwV]
  have hα : z2 (α : ℤ_[p]) = z2 a := by rw [map_natCast, ZMod.natCast_zmod_val]
  have hβ : z2 (β : ℤ_[p]) = z2 b := by rw [map_natCast, ZMod.natCast_zmod_val]
  have hA1 : z2 A1 = (Multiplicative.toAdd q).1 := by
    simp only [A1]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hA2 : z2 A2 = (Multiplicative.toAdd q).2 := by
    simp only [A2]
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine Prod.ext ?_ ?_
  · show z2 (↑α * L x0 + ↑β * L w0) = (Multiplicative.toAdd q).1
    rw [map_add, map_mul, map_mul, hα, hβ, ← map_mul, ← map_mul, ← map_add, ea, hA1]
  · show z2 (↑α * L' x0 + ↑β * L' w0) = (Multiplicative.toAdd q).2
    rw [map_add, map_mul, map_mul, hα, hβ, ← map_mul, ← map_mul, ← map_add, eb, hA2]

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
