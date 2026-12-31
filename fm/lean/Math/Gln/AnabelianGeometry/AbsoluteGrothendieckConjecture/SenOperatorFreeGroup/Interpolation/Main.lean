import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.CharacterOrthogonality

namespace AbsoluteGrothendieck.SenOperatorFreeProP.BB
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def torsionCharInv {V : Subgroup F} {n : ℕ} (χ : PPowerTorsionChars p V n) : PPowerTorsionChars p V n :=
  ⟨χ.1⁻¹, by have h := χ.2.1.comp (fun u : ℂ_[p]ˣ => u⁻¹); exact h, fun v => by
    rw [MonoidHom.inv_apply, inv_pow, χ.2.2 v, inv_one]⟩

theorem invC_invC {V : Subgroup F} {n : ℕ} (χ : PPowerTorsionChars p V n) :
    torsionCharInv p (torsionCharInv p χ) = χ :=
  Subtype.ext (inv_inv χ.1)

def torsionCharInvEquiv (V : Subgroup F) (n : ℕ) : PPowerTorsionChars p V n ≃ PPowerTorsionChars p V n :=
  Function.Involutive.toPerm (torsionCharInv p) (invC_invC p)

theorem charExtendZero_eq_torsionCharInv_inv [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F)) {n : ℕ}
    (χ : PPowerTorsionChars p V n) (x : F) :
    charExtendZero p hV χ.1 χ.2.1 x = charExtendZero p hV (torsionCharInv p χ).1 (torsionCharInv p χ).2.1 x⁻¹ := by
  by_cases hx : x ∈ V
  · have h1 := charExtendZero_apply p hV χ.1 χ.2.1 ⟨x, hx⟩
    have h2 := charExtendZero_apply p hV (torsionCharInv p χ).1 (torsionCharInv p χ).2.1 (⟨x, hx⟩⁻¹)
    have e1 : (((⟨x, hx⟩ : V)) : F) = x := rfl
    have e2 : (((⟨x, hx⟩⁻¹ : V)) : F) = x⁻¹ := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    show ((χ.1 ⟨x, hx⟩ : ℂ_[p]ˣ) : ℂ_[p]) = (((χ.1⁻¹) (⟨x, hx⟩⁻¹) : ℂ_[p]ˣ) : ℂ_[p])
    rw [MonoidHom.inv_apply, map_inv, inv_inv]
  · rw [charExtendZero_of_not_mem p hV _ _ x hx, charExtendZero_of_not_mem p hV _ _ x⁻¹ (fun h => hx (by simpa using V.inv_mem h))]
end

theorem of_interp (hI : Interp_Cut p) : B_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ hG j Q hj hQ V hV
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV
  have hF : IsFreeProPBasis p V h a := ha
  obtain ⟨C, hC⟩ := hI H0 F ρ hG j Q hj hQ V h a hV hF
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨h + ⌈max C 0⌉₊, fun n d0 hd0 f hf => ?_⟩
  obtain ⟨P, hPT, hPG, hPv⟩ := hC n
  have := finite_PPowerTorsionChars p hF n
  have := Fintype.ofFinite (PPowerTorsionChars p V n)
  set A : Fin h → ℕ := fun k => (Multiplicative.toAdd (basisExponentHom p hF n (⟨d0, hd0⟩⁻¹)) k).val with hA
  have hsum2 : ∀ G : (Fin h → ℂ_[p]) → ℂ_[p], ∑ χ : PPowerTorsionChars p V n,
      G (fun k => ((torsionCharInv p χ).1 (a k) : ℂ_[p])) =
      ∑ ζ ∈ Fintype.piFinset (fun _ : Fin h => nthRootsFinset (p ^ n) (1 : ℂ_[p])), G ζ :=
    fun G => ((torsionCharInvEquiv p V n).sum_comp (fun ψ => G (fun k => (ψ.1 (a k) : ℂ_[p])))).trans
      (sum_torsionChars_eq_sum_piFinset_nthRoots p hF n G)
  have hval : (V.index : ℂ_[p]) * Q f = ((p : ℂ_[p]) ^ (n * h))⁻¹ *
      ∑ ζ ∈ Fintype.piFinset (fun _ : Fin h => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
        evalCpPowerSeries p (fun k => ζ k - 1) P * ∏ k, (ζ k ^ A k)⁻¹ := by
    rw [coset_indicator_eq_sum_charExtendZero p hV hF n d0 hd0 f hf, map_smul, map_sum, smul_eq_mul, mul_left_comm,
      ← hsum2 (fun ζ => evalCpPowerSeries p (fun k => ζ k - 1) P * ∏ k, (ζ k ^ A k)⁻¹)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    beta_reduce
    set ψ := torsionCharInv p χ with hψ
    obtain ⟨hc1, hc2⟩ := isChr_charExtendZero_and_pow_eq_one p hV n ψ
    have hv := hPv _ _ hc1 hc2 (charExtendZero_eq_torsionCharInv_inv p hV χ)
    have hg : (fun k => charExtendZero p hV ψ.1 ψ.2.1 ((a k : V) : F) - 1) =
        fun k => ((ψ.1 (a k) : ℂ_[p]ˣ) : ℂ_[p]) - 1 := by
      funext k
      rw [charExtendZero_apply]
    rw [hg] at hv
    have hd : (((χ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
        (((ψ.1 (⟨d0, hd0⟩⁻¹) : ℂ_[p]ˣ) : ℂ_[p]))⁻¹ := by
      rw [hψ]
      show (((χ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = ((((χ.1⁻¹) (⟨d0, hd0⟩⁻¹)) : ℂ_[p]ˣ) : ℂ_[p])⁻¹
      rw [MonoidHom.inv_apply, map_inv, inv_inv, Units.val_inv_eq_inv_val]
    rw [map_smul, smul_eq_mul, mul_left_comm, ← hv, hd,
      char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 (⟨d0, hd0⟩⁻¹), ← Finset.prod_inv_distrib, mul_comm]
  rw [hval]
  calc _ ≤ (p : ℝ) ^ h * (p : ℝ) ^ ((j : ℝ) * n + C) := Four_thm p h n P _ hPT hPG A
    _ ≤ (p : ℝ) ^ (j * n + (h + ⌈max C 0⌉₊)) := by
      rw [← Real.rpow_natCast (p : ℝ) h, ← Real.rpow_add hp0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      push_cast
      have h1 := Nat.le_ceil (max C 0)
      have h2 := le_max_left C 0
      linarith

theorem b_main (hINT : Interp_Cut p) : B_Cut p := of_interp p hINT

end
end AbsoluteGrothendieck.SenOperatorFreeProP.BB
