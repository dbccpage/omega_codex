import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension

noncomputable section

open Classical

namespace PadicSections.G.Mv.RationalPointChoice

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem k0_infinite (hU : IsUniversalDomain p K k Ω) : Infinite (k0 K k Ω) := by
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  let φ := IsScalarTower.toAlgHom K k Ω
  exact Infinite.of_injective (fun x : k => (⟨φ x, ⟨x, rfl⟩⟩ : k0 K k Ω))
    (fun a b h => φ.toRingHom.injective (congrArg Subtype.val h))

theorem sum_pnt_apply_eq_one {n : ℕ} {E : Fin n → C.CurvePlace₂} (hE : Function.Injective E) (i : Fin n) :
    (∑ j, C.pnt (E j)) (E i) = 1 := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [pointDivisor_apply, if_pos rfl]
  · intro j _ hj; rw [pointDivisor_apply, if_neg (fun h => hj (hE h))]
  · simp

theorem nInf_apply_ne {V : C.CurvePlace₂} (hV : V ≠ C.inf) (N : ℤ) : C.nInf N V = 0 := by
  unfold Cv.nInf
  rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hV), smul_zero]

end

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem pts (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hAv : PlaceDivisorSixthStatement) (hRa : PlaceDivisorFifthStatement) :
    ∃ (E : Fin C.g → C.CurvePlace₂) (v : C.F), Function.Injective E ∧
      (∀ i, C.IsRationalPointOver (k0 K k Ω) (E i) ∧ E i ≠ C.inf) ∧
      C.ℓ (∑ i, C.pnt (E i)) = 1 ∧ C.ℓ (Δ.K₀ - ∑ i, C.pnt (E i)) = 0 ∧
      v ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ v ∈ LSp (C.nInf (3 * (C.g : ℤ)) - ∑ i, C.pnt (E i)) ∧
      ∀ i, IsUnif (E i) v := by
  obtain ⟨hRR, hdegK⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC Δ
  have hK := ell_K hU hC Δ
  obtain ⟨Q, hQi, hQp, hQℓ⟩ := hAv p K k Ω hp hU C hC {Δ.K₀} {C.inf}
  set E : Fin C.g → C.CurvePlace₂ := fun i => Q i.val with hEdef
  have hEi : Function.Injective E := fun a b h => Fin.ext (hQi h)
  have hsum : (∑ i, C.pnt (E i)) = ∑ i ∈ Finset.range C.g, C.pnt (Q i) :=
    Fin.sum_univ_eq_sum_range (fun i => C.pnt (Q i)) C.g
  have hK0 : C.ℓ (Δ.K₀ - ∑ i, C.pnt (E i)) = 0 := by
    rw [hsum, hQℓ Δ.K₀ (Finset.mem_singleton_self _) C.g, hK, Nat.sub_self]
  have hdE := deg_sum hU hC E
  have hE1 : C.ℓ (∑ i, C.pnt (E i)) = 1 := by
    have h := hRR (∑ i, C.pnt (E i))
    rw [hK0, hdE] at h
    omega
  have hEp : ∀ i, C.IsRationalPointOver (k0 K k Ω) (E i) ∧ E i ≠ C.inf := fun i =>
    ⟨(hQp i).1, fun h => (hQp i).2 (by rw [Finset.mem_singleton]; exact h)⟩
  set E0 := ∑ i, C.pnt (E i) with hE0
  set D := C.nInf (3 * (C.g : ℤ)) - E0 with hD
  have hdD : HDiv.deg D = 2 * C.g := by
    rw [hD, deg_sub, deg_nInf hU hC, hdE]; ring
  have hℓD : C.ℓ D = C.g + 1 := by
    have h := hRR D
    rw [ell_zero_of_neg (D := Δ.K₀ - D) hC (by rw [deg_sub, hdegK, hdD]; omega), hdD] at h
    omega
  have hℓD' : ∀ i, C.ℓ (D - C.pnt (E i)) = C.g := by
    intro i
    have h := hRR (D - C.pnt (E i))
    have hd : HDiv.deg (D - C.pnt (E i)) = 2 * C.g - 1 := by rw [deg_sub, hdD, deg_pointDivisor hU hC]
    rw [ell_zero_of_neg (D := Δ.K₀ - (D - C.pnt (E i))) hC (by rw [deg_sub, hdegK, hd]; omega), hd] at h
    omega
  have hW : ∀ i, ¬ LSp D ≤ LSp (D - C.pnt (E i)) := by
    intro i hle
    have := (hC.2.1.1 (D - C.pnt (E i))).1
    have := Submodule.finrank_mono hle
    change C.ℓ D ≤ C.ℓ (D - C.pnt (E i)) at this
    rw [hℓD, hℓD'] at this
    omega
  obtain ⟨G, hG, hGpt, -⟩ := hRa p K k Ω hp hU C hC (k0 K k Ω)
  have hE0G : E0 ∈ G := G.sum_mem (fun i _ => hGpt _ (hEp i).1)
  have hOvr : C.IsSpannedOverSubfield (k0 K k Ω) (LSp D) := by
    have h := (hG (-E0)).1 (G.neg_mem hE0G) (3 * (C.g : ℤ))
    have e : -E0 + C.nInf (3 * (C.g : ℤ)) = D := by rw [hD]; abel
    rw [e] at h
    exact h
  have := k0_infinite hU
  obtain ⟨v, hvD, hvF, hvW⟩ := avoid (L0 := k0 K k Ω) (LSp D) hOvr
    (fun i => LSp (D - C.pnt (E i))) hW
  refine ⟨E, v, hEi, hEp, hE1, hK0, hvF, hvD, fun i => ?_⟩
  apply unif_of_mem hC.1 hvD (hvW i)
  rw [hD, Finsupp.sub_apply, nInf_apply_ne (hEp i).2, hE0, sum_pnt_apply_eq_one hEi]
  ring

end

end PadicSections.G.Mv.RationalPointChoice
