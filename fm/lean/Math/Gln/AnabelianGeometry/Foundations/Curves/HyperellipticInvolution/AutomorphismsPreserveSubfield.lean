import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DegreeAtLeastTwo
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusTwo
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace DivisorPushforward₂

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem push_nonneg (σ : F ≃ₐ[k] F) {D : HDiv k F} (hD : 0 ≤ D) :
    0 ≤ HDiv.push (kaA σ) D := by
  intro W
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push (kaA σ) V = W := ⟨_, HPlace.push_inv (kaA σ) W⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, HDiv.push_apply]
  exact hD V

theorem deg_push [IsAlgClosed k] (hF : IsFunField k F) (σ : F ≃ₐ[k] F) (D : HDiv k F) :
    (HDiv.push (kaA σ) D).deg = D.deg := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := V.CBaseT_base k F hF
  unfold HDiv.deg HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [hdeg]

theorem inL_push (σ : F ≃ₐ[k] F) {D : HDiv k F} {f : F} (h : InL D f) :
    InL (HDiv.push (kaA σ) D) (σ f) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push (kaA σ) V = W := ⟨_, HPlace.push_inv (kaA σ) W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff]
  have ht' := IsUnif.of_push (kaA σ) V ht
  have h1 := h V _ ht'
  have e1 : (kaA σ).σ.symm (σ f) = f := (kaA σ).σ.symm_apply_apply f
  rw [e1, map_zpow₀, map_zpow₀]
  exact h1

theorem mem_of_aut (hM : MCa) [IsAlgClosed k] (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g)
    (h2 : 2 ≤ g) {D : HDiv k F} (hD0 : 0 ≤ D) (hD : D.deg = 2) {φ : F} (hφD : InL D φ)
    (hφ : Transcendental k φ) (σ : F ≃ₐ[k] F) :
    σ φ ∈ IntermediateField.adjoin k {φ} := by
  set K := IntermediateField.adjoin k {φ}
  by_contra hnot
  obtain ⟨n, hn⟩ := GenusExistsTwo.genEx k F inferInstance hF
  have e := GenusAscent.genus_unique hg hn
  subst e
  set φ' : K := ⟨φ, IntermediateField.mem_adjoin_simple_self k φ⟩
  have hφ' : Transcendental k φ' := by
    intro h
    exact hφ ((isAlgebraic_algHom_iff K.val K.val.toRingHom.injective).2 h)
  have hb := lin_pow hφ'
  have hc : LinearIndependent K ![(1 : F), σ φ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
      exact ⟨(algebraMap K F).injective (hst.trans (map_zero _).symm), rfl⟩
    · exfalso
      apply hnot
      have : σ φ = algebraMap K F (-s / t) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
        rw [map_div₀, map_neg]
        have htF : algebraMap K F t ≠ 0 := fun h0 => ht ((algebraMap K F).injective (h0.trans (map_zero _).symm))
        field_simp
        linear_combination hst
      rw [this]
      exact (-s / t).2
  have hc' : LinearIndependent K (fun j : Fin 2 => (σ φ) ^ (j : ℕ)) := by
    have e : (fun j : Fin 2 => (σ φ) ^ (j : ℕ)) = ![(1 : F), σ φ] := by
      funext j; fin_cases j <;> simp
    rw [e]; exact hc
  have hli := linearIndependent_smul hb hc'
  have hli' : LinearIndependent k (fun a : ℕ × Fin 2 => φ ^ a.1 * (σ φ) ^ (a.2 : ℕ)) := by
    convert hli using 1
    skip
  have hdeg2 : (HDiv.push (kaA σ) D).deg = ((2 : ℕ) : ℤ) := by rw [deg_push hF, hD]; rfl
  have := hM k F inferInstance hF n 2 φ (σ φ) D (HDiv.push (kaA σ) D) hn (by norm_num) hD0
    (push_nonneg σ hD0) (by rw [hD]; rfl) hdeg2 ((PadicSections.K.mem_riemannRochSpace_iff_inL₇ D φ).2 hφD)
    ((PadicSections.K.mem_riemannRochSpace_iff_inL₇ _ _).2 (inL_push σ hφD)) hli'
  norm_num at this
  omega

end DivisorPushforward₂

end PadicSections.G.Mv
