import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.WronskianHyperplane
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.FreePairs
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.TranscendenceDegreeTwo
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.WronskianLinearMap
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.PointAndTangent
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.ThirdPoint

noncomputable section

open TensorProduct PadicSections.G.TwoFoldTensorInjectivity

set_option synthInstance.maxHeartbeats 200000

namespace PadicSections.G.CoplanarTangents

theorem ext2 (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {L : Type} [Field L]
    [Algebra k L] (h0 h1 : F →ₐ[k] L)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap h0 h1)) :
    ∃ φ : K2 k F →+* L, (∀ f, φ (ι0 k F f) = h0 f) ∧ ∀ f, φ (ι1 k F f) = h1 f := by
  refine ⟨IsFractionRing.lift (A := A2 k F) (K := K2 k F)
    (g := (Algebra.TensorProduct.productMap h0 h1).toRingHom) hinj, fun f => ?_, fun f => ?_⟩
  · show IsFractionRing.lift _ (algebraMap (A2 k F) (K2 k F) (f ⊗ₜ 1)) = _
    rw [IsFractionRing.lift_algebraMap]
    simp [Algebra.TensorProduct.productMap_apply_tmul]
  · show IsFractionRing.lift _ (algebraMap (A2 k F) (K2 k F) (1 ⊗ₜ f)) = _
    rw [IsFractionRing.lift_algebraMap]
    simp [Algebra.TensorProduct.productMap_apply_tmul]

theorem inj01ψ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] :
    Function.Injective (Algebra.TensorProduct.productMap ((ψ k F).comp (ι0 k F))
      ((ψ k F).comp (ι1 k F))) := by
  have e : ∀ z, Algebra.TensorProduct.productMap ((ψ k F).comp (ι0 k F)) ((ψ k F).comp (ι1 k F)) z
      = ψ k F (Algebra.TensorProduct.productMap (ι0 k F) (ι1 k F) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.productMap_apply_tmul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  intro z w hzw
  rw [e, e] at hzw
  exact productMap_injective₂ k F ((ψ k F).toRingHom.injective hzw)

theorem core {k F K L : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K]
    [Field L] [Algebra k L] (dr : Derivation k F F) (U : Submodule k F) [FiniteDimensional k U]
    {n : ℕ} (b : Module.Basis (Fin n) k U) (hU : 4 ≤ n) (j1 j2 : Fin n)
    (hW : (b j1 : F) * dr (b j2) ≠ (b j2 : F) * dr (b j1))
    (ι0 ι1 : F →ₐ[k] K) (ψ : K →ₐ[k] L) (g2 : F →ₐ[k] L)
    (hψg : Function.Injective (Algebra.TensorProduct.productMap ψ g2))
    (h01 : Function.Injective (Algebra.TensorProduct.productMap (ψ.comp ι0) (ψ.comp ι1)))
    (χ02 χ12 : K →+* L) (hχ0 : ∀ f, χ02 (ι0 f) = ψ (ι0 f)) (hχ2 : ∀ f, χ02 (ι1 f) = g2 f)
    (hχ1 : ∀ f, χ12 (ι0 f) = ψ (ι1 f)) (hχ2' : ∀ f, χ12 (ι1 f) = g2 f)
    (c' : Fin 4 → K) (hc' : c' ≠ 0)
    (hR : ∀ j, c' 0 * ι0 (b j) + c' 1 * ι0 (dr (b j)) + c' 2 * ι1 (b j) + c' 3 * ι1 (dr (b j)) = 0) :
    ∃ U' : Submodule k F, U' ≤ U ∧ Module.finrank k U' + 1 = Module.finrank k U ∧
      ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u := by
  let bF : Fin n → F := fun j => (b j : F)
  have hbli : LinearIndependent k bF :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let x : Fin 4 → Fin n → K :=
    ![fun j => ι0 (bF j), fun j => ι0 (dr (bF j)), fun j => ι1 (bF j), fun j => ι1 (dr (bF j))]
  have hrel' : ∀ j, ∑ r, c' r * x r j = 0 := fun j => by
    simp only [Fin.sum_univ_four, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact hR j
  let h0 := ψ.comp ι0
  let h1 := ψ.comp ι1
  let P0 : Fin n → L := fun j => h0 (bF j)
  let T0 : Fin n → L := fun j => h0 (dr (bF j))
  let P1 : Fin n → L := fun j => h1 (bF j)
  let T1 : Fin n → L := fun j => h1 (dr (bF j))
  let P2 : Fin n → L := fun j => g2 (bF j)
  let T2 : Fin n → L := fun j => g2 (dr (bF j))
  have rmap : ∀ (m : K →+* L) (ha hb : F →ₐ[k] L),
      (∀ f, m (ι0 f) = ha f) → (∀ f, m (ι1 f) = hb f) →
      m (c' 0) • (fun j => ha (bF j)) + m (c' 1) • (fun j => ha (dr (bF j)))
        + m (c' 2) • (fun j => hb (bF j)) + m (c' 3) • (fun j => hb (dr (bF j))) = 0 := by
    intro m ha hb hma hmb
    funext j
    have := congrArg m (hR j)
    simp only [map_add, map_mul, map_zero, hma, hmb] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  have hne : ∀ m : K →+* L, (fun i => m (c' i)) ≠ 0 := by
    intro m hm
    apply hc'
    funext i
    exact (map_eq_zero m).1 (congrFun hm i)
  have R01 := rmap ψ.toRingHom h0 h1 (fun _ => rfl) (fun _ => rfl)
  have R02 := rmap χ02 h0 g2 hχ0 hχ2
  have R12 := rmap χ12 h1 g2 hχ1 hχ2'
  have i0 := PadicSections.G.SubspaceMeetIndependence.ind h0.toRingHom dr bF j1 j2 hW
  have i1 := PadicSections.G.SubspaceMeetIndependence.ind h1.toRingHom dr bF j1 j2 hW
  have i2 := PadicSections.G.SubspaceMeetIndependence.ind g2.toRingHom dr bF j1 j2 hW
  have m02 := PadicSections.G.SubspaceMeetIndependence.meet P0 T0 P2 T2 i0 i2 _ (hne χ02) R02
  have m12 := PadicSections.G.SubspaceMeetIndependence.meet P1 T1 P2 T2 i1 i2 _ (hne χ12) R12
  have hnin : P0 ∉ Submodule.span L {P1, T1} :=
    PadicSections.G.ThirdPlaceNotInSpan.nin h0 h1 h01 dr bF hbli (by omega) j1 j2 hW
  have h3 : ¬ Submodule.span L {P2, T2} ≤
      Submodule.span L {P0, T0} ⊔ Submodule.span L {P1, T1} := by
    intro hle
    have hm : P2 ∈ Submodule.span L {P0, T0} ⊔ Submodule.span L {P1, T1} :=
      hle (Submodule.subset_span (by simp))
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hm
    obtain ⟨x0, y0, rfl⟩ := Submodule.mem_span_pair.1 hy
    obtain ⟨x1, y1, rfl⟩ := Submodule.mem_span_pair.1 hz
    refine PadicSections.G.ThirdPlaceNotInSpan.nin2 ψ g2 hψg bF hbli hU x c' hc' hrel'
      ![x0, y0, x1, y1] (fun j => ?_)
    have := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Fin.sum_univ_four, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    simp only [P0, T0, P1, T1, P2, h0, h1, AlgHom.comp_apply] at this
    linear_combination -this
  have fr : ∀ a d : Fin n → L, Module.finrank L (Submodule.span L {a, d}) ≤ 2 := by
    intro a d
    classical
    have h := finrank_span_finset_le_card (R := L) ({a, d} : Finset _)
    rw [Finset.coe_pair] at h
    exact h.trans Finset.card_le_two
  have hle := PadicSections.G.SubspaceMeetIndependence.la _ _ _ (fr P0 T0) (fr P2 T2) P0
    (Submodule.subset_span (by simp)) hnin m02 m12 h3
  let cv : Fin n → K := fun j => c' 0 * ι0 (bF j) + c' 1 * ι0 (dr (bF j))
  have hcv : cv ≠ 0 := by
    intro hz
    obtain ⟨a0, a1⟩ := PadicSections.G.SubspaceMeetIndependence.ind ι0.toRingHom dr bF j1 j2 hW (c' 0) (c' 1) (by
      funext j
      have := congrFun hz j
      simpa [cv] using this)
    obtain ⟨a2, a3⟩ := PadicSections.G.SubspaceMeetIndependence.ind ι1.toRingHom dr bF j1 j2 hW (c' 2) (c' 3) (by
      funext j
      have := hR j
      rw [a0, a1, zero_mul, zero_mul, zero_add, zero_add] at this
      simpa using this)
    apply hc'
    funext i
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  have hv0 : (fun j => ψ (cv j)) = ψ (c' 0) • P0 + ψ (c' 1) • T0 := by
    funext j
    simp [cv, P0, T0, h0]
  have hv1 : (fun j => ψ (cv j)) = (-ψ (c' 2)) • P1 + (-ψ (c' 3)) • T1 := by
    funext j
    have := congrFun R01 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [cv, P1, T1, h0, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      AlgHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    linear_combination this
  have hmem : (fun j => ψ (cv j)) ∈ Submodule.span L {P0, T0} ⊓ Submodule.span L {P1, T1} := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [hv0]
      exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
    · rw [hv1]
      exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  obtain ⟨xx, yy, hxy⟩ := Submodule.mem_span_pair.1 (hle hmem)
  refine PadicSections.G.WronskianOnBasis.fin_of_proj dr U b ψ g2 hψg cv hcv xx yy (fun j => ?_)
  have := congrFun hxy j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

end PadicSections.G.CoplanarTangents
