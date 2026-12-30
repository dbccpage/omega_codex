import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.JumpConverse

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem nu_vec {k : ℕ} (β : Fin k → F → F → A) (f : (Fin k → A) →+ B) {g : ℕ} (a b : Fin g → F) :
    relatorCentralPart (fun x y => f (fun s => β s x y)) a b = f (fun s => relatorCentralPart (β s) a b) := by
  rw [relatorCentralPart_map f (fun x y s => β s x y)]
  congr 1
  funext s
  exact (relatorCentralPart_map (Pi.evalAddMonoidHom (fun _ : Fin k => A) s) (fun x y s => β s x y) a b).symm
end

section
variable {F : Type} [Group F] {V : Type} [TopologicalSpace V] [MulAction F V] {R S : Type} [CommRing R]
  [CommRing S]

theorem locallyConstant_sum_smul_apply₂ {k : ℕ} (a : Fin k → R) (f : Fin k → LocallyConstant V R) (v : V) :
    (∑ s, a s • f s) v = ∑ s, a s * f s v := by
  rw [show (∑ s, a s • f s) v = LocallyConstant.evalₗ R v (∑ s, a s • f s) from rfl, map_sum]
  simp [LocallyConstant.evalₗ_apply, smul_eq_mul]

theorem cocycleDefect_sum (v0 : V) {k : ℕ} (a : Fin k → S) (f : R →+* S) (ψs : Fin k → F → LocallyConstant V R)
    (x y : F) :
    cocycleDefect v0 (fun g => ∑ s, a s • (ψs s g).map f) x y = ∑ s, a s * f (cocycleDefect v0 (ψs s) x y) := by
  simp only [cocycleDefect, locallyConstant_sum_smul_apply₂, LocallyConstant.map_apply, Function.comp_apply, map_sub, map_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; funext s; ring

theorem b_sum0 (v0 : V) {k : ℕ} (a : Fin k → R) (ψs : Fin k → F → LocallyConstant V R) (x y : F) :
    cocycleDefect v0 (fun g => ∑ s, a s • ψs s g) x y = ∑ s, a s * cocycleDefect v0 (ψs s) x y := by
  simp only [cocycleDefect, locallyConstant_sum_smul_apply₂]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; funext s; ring

theorem defectConstant_sum {k : ℕ} (a : Fin k → S) (f : R →+* S) (ψs : Fin k → F → LocallyConstant V R)
    (hc : ∀ s, DefectConstant₂ (ψs s)) : DefectConstant₂ (fun g => ∑ s, a s • (ψs s g).map f) := by
  intro g g' v w
  simp only [locallyConstant_sum_smul_apply₂, LocallyConstant.map_apply, Function.comp_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; funext s
  have := congrArg (fun z => a s * f z) (hc s g g' v w)
  simp only [map_sub, map_add] at this
  linear_combination this
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {R : Type} [CommRing R]
  {k : ℕ} (c : Fin k → F) {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousConstSMul F V]
  {o t : procyclicCosetSpace c → V}

theorem normalisedLift_edgeCocycle_eq_sum (L : LocallyConstant (procyclicCosetSpace c) R → LocallyConstant V R) (v0 : V)
    (hL : ∀ h e, L h (t e) - L h (o e) = h e)
    (hker : ∀ f : LocallyConstant V R, (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s)
    (T χ : Fin k → F → R) (hT : ∀ i x, ∀ y ∈ Cyc (c i), T i (x * y) = T i x + χ i y)
    (hTl : ∀ i, IsLocallyConstant (T i)) (θ : Fin k → R) (g : F) :
    normalisedLift L v0 (edgeCocycle c T χ hT hTl θ) g =
      ∑ s, θ s • normalisedLift L v0 (edgeCocycle c T χ hT hTl (Pi.single s 1)) g := by
  ext v
  have := eq_zero_of_jumps_eq_zero_of_apply_eq_zero (o := o) (t := t) v0 hker
    (normalisedLift L v0 (edgeCocycle c T χ hT hTl θ) g -
      ∑ s, θ s • normalisedLift L v0 (edgeCocycle c T χ hT hTl (Pi.single s 1)) g) (fun e => by
      simp only [LocallyConstant.sub_apply, locallyConstant_sum_smul_apply₂]
      have h1 := psi_jump L v0 hL (edgeCocycle c T χ hT hTl θ) g e
      have h2 : ∀ s, normalisedLift L v0 (edgeCocycle c T χ hT hTl (Pi.single s 1)) g (t e) -
          normalisedLift L v0 (edgeCocycle c T χ hT hTl (Pi.single s 1)) g (o e) =
          edgeCocycle c T χ hT hTl (Pi.single s 1) g e := fun s => psi_jump L v0 hL _ g e
      have h3 : ∑ s, θ s * edgeCocycle c T χ hT hTl (Pi.single s 1) g e = edgeCocycle c T χ hT hTl θ g e := by
        simp only [edgeCocycle_apply]
        simp only [← mul_assoc, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single e.1 (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have h4 : ∑ s, θ s * normalisedLift L v0 (edgeCocycle c T χ hT hTl (Pi.single s 1)) g (t e) -
          ∑ s, θ s * normalisedLift L v0 (edgeCocycle c T χ hT hTl (Pi.single s 1)) g (o e) =
          ∑ s, θ s * edgeCocycle c T χ hT hTl (Pi.single s 1) g e := by
        rw [← Finset.sum_sub_distrib]; congr 1; funext s; rw [← h2 s]; ring
      linear_combination h1 - h4 - h3) (by simp only [LocallyConstant.sub_apply, locallyConstant_sum_smul_apply₂, psi_v0, mul_zero,
        Finset.sum_const_zero, sub_zero]) v
  rw [LocallyConstant.sub_apply, sub_eq_zero] at this
  exact this
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
