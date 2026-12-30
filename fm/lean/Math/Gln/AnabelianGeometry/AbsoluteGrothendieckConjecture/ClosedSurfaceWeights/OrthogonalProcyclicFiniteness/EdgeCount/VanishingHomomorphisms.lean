import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.OrbitCount

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V)

theorem succ_le_finrank_vanishingHoms_add_card_orbits (hT : isProfiniteTreeModP p c V o t) (i0 : Fin k)
    [Finite (MulAction.orbitRel.Quotient F V)] [FiniteDimensional (ZMod p) (homsVanishingOnStabilizers p F V)] :
    k + 1 ≤ Module.finrank (ZMod p) (homsVanishingOnStabilizers p F V) +
      Nat.card (MulAction.orbitRel.Quotient F V) := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient F V) := Fintype.ofFinite _
  have hT' := hT
  obtain ⟨-, -, heo, het, -, -, hsurj⟩ := hT'
  choose A hA using fun i => hsurj (edgeOrbitIndicator p c i)
  have hjump : ∀ (l : Fin k → ZMod p) (e : procyclicCosetSpace c),
      (∑ i, l i • A i) (t e) - (∑ i, l i • A i) (o e) = l e.1 := by
    intro l e
    rw [locallyConstant_sum_smul_apply, locallyConstant_sum_smul_apply, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hA]
    simp [edgeOrbitIndicator]
  have hkey : ∀ (l : Fin k → ZMod p) (g : F) (w w' : V),
      (∑ i, l i • A i) (g⁻¹ • w) - (∑ i, l i • A i) w =
        (∑ i, l i • A i) (g⁻¹ • w') - (∑ i, l i • A i) w' := by
    intro l g w w'
    apply sub_smul_eq_of_invariant_edge_jumps p c o t hT
    intro g' e
    rw [hjump, hjump]; rfl
  let w0 := o (baseEdge c i0)
  let B : (Fin k → ZMod p) →ₗ[ZMod p] (F → ZMod p) :=
    { toFun := fun l g => (∑ i, l i • A i) (g⁻¹ • w0) - (∑ i, l i • A i) w0
      map_add' := by
        intro l l'; ext g
        simp only [locallyConstant_sum_smul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro s l; ext g
        simp only [locallyConstant_sum_smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
          Finset.mul_sum, mul_assoc] }
  have hB0 : LinearMap.range B ≤ homsVanishingOnStabilizers p F V := by
    rintro _ ⟨l, rfl⟩
    have hx : ∀ (x y : F), (∑ i, l i • A i) ((x * y)⁻¹ • w0) - (∑ i, l i • A i) w0 =
        ((∑ i, l i • A i) (x⁻¹ • w0) - (∑ i, l i • A i) w0) +
          ((∑ i, l i • A i) (y⁻¹ • w0) - (∑ i, l i • A i) w0) := by
      intro x y
      have := hkey l y (x⁻¹ • w0) w0
      rw [mul_inv_rev, mul_smul]
      linear_combination this
    have hz : ∀ (w : V) (y : F), y • w = w →
        (∑ i, l i • A i) (y⁻¹ • w0) - (∑ i, l i • A i) w0 = 0 := by
      intro w y hy
      have h1 : y⁻¹ • w = w := inv_smul_eq_iff.mpr hy.symm
      rw [← hkey l y w w0, h1, sub_self]
    exact ⟨⟨((∑ i, l i • A i).isLocallyConstant.comp_continuous
      (continuous_inv.smul continuous_const)).sub (IsLocallyConstant.const _), hx⟩, hz⟩
  let δ : (MulAction.orbitRel.Quotient F V → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
    { toFun := fun μ i => μ (vertexOrbitClass F (t (baseEdge c i))) - μ (vertexOrbitClass F (o (baseEdge c i)))
      map_add' := by intro μ ν; ext i; simp only [Pi.add_apply]; ring
      map_smul' := by intro s μ; ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hkerB : LinearMap.ker B ≤ LinearMap.range δ := by
    intro l hl
    rw [LinearMap.mem_ker] at hl
    have hinv : ∀ (g : F) (w : V), (∑ i, l i • A i) (g⁻¹ • w) = (∑ i, l i • A i) w := by
      intro g w
      have h1 := hkey l g w w0
      have h2 : (∑ i, l i • A i) (g⁻¹ • w0) - (∑ i, l i • A i) w0 = 0 := congrFun hl g
      rw [h2, sub_eq_zero] at h1; exact h1
    have hout : ∀ w : V, (∑ i, l i • A i) (vertexOrbitClass F w).out = (∑ i, l i • A i) w := by
      intro w
      obtain ⟨x, hx⟩ := exists_smul_eq_orbitClass_out F w
      rw [← hx, ← inv_inv x, hinv]
    refine ⟨fun ω => (∑ i, l i • A i) ω.out, ?_⟩
    ext i
    show (∑ i, l i • A i) (vertexOrbitClass F (t (baseEdge c i))).out -
      (∑ i, l i • A i) (vertexOrbitClass F (o (baseEdge c i))).out = l i
    rw [hout, hout, hjump]; rfl
  have hδ : Module.finrank (ZMod p) (LinearMap.range δ) + 1 ≤
      Nat.card (MulAction.orbitRel.Quotient F V) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker δ
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1
    have hne : LinearMap.ker δ ≠ ⊥ := by
      intro h
      have := (LinearMap.ker_eq_bot'.mp h) (fun _ => 1) (by
        ext i
        show (1 : ZMod p) - 1 = 0
        exact sub_self _)
      exact one_ne_zero (congrFun this (vertexOrbitClass F w0))
    have h2 : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker δ) :=
      Nat.pos_of_ne_zero (fun h0 => hne (Submodule.finrank_eq_zero.mp h0))
    omega
  have e1 := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_fin_fun] at e1
  have e2 : Module.finrank (ZMod p) (LinearMap.range B) ≤
      Module.finrank (ZMod p) (homsVanishingOnStabilizers p F V) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hB0)
  have e3 : Module.finrank (ZMod p) (LinearMap.ker B) ≤
      Module.finrank (ZMod p) (LinearMap.range δ) := Submodule.finrank_mono hkerB
  omega
end
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
