import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.OpenSubgroupSection

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'} {ι : F →* E} {ι' : F' →* E'} {T : CrossedProductExtension.Fx C.π ≃+* CrossedProductExtension.Fx C'.π}
  {Θ : E ≃* E'} {φ : F ≃* F'} {ε : ℕ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F}
  {y' : J' → F'} {h h' : ℤ_[p]} {g g' : ℕ} {σ : padicAbsGaloisGroup p}

theorem is_cs (hC : C.IsCurveGaloisGroup ε ι pr y h g) (e : E) (s : Qb p) : C.Φ e (C.cs s) = C.cs (pr e s) :=
  (hC.2.2.2.2.2.2.2.2.1 e _).trans (congrArg _ ((hC.2.2.2.2.1 e).1 s))

theorem is_up [T2Space F] [T2Space F'] (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g')
    (hi' : Function.Injective ι') (hs : C.SemiT C' σ T) (hc : ∀ d : F, C.ConjugatesAction C' T (ι d) (ι' (φ d))) :
    ∃ (ψ : C.M ≃+* C'.M) (Ψ : AlgebraicClosure C.M ≃+* AlgebraicClosure C'.M), ProPCurveIsomorphisms.Semi p σ ψ ∧
      ProPCurveIsomorphisms.Ind C.π C'.π ψ Ψ φ ∧ ∀ z : CrossedProductExtension.Fx C.π, Ψ z = (T z : CrossedProductExtension.Fx C'.π) := by
  have : CharZero C.M := charZero_of_injective_algebraMap (algebraMap (Qb p) C.M).injective
  have : CharZero C'.M := charZero_of_injective_algebraMap (algebraMap (Qb p) C'.M).injective
  obtain ⟨ψ, hψ⟩ := is_desc hC.2.2.2.1.2.1 hC'.2.2.2.1.2.1 (is_acts hC) (is_acts hC') T hc
  obtain ⟨Ψ, h1, h2⟩ := is_ext (is_acts hC) (is_acts hC') (hC'.2.2.2.2.2.1.comp hi') T hψ hc
  exact ⟨ψ, Ψ, fun s => (algebraMap C'.M (CrossedProductExtension.Fx C'.π)).injective ((hψ _).symm.trans (hs s)), h1, h2⟩

theorem is_all (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hi : Function.Injective ι)
    (hr : ι.range = pr.ker) (h1 : ∀ d : F, Θ (ι d) = ι' (φ d)) (h2 : ∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹)
    (hs : C.SemiT C' σ T) (hc : ∀ d : F, C.ConjugatesAction C' T (ι d) (ι' (φ d)))
    (hu : ∀ T1 : CrossedProductExtension.Fx C.π ≃+* CrossedProductExtension.Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (ι' (φ d))) → T1 = T)
    (e : E) : C.ConjugatesAction C' T e (Θ e) := by
  obtain ⟨κ, hκ⟩ := is_kap hi hr e
  have key := hu ((C.Φ e).trans (T.trans (C'.Φ (Θ e)⁻¹))) (fun s => by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, is_cs hC e s, hs (pr e s), is_cs hC' (Θ e)⁻¹ _, map_inv pr',
      h2 e]
    exact congrArg C'.cs (by simp)) fun d z => by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
      tower_action_comp_conj C hκ d z, hc (κ d) (C.Φ e z), ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul,
      ← h1 (κ d), ← h1 d, hκ d, map_mul Θ, map_mul Θ, map_inv Θ, mul_assoc (Θ e), inv_mul_cancel_left]
  intro z
  have k2 : C'.Φ (Θ e)⁻¹ (T (C.Φ e z)) = T z := RingEquiv.congr_fun key z
  rw [← k2, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem is_gm {G1 G1' : Subgroup (padicAbsGaloisGroup p)} {ρ : G1 →* MulAut F} {ρ' : G1' →* MulAut F'}
    (hi' : Function.Injective ι') (hr' : ι'.range = pr'.ker) (h1 : ∀ d : F, Θ (ι d) = ι' (φ d))
    (h2 : ∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹)
    (hρ : ∀ τ : G1, ∃ e : E, pr e = τ ∧ ∀ d : F, ι (ρ τ d) = e * ι d * e⁻¹)
    (hρ' : ∀ τ : G1', ∃ e : E', pr' e = τ ∧ ∀ d : F', ι' (ρ' τ d) = e * ι' d * e⁻¹) : ProPCurveIsomorphisms.IsOpenOuterEquivariant p σ ρ ρ' φ := by
  refine ⟨⊤, isOpen_univ, fun τ τ' _ ht => ?_⟩
  obtain ⟨e, he, k⟩ := hρ τ
  obtain ⟨e', he', k'⟩ := hρ' τ'
  obtain ⟨u, hu⟩ : Θ e * e'⁻¹ ∈ ι'.range := by
    rw [hr', MonoidHom.mem_ker, map_mul, map_inv, h2, he, he', ht, mul_inv_cancel]
  refine ⟨u, fun d => hi' ?_⟩
  rw [← h1, k, map_mul ι', map_mul ι', map_inv ι', k', hu, ← h1, map_mul, map_mul, map_inv]
  group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
