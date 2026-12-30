import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.FunctionFieldGenerators

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (Qb p) M] {F1 : Type} [Group F1] {KK : Type} [Field KK] [Algebra (Qb p) KK]
  {af : F1 →* RingAut KK} {j : M →ₐ[Qb p] KK} {ρ : GaM M →* F1} {θ0 : KK ≃+* CrossedProductExtension.Fx ρ}
  {ac : F1 →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ)}

theorem tr_lin (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) (s : Qb p) :
    θ0 (algebraMap (Qb p) KK s) = algebraMap (Qb p) (CrossedProductExtension.Fx ρ) s := by
  rw [← j.commutes s, hθ1]
  rfl

theorem tr_sym (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) (m : M) :
    θ0.symm (algebraMap M (CrossedProductExtension.Fx ρ) m) = j m := by
  rw [RingEquiv.symm_apply_eq, hθ1]

theorem fieldEquiv_action_comm (hs : Function.Surjective ρ) (ha : ProPCurveIsomorphisms.Acts ρ ac)
    (hθ2 : ∀ (γ : GaM M) (z : KK), ((θ0 (af (ρ γ) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ (θ0 z : CrossedProductExtension.Fx ρ))
    (f : F1) (z : KK) : θ0 (af f z) = ac f (θ0 z) := by
  obtain ⟨γ, rfl⟩ := hs f
  apply Subtype.ext
  rw [hθ2, ha]

theorem fieldEquiv_symm_action_comm (hs : Function.Surjective ρ) (ha : ProPCurveIsomorphisms.Acts ρ ac)
    (hθ2 : ∀ (γ : GaM M) (z : KK), ((θ0 (af (ρ γ) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ (θ0 z : CrossedProductExtension.Fx ρ))
    (f : F1) (w : ProPCurveIsomorphisms.KernelFixedField₃ ρ) : θ0.symm (ac f w) = af f (θ0.symm w) := by
  rw [RingEquiv.symm_apply_eq, fieldEquiv_action_comm hs ha hθ2, RingEquiv.apply_symm_apply]

def transportPlace (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) (O : Place (Qb p) KK) : Place (Qb p) (CrossedProductExtension.Fx ρ) :=
  ⟨O.1.comap (θ0.symm : CrossedProductExtension.Fx ρ →+* KK), fun s => by
    show θ0.symm (algebraMap (Qb p) (CrossedProductExtension.Fx ρ) s) ∈ O.1
    rw [← tr_lin hθ1 s, RingEquiv.symm_apply_apply]
    exact O.2.1 s, fun h => O.2.2 (ValuationSubring.ext _ _ fun z => ⟨fun _ => ValuationSubring.mem_top z, fun _ => by
      have : θ0 z ∈ O.1.comap (θ0.symm : CrossedProductExtension.Fx ρ →+* KK) := by rw [h]; exact ValuationSubring.mem_top _
      have e : θ0.symm (θ0 z) ∈ O.1 := this
      rwa [RingEquiv.symm_apply_apply] at e⟩)⟩

theorem mem_transportPlace_iff (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) (O : Place (Qb p) KK) (w : CrossedProductExtension.Fx ρ) :
    w ∈ (transportPlace hθ1 O).1 ↔ θ0.symm w ∈ O.1 := Iff.rfl

theorem comap_transported_place (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) (O : Place (Qb p) KK) :
    (transportPlace hθ1 O).1.comap (algebraMap M (CrossedProductExtension.Fx ρ)) = O.1.comap (j : M →+* KK) :=
  ValuationSubring.ext _ _ fun m => by
    show θ0.symm (algebraMap M (CrossedProductExtension.Fx ρ) m) ∈ O.1 ↔ j m ∈ O.1
    rw [tr_sym hθ1]

theorem tr_cyc [TopologicalSpace F1] [IsTopologicalGroup F1] {n : ℕ} {y x : Fin n → F1}
    {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)}
    (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) (hs : Function.Surjective ρ) (ha : ProPCurveIsomorphisms.Acts ρ ac)
    (hθ2 : ∀ (γ : GaM M) (z : KK), ((θ0 (af (ρ γ) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ (θ0 z : CrossedProductExtension.Fx ρ))
    {O : Fin n → Place (Qb p) KK} (hPl : HasCuspStabilisers af ⊥ y O) (hO : ∀ c : Fin n, (O c).1.comap (j : M →+* KK) = (b c).1)
    (hPC : ∀ O' : Place (Qb p) (ProPCurveIsomorphisms.KernelFixedField₃ ρ), ∃ V : Place (Qb p) M, O'.1.comap (algebraMap M (ProPCurveIsomorphisms.KernelFixedField₃ ρ)) = V.1 ∧
        (V ∉ S → ∀ d : F1, (∀ z : ProPCurveIsomorphisms.KernelFixedField₃ ρ, z ∈ O'.1 ↔ ac d z ∈ O'.1) → d = 1) ∧
        ∀ c : Fin n, V = b c → ∃ t : F1, ∀ d : F1, (∀ z : ProPCurveIsomorphisms.KernelFixedField₃ ρ, z ∈ O'.1 ↔ ac d z ∈ O'.1) ↔
          d ∈ Cyc (t * x c * t⁻¹)) (c : Fin n) :
    ∃ t : F1, Cyc (y c) = Cyc (t * x c * t⁻¹) := by
  obtain ⟨V, hV, -, hc⟩ := hPC (transportPlace hθ1 (O c))
  have e : V = b c := Subtype.ext (hV.symm.trans ((comap_transported_place hθ1 (O c)).trans (hO c)))
  obtain ⟨t, ht⟩ := hc c e
  refine ⟨t, Subgroup.ext fun d => ?_⟩
  have h1 : (∀ z : ProPCurveIsomorphisms.KernelFixedField₃ ρ, z ∈ (transportPlace hθ1 (O c)).1 ↔ ac d z ∈ (transportPlace hθ1 (O c)).1) ↔ MapsPlaceTo af d (O c) (O c) := by
    constructor
    · intro h w
      have := h (θ0 w)
      rwa [mem_transportPlace_iff, mem_transportPlace_iff, fieldEquiv_symm_action_comm hs ha hθ2, RingEquiv.symm_apply_apply] at this
    · intro h w
      rw [mem_transportPlace_iff, mem_transportPlace_iff, fieldEquiv_symm_action_comm hs ha hθ2]
      exact h _
  have := (hPl.1 c d).symm.trans (h1.symm.trans (ht d))
  rwa [sup_bot_eq] at this

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
