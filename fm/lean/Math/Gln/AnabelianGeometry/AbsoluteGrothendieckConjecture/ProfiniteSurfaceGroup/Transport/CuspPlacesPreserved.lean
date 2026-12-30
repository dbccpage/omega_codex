import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.QuotientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.CurveGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : E →* RingAut KK}

theorem extensionAction_mul_apply (e g : E) (w : KK) : ac (e * g) w = ac e (ac g w) := by
  rw [map_mul]
  rfl

theorem extensionAction_inv_apply_apply (e : E) (w : KK) : ac e⁻¹ (ac e w) = w := by
  rw [← extensionAction_mul_apply, inv_mul_cancel, map_one]
  rfl

theorem extensionAction_apply_inv_apply (e : E) (w : KK) : ac e (ac e⁻¹ w) = w := by
  rw [← extensionAction_mul_apply, mul_inv_cancel, map_one]
  rfl

def placePreimageUnderAction {π : E →* Γ} (hS : ∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) (e : E)
    (O : Place (Qb p) KK) : Place (Qb p) KK :=
  ⟨O.1.comap (ac e : KK ≃+* KK).toRingHom, fun s => by
    show ac e (algebraMap (Qb p) KK s) ∈ O.1
    rw [hS e s]
    exact O.2.1 _, fun h => O.2.2 (ValuationSubring.ext _ _ fun z => ⟨fun _ => ValuationSubring.mem_top z, fun _ => by
      have : ac e⁻¹ z ∈ O.1.comap (ac e : KK ≃+* KK).toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      have e' : ac e (ac e⁻¹ z) ∈ O.1 := this
      rwa [extensionAction_apply_inv_apply] at e'⟩)⟩

theorem placePreimageUnderAction_mem {π : E →* Γ} (hS : ∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) (e : E)
    (O : Place (Qb p) KK) (w : KK) : w ∈ (placePreimageUnderAction hS e O).1 ↔ ac e w ∈ O.1 := Iff.rfl

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem placePreimageUnderAction_stab {π : E →* Γ} (hS : ∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) (e : E)
    (O : Place (Qb p) KK) (g : π.ker) :
    MapsPlaceTo (ac.comp π.ker.subtype) g (placePreimageUnderAction hS e O) (placePreimageUnderAction hS e O) ↔
      MapsPlaceTo (ac.comp π.ker.subtype) (MulAut.conjNormal e g) O O := by
  have hconj : ∀ w, ac (e * (g : E) * e⁻¹) w = ac e (ac g (ac e⁻¹ w)) := fun w => by rw [extensionAction_mul_apply, extensionAction_mul_apply]
  show (∀ w, ac e w ∈ O.1 ↔ ac e (ac (g : E) w) ∈ O.1) ↔
    ∀ z, z ∈ O.1 ↔ ac (((MulAut.conjNormal e g) : π.ker) : E) z ∈ O.1
  rw [MulAut.conjNormal_apply]
  constructor
  · intro h z
    rw [hconj]
    have := h (ac e⁻¹ z)
    rwa [extensionAction_apply_inv_apply] at this
  · intro h w
    have := h (ac e w)
    rwa [hconj, extensionAction_inv_apply_apply] at this

theorem mem_cuspPlace_iff_action_mem {π : E →* Γ} (hπ : Continuous π) {n : ℕ} {x : Fin n → π.ker} {M : Type} [Field M]
    [Algebra (Qb p) M] {j : M →ₐ[Qb p] KK} (hFix : Fix (ac.comp π.ker.subtype) j)
    (hS : ∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) {O : Fin n → Place (Qb p) KK}
    (hPl : HasCuspStabilisers (ac.comp π.ker.subtype) ⊥ x O) (malnormal_quotientKernel : Mal ⊥ x) (hKp : ∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e))
    (e : E) (c : Fin n) (m : M) : j m ∈ (O c).1 ↔ ac e (j m) ∈ (O c).1 := by
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨f0, hf0⟩ := hKp e⁻¹ c
  have hstab : ∀ g : π.ker, MapsPlaceTo (ac.comp π.ker.subtype) g (placePreimageUnderAction hS e (O c)) (placePreimageUnderAction hS e (O c)) ↔
      g ∈ Cyc (f0 * x c * f0⁻¹) := fun g => by
    rw [placePreimageUnderAction_stab, hPl.1, sup_bot_eq, hf0, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      MulAut.one_apply]
  have hne : f0 * x c * f0⁻¹ ≠ 1 := fun h => malnormal_quotientKernel.1 c (Subgroup.mem_bot.2 (by
    have : x c = f0⁻¹ * (f0 * x c * f0⁻¹) * f0 := by group
    rw [this, h]; group))
  rcases hPl.2 (placePreimageUnderAction hS e (O c)) with ⟨c', f', hf'⟩ | h
  · have hc : c' = c := by
      refine (malnormal_quotientKernel.2 c' c (f0⁻¹ * f') fun z hz => ?_).1
      have h1 : MapsPlaceTo (ac.comp π.ker.subtype) (f' * z * f'⁻¹) (placePreimageUnderAction hS e (O c)) (placePreimageUnderAction hS e (O c)) :=
        fun w => AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.valuationSubring_mem_iff_conj_action_mem hf' ((hPl.1 c' z).2 (Subgroup.mem_sup_left hz)) w
      have h2 := (AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc f0 (x c) _).1 ((hstab _).1 h1)
      rw [sup_bot_eq]
      convert h2 using 1
      group
    subst hc
    rw [hf' (j m), (hFix (j m)).2 ⟨m, rfl⟩ f']
    exact placePreimageUnderAction_mem hS e (O c') (j m)
  · exact absurd (Subgroup.mem_bot.1 (h _ ((hstab _).2 (tr_self _)))) hne

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
