import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {B : Fin (S.r + 1) → Type}
  [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  {pr : ∀ v : Fin (S.r + 1), B v →* Γ} {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker}
  {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ} {i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker} {t : Fin k → π.ker}
  {J : ∀ v : Fin (S.r + 1), B v →* E}

theorem inv_mul_conjNormal_mem_near_one (hG : Glued pr y Q π i t J) (O : Subgroup E) (hO : O.Normal) (N : Subgroup π.ker) [N.Normal]
    (hNo : IsOpen (N : Set π.ker)) (hN : ∀ v (d : (pr v).ker), J v d ∈ O → i v d ∈ N) (σ : Γ) (γ : ∀ v, B v)
    (h1 : ∀ v, pr v (γ v) = σ) (h2 : ∀ v, J v (γ v) ∈ O)
    (h3 : ∀ e, ∃ η ∈ Q e, pr _ η.1 = σ ∧ pr _ η.2 = σ ∧ J _ η.1 ∈ O) (z : π.ker) :
    z⁻¹ * MulAut.conjNormal (J 0 (γ 0)) z ∈ N := by
  obtain ⟨hπ, -, hP, hU, hJ, hQ⟩ := hG
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨m, hm⟩ := hP _ hNo inferInstance
  have : Finite (π.ker ⧸ N) := Subgroup.quotient_finite_of_isOpen _ hNo
  have hpg : IsPGroup p (π.ker ⧸ N) := IsPGroup.of_card hm
  have : DiscreteTopology (π.ker ⧸ N) := QuotientGroup.discreteTopology hNo
  let r := QuotientGroup.mk' N
  have hr : IsLocallyConstant r := (IsLocallyConstant.iff_continuous _).2 continuous_quotient_mk'
  let c : MulAut π.ker := MulAut.conjNormal (J 0 (γ 0))
  have hc : ∀ u : π.ker, (c u : E) = J 0 (γ 0) * u * (J 0 (γ 0))⁻¹ := fun u => MulAut.conjNormal_apply _ _
  have hcc : Continuous c := by
    refine continuous_induced_rng.2 ?_
    rw [show Subtype.val ∘ c = _ from funext hc]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  let w : ∀ v, π.ker := fun v => ⟨J 0 (γ 0) * (J v (γ v))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (hJ _).2.1, (hJ _).2.1, h1, h1, mul_inv_cancel]⟩
  have hw : ∀ v, (w v : E) = J 0 (γ 0) * (J v (γ v))⁻¹ := fun _ => rfl
  have r1 : ∀ v (d : (pr v).ker), J v d ∈ O → r (i v d) = 1 := fun v d h => (QuotientGroup.eq_one_iff _).2 (hN v d h)
  have key : ∀ v (d : (pr v).ker), r (c (i v d)) = r (w v) * r (i v d) * (r (w v))⁻¹ := fun v d => by
    have e1 : c (i v d) = w v * i v (MulAut.conjNormal (γ v) d * d⁻¹) * i v d * (w v)⁻¹ := by
      apply Subtype.ext
      simp only [hc, Subgroup.coe_mul, Subgroup.coe_inv, hw, ← (hJ v).2.2, MulAut.conjNormal_apply, map_mul, map_inv]
      group
    have e2 : r (i v (MulAut.conjNormal (γ v) d * d⁻¹)) = 1 := r1 v _ (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, map_mul, map_inv]
      have := O.mul_mem (h2 v) (hO.conj_mem _ (O.inv_mem (h2 v)) (J v d))
      simpa only [mul_assoc] using this)
    rw [e1, map_mul, map_mul, map_mul, e2, map_inv, mul_one]
  have hcmp : Cmp y (fun v => r.comp (i v)) (fun e => r (t e)) := fun e => by
    have h5 := congrArg r (hU.2.1 e)
    simpa only [map_mul, map_inv, map_one, MonoidHom.comp_apply] using h5
  have hu := (hU.2.2 _ hpg (fun v => r.comp (i v)) (fun e => r (t e)) (fun v => hr.comp_continuous (hU.1 v)) hcmp).unique
    (y₁ := (r, fun _ => 1)) (y₂ := (r.comp c.toMonoidHom, fun v => r (w v)))
    ⟨hr, rfl, fun v d => by simp, fun e => by simp⟩
    ⟨hr.comp_continuous hcc, ?_, key, fun e => ?_⟩
  · have e1 : r z = r (c z) := DFunLike.congr_fun (congrArg Prod.fst hu) z
    exact QuotientGroup.eq.1 e1
  · show r (w 0) = 1
    rw [show w 0 = 1 from Subtype.ext (mul_inv_cancel _), map_one]
  · obtain ⟨η, hη, a1, a2, a3⟩ := h3 e
    have hq := hQ e η hη
    have a4 : J _ η.2 ∈ O := by
      have := hO.conj_mem _ a3 (t e : E)⁻¹
      rw [← hq] at this
      simpa [mul_assoc] using this
    let a : (pr (S.vt e)).ker := ⟨η.1⁻¹ * γ _, by rw [MonoidHom.mem_ker, map_mul, map_inv, a1, h1, inv_mul_cancel]⟩
    let b : (pr (S.vo e)).ker := ⟨η.2⁻¹ * γ _, by rw [MonoidHom.mem_ker, map_mul, map_inv, a2, h1, inv_mul_cancel]⟩
    have ha : J (S.vt e) a = (J _ η.1)⁻¹ * J _ (γ (S.vt e)) := by rw [← map_inv, ← map_mul]
    have hb : J (S.vo e) b = (J _ η.2)⁻¹ * J _ (γ (S.vo e)) := by rw [← map_inv, ← map_mul]
    have ra : r (c (i _ a)) = 1 := by
      rw [key, r1 _ a (ha ▸ O.mul_mem (O.inv_mem a3) (h2 _))]; group
    have rb : r (c (i _ b)) = 1 := by
      rw [key, r1 _ b (hb ▸ O.mul_mem (O.inv_mem a4) (h2 _))]; group
    have e1 : w (S.vt e) * t e * (w (S.vo e))⁻¹ = (c (i _ a))⁻¹ * c (t e) * c (i _ b) := by
      apply Subtype.ext
      simp only [hc, Subgroup.coe_mul, Subgroup.coe_inv, hw, ← (hJ _).2.2, ha, hb, ← hq]
      group
    show r (c (t e)) = r _ * r _ * (r _)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, e1, map_mul, map_mul, map_inv, ra, rb, inv_one, one_mul, mul_one]

end
end AbsoluteGrothendieck.NodalDataConverse
