import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.FieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem z0_desc_atEveryPrime {c : Prop} (hI : IsomOverOpenSubgroupFromFieldsAtEveryPrime p c) : GroupActionDescentToFieldAtEveryPrime p c := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε Γ _ pr κ hX ho hn h3 hκ
  have k := fun e : Γ => hI hp G1 F ρ1 g n x M b S π a ε G1 F ρ1 g n x M b S π a ε (pr e) (κ e) hX hX ho ho hn h3 h3
    (hκ e).1 (hκ e).2
  choose ψ Ψ k1 k2 using fun e => (k e).1
  choose G hG using fun e => exists_kernelField_equiv_of_induces (k2 e)
  let ac : Γ →* RingAut (KernelFixedField₃ π) := MonoidHom.mk' G fun e f => RingEquiv.ext fun z => Subtype.ext (by
    show (G (e * f) z : AlgebraicClosure M) = (G e (G f z) : KernelFixedField₃ π)
    rw [hG, hG, hG]
    have t := induces_trans (k2 f) (k2 e)
    have t2 : (κ f).trans (κ e) = κ (e * f) := by rw [map_mul]; rfl
    rw [t2] at t
    exact (k (e * f)).2 _ _ _ _ (k1 _) (k2 _) (fun s => by
      rw [RingEquiv.trans_apply, k1 f s, k1 e, map_mul]; rfl) t z)
  have u : ∀ (e : Γ) (ψ1 : M ≃+* M) (Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ1 →
      Ind π π ψ1 Ψ1 (κ e) → ∀ z : KernelFixedField₃ π, ((ac e z : KernelFixedField₃ π) : AlgebraicClosure M) = Ψ1 z := fun e ψ1 Ψ1 l1 l2 z =>
    (hG e z).trans ((k e).2 _ _ _ _ (k1 e) (k2 e) l1 l2 z)
  refine ⟨ac, fun e => ⟨ψ e, Ψ e, k1 e, k2 e⟩, u, fun hc z => ?_⟩
  obtain ⟨G3, H0, s, ρ3, ρ, a1, a5, a11, a12, a13⟩ := z0_sec hX ho
  obtain ⟨a8, a9, a10⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨⟨a0, ha0⟩, pl⟩ := ProPCurveIsomorphisms.place_stabilisers_holds p M F n x b S π ε a8 a9 a10
  obtain ⟨N, n1, -, n3⟩ := (pl a0 ha0).2.1 z
  obtain ⟨U, u1, u2⟩ := a11.2.2 z
  obtain ⟨H, h1, h2⟩ := CurveSurfaceGroup.w86_Inn G3 F ρ3 (ρ1.comp (Subgroup.inclusion a1)) N a5.2.1
    (hc.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)) (fun τ => by
      obtain ⟨-, w, hw⟩ := a13 τ (Subgroup.inclusion a1 τ) rfl
      exact ⟨w⁻¹, fun v => by rw [hw]; simp [mul_assoc]⟩) n1
  refine ⟨N, H.map G3.subtype ⊓ U, n1, (a5.1.isOpenMap_subtype_val _ h1).inter u1, fun e τ w hw hU he hk => ?_⟩
  obtain ⟨⟨τ3, t1, t2⟩, t3⟩ := hU
  have t4 : (τ3 : padicAbsGaloisGroup p) = τ := t2.trans he
  obtain ⟨w', hw', t5⟩ := h2 τ3 t1
  have t6 : Subgroup.inclusion a1 τ3 = τ := Subtype.ext t4
  have t7 : Ind π π (a τ) (s τ3) (ρ3 τ3) := ⟨(a13 τ3 τ t4).1, a12 τ3⟩
  obtain ⟨δ, d1, d2⟩ := exists_induces_trans_of_conj (φ1 := κ e) a8.2.1 t7 (w * w') fun v => by
    rw [hk, ← t6]
    have := t5 v
    rw [MonoidHom.comp_apply] at this
    rw [this]
    simp [mul_assoc]
  apply Subtype.ext
  rw [u e _ _ (fun c0 => by rw [he]; exact (hX.2.2.2.2.2.2.2.1 τ).1 c0) d2]
  show δ (s τ3 z) = z
  rw [u2 τ3 (t4 ▸ he ▸ t3), ← ha0, d1, n3 _ (N.mul_mem hw hw')]

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
