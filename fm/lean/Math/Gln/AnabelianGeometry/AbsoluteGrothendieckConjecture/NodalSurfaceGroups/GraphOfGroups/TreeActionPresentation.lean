import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.EquivariantFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CentralCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.ConnectedUniqueness

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem locallyConstant_mul_procyclic_invariant {X : Type} (J : F → X) (hJ : IsLocallyConstant J) (c : F) (h : ∀ f, J (f * c) = J f)
    (f : F) : ∀ d ∈ Cyc c, J (f * d) = J f := by
  let S : Subgroup F :=
    { carrier := {d | ∀ f, J (f * d) = J f}
      one_mem' := fun f => by rw [mul_one]
      mul_mem' := fun {a b} ha hb f => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha f => by rw [← ha (f * a⁻¹), inv_mul_cancel_right] }
  have hS : IsClosed (S : Set F) := by
    rw [show (S : Set F) = ⋂ f, {d | J (f * d) = J f} from Set.ofPred_forall _]
    exact isClosed_iInter fun f => (hJ.comp_continuous (continuous_const_mul f)).isClosed_fiber _
  exact fun d hd => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show c ∈ S from h)) hS hd f

theorem exists_equivariant_family_edge_compatible {k : ℕ} (G : CuspidalGraphOfGroups F k 0) (hS : G.Str p (nl F)) (hU : JumpMapSurjective p G) {P : Type} [Group P] {z : P}
    (hzc : z ∈ Subgroup.center P) (hzo : orderOf z = p)
    (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P) (hCmp : G.Cmp φ s) (B : Fin (G.r + 1) → F → P)
    (hl : ∀ v, IsLocallyConstant (B v)) (hd : ∀ v (f : F) (d : G.D v), B v (f * d) = B v f * φ v d)
    (he : ∀ e f, B (G.vt e) f * s e * (B (G.vo e) (f * G.t e))⁻¹ ∈ Subgroup.zpowers z) :
    ∃ B' : Fin (G.r + 1) → F → P, (∀ v, IsLocallyConstant (B' v)) ∧
      (∀ v (f : F) (d : G.D v), B' v (f * d) = B' v f * φ v d) ∧
      ∀ e f, B' (G.vo e) (f * G.t e) = B' (G.vt e) f * s e := by
  let J : Fin k → F → P := fun e f => B (G.vt e) f * s e * (B (G.vo e) (f * G.t e))⁻¹
  have hJl : ∀ e, IsLocallyConstant (J e) := fun e =>
    (hl _).comp₂ ((hl _).comp_continuous (continuous_mul_const (G.t e))) fun x y => x * s e * y⁻¹
  have hJc : ∀ e f, J e (f * G.c e) = J e f := by
    intro e f
    have h1 := hd (G.vt e) f (G.yD (Sum.inl (e, true)))
    have h2 := hd (G.vo e) (f * G.t e) (G.yD (Sum.inl (e, false)))⁻¹
    have h3 : f * G.c e * G.t e = f * G.t e * (G.y (Sum.inl (e, false)))⁻¹ := by
      rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (hS.2.1 e)]; group
    have h4 : ∀ X Y u w : P, s e * u * (s e)⁻¹ * w = 1 → X * w * s e * (Y * u⁻¹)⁻¹ = X * s e * Y⁻¹ :=
      fun X Y u w h => by rw [eq_inv_of_mul_eq_one_right h]; group
    have h5 := h2.trans (congrArg _ (map_inv (φ (G.vo e)) _))
    show B (G.vt e) (f * G.c e) * s e * (B (G.vo e) (f * G.c e * G.t e))⁻¹ = _
    rw [h3]
    exact (congrArg₂ (fun x y : P => x * s e * y⁻¹) h1 h5).trans (h4 _ _ _ _ (hCmp e))
  obtain ⟨A, hA1, hA2, hA3⟩ := hU (fun e f => ps_κ z (J e f)) (fun e => (hJl e).comp (ps_κ z))
    fun e f d h => congrArg _ (locallyConstant_mul_procyclic_invariant _ (hJl e) _ (hJc e) f d h)
  refine ⟨fun v f => ps_ι z (-A v f) * B v f, fun v => (hA1 v).comp₂ (hl v) fun a x => ps_ι z (-a) * x,
    fun v f d => ?_, fun e f => ?_⟩
  · beta_reduce
    rw [hA2 v f d d.2, hd, mul_assoc]
  · have h1 : ps_ι z (ps_κ (p := p) z (J e f)) = J e f := ps_ι_κ hzo (he e f)
    rw [← hA3] at h1
    have h2 : B (G.vt e) f * s e = J e f * B (G.vo e) (f * G.t e) := (inv_mul_cancel_right _ _).symm
    beta_reduce
    rw [mul_assoc, h2, ← h1, ← mul_assoc, ← ps_ι_add hzo]
    congr 2
    ring
end

variable (p) in
theorem pres_main : AbsoluteGrothendieck.NodalSurfaceGroup.Pres_Cut p := by
  intro F _ _ _ _ _ _ k G _ hS hC hU
  have key : ∀ (N : ℕ) (P : Type) [Group P] [Finite P], IsPGroup p P → Nat.card P = N →
      ∀ (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v, IsLocallyConstant (φ v)) →
      G.Cmp φ s → ∃ a : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧
        G.Over φ s a.1 a.2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro P _ _ hp hcard φ s hφ hCmp
    rcases subsingleton_or_nontrivial P with hP1 | hP1
    · exact ⟨(1, 1), IsLocallyConstant.of_constant _ (fun _ _ => Subsingleton.elim _ _), rfl,
        fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨z₀, hzc, hzo⟩ := ps_center hp
    have := ps_zpow_normal hzc
    have hQ : Nat.card (P ⧸ Subgroup.zpowers z₀) < N := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z₀)
      rw [Nat.card_zpowers, hzo, hcard] at h1
      have h2 : 0 < Nat.card (P ⧸ Subgroup.zpowers z₀) := Nat.card_pos
      have h3 := (Fact.out : p.Prime).two_le
      rw [h1]
      nlinarith
    obtain ⟨a, ha1, -, haO⟩ := ih _ hQ (P ⧸ Subgroup.zpowers z₀) (hp.to_quotient _) rfl
      (fun v => (QuotientGroup.mk' _).comp (φ v)) (fun e => (s e : P ⧸ Subgroup.zpowers z₀))
      (fun v => (hφ v).comp _) (fun e => by
        have := congrArg (QuotientGroup.mk' (Subgroup.zpowers z₀)) (hCmp e)
        simp only [map_mul, map_inv, map_one] at this
        simpa [MonoidHom.comp_apply] using this)
    choose B hB1 hB2 hB3 using fun v => exists_equivariant_lift₂ (QuotientGroup.mk' (Subgroup.zpowers z₀))
      (QuotientGroup.mk'_surjective _) (G.D v) (φ v) (hφ v) a.1 ha1 (a.2 v) (haO.1 v)
    obtain ⟨B', h1, h2, h3⟩ := exists_equivariant_family_edge_compatible G hS hU hzc hzo φ s hCmp B hB1 hB2 fun e f => by
      rw [← QuotientGroup.ker_mk' (Subgroup.zpowers z₀), MonoidHom.mem_ker, map_mul, map_mul, map_inv, hB3,
        hB3, map_mul, haO.2 e, QuotientGroup.mk'_apply]
      group
    exact exists_hom_of_equivariant_agree_on_edges G hC φ s B' h1 h2 h3
  intro P _ _ hp φ s hφ hCmp
  obtain ⟨a, ha⟩ := key _ P hp rfl φ s hφ hCmp
  exact ⟨a, ha, fun a' ha' => over_unique_of_connected G hC φ s a' a ha'.1 ha.1 ha'.2.1 ha.2.1 ha'.2.2 ha.2.2⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
