import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)

@[ext] structure functionWreath (H A : Type) where
  l : H → A
  r : H

section
variable {H A : Type} [Group H] [AddCommGroup A]
instance functionWreath_instMul : Mul (functionWreath H A) := ⟨fun a b => ⟨fun x => a.l x + b.l (x * a.r), a.r * b.r⟩⟩
instance functionWreath_one : One (functionWreath H A) := ⟨⟨0, 1⟩⟩
instance functionWreath_instInv : Inv (functionWreath H A) := ⟨fun a => ⟨fun x => - a.l (x * a.r⁻¹), a.r⁻¹⟩⟩
@[simp] theorem functionWreath_mul_l (a b : functionWreath H A) (x : H) : (a * b).l x = a.l x + b.l (x * a.r) := rfl
@[simp] theorem functionWreath_mul_r (a b : functionWreath H A) : (a * b).r = a.r * b.r := rfl
@[simp] theorem functionWreath_one_left (x : H) : (1 : functionWreath H A).l x = 0 := rfl
@[simp] theorem functionWreath_one_right : (1 : functionWreath H A).r = 1 := rfl
@[simp] theorem functionWreath_inv_l (a : functionWreath H A) (x : H) : (a⁻¹).l x = - a.l (x * a.r⁻¹) := rfl
@[simp] theorem functionWreath_inv_r (a : functionWreath H A) : (a⁻¹).r = a.r⁻¹ := rfl
instance functionWreath_instGroup : Group (functionWreath H A) := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp [add_assoc, mul_assoc]) (fun a => by ext <;> simp) (fun a => by ext <;> simp)
def functionWreathEquivProd : functionWreath H A ≃ (H → A) × H := ⟨fun a => (a.l, a.r), fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩
def functionWreathProj : functionWreath H A →* H := ⟨⟨fun a => a.r, rfl⟩, fun _ _ => rfl⟩
def functionWreathInr : H →* functionWreath H A := ⟨⟨fun h => ⟨0, h⟩, rfl⟩, fun a b => by ext <;> simp⟩
@[simp] theorem functionWreathInr_l (h x : H) : (functionWreathInr h : functionWreath H A).l x = 0 := rfl
@[simp] theorem functionWreathInr_r (h : H) : (functionWreathInr h : functionWreath H A).r = h := rfl
@[simp] theorem functionWreathProj_ap (a : functionWreath H A) : functionWreathProj a = a.r := rfl
end

theorem exists_locallyConstant_coboundary_eq (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k 0)
    (hS : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1) (hP : G.Pres p)
    (H : Type) [Group H] [Finite H] (hH : IsPGroup p H) (π : F →* H) (hπ : IsLocallyConstant π)
    (τ : Fin k → H → ZMod p) (hτ : ∀ i x, τ i (x * π (G.c i)) = τ i x) :
    ∃ φ : Fin (G.r + 1) → F → ZMod p, (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v f, ∀ d ∈ G.D v, φ v (f * d) = φ v f) ∧
      ∀ i f, φ (G.vo i) (f * G.t i) - φ (G.vt i) f = τ i (π f) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Finite (functionWreath H (ZMod p)) := Finite.of_equiv _ functionWreathEquivProd.symm
  have hW : IsPGroup p (functionWreath H (ZMod p)) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hH
    refine IsPGroup.of_card (n := Nat.card H + n) ?_
    rw [Nat.card_congr functionWreathEquivProd, Nat.card_prod, Nat.card_fun, Nat.card_zmod, pow_add, ← hn]
  have hl : ∀ v, IsLocallyConstant (π.comp (G.D v).subtype) := fun v => hπ.comp_continuous continuous_subtype_val
  have hR : ∀ e, π (G.t e) * π (G.y (Sum.inl (e, false))) * (π (G.t e))⁻¹ * π (G.y (Sum.inl (e, true))) = 1 := fun e => by
    simpa using congrArg π (hS e)
  obtain ⟨⟨ψ, q⟩, ⟨h1, h2, h3, h4⟩, -⟩ := hP (functionWreath H (ZMod p)) hW (fun v => functionWreathInr.comp (π.comp (G.D v).subtype))
    (fun e => ⟨τ e, π (G.t e)⟩) (fun v => (hl v).comp functionWreathInr) (fun e => by
      have := hR e
      ext x
      · have h := hτ e (x * (π (G.t e) * π (G.y (Sum.inl (e, false)))) * (π (G.t e))⁻¹)
        have h' : x * (π (G.t e) * π (G.y (Sum.inl (e, false)))) * (π (G.t e))⁻¹ * π (G.c e) = x := by
          rw [MarkedGraphOfGroups.CuspidalGraphOfGroups.c, mul_assoc x, mul_assoc x, this, mul_one]
        rw [h'] at h
        simp [MarkedGraphOfGroups.CuspidalGraphOfGroups.yD, ← h]
      · simpa [MarkedGraphOfGroups.CuspidalGraphOfGroups.yD] using this)
  obtain ⟨a, -, ha⟩ := hP H hH (fun v => π.comp (G.D v).subtype) (fun e => π (G.t e)) hl (fun e => hR e)
  have e1 := ha (π, fun _ => 1) ⟨hπ, rfl, fun v d => by simp, fun e => by simp⟩
  have e2 := ha (functionWreathProj.comp ψ, fun v => (q v).r) ⟨h1.comp functionWreathProj, congrArg functionWreath.r h2,
    fun v d => congrArg functionWreath.r (h3 v d), fun e => congrArg functionWreath.r (h4 e)⟩
  have e3 := e2.trans e1.symm
  have hψ : ∀ f, (ψ f).r = π f := fun f => DFunLike.congr_fun (congrArg Prod.fst e3) f
  have hq : ∀ v, (q v).r = 1 := fun v => congrFun (congrArg Prod.snd e3) v
  refine ⟨fun v f => (ψ f * q v).l 1, fun v => h1.comp fun a => (a * q v).l 1, fun v f d hd => ?_, fun i f => ?_⟩
  · have := h3 v ⟨d, hd⟩
    dsimp only at this ⊢
    rw [map_mul, this, mul_assoc, inv_mul_cancel_right, ← mul_assoc, functionWreath_mul_l]
    simp
  · have := h4 i
    dsimp only at this ⊢
    rw [map_mul, this, mul_assoc, inv_mul_cancel_right, ← mul_assoc, functionWreath_mul_l]
    simp [hψ, hq]

theorem su_holds₃ : SU := by
  intro p _ F _ _ _ _ _ _ k G hF hS hP σ hσ hc
  have hO : IsOpen {n : F | ∀ i f, σ i (f * n) = σ i f} := by
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    have h1 : IsLocallyConstant fun z : F × F => σ i (z.1 * z.2) - σ i z.1 :=
      ((hσ i).comp_continuous continuous_mul).sub ((hσ i).comp_continuous continuous_fst)
    have h2 := isClosedMap_snd_of_compactSpace _ (h1 {0}).isClosed_compl
    convert h2.isOpen_compl using 1
    ext n
    simp [sub_eq_zero]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (by simp)
  have ho : IsOpen (N.toSubgroup : Set F) := N.isOpen'
  haveI : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ ho
  haveI : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology ho
  obtain ⟨n, hn⟩ := hF N.toSubgroup ho inferInstance
  have key : ∀ i f, σ i (QuotientGroup.mk' N.toSubgroup f).out = σ i f := fun i f => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup f
    rw [QuotientGroup.mk'_apply, hh]
    exact hN h.2 i f
  obtain ⟨φ, h1, h2, h3⟩ := exists_locallyConstant_coboundary_eq p F k G hS.2.1 hP (F ⧸ N.toSubgroup) (IsPGroup.of_card hn) (QuotientGroup.mk' _)
    ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (fun i x => σ i x.out) (fun i x => by
      obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective _ x
      rw [← map_mul, key, key, hc])
  exact ⟨φ, h1, h2, fun i f => (h3 i f).trans (key i f)⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
