import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
section
variable {G : Type} [Group G] {H : Subgroup G}
def cosetCocycle₂ (γ : G) (c : G ⧸ H) : H := ⟨(γ • c).out⁻¹ * (γ * c.out), QuotientGroup.eq.1 (by
  rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq'])⟩
theorem cosetCocycle_mul (γ δ : G) (c : G ⧸ H) : cosetCocycle₂ (γ * δ) c = cosetCocycle₂ γ (δ • c) * cosetCocycle₂ δ c := Subtype.ext (by simp [cosetCocycle₂, mul_smul, mul_assoc])
theorem cosetCocycle_one₂ (c : G ⧸ H) : cosetCocycle₂ 1 c = 1 := Subtype.ext (by simp [cosetCocycle₂])
variable (H) in
def cosetSubgroupPart (a : G) : H := ⟨(a : G ⧸ H).out⁻¹ * a, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩
theorem cosetCocycle_mul_cosetSubgroupPart (γ a : G) : cosetCocycle₂ γ (a : G ⧸ H) * cosetSubgroupPart H a = cosetSubgroupPart H (γ * a) := Subtype.ext (by simp [cosetCocycle₂, cosetSubgroupPart, mul_assoc])
theorem cosetSubgroupPart_mul (a : G) (γ : H) : cosetSubgroupPart H (a * γ) = cosetSubgroupPart H a * γ := Subtype.ext (by simp [cosetSubgroupPart, mul_assoc])
end
section
variable {k G I : Type} [Field k] [Group G] [Finite G] [Finite I] (N : I → CoordinatisedFunctionField k) (H : I → Subgroup G) (ρ : ∀ v, H v →* ((N v).F ≃ₐ[RatFunc k] (N v).F))
abbrev inducedCurve : NodalCurve k := { V := Σ v, G ⧸ H v, H := Empty, v := Fintype.ofFinite _, C := fun w => N w.1, nd := Empty.elim, inj := fun a => a.elim, ι := id, inv := fun a => a.elim }
def inducedCurveAlgHom (γ : G) : (inducedCurve N H).Fn →ₐ[RatFunc k] (inducedCurve N H).Fn :=
  Pi.algHom _ _ fun w => ((ρ w.1 (cosetCocycle₂ γ⁻¹ w.2)⁻¹ : _ ≃ₐ[RatFunc k] _) : (N w.1).F →ₐ[RatFunc k] (N w.1).F).comp (Pi.evalAlgHom _ (fun w : (inducedCurve N H).V => (N w.1).F) ⟨w.1, γ⁻¹ • w.2⟩)
theorem inducedCurveAlgHom_apply (γ : G) (f : (inducedCurve N H).Fn) v c : inducedCurveAlgHom N H ρ γ f ⟨v, c⟩ = ρ v (cosetCocycle₂ γ⁻¹ c)⁻¹ (f ⟨v, γ⁻¹ • c⟩) := rfl
theorem inducedCurveAlgHom_mul (γ δ : G) f : inducedCurveAlgHom N H ρ (γ * δ) f = inducedCurveAlgHom N H ρ γ (inducedCurveAlgHom N H ρ δ f) := funext fun ⟨v, c⟩ => by
  rw [inducedCurveAlgHom_apply, inducedCurveAlgHom_apply, inducedCurveAlgHom_apply, mul_inv_rev, cosetCocycle_mul, mul_inv_rev, map_mul, mul_smul]; rfl
theorem inducedCurveAlgHom_one f : inducedCurveAlgHom N H ρ 1 f = f := funext fun ⟨v, c⟩ => by
  rw [inducedCurveAlgHom_apply, inv_one, cosetCocycle_one₂, inv_one, map_one, one_smul]; rfl
def inducedFunctionAction : G →* ((inducedCurve N H).Fn ≃ₐ[RatFunc k] (inducedCurve N H).Fn) := MonoidHom.mk' (fun γ => AlgEquiv.ofAlgHom (inducedCurveAlgHom N H ρ γ) (inducedCurveAlgHom N H ρ γ⁻¹)
  (AlgHom.ext fun f => (inducedCurveAlgHom_mul N H ρ _ _ f).symm.trans (by rw [mul_inv_cancel]; exact inducedCurveAlgHom_one N H ρ f))
  (AlgHom.ext fun f => (inducedCurveAlgHom_mul N H ρ _ _ f).symm.trans (by rw [inv_mul_cancel]; exact inducedCurveAlgHom_one N H ρ f))) fun γ δ => AlgEquiv.ext (inducedCurveAlgHom_mul N H ρ γ δ)
theorem inducedFunctionAction_apply (γ : G) (f : (inducedCurve N H).Fn) v c : inducedFunctionAction N H ρ γ f ⟨v, γ • c⟩ = ρ v (cosetCocycle₂ γ c) (f ⟨v, c⟩) := by
  refine (inducedCurveAlgHom_apply N H ρ γ f v _).trans ?_
  rw [inv_eq_of_mul_eq_one_right (a := cosetCocycle₂ γ⁻¹ (γ • c)) (b := cosetCocycle₂ γ c) (by rw [← cosetCocycle_mul, inv_mul_cancel, cosetCocycle_one₂]), inv_smul_smul]
def placeComapAlgEquiv₅ {M : CoordinatisedFunctionField k} (σ : M.F ≃ₐ[RatFunc k] M.F) (P : M.FunctionFieldPlace) : M.FunctionFieldPlace := ⟨P.1.comap (σ : M.F →+* M.F), fun a => by
  show σ _ ∈ P.1
  rw [IsScalarTower.algebraMap_apply k (RatFunc k), AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]; exact P.2.1 a, fun h => P.2.2 (eq_top_iff.2 fun y _ => by
    have : σ.symm y ∈ P.1.comap (σ : M.F →+* M.F) := by rw [h]; trivial
    simpa using this)⟩
def inducedPointAction : G →* Equiv.Perm (inducedCurve N H).Pt := MonoidHom.toHomPerm
  { toFun := fun γ z => ⟨⟨z.1.1, γ • z.1.2⟩, placeComapAlgEquiv₅ (M := N z.1.1) (ρ _ (cosetCocycle₂ γ z.1.2)⁻¹) z.2⟩
    map_one' := funext fun ⟨⟨v, c⟩, P⟩ => by
      show (⟨⟨v, (1 : G) • c⟩, placeComapAlgEquiv₅ (M := N v) (ρ _ (cosetCocycle₂ 1 c)⁻¹) P⟩ : (inducedCurve N H).Pt) = ⟨⟨v, c⟩, P⟩
      rw [cosetCocycle_one₂, inv_one, map_one, one_smul]; rfl
    map_mul' := fun γ δ => funext fun ⟨⟨v, c⟩, P⟩ => by
      show (⟨⟨v, (γ * δ) • c⟩, placeComapAlgEquiv₅ (M := N v) (ρ _ (cosetCocycle₂ (γ * δ) c)⁻¹) P⟩ : (inducedCurve N H).Pt) = _
      rw [cosetCocycle_mul, mul_inv_rev, map_mul, mul_smul]; rfl }
end
theorem existsUnnodedCoverLayer_of_vertexFunctionFields (ka : EmbeddedFunctionFieldPlaces) (kb : VertexFunctionFields) : ExistsUnnodedCoverLayer := by
  intro p _ _ Q G _ _ _ _ _ _ _ g h r x hp hl S
  choose N e H ρ tx rg hH hρ _ using fun v => (kb p Q G g h r x hp hl S v).2.2.2.2
  let em : ∀ (f : Q) v, (N v).F →ₐ[Qb p] S.X.Ω := fun f v => (e v).comp ((ρ v (cosetSubgroupPart (H v) (r f))⁻¹).restrictScalars (Qb p) : _ →ₐ[Qb p] _)
  have ea : ∀ f v z, em f v z = e v (ρ v (cosetSubgroupPart (H v) (r f))⁻¹ z) := fun _ _ _ => rfl
  obtain ⟨V0, h0, -⟩ := PP_singleton_nonempty S.tr 0
  have ex : ∀ f v V, ∃ P : (N v).FunctionFieldPlace, IsPlaceTrivialOnConstants ℚ_[p] V → Ovp (em f v) V P := fun f v V => by
    by_cases hV : IsPlaceTrivialOnConstants ℚ_[p] V
    · exact ((ka p S.X _ (em f v)).1 V hV).exists.imp fun _ a _ => a
    · exact ((ka p S.X _ (em f v)).1 V0 h0).exists.imp fun _ _ a => (hV a).elim
  choose pt hpt using ex
  refine ⟨⟨inducedCurve N H, MulAction.toPermHom G (Σ v, G ⧸ H v), inducedPointAction N H ρ, inducedFunctionAction N H ρ, fun _ _ => rfl, ?_, ?_, fun f v => ⟨v, r f⟩, em, fun f v V => ⟨⟨v, r f⟩, pt f v V⟩, ?_, ?_, ?_, ?_, ?_,
    fun f v V hV w => hpt f v V hV _, ?_⟩⟩
  · rintro γ f ⟨v, c⟩
    exact (inducedFunctionAction_apply N H ρ γ f v c).congr_left.trans (map_eq_zero _)
  · rintro γ f ⟨⟨v, c⟩, P⟩
    show ρ v (cosetCocycle₂ γ c)⁻¹ (inducedFunctionAction N H ρ γ f ⟨v, γ • c⟩) ∈ P.1 ↔ _
    rw [inducedFunctionAction_apply, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  · rintro ⟨v, ⟨c⟩⟩
    obtain ⟨f, rfl⟩ := hl.1 c
    exact ⟨f, v, rfl⟩
  · intro f v f' v'
    constructor
    · intro a
      obtain rfl : v = v' := congrArg Sigma.fst a
      obtain ⟨s, hs, b⟩ := (hH v _).1 (QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj a).2).symm)
      exact ⟨rfl, s, hs, by rw [map_mul, b, mul_inv_cancel_left]⟩
    · rintro ⟨rfl, s, hs, b⟩
      exact congrArg (Sigma.mk v) (QuotientGroup.eq.2 ((hH v _).2 ⟨s, hs, by rw [b, map_mul, inv_mul_cancel_left]⟩)).symm
  · intro f v
    exact (congrArg (e v) (AlgEquiv.commutes _ _)).trans (tx v)
  · intro f v z
    rw [← rg]
    exact ⟨fun ⟨y, a⟩ => ⟨_, a⟩, fun ⟨y, a⟩ => ⟨(ρ v (cosetSubgroupPart (H v) (r f))⁻¹).symm y, (congrArg (e v) (AlgEquiv.apply_symm_apply _ _)).trans a⟩⟩
  · intro w f f' v s hs a
    have m := (hH v _).2 ⟨s, hs, rfl⟩
    show s (em f v (w ⟨v, r f⟩)) = em f' v (w ⟨v, r f'⟩)
    rw [ea, ea, ← hρ v s hs ⟨_, m⟩ rfl, a, map_mul r, QuotientGroup.mk_mul_of_mem _ m, ← AlgEquiv.mul_apply, ← map_mul, cosetSubgroupPart_mul _ ⟨_, m⟩, mul_inv_rev, mul_inv_cancel_left]
  · intro q w f v
    show em f v (inducedCurveAlgHom N H ρ (r q) w ⟨v, r f⟩) = em (q⁻¹ * f) v (w ⟨v, r (q⁻¹ * f)⟩)
    rw [ea, ea, inducedCurveAlgHom_apply, ← AlgEquiv.mul_apply, ← map_mul, ← mul_inv_rev, cosetCocycle_mul_cosetSubgroupPart, map_mul r, map_inv r]; rfl
end ProPGrothendieck.NodalCurveReduction
