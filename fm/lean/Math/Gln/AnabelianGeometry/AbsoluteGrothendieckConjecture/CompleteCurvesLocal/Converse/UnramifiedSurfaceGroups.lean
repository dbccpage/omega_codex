import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rel_nil_eq_prod_commutators {G : Type} [Group G] {g : ℕ} (α β : Fin g → G) (x : Fin 0 → G) :
    rel α β x = (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod := by
  simp [rel]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem surfSys_of_pre {g : ℕ} {α β : Fin g → F} {x : Fin 0 → F} (h : CurveSurfaceGroup.Pre p α β x) (hg : 2 ≤ g) :
    SurfSys p ⊤ g (fun i => ⟨α i, Subgroup.mem_top _⟩) (fun i => ⟨β i, Subgroup.mem_top _⟩) := by
  refine ⟨hg, ?_, fun P _ _ hP a b hr => ?_⟩
  · apply (⊤ : Subgroup F).subtype_injective
    rw [map_list_prod, List.map_ofFn, map_one]
    have h1 := h.1
    rw [rel_nil_eq_prod_commutators] at h1
    simpa [Function.comp_def] using h1
  · obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P hP a b Fin.elim0 (by rw [rel_nil_eq_prod_commutators, hr])
    refine ⟨t.comp (⊤ : Subgroup F).subtype, ⟨h0.comp_continuous continuous_subtype_val, ha, hb⟩, ?_⟩
    rintro t1 ⟨k0, ka, kb⟩
    have := hu (t1.comp ((MonoidHom.id F).codRestrict ⊤ fun _ => Subgroup.mem_top _))
      ⟨k0.comp_continuous (continuous_id.subtype_mk _), ka, kb, fun c => c.elim0⟩
    rw [← this]
    rfl

theorem pre_of_surfSys {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (h : SurfSys p ⊤ g a b) :
    CurveSurfaceGroup.Pre p (fun i => (a i : F)) (fun i => (b i : F)) (nil F) := by
  refine ⟨?_, fun P _ _ hP α β ξ hr => ?_⟩
  · have h1 := congrArg (⊤ : Subgroup F).subtype h.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h1
    rw [rel_nil_eq_prod_commutators]
    simpa [Function.comp_def] using h1
  · rw [rel_nil_eq_prod_commutators] at hr
    obtain ⟨t, ⟨h0, ha, hb⟩, hu⟩ := h.2.2 P hP α β hr
    refine ⟨t.comp ((MonoidHom.id F).codRestrict ⊤ fun _ => Subgroup.mem_top _),
      ⟨h0.comp_continuous (continuous_id.subtype_mk _), ha, hb, fun c => c.elim0⟩, ?_⟩
    rintro t1 ⟨k0, ka, kb, -⟩
    have := hu (t1.comp (⊤ : Subgroup F).subtype) ⟨k0.comp_continuous continuous_subtype_val, ka, kb⟩
    rw [← this]
    rfl

theorem locallyConstant_hom_ext_of_generators {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : CurveSurfaceGroup.Pre p α β x)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t1 t2 : F →* P)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (ha : ∀ i, t1 (α i) = t2 (α i))
    (hb : ∀ i, t1 (β i) = t2 (β i)) (hx : ∀ c, t1 (x c) = t2 (x c)) : t1 = t2 := by
  have hr : rel (fun i => t2 (α i)) (fun i => t2 (β i)) (fun c => t2 (x c)) = 1 := by
    rw [← as_rel_map, hM.1, map_one]
  exact (hM.2 P hP _ _ _ hr).unique ⟨h1, ha, hb, hx⟩ ⟨h2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

abbrev SurfaceRelationSolutions (P : Type) [Group P] (g : ℕ) : Type :=
  {r : (Fin g → P) × (Fin g → P) // rel r.1 r.2 (nil P) = 1}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem exists_injective_surfaceRelationSolutions {g g' : ℕ} {α β : Fin g → F} {α' β' : Fin g' → E} (h : CurveSurfaceGroup.Pre p α β (nil F))
    (h' : CurveSurfaceGroup.Pre p α' β' (nil E)) (q : E →* F) (hq : Continuous q) (hs : Function.Surjective q)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) : ∃ u : SurfaceRelationSolutions P g → SurfaceRelationSolutions P g', Function.Injective u ∧
      ∀ r : SurfaceRelationSolutions P g, ∃ t : F →* P, IsLocallyConstant t ∧ (∀ i, t (q (α' i)) = (u r).1.1 i) ∧
        ∀ i, t (q (β' i)) = (u r).1.2 i := by
  choose T h0 ha hb _hx using fun r : SurfaceRelationSolutions P g => (h.2 P hP r.1.1 r.1.2 (nil P) r.2).exists
  refine ⟨fun r => ⟨(fun i => T r (q (α' i)), fun i => T r (q (β' i))), ?_⟩, fun r r' e => ?_,
    fun r => ⟨T r, h0 r, fun _ => rfl, fun _ => rfl⟩⟩
  · have := as_rel_map ((T r).comp q) α' β' (nil E)
    rw [h'.1, map_one, rel_nil_eq_prod_commutators] at this
    rw [rel_nil_eq_prod_commutators]
    exact this.symm
  · have e1 := congrArg (fun w : SurfaceRelationSolutions P g' => w.1.1) e
    have e2 := congrArg (fun w : SurfaceRelationSolutions P g' => w.1.2) e
    have e3 := locallyConstant_hom_ext_of_generators h' hP ((T r).comp q) ((T r').comp q) ((h0 r).comp_continuous hq) ((h0 r').comp_continuous hq)
      (congrFun e1) (congrFun e2) (fun c => c.elim0)
    have e4 : ∀ y : F, T r y = T r' y := fun y => by
      obtain ⟨z, rfl⟩ := hs y
      exact DFunLike.congr_fun e3 z
    exact Subtype.ext (Prod.ext (funext fun i => by rw [← ha, ← ha, e4]) (funext fun i => by rw [← hb, ← hb, e4]))

theorem card_surfaceRelationSolutions (P : Type) [CommGroup P] (g : ℕ) : Nat.card (SurfaceRelationSolutions P g) = Nat.card P ^ g * Nat.card P ^ g := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun r => by
    rw [rel_nil_eq_prod_commutators]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    rw [mul_comm (r.1 j) (r.2 j)]
    group), Nat.card_prod, Nat.card_fun, Nat.card_fin]

variable (p) in
theorem unramifiedQuotientGenusBound_holds : QuotientBoundByGenus p := by
  intro hp M _ _ _ _ _ F _ _ _ _ _ _ g a b π _ hS hc hs hin
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨⟨ε, hε⟩, ⟨E, _, _, _, _, _, _, π0, hπ⟩, -⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  obtain ⟨-, α, β, x, -, h', -⟩ := curveGroupMarkedType_holds p hp M (AlgebraicClosure M) E π0 ∅ ε 0 Fin.elim0 (nil E) hπ hε
    ⟨fun c => c.elim0, fun V => by simp, fun c => c.elim0⟩
  obtain rfl : x = nil E := Subsingleton.elim _ _
  obtain ⟨q, hq, hqπ⟩ := as_lift π0 π hπ.1 hπ.2.1 hc fun γ h => hin γ ((fixesMaxProPUnramifiedOutside_iff₂ _ γ).2 ((hπ.2.2 γ).1 h))
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hs y
    exact ⟨π0 δ, hqπ δ⟩
  have hle : g ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M := by
    obtain ⟨u, hu, -⟩ := exists_injective_surfaceRelationSolutions (pre_of_surfSys hS) h' q hq hqs _ as_zmodp
    have h1 := Nat.card_le_card_of_injective u hu
    rw [card_surfaceRelationSolutions, card_surfaceRelationSolutions, ← pow_add, ← pow_add, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h1
    omega
  refine ⟨hle, fun hge γ hγ N hN hO he hI => ?_⟩
  obtain rfl : g = FunctionFieldAdelesRiemannRoch.gen (Qb p) M := le_antisymm hle hge
  have : Finite (GaM M ⧸ N) := N.quotient_finite_of_isOpen hO
  have : DiscreteTopology (GaM M ⧸ N) := QuotientGroup.discreteTopology hO
  have hP : IsPGroup p (GaM M ⧸ N) := by
    obtain ⟨e, he⟩ := he
    exact IsPGroup.of_card (n := e) he
  obtain ⟨t0, ht0, ht0π⟩ := as_lift π0 (QuotientGroup.mk' N) hπ.1 hπ.2.1 QuotientGroup.continuous_mk fun δ h =>
    (QuotientGroup.eq_one_iff δ).2 ((fixesMaxProPUnramifiedOutside_iff₂ _ δ).2 ((hπ.2.2 δ).1 h) N hN hO he hI)
  obtain ⟨u, hu, hut⟩ := exists_injective_surfaceRelationSolutions (pre_of_surfSys hS) h' q hq hqs _ hP
  obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.1 hu ⟨(fun i => t0 (α i), fun i => t0 (β i)), by
    have := as_rel_map t0 α β (nil E)
    rw [h'.1, map_one, rel_nil_eq_prod_commutators] at this
    rw [rel_nil_eq_prod_commutators]
    exact this.symm⟩
  obtain ⟨t, k0, ka, kb⟩ := hut r
  rw [hr] at ka kb
  have e := locallyConstant_hom_ext_of_generators h' hP (t.comp q) t0 (k0.comp_continuous hq) ((IsLocallyConstant.iff_continuous _).2 ht0) ka kb
    (fun c => c.elim0)
  have h1 := ht0π γ
  rw [← e, MonoidHom.comp_apply, hqπ, hγ, map_one] at h1
  exact (QuotientGroup.eq_one_iff γ).1 h1.symm

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
