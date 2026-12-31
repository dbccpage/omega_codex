import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Unique
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.FunctionFieldIsomorphisms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Uniqueness
open Filter Topology Cusps Descent.Models
open Forms.Rigidity (RiemannExistence)
open AnabelianReciprocityLaw (Extension)

variable {p : ℕ} {K : Type} [Field K] {X : Extension K} {M M' M'' : PuncturedModel p X K}

variable (M M') in
structure IsModelIso (α : FieldIso M.C M'.C) : Prop where
  constants : ∀ c, α.lift (M.θ c) = M'.θ c
  galois : ∀ s, M'.f (α.galois s) = M.f s

variable {α : FieldIso M.C M'.C}

theorem IsModelIso.symm (h : IsModelIso M M' α) : IsModelIso M' M α.symm :=
  ⟨fun c => α.lift.symm_apply_eq.2 (h.constants c).symm, fun s => by rw [← h.galois, α.galois_symm]⟩

theorem IsModelIso.trans {β : FieldIso M'.C M''.C} (h : IsModelIso M M' α) (h' : IsModelIso M' M'' β) :
    IsModelIso M M'' (α.trans β) :=
  ⟨fun c => (congrArg β.lift (h.constants c)).trans (h'.constants c), fun s => by rw [α.galois_trans, h'.galois, h.galois]⟩

variable [Fact p.Prime] (hX : IsProHyperbolic p X)
include hX

theorem IsModelIso.matchesCusps (h : IsModelIso M M' α) : AnabelianReciprocityLaw.Complements.MatchesCusps α.base := fun v top hK => by
  obtain ⟨V, hV, rfl⟩ := M'.C.exists_place_over v top hK
  have below : (V.comap (algebraMap M'.C.F M'.C.Ω)).comap (α.base : M.C.F →+* M'.C.F) =
      (V.comap α.lift.toRingHom).comap (algebraMap M.C.F M.C.Ω) :=
    SetLike.ext fun a => iff_of_eq (congrArg (· ∈ V) (α.lift_algebraMap a).symm)
  rw [below, M.mem_cusps_iff hX.bot_notMem (α.comap_mem_places hV), M'.mem_cusps_iff hX.bot_notMem hV]
  refine iff_of_eq (congrArg (· ≠ ⊥) (Subgroup.ext fun e => ?_))
  simp only [Subgroup.mem_map, α.galois_surjective.exists, α.galois_mem_inertiaGroup, h.galois]

variable [NumberField K]

variable (M) in
theorem exists_cover : ∃ (Y : PuncturedCover p X (AlgebraicClosure K)) (_ : Algebra Y.E M.C.Ω), M.IsCover Y.E ∧
    (∀ c, algebraMap Y.E M.C.Ω (algebraMap _ Y.E c) = M.θ c) ∧ Y.HasAction ∧ ∀ s, ∃ ε,
      Y.IsSymmetry (X.proj (M.f s)).toRingEquiv (M.f s) ε ∧ ∀ y, algebraMap Y.E M.C.Ω (ε y) = s (algebraMap Y.E M.C.Ω y) := by
  obtain ⟨Y, _, h, hj⟩ := M.exists_cover hX ⟨M.θ, M.θ_algebraMap⟩
  have act (s) := h.exists_isSymmetry hj (s := s) (σ := (X.proj (M.f s)).toRingEquiv) fun c => (M.proj_apply s c).symm
  refine ⟨Y, _, h, hj, fun S => ?_, act⟩
  rw [← map_one M.f]
  refine (M.f.isOpenMap_of_sigmaCompact M.surjective M.continuous).nhds_le 1 <| eventually_map.2 ?_
  filter_upwards [S.eventually_all.2 fun y _ =>
    (stabilizer_isOpen_of_isIntegral (K := M.C.F) (algebraMap Y.E M.C.Ω y)).eventually_mem (one_mem _)] with s hs
  exact (act s).imp fun ε hε => ⟨hε.1, fun y hy => (algebraMap Y.E M.C.Ω).injective ((hε.2 y).trans (hs y hy))⟩

variable [RiemannExistence]

theorem IsModelIso.fixes_functionField {α : FieldIso M.C M.C} (hα : IsModelIso M M α) (a : M.C.F) : α.base a = a := by
  obtain ⟨Y, _, h, const, -⟩ := exists_cover M hX
  have inj := (algebraMap Y.E M.C.Ω).injective
  have restrict {β : FieldIso M.C M.C} (hβ : IsModelIso M M β) :
      ∃ ψ : Y.E →+* Y.E, ∀ y, algebraMap Y.E M.C.Ω (ψ y) = β.lift (algebraMap Y.E M.C.Ω y) :=
    exists_comp_eq (β.lift.toRingHom.comp (algebraMap Y.E M.C.Ω)) fun y => h.mem_range _ fun s hs one =>
      β.lift.symm_apply_eq.1 (h.apply_eq ⟨β.symm.galois_mem_geometric hs, (hβ.symm.galois s).trans one⟩ y)
  obtain ⟨ψ, hψ⟩ := restrict hα
  obtain ⟨χ, hχ⟩ := restrict hα.symm
  let ε := RingEquiv.ofBijective ψ ⟨ψ.injective, fun y => ⟨χ y, inj (by rw [hψ, hχ]; exact α.lift.apply_symm_apply _)⟩⟩
  have hε (y) : algebraMap Y.E M.C.Ω (ε y) = α.lift (algebraMap Y.E M.C.Ω y) := hψ y
  have one : ε = 1 := by
    refine Y.eq_one_of_isSymmetry hX ⟨fun c => inj ?_, M.geometricHom_surjective.forall.2 fun s y => inj ?_⟩
    · rw [hε, const, const, hα.constants]
      rfl
    · have e : MulAut.conjNormal 1 (M.geometricHom s) = M.geometricHom ⟨_, α.galois_mem_geometric s.2⟩ := by
        rw [map_one]
        exact Subtype.ext (hα.galois s).symm
      rw [e, hε, h.map_smul, h.map_smul, hε, α.galois_apply]
  obtain ⟨y, hy⟩ := h.mem_range (algebraMap M.C.F M.C.Ω a) fun s _ _ => s.commutes a
  refine (algebraMap M.C.F M.C.Ω).injective ?_
  rw [← α.lift_algebraMap, ← hy, ← hε, one]
  rfl

theorem IsModelIso.eq_on_functionField {β : FieldIso M.C M'.C} (hα : IsModelIso M M' α) (hβ : IsModelIso M M' β) : α.base = β.base :=
  AlgEquiv.ext fun a => β.base.symm_apply_eq.1 ((hα.trans hβ.symm).fixes_functionField hX a)

variable (M M') in
theorem exists_isModelIso : ∃ α, IsModelIso M M' α := by
  obtain ⟨Y, _, h, const, action, act⟩ := exists_cover M hX
  obtain ⟨Y', _, h', const', action', act'⟩ := exists_cover M' hX
  obtain ⟨ε, hε⟩ := action.exists_algEquiv hX action'
  have : IsAlgClosure Y.E M.C.Ω := ⟨inferInstance, h.isAlgebraic⟩
  have : IsAlgClosure Y'.E M'.C.Ω := ⟨inferInstance, h'.isAlgebraic⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : M.C.Ω ≃+* M'.C.Ω, ∀ y, τ (algebraMap Y.E _ y) = algebraMap Y'.E _ (ε y) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap _ _ ε.toRingEquiv⟩
  have constants (c) : τ (M.θ c) = M'.θ c := by rw [← const, hτ, ε.commutes, const']
  have commutes {s t} (e : M.f s = M'.f t) (y) : τ (s (algebraMap Y.E _ y)) = t (τ (algebraMap Y.E _ y)) := by
    obtain ⟨η, symmetry, hη⟩ := act s
    obtain ⟨η', symmetry', hη'⟩ := act' t
    have moved : Y'.IsSymmetry (X.proj (M.f s)).toRingEquiv (M.f s) (ε.symm.toRingEquiv.trans (η.trans ε.toRingEquiv)) :=
      ⟨fun c => by simp [symmetry.1], fun γ => ε.surjective.forall.2 fun y => by simp [← hε, symmetry.2]⟩
    have same := inv_mul_eq_one.1 (Y'.eq_one_of_isSymmetry hX (by simpa only [e, inv_mul_cancel] using moved.inv.mul symmetry'))
    rw [← hη, hτ, hτ, ← hη', ← same]
    simp
  have fields (y) : τ (algebraMap Y.E _ y) ∈ Set.range (algebraMap M'.C.F _) ↔
      algebraMap Y.E M.C.Ω y ∈ Set.range (algebraMap M.C.F _) := by
    simp only [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun H s => let ⟨t, e⟩ := M'.surjective (M.f s); τ.injective ((commutes e.symm y).trans (H t)),
      fun H t => let ⟨s, e⟩ := M.surjective (M'.f t); (commutes e y).symm.trans (congrArg τ (H s))⟩
  obtain ⟨e, he⟩ : ∃ e : M.C.F →+* M'.C.F, ∀ a, algebraMap _ M'.C.Ω (e a) = τ (algebraMap _ _ a) :=
    exists_comp_eq (τ.toRingHom.comp (algebraMap M.C.F _)) fun a => by
      obtain ⟨y, hy⟩ := h.mem_range (algebraMap M.C.F _ a) fun s _ _ => s.commutes a
      exact ((fields y).2 ⟨a, hy.symm⟩).imp fun _ hb => hb.trans (congrArg τ hy)
  have inj := (algebraMap M'.C.F M'.C.Ω).injective
  have onto : Function.Surjective e := fun b => by
    obtain ⟨y, hy⟩ := ε.surjective.exists.1 (h'.mem_range (algebraMap M'.C.F _ b) fun s _ _ => s.commutes b)
    exact ((fields y).1 ⟨b, by rw [hτ, hy]⟩).imp fun a ha => inj (by rw [he, ha, hτ, hy])
  have linear (c : K) : e (algebraMap K _ c) = algebraMap K _ c := inj <| (he _).trans <|
    (congrArg τ (M.θ_algebraMap c)).symm.trans ((constants _).trans (M'.θ_algebraMap c))
  let α : FieldIso M.C M'.C := ⟨.ofBijective ⟨e, linear⟩ ⟨e.injective, onto⟩, τ, fun a => (he a).symm⟩
  refine ⟨α, constants, fun s => ?_⟩
  obtain ⟨t, ht⟩ := M'.surjective (M.f s)
  have fixed : ∀ y, (t⁻¹ * α.galois s) (algebraMap Y'.E _ y) = algebraMap Y'.E _ y := ε.surjective.forall.2 fun y => by
    rw [← hτ]
    exact t.symm_apply_eq.2 ((α.galois_apply s _).trans (commutes ht.symm y))
  have mem : t⁻¹ * α.galois s ∈ M'.C.geometric ⊓ M'.f.ker := by
    refine (InfiniteGalois.fixingSubgroup_fixedField ⟨_, M'.isClosed_geometric_inf_ker⟩).le fun ⟨x, hx⟩ => ?_
    obtain ⟨y, rfl⟩ := h'.mem_range x fun r hr one => hx ⟨r, hr, one⟩
    exact fixed y
  exact (M'.f.eq_iff.2 mem.2).trans ht

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Uniqueness
