import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Rigid
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Weil.Cover
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology AnabelianReciprocityLaw Forms.Rigidity

namespace Weil
variable {p : ℕ} {G K k : Type} [Group G] [Field K] [Field k] {X : Extension K}

section
variable {Z : UniversalCover p (AlgebraicClosure K) X.Δ}
  (rigid : ∀ ε : Z.E ≃ₐ[AlgebraicClosure K] Z.E, (∀ (γ : X.Δ) y, ε (γ • y) = γ • ε y) → ∀ y, ε y = y)
include rigid

theorem eventually_apply_eq (ρ : X.E →* Z.E ≃+* Z.E)
    (const : ∀ e c, ρ e (algebraMap _ Z.E c) = algebraMap _ Z.E (X.proj e c))
    (deck : ∀ e (γ : X.Δ) y, ρ e (γ • y) = MulAut.conjNormal e γ • ρ e y) (finite : ∀ y, (Set.range (ρ · y)).Finite)
    (y : Z.E) : ∀ᶠ e in 𝓝 1, ρ e y = y := by
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  have limit (f : X.E → X.E) (y) : ∃ z, ∀ᶠ e in U, ρ (f e) y = z :=
    ((Ultrafilter.eventually_exists_mem_iff (finite y)).1 (.of_forall fun e => ⟨_, ⟨f e, rfl⟩, rfl⟩)).imp fun _ h => h.2
  choose ε hε using limit fun e => e
  have eq {y z} (h : ∀ᶠ e in U, ρ e y = z) : ε y = z := ((hε y).and h).exists.elim fun _ h => h.1.symm.trans h.2
  let φ : Z.E →ₐ[AlgebraicClosure K] Z.E :=
    { toFun := ε
      map_zero' := eq (by simp)
      map_one' := eq (by simp)
      map_add' a b := eq (((hε a).and (hε b)).mono fun e h => by rw [map_add, h.1, h.2])
      map_mul' a b := eq (((hε a).and (hε b)).mono fun e h => by rw [map_mul, h.1, h.2])
      commutes' c := eq <| by
        filter_upwards [hU (((stabilizer_isOpen_of_isIntegral (K := K) c).preimage X.continuous).mem_nhds (by simp))]
          with e he using (const e c).trans (congrArg _ he) }
  have onto : Function.Surjective φ := fun z => (limit (·⁻¹) z).imp fun y h => eq <| h.mono fun e h => by simp [← h]
  suffices h : ε y = y from (hε y).mono fun _ e => e.trans h
  refine rigid (.ofBijective φ ⟨φ.injective, onto⟩) (fun γ y => eq (z := γ • ε y) ?_) y
  have cont : Continuous fun e : X.E => γ⁻¹ * MulAut.conjNormal e γ :=
    continuous_induced_rng.2 (show Continuous fun e : X.E => γ.1⁻¹ * (e * γ * e⁻¹) by fun_prop)
  filter_upwards [hε y, hU (((Z.isOpen (ε y)).preimage cont).mem_nhds (by simp))] with e hy he
  rwa [deck, hy, ← inv_smul_eq_iff, ← mul_smul]

theorem nonempty_realization_of_finite {π : G →* X.E} (hπ : Function.Surjective π) (ρ : G →* Z.E ≃+* Z.E)
    (const : ∀ g c, ρ g (algebraMap _ Z.E c) = algebraMap _ Z.E (X.proj (π g) c))
    (deck : ∀ g (γ : X.Δ) y, ρ g (γ • y) = MulAut.conjNormal (π g) γ • ρ g y)
    (finite : ∀ y, (Set.range (ρ · y)).Finite) : Nonempty (Realization p X) := by
  have key (g) (δ : X.Δ) (h : π g = δ) (y) : ρ g y = δ • y := inv_smul_eq_iff.1 <|
    rigid (.ofRingEquiv (f := (ρ g).trans (MulSemiringAction.toRingAut X.Δ Z.E δ⁻¹)) fun c => by
      change δ⁻¹ • ρ g _ = _
      rw [const, h, show X.proj δ = 1 from δ.2, smul_algebraMap, AlgEquiv.one_apply]) (fun γ y => by
      change δ⁻¹ • ρ g _ = γ • δ⁻¹ • ρ g y
      rw [deck, h, MulAut.conjNormal_val, MulAut.conj_apply, mul_smul, mul_smul, inv_smul_smul]) y
  obtain ⟨act, rfl⟩ : ∃ act : X.E →* Z.E ≃+* Z.E, act.comp π = ρ :=
    ⟨π.liftOfSurjective hπ ⟨ρ, fun g h => RingEquiv.ext fun y => (key g 1 h y).trans (one_smul _ y)⟩,
      MonoidHom.liftOfRightInverse_comp ..⟩
  exact ⟨Z, act, fun δ => (hπ δ).elim fun g h => h ▸ key g δ h, hπ.forall.2 const,
    eventually_apply_eq rigid act (hπ.forall.2 const) (hπ.forall.2 deck) fun y => hπ.range_comp (act · y) ▸ finite y⟩

end

variable (ι : AlgebraicClosure K →+* k) (Y : UniversalCover p k X.Δ)

def symmetries : Subgroup ((k ≃+* k) × X.E × (Y.E ≃+* Y.E)) where
  carrier := {g | (∀ c, g.1 (ι c) = ι (X.proj g.2.1 c)) ∧ (∀ c, g.2.2 (algebraMap k Y.E c) = algebraMap k Y.E (g.1 c)) ∧
    ∀ (γ : X.Δ) y, g.2.2 (γ • y) = MulAut.conjNormal g.2.1 γ • g.2.2 y}
  one_mem' := by simp
  mul_mem' h h' := ⟨fun c => by simp [h.1, h'.1], fun c => by simp [h.2.1, h'.2.1], fun γ y => by simp [h.2.2, h'.2.2]⟩
  inv_mem' {g} h := ⟨fun c => g.1.injective (by simp [h.1]), fun c => g.2.2.injective (by simp [h.2.1]),
    fun γ y => g.2.2.injective (by simp [h.2.2])⟩

instance instMulSemiringActionSubtypeProdRingEquivEEMemSubgroupΔSymmetries : MulSemiringAction (symmetries ι Y) k := .compHom k ((MonoidHom.fst _ _).comp (symmetries ι Y).subtype)

instance instMulSemiringActionSubtypeProdRingEquivEEMemSubgroupΔSymmetries_1 : MulSemiringAction (symmetries ι Y) Y.E :=
  .compHom Y.E ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (symmetries ι Y).subtype))

instance instSMulDistribClassSubtypeProdRingEquivEEMemSubgroupΔSymmetries : SMulDistribClass (symmetries ι Y) k Y.E :=
  ⟨fun g c y => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul']; exact congrArg (· * _) (g.2.2.1 c)⟩

theorem smul_mem_level (N : Subgroup X.E) [hN : N.Normal] (g : symmetries ι Y) (y : Y.E)
    (hy : y ∈ Y.level (N.subgroupOf X.Δ)) : g • y ∈ Y.level (N.subgroupOf X.Δ) := by
  refine Y.mem_level.2 <| (MulAut.conjNormal g.1.2.1).surjective.forall.2 fun γ hγ =>
    (g.2.2.2 γ y).symm.trans (congrArg _ (Y.mem_level.1 hy γ ?_))
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using hN.conj_mem' _ hγ g.1.2.1

theorem nonempty_realization [RiemannExistence] [hp : Fact p.Prime] [CharZero K] [IsAlgClosed k] [CharZero k] {g : ℕ}
    (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g X.Δ)
    (h : ∀ σ e, (∀ c, σ (ι c) = ι (X.proj e c)) → ∃ ε, (σ, e, ε) ∈ symmetries ι Y) : Nonempty (Realization p X) := by
  have : CompactSpace X.Δ := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage X.continuous).isCompact
  have constants (c) : c ∈ finiteOrbits (symmetries ι Y) k ↔ c ∈ Set.range ι := by
    refine ⟨fun hc => by_contra fun tr => ?_, ?_⟩
    · obtain ⟨σ, hσ, e⟩ := exists_ringEquiv_add_one ι tr
      obtain ⟨ε, hε⟩ := h σ 1 (by simpa using hσ)
      exact smul_ne_add_one hc ⟨_, hε⟩ e
    · rintro ⟨c, rfl⟩
      refine eventually_smul_eq (((minpoly K c).rootSet_finite _).image ι) (.of_forall fun g => ⟨_, ?_, (g.2.1 c).symm⟩)
      exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c),
        minpoly.aeval_algHom K (X.proj _).toAlgHom c⟩
  have deck (δ : X.Δ) : (1, δ.1, MulSemiringAction.toRingAut X.Δ Y.E δ) ∈ symmetries ι Y :=
    ⟨fun c => by simp [show X.proj δ = 1 from δ.2], smul_algebraMap δ, fun γ y => by simp [MulAut.conjNormal_val, mul_smul]⟩
  obtain ⟨Z, φ, ρ, hι, hφ, hρ, finite⟩ := exists_universalCover (hg.trans (Y.genus_eq hP).ge) (smul_mem_level ι Y ⊤)
    constants hp.out.pos (fun δ => ⟨⟨_, deck δ⟩, fun _ => rfl⟩) fun S hS => by
      obtain ⟨T, hT, le⟩ := (mem_nhds_induced _ _ _).1 hS
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
        (mem_interior_iff_mem_nhds.2 hT)
      exact ⟨⟨⟨N.toSubgroup.subgroupOf X.Δ, N.isOpen.preimage continuous_subtype_val⟩, inferInstance⟩,
        fun γ hγ => le (interior_subset (s := T) (hN hγ)), smul_mem_level ι Y N.toSubgroup⟩
  refine nonempty_realization_of_finite (Z.apply_eq_of_commute hg hP)
    (π := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (symmetries ι Y).subtype)) (fun e => ?_) ρ
    (fun g c => φ.injective ?_) (fun g γ y => φ.injective ?_) fun y => ?_
  · obtain ⟨σ, hσ⟩ := Forms.HyperbolicCurveLGroup.Curves.exists_ringEquiv_extension ι (X.proj e).toRingEquiv
    exact (h σ e hσ).elim fun ε hε => ⟨⟨_, hε⟩, rfl⟩
  · rw [hρ, hι, hι]
    exact (g.2.2.1 _).trans (congrArg _ (g.2.1 c))
  · rw [hρ, hφ, hφ, hρ]
    exact g.2.2.2 γ _
  · exact ((eventually_smul_eq_iff.1 (finite y)).preimage φ.injective.injOn).subset
      (Set.range_subset_iff.2 fun g => ⟨g, (hρ g y).symm⟩)

end Weil

theorem weilDescent [RiemannExistence] (p : ℕ) [Fact p.Prime] : WeilDescent p := fun _ _ _ _ _ ι Y hg hP h =>
  Weil.nonempty_realization ι Y.toUniversalCover hg hP fun σ e hσ =>
    (h σ e fun c => (hσ c).symm).imp fun _ hε => ⟨hσ, hε⟩

end MainClauses.AnabelianReciprocity.ProP.Descent
