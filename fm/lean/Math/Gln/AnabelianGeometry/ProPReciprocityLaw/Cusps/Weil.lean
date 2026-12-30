import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Rigid
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Weil.Cover
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology Forms.Rigidity Descent Descent.Weil
open AnabelianReciprocityLaw (Extension)

variable {p : ℕ} {G K k : Type} [Group G] [Field K] [Field k] {X : Extension K}

namespace Weil

section
variable {Z : PuncturedCover p X (AlgebraicClosure K)} (rigid : ∀ ε, Z.IsSymmetry 1 1 ε → ε = 1)
include rigid

theorem eventually_apply_eq (ρ : X.E →* Z.E ≃+* Z.E) (hρ : ∀ e, Z.IsSymmetry (X.proj e).toRingEquiv e (ρ e))
    (finite : ∀ y, (Set.range (ρ · y)).Finite) (y : Z.E) : ∀ᶠ e in 𝓝 1, ρ e y = y := by
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  have limit (f : X.E → X.E) (y) : ∃ z, ∀ᶠ e in U, ρ (f e) y = z :=
    ((Ultrafilter.eventually_exists_mem_iff (finite y)).1 (.of_forall fun e => ⟨_, ⟨f e, rfl⟩, rfl⟩)).imp fun _ h => h.2
  choose ε hε using limit fun e => e
  have eq {y z} (h : ∀ᶠ e in U, ρ e y = z) : ε y = z := ((hε y).and h).exists.elim fun _ h => h.1.symm.trans h.2
  let φ : Z.E →+* Z.E :=
    { toFun := ε
      map_zero' := eq (by simp)
      map_one' := eq (by simp)
      map_add' a b := eq (((hε a).and (hε b)).mono fun e h => by rw [map_add, h.1, h.2])
      map_mul' a b := eq (((hε a).and (hε b)).mono fun e h => by rw [map_mul, h.1, h.2]) }
  have onto : Function.Surjective φ := fun z => (limit (·⁻¹) z).imp fun y h => eq <| h.mono fun e h => by simp [← h]
  suffices h : ε y = y from (hε y).mono fun _ e => e.trans h
  refine DFunLike.congr_fun (rigid (.ofBijective φ ⟨φ.injective, onto⟩)
    ⟨fun c => eq ?_, fun γ y => (eq (z := γ • ε y) ?_).trans (by rw [map_one]; rfl)⟩) y
  · filter_upwards [hU (((stabilizer_isOpen_of_isIntegral (K := K) c).preimage X.continuous).mem_nhds (by simp))]
      with e he using ((hρ e).map_algebraMap c).trans (congrArg _ he)
  have cont : Continuous fun e : X.E => γ⁻¹ * MulAut.conjNormal e γ :=
    continuous_induced_rng.2 (show Continuous fun e : X.E => γ.1⁻¹ * (e * γ * e⁻¹) by fun_prop)
  filter_upwards [hε y, hU (((Z.isOpen (ε y)).preimage cont).mem_nhds (by simp))] with e hy he
  rwa [(hρ e).map_smul, hy, ← inv_smul_eq_iff, ← mul_smul]

theorem nonempty_realization_of_finite {π : G →* X.E} (hπ : Function.Surjective π) (ρ : G →* Z.E ≃+* Z.E)
    (hρ : ∀ g, Z.IsSymmetry (X.proj (π g)).toRingEquiv (π g) (ρ g)) (finite : ∀ y, (Set.range (ρ · y)).Finite) :
    Nonempty (PuncturedRealization p X) := by
  have key (g) (δ : X.Δ) (h : π g = δ) : ρ g = MulSemiringAction.toRingAut X.Δ Z.E δ := by
    have := (hρ g).mul (Z.isSymmetry_deck δ).inv
    rw [h, show X.proj δ = 1 from δ.2, mul_inv_cancel, inv_one, mul_one] at this
    exact mul_inv_eq_one.1 (rigid _ this)
  obtain ⟨act, rfl⟩ : ∃ act : X.E →* Z.E ≃+* Z.E, act.comp π = ρ :=
    ⟨π.liftOfSurjective hπ ⟨ρ, fun g h => (key g 1 h).trans (map_one _)⟩, MonoidHom.liftOfRightInverse_comp ..⟩
  exact ⟨Z, act, fun δ => (hπ δ).elim fun g h => h ▸ DFunLike.congr_fun (key g δ h),
    hπ.forall.2 fun g => (hρ g).map_algebraMap,
    eventually_apply_eq rigid act (hπ.forall.2 hρ) fun y => hπ.range_comp (act · y) ▸ finite y⟩

end

variable (ι : AlgebraicClosure K →+* k) (Y : PuncturedCover p X k)

def symmetries : Subgroup ((k ≃+* k) × X.E × (Y.E ≃+* Y.E)) where
  carrier := {g | (∀ c, g.1 (ι c) = ι (X.proj g.2.1 c)) ∧ Y.IsSymmetry g.1 g.2.1 g.2.2}
  one_mem' := ⟨by simp, .one⟩
  mul_mem' h h' := ⟨fun c => by simp [h.1, h'.1], h.2.mul h'.2⟩
  inv_mem' {g} h := ⟨fun c => g.1.injective (by simp [h.1]), h.2.inv⟩

instance instMulSemiringActionSubtypeProdRingEquivEEMemSubgroupSymmetries : MulSemiringAction (symmetries ι Y) k := .compHom k ((MonoidHom.fst _ _).comp (symmetries ι Y).subtype)

instance instMulSemiringActionSubtypeProdRingEquivEEMemSubgroupSymmetries_1 : MulSemiringAction (symmetries ι Y) Y.E :=
  .compHom Y.E ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (symmetries ι Y).subtype))

instance instSMulDistribClassSubtypeProdRingEquivEEMemSubgroupSymmetries : SMulDistribClass (symmetries ι Y) k Y.E :=
  ⟨fun g c y => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul']; exact congrArg (· * _) (g.2.2.map_algebraMap c)⟩

variable {ι Y} in
theorem mem_finiteOrbits_iff [IsAlgClosed k] [CharZero k] (h : Y.IsInvariant ι) (c : k) :
    c ∈ finiteOrbits (symmetries ι Y) k ↔ c ∈ Set.range ι := by
  refine ⟨fun hc => by_contra fun tr => ?_, ?_⟩
  · obtain ⟨σ, hσ, e⟩ := exists_ringEquiv_add_one ι tr
    obtain ⟨ε, hε⟩ := h σ 1 (by simp [hσ])
    exact smul_ne_add_one hc ⟨(σ, 1, ε), by simp [hσ], hε⟩ e
  · rintro ⟨c, rfl⟩
    refine eventually_smul_eq (((minpoly K c).rootSet_finite _).image ι) (.of_forall fun g => ⟨_, ?_, (g.2.1 c).symm⟩)
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c),
      minpoly.aeval_algHom K (X.proj _).toAlgHom c⟩

end Weil

theorem PuncturedCover.IsInvariant.nonempty_realization [RiemannExistence] [hp : Fact p.Prime] [CharZero K]
    [IsAlgClosed k] [CharZero k] {ι : AlgebraicClosure K →+* k} {Y : PuncturedCover p X k} (h : Y.IsInvariant ι)
    (hX : IsProHyperbolic p X) : Nonempty (PuncturedRealization p X) := by
  obtain ⟨Z, φ, ρ, hφ, hρ, finite⟩ := Weil.exists_puncturedCover (G := Weil.symmetries ι Y)
    (Y.eventually_two_le_genus hX) (fun N g _ => g.2.2.mem_level N.toSubgroup) (Weil.mem_finiteOrbits_iff h) hp.out.pos
    fun δ => ⟨⟨(1, δ.1, _), fun c => by simp [show X.proj δ = 1 from δ.2], Y.isSymmetry_deck δ⟩, fun _ => rfl⟩
  refine Weil.nonempty_realization_of_finite (fun _ => Z.eq_one_of_isSymmetry hX)
    (π := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (Weil.symmetries ι Y).subtype)) (fun e => ?_) ρ
    (fun g => ⟨fun c => φ.injective ?_, fun γ y => φ.injective ?_⟩) fun y => ?_
  · obtain ⟨σ, hσ⟩ := Forms.HyperbolicCurveLGroup.Curves.exists_ringEquiv_extension ι (X.proj e).toRingEquiv
    exact (h σ e fun c => (hσ c).symm).elim fun ε hε => ⟨⟨(σ, e, ε), hσ, hε⟩, rfl⟩
  · rw [hρ, hφ.map_algebraMap, hφ.map_algebraMap]
    exact (g.2.2.map_algebraMap _).trans (congrArg _ (g.2.1 c))
  · rw [hρ, hφ.map_smul, hφ.map_smul, hρ]
    exact g.2.2.map_smul γ _
  · exact ((eventually_smul_eq_iff.1 (finite y)).preimage φ.injective.injOn).subset
      (Set.range_subset_iff.2 fun g => ⟨g, (hρ g y).symm⟩)

end MainClauses.AnabelianReciprocity.ProP.Cusps
