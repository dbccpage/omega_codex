import Gln.AnabelianGeometry.TeichmullerForms.LGroup.SurfaceType
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Continuity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function SurfaceGroup

open scoped Pointwise

variable {K : Type} [Field K] {X : AnabelianReciprocityLaw.Extension K} {g n g' n' : ℕ} {e : ProSurface g n ≃ₜ* X.Δ}

theorem compactSpace_geometric (X : AnabelianReciprocityLaw.Extension K) : CompactSpace X.Δ :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage X.continuous).isCompact

def MatchesCusps (e : ProSurface g n ≃ₜ* X.Δ) : Prop :=
  Set.image (fun x => (e x : X.E)) '' cuspGroups g n = SetLike.coe '' X.cuspGroups

theorem injective_marking (e : ProSurface g n ≃ₜ* X.Δ) : Injective fun x => (e x : X.E) :=
  Subtype.val_injective.comp e.injective

theorem matchesCusps_iff (I : Fin n → ProSurface g n → Subgroup X.E)
    (hI : ∀ i γ, (fun x => (e x : X.E)) '' (inn γ '' inertia g i) = I i γ) :
    MatchesCusps e ↔ X.cuspGroups = {J | ∃ i γ, J = I i γ} := by
  rw [MatchesCusps, eq_comm, ← SetLike.coe_injective.image_injective.eq_iff (a := X.cuspGroups)]
  refine Eq.congr_right (Set.ext fun _ => ⟨?_, ?_⟩) <;> rintro ⟨_, ⟨i, γ, rfl⟩, rfl⟩
  exacts [⟨_, ⟨i, γ, rfl⟩, (hI i γ).symm⟩, ⟨_, ⟨i, γ, rfl⟩, hI i γ⟩]

theorem exists_matchesCusps (h : X.HasType g n) : ∃ e : ProSurface g n ≃ₜ* X.Δ, MatchesCusps e := by
  have := compactSpace_geometric X
  obtain ⟨u, v, w, h, hX⟩ := h
  obtain ⟨e, -, -, hw⟩ := exists_equiv_of_presentation h
  refine ⟨e, (matchesCusps_iff (fun i γ => _) fun i γ => ?_).2
    (hX.trans (Set.ext fun _ => exists_congr fun _ => (EquivLike.surjective e).exists))⟩
  let f : ProSurface g n →ₜ* X.E := ⟨.mk' (fun x => e (inn γ x)) (by simp [-innerAut_apply]),
    continuous_subtype_val.comp (e.continuous.comp (map_continuous (inn γ)))⟩
  have hf : ((e γ * w i * (e γ)⁻¹ : X.Δ) : X.E) = f (η (c i)) := congrArg Subtype.val (by simp [hw])
  rw [Set.image_image, hf]
  change f '' _ = _
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, mem_inertia, mem_closure_zpowers, exists_exists_eq_and, map_power]

theorem MatchesCusps.type_eq (hyp : 2 < 2 * g + n) (hyp' : 2 < 2 * g' + n') (h : MatchesCusps e)
    {e' : ProSurface g' n' ≃ₜ* X.Δ} (h' : MatchesCusps e') : g = g' ∧ n = n' :=
  HyperbolicCurveLGroup.type_eq hyp hyp' (e.trans e'.symm) <| (injective_marking e').image_injective.image_injective <| by
    rw [h', ← h]
    simp [Set.image_image]

theorem MatchesCusps.exists_ne_one (hyp : 2 < 2 * g + n) (h : MatchesCusps e) {I} (hI : I ∈ X.cuspGroups) :
    ∃ x ∈ I, x ≠ 1 := by
  obtain ⟨_, ⟨i, γ, rfl⟩, hi⟩ := Eq.ge h ⟨I, hI, rfl⟩
  refine ⟨_, hi.le ⟨_, ⟨_, mem_inertia.2 ⟨η (.ofAdd 1), rfl⟩, rfl⟩, rfl⟩, fun h1 => ?_⟩
  have : η (Multiplicative.ofAdd (1 : ℤ)) = 1 := power_c_injective hyp i (by simpa using h1)
  simpa using congr(power (Multiplicative.ofAdd (1 : ZMod 2)) $this)

theorem exists_mul_ne (hyp : 2 < 2 * g + n) : ∃ x y : ProSurface g n, x * y ≠ y * x := by
  by_contra! h
  have triv (x : ProSurface g n) : x = 1 := innerAut_injective hyp (by ext y; simp [h x y])
  let z := Multiplicative.ofAdd (1 : ZMod 2)
  rcases n with _ | n
  · have rel : AnabelianReciprocityLaw.surfaceWord (g := g) (fun _ => z) 1 ![] = 1 := by simp [AnabelianReciprocityLaw.surfaceWord]
    have := congr(Completion.lift (lift _ _ _ rel) $(triv (η (a ⟨0, by omega⟩))))
    rw [Completion.lift_η, lift_a, map_one] at this
    exact absurd this (by decide)
  · have : η (Multiplicative.ofAdd (1 : ℤ)) = 1 := power_c_injective hyp 0 ((triv _).trans (triv _).symm)
    simpa [z] using congr(power z $this)

def conjugation (e : ProSurface g n ≃ₜ* X.Δ) : X.E →* Aut (ProSurface g n) :=
  .mk' (fun u => .ofBijective ⟨.mk' (fun x => e.symm (MulAut.conjNormal u (e x))) (by simp),
      e.symm.continuous.comp (Continuous.subtype_mk (f := fun x => u * e x * u⁻¹) (by fun_prop) _)⟩
      (e.symm.bijective.comp ((MulEquiv.bijective _).comp e.bijective)))
    fun u v => Aut.ext fun x => show e.symm _ = e.symm (MulAut.conjNormal u (e (e.symm _))) by simp

@[simp] theorem apply_conjugation (u : X.E) (x) : (e (conjugation e u x) : X.E) = u * e x * u⁻¹ :=
  congrArg Subtype.val (e.apply_symm_apply _)

theorem continuous_conjugation : Continuous (conjugation e) := Aut.continuous_iff.2 fun x =>
  e.symm.continuous.comp (Continuous.subtype_mk (f := fun u : X.E => u * e x * u⁻¹) (by fun_prop) _)

theorem conjugation_of_mem {u : X.E} (hu : u ∈ X.Δ) : conjugation e u = inn (e.symm ⟨u, hu⟩) :=
  Aut.ext fun _ => injective_marking e (by simp)

theorem MatchesCusps.keepsCusps (h : MatchesCusps e) (hX : HasRationalCusps X) (u : X.E) :
    KeepsCusps (conjugation e u) := fun i => by
  obtain ⟨I, hI, hi⟩ := Eq.le h ⟨inertia g i, ⟨i, 1, by ext; simp⟩, rfl⟩
  obtain ⟨d, hd, hu⟩ := hX I hI u
  refine ⟨e.symm ⟨d, hd⟩, (injective_marking e).image_injective ?_⟩
  simpa [hi, ← Set.image_smul, Set.image_image] using congrArg SetLike.coe hu

theorem MatchesCusps.exists_outerAction (h : MatchesCusps e) :
    ∃ ρ : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out (ProSurface g n), IsOuterAction X ρ ∧
      ∀ u, ρ (X.proj u) = outer (conjugation e u) := by
  obtain ⟨ρ, hρ⟩ := exists_factor X.proj X.continuous X.surjective (outer.comp (conjugation e))
    (continuous_outer.comp continuous_conjugation) fun u hu => by simp [conjugation_of_mem (e := e) hu]
  let j : ProSurface g n →* X.E := .mk' (e ·) (by simp)
  refine ⟨ρ, ⟨j, continuous_subtype_val.comp e.continuous, injective_marking e,
    SetLike.coe_injective ((e.surjective.range_comp _).trans Subtype.range_val), ?_,
    fun u => ⟨_, (hρ u).symm, apply_conjugation u⟩⟩, hρ⟩
  rw [(matchesCusps_iff (fun i γ => MulAut.conj (j γ) • (inertia g i).map j)
    (by simp [j, ← Set.image_smul, Set.image_image])).1 h]
  exact Set.ext fun I => exists_congr fun i => ⟨fun ⟨γ, h⟩ => ⟨_, (e γ).2, h⟩,
    fun ⟨d, hd, h⟩ => ⟨e.symm ⟨d, hd⟩, by simpa [j] using h⟩⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
