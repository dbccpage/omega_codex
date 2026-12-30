import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.RamifiedCoverDefs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology Cusps

open AnabelianReciprocityLaw (Extension)

variable {p : ℕ} {K : Type} [Field K] {X : Extension K} {N : OpenNormalSubgroup X.E}

namespace Levels

theorem surjective [CharZero K] (M : ProModel p X K) : Function.Surjective M.f := fun e => by
  obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ (X.proj e)
  have : X.proj e = X.proj (M.f s) := AlgEquiv.ext fun y => M.θ.injective ((hs y).trans (M.proj_apply s y).symm)
  obtain ⟨t, -, ht⟩ := M.map.ge (X.proj.eq_iff.1 this)
  exact ⟨s * t, by rw [map_mul, ht, mul_inv_cancel_left]⟩

theorem exists_restrict {M : ProModel p X K} {E : Type} [Field E] [MulSemiringAction X.Δ E] [Algebra E M.C.Ω]
    (h : M.IsCover E) (s : Gal(M.C.Ω/M.C.F)) :
    ∃ ε : E ≃+* E, ∀ y, algebraMap E M.C.Ω (ε y) = s (algebraMap E M.C.Ω y) := by
  have fixed {t} (ht : t ∈ M.C.geometric ⊓ M.f.ker) (y : E) : t (algebraMap E M.C.Ω y) = algebraMap E M.C.Ω y := by
    rw [← h.map_smul ⟨t, ht.1⟩, show M.geometricHom ⟨t, ht.1⟩ = 1 from Subtype.ext ht.2, one_smul]
  have (s : Gal(M.C.Ω/M.C.F)) : ∃ ψ : E →+* E, ∀ y, algebraMap E M.C.Ω (ψ y) = s (algebraMap E M.C.Ω y) :=
    Descent.Models.exists_comp_eq (s.toRingHom.comp (algebraMap E M.C.Ω)) fun y => h.mem_range _ fun t ht hf =>
      s.symm_apply_eq.1 (fixed ((M.C.geometric.normal_inf_normal M.f.ker).conj_mem' t ⟨ht, hf⟩ s) y)
  choose ψ hψ using this
  refine ⟨.ofRingHom (ψ s) (ψ s⁻¹) ?_ ?_, hψ s⟩ <;> ext y <;> exact (algebraMap E M.C.Ω).injective (by simp [hψ])

theorem exists_cover [CharZero K] [NeZero p] (M : ProModel p X K) (hΔ : Forms.Rigidity.IsProPGroup p X.Δ) :
    ∃ Z : UniversalCover p (AlgebraicClosure K) X.Δ, ∀ S : Finset Z.E, ∀ᶠ e : X.E in 𝓝 1, ∃ ε : Z.E ≃+* Z.E,
      (∀ c, ε (algebraMap _ Z.E c) = algebraMap _ Z.E (X.proj e c)) ∧
      (∀ (γ : X.Δ) z, ε (γ • z) = MulAut.conjNormal e γ • ε z) ∧ ∀ z ∈ S, ε z = z := by
  obtain ⟨Z, _, h, hj : ∀ c, _ = M.θ c⟩ := M.exists_universalCover hΔ ⟨M.θ, M.θ_algebraMap⟩
  have inj := (algebraMap Z.E M.C.Ω).injective
  refine ⟨Z, fun S => ?_⟩
  rw [← map_one M.f]
  refine (M.f.isOpenMap_of_sigmaCompact (surjective M) M.continuous).nhds_le 1 <| eventually_map.2 ?_
  filter_upwards [S.eventually_all.2 fun y _ =>
    (stabilizer_isOpen_of_isIntegral (K := M.C.F) (algebraMap Z.E M.C.Ω y)).eventually_mem (one_mem _)] with s hs
  obtain ⟨ε, hε⟩ := exists_restrict h s
  exact ⟨ε, fun c => inj (by rw [hε, hj, hj, M.proj_apply]), h.apply_smul hε, fun y hy => inj ((hε y).trans (hs y hy))⟩

variable (A : Filling N) {Y : X.Level} (hY : Y.R = N.toOpenSubgroup)
include hY

theorem mem_closure_iff (r : Y.R) :
    r ∈ closure (Subgroup.closure {r : Y.R | (r : X.E) ∈ X.cuspidal} : Set Y.R) ↔ r.1 ∈ cuspidalPart N := by
  have : X.cuspidal ∩ N = SubgroupClass.subtype Y.R '' {r : Y.R | (r : X.E) ∈ X.cuspidal} :=
    Set.Subset.antisymm (fun x h => ⟨⟨x, hY.ge h.2⟩, h.1, rfl⟩) (Set.image_subset_iff.2 fun r h => ⟨h, hY.le r.2⟩)
  rw [cuspidalPart, this, ← MonoidHom.map_closure]
  exact closure_subtype

include A in
theorem exists_filling : ∃ X' : Extension Y.L, Nonempty (Y.Filling X') := by
  let E := Y.R.toSubgroup.map A.π
  let f : Y.R →* E := A.π.subgroupMap Y.R.toSubgroup
  have onto : Function.Surjective f := A.π.subgroupMap_surjective _
  have hf : Continuous f := (A.continuous_π.comp continuous_subtype_val).subtype_mk _
  have ker (r) : f r = 1 ↔ A.π r = 1 := Subtype.ext_iff
  have : CompactSpace Y.R := Y.toExtension.compact
  have : CompactSpace E := onto.compactSpace hf
  obtain ⟨proj, h⟩ : ∃ proj : E →* AnabelianReciprocityLaw.GaloisGroup Y.L, ∀ r, proj (f r) = Y.proj r :=
    ⟨f.liftOfSurjective onto ⟨Y.proj, fun r hr => (Y.mem_ker_proj r).2 <| by
      rw [MonoidHom.mem_ker, ← A.proj_π, (ker r).1 hr, map_one]⟩, fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
  exact ⟨{
    E, proj
    continuous := (hf.isClosedMap.isQuotientMap hf onto).continuous_iff.2 (Y.continuous_proj.congr fun r => (h r).symm)
    surjective := Y.surjective.forall.2 fun r => ⟨_, h r⟩
    cuspGroups := ∅ }, ⟨f, hf, onto, h,
    Set.ext fun r => (ker r).trans ((SetLike.ext_iff.1 A.ker_π r.1).trans (mem_closure_iff hY r).symm), rfl⟩⟩

theorem exists_equiv {X' : Extension Y.L} (F : Y.Filling X') :
    ∃ α : A.P ≃ₜ* X'.Δ, ∀ (r : Y.R) γ, α (A.conj r γ) = MulAut.conjNormal (F.map r) (α γ) := by
  have := Descent.Levels.compactSpace_openSubgroup (geometricPart N).toOpenSubgroup
  have hΔ (r : Y.R) : F.map r ∈ X'.Δ ↔ r.1 ∈ X.Δ := (F.proj_map r).congr_left.trans (Y.mem_ker_proj r)
  let i : (geometricPart N).toSubgroup →* Y.R := .mk' (fun x => ⟨x.1.1, hY.ge x.2⟩) fun _ _ => rfl
  let q := (F.map.comp i).codRestrict X'.Δ fun x => (hΔ _).2 x.1.2
  have hq : Continuous q := (F.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have ker (x) : q x = 1 ↔ A.q x = 1 :=
    Subtype.ext_iff.trans <| (Set.ext_iff.1 F.ker (i x)).trans ((mem_closure_iff hY _).trans A.q_eq_one.symm)
  obtain ⟨f, hf⟩ : ∃ f : A.P →* X'.Δ, ∀ x, f (A.q x) = q x :=
    ⟨A.q.liftOfSurjective A.surjective_q ⟨q, fun x => (ker x).2⟩, fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
  have onto : Function.Surjective f := fun ⟨δ, hδ⟩ => by
    obtain ⟨r, rfl⟩ := F.surjective δ
    exact ⟨_, hf ⟨⟨r, (hΔ r).1 hδ⟩, hY.le r.2⟩⟩
  let α := MulEquiv.ofBijective f
    ⟨(injective_iff_map_eq_one' f).2 (A.surjective_q.forall.2 fun x => hf x ▸ ker x), onto⟩
  have hα : Continuous α.toEquiv := (A.continuous_q.isClosedMap.isQuotientMap A.continuous_q A.surjective_q).continuous_iff.2
    (hq.congr fun x => (hf x).symm)
  refine ⟨⟨α, hα, hα.continuous_symm_of_equiv_compact_to_t2⟩, fun r => A.surjective_q.forall.2 fun x => ?_⟩
  change f _ = MulAut.conjNormal _ (f _)
  rw [A.conj_q, hf, hf]
  exact Subtype.ext (show F.map (r * i x * r⁻¹) = F.map r * F.map (i x) * (F.map r)⁻¹ by simp)

end Levels

theorem exists_hasGermOfActionOnFilledLevel [Fact p.Prime] [NumberField K]
    (H : ∀ (Y : X.Level) (X' : Extension Y.L) (g : ℕ), Y.Filling X' → 2 ≤ g → IsProSurfaceGroup p g X'.Δ → IsCurve p X')
    (A : Cusps.Filling N) {g : ℕ} (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g A.P) :
    ∃ Z : UniversalCover p (AlgebraicClosure K) A.P, HasGermOfActionOnFilledLevel A Z := by
  obtain ⟨Y, hY⟩ := X.exists_level N.toOpenSubgroup
  obtain ⟨X', ⟨F⟩⟩ := Levels.exists_filling A hY
  obtain ⟨α, hα⟩ := Levels.exists_equiv A hY F
  obtain ⟨M⟩ := Descent.nonempty_proModel (H Y X' g F hg (hP.of_equiv α))
  obtain ⟨Z, hZ⟩ := Levels.exists_cover M (hP.of_equiv α).1
  refine ⟨Z.transport Y.τ.toRingEquiv α.symm, fun S => ?_⟩
  refine Y.R.isOpen.isOpenMap_subtype_val.nhds_le (1 : Y.R) <| eventually_map.2 <|
    ((F.continuous.tendsto' 1 1 (map_one _)).eventually (hZ S)).mono fun r ⟨ε, const, deck, fixed⟩ => ?_
  refine ⟨ε, fun c => (const (Y.τ.symm c)).trans (congrArg (algebraMap _ Z.E) (Y.τ.eq_symm_apply.2 ?_)),
    fun γ z => (deck (α γ) z).trans (congrArg (· • ε z) (hα r γ).symm), fixed⟩
  rw [F.proj_map, Y.proj_apply, Y.τ.apply_symm_apply]

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
