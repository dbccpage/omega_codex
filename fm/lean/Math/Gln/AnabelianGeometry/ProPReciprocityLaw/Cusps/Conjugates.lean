import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Gluing
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Mochizuki

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

def MarkedMembersAgree (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (g : ℕ) (P : ProfiniteGrp.{0}) (K : Type) [Field K] [NumberField K] (X : Extension K) (m : Marking X P)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (C : Curve p (PadicAlgCl p) P)
    (Ψ : (PadicAlgCl p ≃+* PadicAlgCl p) → MulAut P), 2 ≤ g → IsProSurfaceGroup p g P → Motives.IsGeometricMarking p m →
    m.Induces ι (localGalois p) C.aut → m.Induces ι (globalGalois _) Ψ →
    ∀ᶠ V : OpenNormalSubgroup P in atBot, AgreeGenerically p V.toSubgroup (globalGalois _) C.aut Ψ

variable {p g : ℕ} [Fact p.Prime] {K k : Type} [Field K] [Field k] {X : Extension K} {N : OpenNormalSubgroup X.E}

theorem markedMembersAgree_of [RiemannExistence] (odd : p ≠ 2) (agree : Count.Members.CurveMembersAgree p)
    (density : Density.LocalBigMonodromy) : MarkedMembersAgree p := by
  intro g P K _ _ X m ι C Ψ hg hP hm hC hΨ
  filter_upwards [Density.eventually_isDeep C hg hP] with V ⟨g', deep⟩
  have := Levels.compactSpace_openSubgroup V.toOpenSubgroup
  exact agree g' V.toSubgroup K X (m.restrict _ V.isOpen) ι (C.restrict V.toOpenSubgroup) _
    (le_trans (by norm_num) deep.six_le) deep.surface
    ⟨hm.1, hm.2, fun θ => (hm.3 θ).elim fun D hD => ⟨D.restrict V.toOpenSubgroup, hD.restrict V.isOpen⟩⟩
    (hC.restrict V.isOpen) (hΨ.restrict V.isOpen) (density p g' _ _ odd deep)

namespace Filling
variable (A : Filling N) {ι : AlgebraicClosure K →+* k} {l : Filter (k ≃+* k)}

theorem mem_Δ {e : X.E} : A.π e ∈ A.orbifold.Δ ↔ e ∈ X.Δ := (A.proj_π e).congr_left

theorem tendsto_π : Tendsto A.π (𝓝 1) (𝓝 1) := A.continuous_π.tendsto' 1 1 (map_one _)

theorem isUnramifiedAt [NumberField K] {v : AnabelianReciprocityLaw.Place K} (h : IsUnramifiedAt X v) : IsUnramifiedAt A.orbifold v :=
  A.surjective_π.forall.2 fun e he =>
    have ⟨d, hd, h⟩ := h e (A.proj_π e ▸ he)
    ⟨A.π d, A.mem_Δ.2 hd, A.surjective_π.forall.2 fun x hx => by simpa using congrArg A.π (h x (A.mem_Δ.1 hx))⟩

theorem induces_conj {s : (k ≃+* k) → X.E} (hs : Tendsto s l (𝓝 1))
    (above : ∀ᶠ σ in l, ∀ y, ι (X.proj (s σ) y) = σ (ι y)) : A.marking.Induces ι l fun σ => A.conj (s σ) := fun U hU => by
  filter_upwards [hs (A.tendsto_π hU), above] with σ mem above
  exact ⟨A.π (s σ), mem, A.proj_π _ ▸ above, A.marking_conj _⟩

variable [IsAlgClosed k] [CharZero k] (hX : IsProHyperbolic p X) (hP : IsProSurfaceGroup p g A.P)
include hX hP

theorem exists_curve {Y : PuncturedCover p X k} (h : Y.Induces ι l) (hl : l ≤ globalGalois k) :
    ∃ (C : Curve p k A.P) (φ : C.E →ₐ[k] Y.E), A.IsCover φ ∧ A.marking.Induces ι l C.aut := by
  classical
  obtain ⟨Z, φ, hφ⟩ := A.exists_cover Y
  obtain ⟨C, rfl⟩ := spreadsOut p k A.P Z hP.1
  refine ⟨C, φ, hφ, fun U hU => ?_⟩
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  let V := (geometricPart M).toOpenSubgroup.comap A.marking.hom A.marking.isOpenEmbedding.continuous
  obtain ⟨S, hS⟩ := C.fg_level V
  filter_upwards [h _ (A.tendsto_π M.mem_nhds_one) (S.image φ), hl C.eventually_mem_galois,
    hl (S.eventually_all.2 fun y _ => C.eventually_lift_eq y)] with σ ⟨e, he, above, η, hη, fixed⟩ hσ fixed'
  obtain ⟨ε, hε, const, deck⟩ := (hη.isIsoOn hX N).exists_ringEquiv hφ hφ
  have same (y) (hy : y ∈ C.level V.toSubgroup) : ε.symm (C.lift σ y) = y := by
    refine ε.symm_apply_eq.2 (RingHom.eqOn_field_closure (f := (C.lift σ).toRingHom) (g := ε.toRingHom) ?_ (hS.ge hy))
    rintro z (⟨c, rfl⟩ | hz)
    · exact (C.lift_algebraMap σ hσ c).trans (const c).symm
    · exact (fixed' z hz).trans (φ.injective ((hε z).trans (fixed _ (S.mem_image_of_mem φ hz)))).symm
  obtain ⟨δ, hδ⟩ := C.exists_smul_eq ((C.lift σ).trans ε.symm) fun y hy => same y (C.level_antitone le_top hy)
  have small : δ ∈ V.toSubgroup := C.mem_of_smul_eq V.isClosed fun y hy => (hδ y).trans (same y hy)
  replace hδ (y) : C.lift σ y = ε (δ • y) := by simp [hδ]
  refine ⟨A.π e * A.marking.hom δ, interior_subset (hM (M.mul_mem he small)), ?_, fun γ => ?_⟩
  · rwa [map_mul, show A.orbifold.proj (A.marking.hom δ) = 1 from (A.marking.hom δ).2, mul_one, A.proj_π]
  have : C.aut σ γ = A.conj e (δ * γ * δ⁻¹) := eq_of_smul_eq_smul <| (C.lift σ).surjective.forall.2 fun y => by
    rw [← C.lift_smul, hδ, hδ, ← deck, mul_smul, inv_smul_smul, mul_smul]
  rw [this, A.marking_conj]
  simp [mul_assoc]

theorem center_eq_bot [RiemannExistence] (hg : 2 ≤ g) (Y : PuncturedCover p X k) : Subgroup.center A.orbifold.Δ = ⊥ := by
  refine eq_bot_iff.2 fun ⟨z, hz⟩ central => ?_
  obtain ⟨e, rfl⟩ := A.surjective_π z
  obtain ⟨δ, rfl⟩ : ∃ δ : X.Δ, δ = e := ⟨⟨e, A.mem_Δ.1 hz⟩, rfl⟩
  obtain ⟨Z, φ, hφ⟩ := A.exists_cover Y
  obtain ⟨ε, hε, const, deck⟩ := ((Y.isSymmetry_deck δ).isIsoOn hX N).exists_ringEquiv hφ hφ
  have conj (γ) : A.conj δ γ = γ := A.marking.isEmbedding.injective <| (A.marking_conj δ γ).trans <|
    mul_inv_eq_of_eq_mul (congrArg Subtype.val (Subgroup.mem_center_iff.1 central (A.marking.hom γ))).symm
  refine Subtype.ext <| A.ker_π.ge <| Y.mem_of_smul_eq (U := (cuspidalPart N).subgroupOf X.Δ) (γ := δ)
    (isClosed_closure.preimage continuous_subtype_val) fun y hy => ?_
  obtain ⟨y, rfl⟩ := hφ.exists_eq hy
  exact (hε y).symm.trans (congrArg φ (Z.apply_eq_of_commute hg hP (.ofRingEquiv (f := ε) const)
    (fun γ y => (deck γ y).trans (congrArg (· • ε y) (conj γ))) y))

end Filling

theorem PuncturedCover.Induces.isInvariant [RiemannExistence] [NumberField K] (agree : MarkedMembersAgree p)
    (hX : IsProHyperbolic p X) (unramified : ∀ᶠ v in cofinite, IsUnramifiedAt X v)
    (curves : ∀ ι, ∃ Y : PuncturedCover p X (PadicAlgCl p), Y.Induces ι (localGalois p))
    {ι} {Y : PuncturedCover p X (PadicAlgCl p)} (h : Y.Induces ι (localGalois p)) : Y.IsInvariant ι := by
  refine fun σ e he => (exists_ringEquiv_of_eventually (σ := σ) (e := e) hX ?_).imp fun _ h => ⟨h.1, h.2⟩
  filter_upwards [Y.eventually_exists_filling hX] with N ⟨A, g, hg, hP⟩
  have := MochizukiProPIsomorphism.nonempty_openNormalSubgroup A.P
  obtain ⟨C, φ, hφ, hC⟩ := A.exists_curve hX hP h localGalois_le_globalGalois
  obtain ⟨s, hs, above⟩ := hX.exists_tendsto_lift ι
  have hΨ := A.induces_conj hs above
  have conjugate := A.induces_conj (ι := ι) (l := globalGalois _) (s := fun τ => e * s (σ⁻¹ * τ * σ) * e⁻¹)
    (by simpa using ((hs.comp (tendsto_globalGalois_conj σ)).const_mul e).mul_const e⁻¹) <|
    ((tendsto_globalGalois_conj σ).eventually above).mono fun τ h => (X.proj e).surjective.forall.2 fun y => by simp [he, h]
  simp only [map_mul, map_inv] at conjugate
  have members := agree g A.P K _ A.marking ι C _ hg hP ⟨A.center_eq_bot hX hP hg Y,
    unramified.mono fun _ => A.isUnramifiedAt, fun θ => (curves θ).elim fun _ h =>
      (A.exists_curve hX hP h localGalois_le_globalGalois).imp fun _ ⟨_, h⟩ => h.2⟩ hC hΨ
  have cont := A.continuous_conj e
  obtain ⟨ε, hε⟩ := genericMochizuki p g A.P (C.twist σ _ cont) C hg hP <|
    ((frequently_atBot.2 hP.exists_characteristic_le).and_eventually members).mono fun V ⟨hV, h⟩ =>
      ((((h.comp (tendsto_globalGalois_conj σ)).conj cont (hV _ cont)).trans
        (conjugate.agreeGenerically hΨ V.isOpen)).trans h.symm).mono localGalois_le_globalGalois
  exact exists_isIsoOn hφ hφ ((C.twistEquiv σ _ cont).trans ε.toRingEquiv) (by simp)
    fun γ y => (congrArg ε (C.twistEquiv_smul ..)).trans (hε ..)

end MainClauses.AnabelianReciprocity.ProP.Cusps
