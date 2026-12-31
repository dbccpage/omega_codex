import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Constants
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Cover
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.OuterAction
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Projection

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function

open Markings

variable {K : Type} [Field K] {X : AnabelianReciprocityLaw.Extension K} (M : X.Model K) {g n : ℕ}

def toGeometric : M.C.geometric →* X.Δ :=
  (M.f.comp M.C.geometric.subtype).codRestrict X.Δ fun s => M.map.le ⟨s, s.2, rfl⟩

@[simp] theorem coe_toGeometric (s) : (toGeometric M s : X.E) = M.f s := rfl

theorem toGeometric_eq_one {s} : toGeometric M s = 1 ↔ s.1 ∈ M.C.kernel :=
  M.ker ▸ Subtype.ext_iff.trans (and_iff_left s.2).symm

def geometricInertia (V : M.C.places) : Set M.C.geometric := {s | s.1 ∈ M.C.inertia V}

theorem image_geometricInertia (V) : (↑) '' (toGeometric M '' geometricInertia M V) = M.f '' M.C.inertia V :=
  (Set.image_image ..).trans <| Set.ext fun _ => ⟨fun ⟨s, hs⟩ => ⟨s, hs⟩,
    fun ⟨s, hs, e⟩ => ⟨⟨s, M.C.inertia_subset_geometric V.2 hs⟩, hs, e⟩⟩

theorem inertia_trivial {V : M.C.places} (h : V.1.comap (algebraMap M.C.F M.C.Ω) ∉ M.C.cusps) :
    toGeometric M '' geometricInertia M V ⊆ {1} := Set.image_subset_iff.2 fun _ hs =>
  (toGeometric_eq_one M).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨V, V.2, h, hs⟩))

theorem ker_toGeometric_le (N : Subgroup M.C.geometric) (hN : IsClosed (N : Set M.C.geometric))
    (h : ∀ V, toGeometric M '' geometricInertia M V ⊆ {1} → geometricInertia M V ⊆ N) :
    (toGeometric M).ker ≤ N := fun s hs => by
  refine (Subgroup.mem_map_iff_mem M.C.geometric.subtype_injective).1 <|
    Subgroup.topologicalClosure_minimal (t := N.map M.C.geometric.subtype) _ ((Subgroup.closure_le _).2 ?_)
      (M.C.isClosed_geometric.isClosedMap_subtype_val _ hN) ((toGeometric_eq_one M).1 hs)
  exact fun t ⟨V, hV, hc, ht⟩ => ⟨⟨t, M.C.inertia_subset_geometric hV ht⟩, h ⟨V, hV⟩ (inertia_trivial M hc) ht, rfl⟩

theorem cuspGroups_eq (h : ∀ I ∈ X.cuspGroups, ∃ x ∈ I, x ≠ 1) : SetLike.coe '' X.cuspGroups =
    Set.image (↑) '' ((toGeometric M '' geometricInertia M ·) '' {V | ¬ toGeometric M '' geometricInertia M V ⊆ {1}}) := by
  rw [Set.image_image]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨V, hV, -, e⟩ := M.cuspGroups.le hI
    replace e := (image_geometricInertia M ⟨V, hV⟩).trans e.symm
    obtain ⟨x, hx, hx1⟩ := h I hI
    obtain ⟨y, hy, rfl⟩ := e.ge hx
    exact ⟨⟨V, hV⟩, fun h => hx1 (congrArg Subtype.val (h hy)), e⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact ⟨(M.C.inertiaGroup V).map M.f, M.cuspGroups.ge ⟨V, V.2, by_contra (hV <| inertia_trivial M ·), rfl⟩,
      (image_geometricInertia M V).symm⟩

variable [CharZero K] [RiemannLine] (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K)

theorem exists_marking_curve (hΔ : ∃ x y : X.Δ, x * y ≠ y * x) (hI : ∀ I ∈ X.cuspGroups, ∃ x ∈ I, x ≠ 1) :
    ∃ (g n : ℕ) (e : ProSurface g n ≃ₜ* X.Δ), 2 < 2 * g + n ∧ MatchesCusps e ∧
      ∀ s, ∃ φ, Extends (conjugation e (M.f s)) φ ∧ IharaValue θ (X.proj (M.f s)) (outer φ) := by
  have := compactSpace_geometric X
  have : CompactSpace M.C.geometric := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  obtain ⟨_, _, _, _, P⟩ := exists_projection (Y := M.C) ⟨M.θ, M.θ_algebraMap⟩
  obtain ⟨S, hS, h₀, h₁, stable, branch⟩ := P.exists_branchLocus
  obtain ⟨r, p, μ, hr, range, hμ, H⟩ := exists_marking_line M.C.Ω θ hS h₀ h₁
  rw [← range, ← hμ.ker] at branch
  let ν := μ.1.comp P.toLine
  have full : (P.toLine.range.map μ.1).comap μ.1 = P.toLine.range :=
    Subgroup.comap_map_eq_self (branch.trans (Subgroup.map_le_range ..))
  replace full : μ ⁻¹' Set.range ν = Set.range P.toLine := congrArg SetLike.coe
    (MonoidHom.map_range μ.1 P.toLine ▸ full)
  have trace (V : M.C.places) : μ '' inertiaAt _ V.1 ∩ Set.range ν = ν '' geometricInertia M V := by
    rw [← Set.image_inter_preimage, full, ← Set.image_preimage_eq_inter_range, Set.image_image]
    rfl
  have above : ∀ T ∈ cuspGroups 0 r, ∃ V, T ∩ Set.range ν = ν '' geometricInertia M V := by
    rintro _ ⟨i, γ, rfl⟩
    obtain ⟨V, hV⟩ := exists_liesOver (Ω := M.C.Ω) (p i)
    obtain ⟨d, hd⟩ := hμ.cusp i V hV
    obtain ⟨δ, hδ⟩ := hμ.surjective (γ * d⁻¹)
    refine ⟨⟨_, P.mem_places.2 ⟨_, hV.smul δ⟩⟩, .trans (congrArg (· ∩ _) ?_) (trace _)⟩
    have := congr(inn (μ δ) '' $hd.symm)
    rw [inertiaAt_smul]
    simp only [Set.image_image] at this ⊢
    convert this using 2 <;> simp [hδ, mul_assoc]
  have below (V) (x) (hx : x ∈ geometricInertia M V) (h : ν x ≠ 1) :
      ∃ T ∈ cuspGroups 0 r, T ∩ Set.range ν = ν '' geometricInertia M V := by
    obtain ⟨z, hz⟩ := P.mem_places.1 V.2
    obtain ⟨i, rfl⟩ : z ∈ Set.range p :=
      by_contra fun hn => h (hμ.ker.ge (inertiaAt_subset_inertiaOff hn hz (a := P.toLine x) hx))
    exact ⟨_, ⟨i, hμ.cusp i V hz⟩, trace V⟩
  obtain ⟨g, n, e, hyp, cusps, H'⟩ := exists_marking_of_galois hr hΔ ν (μ.continuous.comp P.continuous_toLine)
    (((map_continuous μ).isClosedMap.isQuotientMap (map_continuous μ) hμ.surjective).isOpen_preimage.1 (full ▸ P.isOpen_range))
    (toGeometric M) ((M.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun x => let ⟨s, hs, e⟩ := M.map.ge x.2; ⟨⟨s, hs⟩, Subtype.ext e⟩)
    (fun x hx => (toGeometric_eq_one M).2 (Subgroup.mem_subgroupOf.1 ((Subgroup.mem_map_iff_mem P.toLine_injective).1 (branch hx))))
    _ above below (ker_toGeometric_le M)
  refine ⟨g, n, e, hyp, ?_, fun s => ?_⟩
  · rw [MatchesCusps, cuspGroups_eq M hI, ← cusps]
    simp only [Set.image_image]
  obtain ⟨β, φ, τ, h, hβ, hφ, hτ⟩ :=
    H (X.proj (M.f s)).toRingEquiv s.toRingEquiv (P.semilinear _ s (M.proj_apply s)) (stable _)
  exact ⟨φ, H' (MulAut.conjNormal s) β _ φ h (fun x => hβ (P.toLine x) (P.toLine _) (by simp))
    fun x => Subtype.ext (by simp), τ, φ, hφ, rfl, hτ⟩

include M in
theorem exists_outerAction_of_model (hyp : 2 < 2 * g + n) (type : X.HasType g n) (rational : HasRationalCusps X) :
    ∃ ρ : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out (ProSurface g n), IsOuterAction X ρ ∧
      ∀ σ, ∃ α φ, outer α = ρ σ ∧ KeepsCusps α ∧ Extends α φ ∧ IharaValue θ σ (outer φ) := by
  obtain ⟨e₀, he₀⟩ := exists_matchesCusps type
  obtain ⟨x, y, hxy⟩ := exists_mul_ne hyp
  obtain ⟨g', n', e, hyp', he, H⟩ := exists_marking_curve M θ ⟨e₀ x, e₀ y, by simpa [← map_mul] using hxy⟩
    fun _ => he₀.exists_ne_one hyp
  obtain ⟨rfl, rfl⟩ := he₀.type_eq hyp hyp' he
  obtain ⟨ρ, hρ, value⟩ := he.exists_outerAction
  refine ⟨ρ, hρ, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ σ
  obtain rfl : X.proj (M.f s) = σ := AlgEquiv.ext fun y => M.θ.injective ((M.proj_apply s y).trans (hs y).symm)
  obtain ⟨φ, hφ⟩ := H s
  exact ⟨_, φ, (value _).symm, he.keepsCusps rational _, hφ⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
