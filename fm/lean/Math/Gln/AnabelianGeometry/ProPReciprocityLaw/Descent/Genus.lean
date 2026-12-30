import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Universal
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Covers
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.TateInvariants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism Descent

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g g' : ℕ} {k P : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P]

namespace Descent.Genus
variable [TotallyDisconnectedSpace P]

theorem bundled (h : IsProSurfaceGroup p g P) : Forms.IsProSurfaceGroup p g (.of P) := h

variable [hp : Fact p.Prime]

theorem genus_le (h : IsProSurfaceGroup p g P) (h' : IsProSurfaceGroup p g' P) : g ≤ g' := by
  classical
  obtain ⟨f, hf, onto⟩ := (bundled h).exists_homology 1
  obtain ⟨a, b, hab⟩ := (bundled h').exists_presentation
  let Q := Multiplicative (Fin (2 * g) → ZMod (p ^ 1))
  have pow (x : Q) : x ^ p ^ 1 = 1 := funext fun i => show p ^ 1 • x.toAdd i = 0 by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have rank : Group.rank Q ≤ 2 * g' :=
    (Group.rank_le (S := Finset.univ.image (Sum.elim (f ∘ a) (f ∘ b))) <| (Subgroup.eq_top_iff' _).2 <|
      onto.forall.2 fun x => by simpa using hab.mem_closure (fun x => ⟨1, pow x⟩) hf x).trans
      (Finset.card_image_le.trans (by simp [two_mul]))
  have : p ^ (2 * g) ∣ p ^ Group.rank Q := by simpa [Q] using card_dvd_exponent_pow_rank' Q pow
  rw [Nat.pow_dvd_pow_iff_le_right hp.1.one_lt] at this
  omega

theorem genus_unique (h : IsProSurfaceGroup p g P) (h' : IsProSurfaceGroup p g' P) : g = g' :=
  (genus_le h h').antisymm (genus_le h' h)

open AnabelianReciprocityLaw.DeRham in
variable (p) in
theorem isTateField_padicAlgCl : IsTateField p (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  refine ⟨UniformSpace.Completion.denseRange_coe, fun s c h => ?_⟩
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 <| (eventually_all_finset s
    (p := fun x (g : LocalGroup p) => g x = x)).2 fun x _ => (Tate.openStabilizer x).mem_nhds_one
  exact eq_zero_of_act_eq_cyclotomic_smul G fun g hg => h g.toRingEquiv ⟨act g, act_algebraMap g⟩ _
    (AddMonoidHomClass.isometry_of_norm (act g) (norm_act g)) (act_coe g) (hG g hg)
    fun _ => cyclotomicCharacter.spec p g.toRingEquiv

end Descent.Genus

namespace UniversalCover
variable (X : UniversalCover p k P)

theorem genus_cover (V : OpenSubgroup P) :
    (genus k (X.cover V.toSubgroup) : ℤ) - 1 = V.index * (genus k X.F - 1) := by
  obtain ⟨R, hR, h⟩ := riemannHurwitz k X.F (X.cover V.toSubgroup)
  obtain rfl : R = 0 := by ext w; simp [hR, X.ramificationIndex_cover]
  rw [X.finrank_cover, map_zero] at h
  linarith

theorem genus_level (V : OpenSubgroup P) :
    (genus k (X.level V.toSubgroup) : ℤ) - 1 = V.index * (genus k X.F - 1) := X.genus_cover V

variable [Fact p.Prime]

omit [CharZero k] in
theorem exists_eigenfunction (R : RootSystem p k) {V : OpenSubgroup P} {β : P → ℤ_[p]}
    (hβ : IsCharacter V.toSubgroup β) (n : ℕ) : ∃ (y : X.E) (f : X.level V.toSubgroup), y ≠ 0 ∧
      y ^ p ^ n = f ∧ (∀ v : Place k (X.level V.toSubgroup), (p : ℤ) ^ n ∣ v.ord f) ∧
      ∀ γ ∈ V, γ • y = R.pow n (β γ) • y := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Gal(X.E/X.level V.toSubgroup) ≃ₜ* V.toSubgroup, ∀ σ y, (ρ σ).1 • y = σ y :=
    ⟨_, Levels.galoisEquiv_symm_smul (G := V.toSubgroup) (E := X.E) _ (X.restrict V).isOpen⟩
  obtain ⟨b, b0, hb⟩ := exists_coboundary (fun σ => R.pow n (β (ρ σ)) • (1 : X.E)) (fun σ τ => by
    rw [map_mul, Subgroup.coe_mul, hβ.2 _ (ρ σ).2 _ (ρ τ).2, R.pow_add, ← hρ, smul_comm]
    simp [mul_smul]) <| by
    filter_upwards [((isLocallyConstant_toZModPow n).comp_continuous (hβ.1.comp_continuous
      (continuous_subtype_val.comp (map_continuous ρ)) fun σ => (ρ σ).2)).eventually_eq 1] with σ h
    rw [show R.pow n (β (ρ σ)) = R.pow n (β (ρ 1)) from R.pow_eq_iff.2 h]
    simp [hβ.map_one]
  have eigen (γ) (hγ : γ ∈ V) : γ • b⁻¹ = R.pow n (β γ) • b⁻¹ := by
    have := hb (ρ.symm ⟨γ, hγ⟩)
    rw [← hρ, ρ.apply_symm_apply] at this
    rw [smul_inv'']
    exact inv_eq_of_mul_eq_one_right (by rw [← smul_one_mul _ b⁻¹, ← mul_assoc, this, mul_inv_cancel₀ b0])
  let f : X.level V.toSubgroup := ⟨b⁻¹ ^ p ^ n, X.mem_level.2 fun γ hγ => by
    rw [smul_pow', eigen γ hγ, smul_pow, R.pow_pow, one_smul]⟩
  refine ⟨b⁻¹, f, inv_ne_zero b0, rfl, fun v => ?_, eigen⟩
  obtain ⟨U, le, mem⟩ : ∃ U : OpenSubgroup P, X.level V.toSubgroup ≤ X.level U.toSubgroup ∧
      b⁻¹ ∈ X.level U.toSubgroup := ⟨V ⊓ ⟨_, X.isOpen b⁻¹⟩, X.level_antitone inf_le_left, fun γ => γ.2.2⟩
  obtain ⟨w, rfl⟩ := Place.comap_surjective (IntermediateField.inclusion le) v
  have e := w.ord_map (IntermediateField.inclusion le) f
  rw [X.ramificationIndex_level, show IntermediateField.inclusion le f = ⟨_, mem⟩ ^ p ^ n from rfl,
    w.ord_pow] at e
  exact ⟨w.ord ⟨_, mem⟩, by simpa using e.symm⟩

variable [TotallyDisconnectedSpace P] [RiemannExistence]

theorem isProSurfaceGroup_of_isGaloisGroup (hP : IsProPGroup p P) (F : Type) [Field F] [Algebra k F]
    [IsFunctionField k F] [Algebra F X.E] [IsScalarTower k F X.E] [IsGaloisGroup P F X.E] :
    IsProSurfaceGroup p (genus k F) P := by
  let Ω := AlgebraicClosure X.E
  have := Algebra.charZero_of_charZero k F
  have := Levels.isGalois F X.isOpen
  have : IsAlgClosure F Ω := ⟨inferInstance, .trans F X.E Ω⟩
  obtain ⟨π, onto, -, inertia, maximal⟩ := X.exists_projection Ω F
  obtain ⟨G, ρ, a, b, hρ, hab, ker⟩ := RiemannExistence.exists_presentation k F Ω
  obtain ⟨π, rfl⟩ := exists_factor_of_ker_le hρ π <| ker.trans_le <|
    Subgroup.topologicalClosure_minimal (t := π.toMonoidHom.ker) _ (iSup_le inertia)
      (isClosed_singleton.preimage (map_continuous π))
  replace onto : Function.Surjective π := .of_comp (g := ρ) onto
  refine ⟨hP, π ∘ a, π ∘ b, surfaceWord_comp_eq_one hab.1 π.toMonoidHom, fun Q _ _ a' b' hQ h => ?_⟩
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨f, ⟨hf, rfl, rfl⟩, unique⟩ := (IsProPresentation.of_isSurfacePresentation p hab).2 Q a' b' hQ h
  obtain ⟨f', e⟩ := exists_factor_of_ker_le onto ⟨f, hf.continuous⟩ <| hρ.forall.2 <|
    maximal Q (f.comp ρ.toMonoidHom) hQ (hf.comp_continuous (map_continuous ρ)) fun w σ h =>
      (congrArg f (ker.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_iSup_of_mem w h)))).trans f.map_one
  obtain rfl : f'.toMonoidHom.comp π.toMonoidHom = f := congrArg (·.toMonoidHom) e
  exact ⟨f'.toMonoidHom, ⟨(IsLocallyConstant.iff_continuous _).2 (map_continuous f'), rfl, rfl⟩, fun φ hφ =>
    (MonoidHom.cancel_right (f := π.toMonoidHom) onto).1
      (unique _ ⟨hφ.1.comp_continuous (map_continuous π), hφ.2⟩)⟩

theorem isProSurfaceGroup (hP : IsProPGroup p P) : IsProSurfaceGroup p (genus k X.F) P :=
  X.isProSurfaceGroup_of_isGaloisGroup hP X.F

theorem genus_eq (hP : IsProSurfaceGroup p g P) : genus k X.F = g :=
  Genus.genus_unique (X.isProSurfaceGroup hP.1) hP

theorem isProSurfaceGroup_iff (hP : IsProPGroup p P) : IsProSurfaceGroup p g P ↔ genus k X.F = g :=
  ⟨X.genus_eq, fun h => h ▸ X.isProSurfaceGroup hP⟩

theorem isProSurfaceGroup_level (hP : IsProPGroup p P) (V : OpenSubgroup P) :
    IsProSurfaceGroup p (genus k (X.level V.toSubgroup)) V.toSubgroup :=
  let _ : Algebra (X.level V.toSubgroup) (X.restrict V).E := (inferInstance : Algebra _ X.E)
  have : IsScalarTower k (X.level V.toSubgroup) (X.restrict V).E := .of_algebraMap_eq' rfl
  have : IsGaloisGroup V.toSubgroup (X.level V.toSubgroup) (X.restrict V).E := X.isGaloisGroup_level _
  (X.restrict V).isProSurfaceGroup_of_isGaloisGroup (Levels.isProPGroup_subgroup hP _) _

theorem genus_level_eq (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (V : OpenSubgroup P) :
    genus k (X.level V.toSubgroup) = V.index * (g - 1) + 1 := by
  zify [hg]
  rw [← X.genus_eq hP, ← X.genus_level, sub_add_cancel]

theorem le_genus_level (hP : IsProSurfaceGroup p g P) (V : OpenSubgroup P) :
    g ≤ genus k (X.level V.toSubgroup) := by
  obtain rfl | hg := g.eq_zero_or_pos
  · exact Nat.zero_le _
  have := Nat.le_mul_of_pos_left (g - 1) (Nat.pos_of_ne_zero V.toSubgroup.index_ne_zero_of_finite)
  rw [X.genus_level_eq hg hP]
  omega

include X in
theorem isProSurfaceGroup_openSubgroup (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (V : OpenSubgroup P) :
    IsProSurfaceGroup p (V.index * (g - 1) + 1) V.toSubgroup :=
  X.genus_level_eq hg hP V ▸ X.isProSurfaceGroup_level hP.1 V

theorem exists_isDualBasis (hP : IsProPGroup p P) (V : OpenSubgroup P) :
    ∃ (e : Fin (2 * genus k (X.level V.toSubgroup)) → P) (β : _ → P → ℤ_[p]),
      IsDualBasis V.toSubgroup e β := by
  obtain ⟨a, b, h⟩ := (Genus.bundled (X.isProSurfaceGroup_level hP V)).exists_presentation
  obtain ⟨e, β, h⟩ := exists_isDualBasis_range (P := .of P) h hP
    ⟨V.toSubgroup.subtype, continuous_subtype_val⟩ fun χ _ hx => (congrArg χ (Subtype.ext hx)).trans (map_one χ)
  exact ⟨e, β, (congrArg (IsDualBasis (P := P) · e β) V.toSubgroup.range_subtype).mp h⟩

theorem exists_isCanonicalPencil (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ t r : X.F, IsCanonicalPencil k t r := MochizukiProPIsomorphism.exists_isCanonicalPencil (hg.trans (X.genus_eq hP).ge)

def toCover (hP : IsProPGroup p P) {t r : X.F} (h : IsCanonicalPencil k t r) :
    Cover p k X.F X.E (.of P) where
  t := t
  r := r
  pencil := h
  roots := (RootSystem.nonempty p k).some
  galois := X.galoisEquiv.toMulEquiv.symm
  galois_smul := Levels.galoisEquiv_symm_smul X.F X.isOpen
  level M := X.cover M.toSubgroup
  mem_level := X.mem_cover
  mem_of_smul_eq {M _} := X.mem_of_smul_eq M.isClosed
  exists_mem_level := X.exists_mem_level
  isFunctionField M := X.isFunctionField_cover M.toOpenSubgroup
  pencil_level M := h.map (IsScalarTower.toAlgHom k X.F _) (X.ramificationIndex_cover M.toOpenSubgroup)
  dualBasis M := X.exists_isDualBasis hP M.toOpenSubgroup
  kummer {M _} := X.exists_eigenfunction _ (V := M.toOpenSubgroup)

end UniversalCover
end MainClauses.AnabelianReciprocity.ProP
