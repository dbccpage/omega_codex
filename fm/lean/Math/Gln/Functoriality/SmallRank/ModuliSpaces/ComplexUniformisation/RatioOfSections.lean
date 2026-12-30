import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.SeveralComplexVariables.HolomorphicIsSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrameMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationPullbackLineBundle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MultiplicationPullbackTranslationInvariant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.ConstantScalarUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TorsionTranslationMultiplication
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PointsWithSameVanishing
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme.Modules
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {A A' : Scheme.{0}} {M N : A.Modules} {U U' U'' W : A.Opens} {P : Spec (CommRingCat.of ℂ) ⟶ A}

noncomputable def ev (P : Spec (CommRingCat.of ℂ) ⟶ A) (U : A.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(A, U) →+* ℂ :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

theorem ev_apply (h : ⊤ ≤ P ⁻¹ᵁ U) (g : Γ(A, U)) :
    ev P U h g = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (P.appLE U ⊤ h g) := rfl

theorem in_mono (h : ⊤ ≤ P ⁻¹ᵁ W) (hW : W ≤ U) : ⊤ ≤ P ⁻¹ᵁ U := fun _ hx => hW (h hx)
theorem in_inf (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ P ⁻¹ᵁ U') : ⊤ ≤ P ⁻¹ᵁ (U ⊓ U') := fun _ hx => ⟨h hx, h' hx⟩

theorem ev_res (h : ⊤ ≤ P ⁻¹ᵁ W) (hW : W ≤ U) (g : Γ(A, U)) :
    ev P W h (A.presheaf.map (homOfLE hW).op g) = ev P U (in_mono h hW) g := by
  rw [ev_apply, ev_apply, ← CommRingCat.comp_apply (A.presheaf.map _), Scheme.Hom.map_appLE]

theorem ev_app (φ : A' ⟶ A) (P : Spec (CommRingCat.of ℂ) ⟶ A') (h : ⊤ ≤ (P ≫ φ) ⁻¹ᵁ U) (g : Γ(A, U)) :
    ev P (φ ⁻¹ᵁ U) h (φ.app U g) = ev (P ≫ φ) U h g := by
  rw [ev_apply, ev_apply, Scheme.Hom.comp_appLE]; rfl

noncomputable def rs (h : W ≤ U) (s : Γ(M, U)) : Γ(M, W) := M.presheaf.map (homOfLE h).op s

theorem restrict_restrict_section₂ (h : W ≤ U) (h' : U ≤ U') (s : Γ(M, U')) : rs h (rs h' s) = rs (h.trans h') s := by
  rw [rs, rs, rs, ← CategoryTheory.comp_apply, ← M.presheaf.map_comp]; rfl

theorem restrict_smul_section (h : W ≤ U) (g : Γ(A, U)) (s : Γ(M, U)) :
    rs h (g • s) = A.presheaf.map (homOfLE h).op g • rs h s := Scheme.Modules.map_smul _ _ _ _

theorem restrict_section_app (φ : M ⟶ N) (h : W ≤ U) (s : Γ(M, U)) : rs h (φ.app U s) = φ.app W (rs h s) := by
  have := (φ.mapPresheaf).naturality (homOfLE h).op
  exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(N, W))) this) s).symm

def Rat (s : Γ(M, U)) (t : Γ(M, U')) (P : Spec (CommRingCat.of ℂ) ⟶ A) (z : ℂ) : Prop :=
  ∃ (W : A.Opens) (h : W ≤ U) (h' : W ≤ U') (hP : ⊤ ≤ P ⁻¹ᵁ W) (g : Γ(A, W)),
    rs h s = g • rs h' t ∧ ev P W hP g = z

variable {s : Γ(M, U)} {t : Γ(M, U')} {u : Γ(M, U'')} {z z' : ℂ}

theorem restrict_trans_eq_smul {W' : A.Opens} {h : W ≤ U} {h' : W ≤ U'} {g : Γ(A, W)} (e : rs h s = g • rs h' t) (k : W' ≤ W) :
    rs (k.trans h) s = A.presheaf.map (homOfLE k).op g • rs (k.trans h') t := by
  rw [← restrict_restrict_section₂ k h, e, restrict_smul_section, restrict_restrict_section₂]

theorem Rat.in₁ (h : Rat s t P z) : ⊤ ≤ P ⁻¹ᵁ U := by obtain ⟨W, a, b, c, -⟩ := h; exact in_mono c a

theorem Rat.trans (h : Rat s t P z) (h' : Rat t u P z') : Rat s u P (z * z') := by
  obtain ⟨W, a, b, c, g, e, rfl⟩ := h
  obtain ⟨W', a', b', c', g', e', rfl⟩ := h'
  refine ⟨W ⊓ W', inf_le_left.trans a, inf_le_right.trans b', in_inf c c',
    A.presheaf.map (homOfLE inf_le_left).op g * A.presheaf.map (homOfLE inf_le_right).op g', ?_, ?_⟩
  · rw [restrict_trans_eq_smul e inf_le_left, mul_smul, ← restrict_trans_eq_smul e' inf_le_right]
  · rw [map_mul, ev_res, ev_res]

theorem Rat.uniq (ht : IsFrameOn t U') (h : Rat s t P z) (h' : Rat s t P z') : z = z' := by
  obtain ⟨W, a, b, c, g, e, rfl⟩ := h
  obtain ⟨W', a', b', c', g', e', rfl⟩ := h'
  have e1 := restrict_trans_eq_smul e (inf_le_left (b := W'))
  have e2 := restrict_trans_eq_smul e' (inf_le_right (a := W))
  have := (ht (inf_le_left.trans b) (inf_le_left.trans b)).1 (e1.symm.trans e2)
  rw [← ev_res (in_inf c c') inf_le_left, this, ev_res]

theorem Rat.ratio_restrict_left_one (k : W ≤ U) (h : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(M, U)) : Rat (rs k s) s P 1 :=
  ⟨W, le_rfl, k, h, 1, by rw [restrict_restrict_section₂, one_smul], map_one _⟩

theorem Rat.ratio_restrict_right_one (k : W ≤ U) (h : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(M, U)) : Rat s (rs k s) P 1 :=
  ⟨W, k, le_rfl, h, 1, by rw [restrict_restrict_section₂, one_smul], map_one _⟩

theorem Rat.refl (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(M, U)) : Rat s s P 1 :=
  ⟨U, le_rfl, le_rfl, h, 1, by rw [one_smul], map_one _⟩

theorem Rat.smul (h : ⊤ ≤ P ⁻¹ᵁ U) (g : Γ(A, U)) (s : Γ(M, U)) : Rat (g • s) s P (ev P U h g) :=
  ⟨U, le_rfl, le_rfl, h, _, restrict_smul_section _ _ _, ev_res _ _ _⟩

theorem Rat.map (φ : M ⟶ N) (h : Rat s t P z) : Rat (φ.app U s) (φ.app U' t) P z := by
  obtain ⟨W, a, b, c, g, e, rfl⟩ := h
  exact ⟨W, a, b, c, g, by rw [restrict_section_app, restrict_section_app, e, Scheme.Modules.Hom.app_smul], rfl⟩

theorem Rat.pb (φ : A' ⟶ A) {P : Spec (CommRingCat.of ℂ) ⟶ A'} (h : Rat s t (P ≫ φ) z) :
    Rat (pullbackLocalSection φ s) (pullbackLocalSection φ t) P z := by
  obtain ⟨W, a, b, c, g, e, rfl⟩ := h
  refine ⟨φ ⁻¹ᵁ W, fun _ hx => a hx, fun _ hx => b hx, c, φ.app W g, ?_, ev_app _ _ _ _⟩
  rw [rs, rs, map_homOfLE_pullbackLocalSection φ a, map_homOfLE_pullbackLocalSection φ b,
    ← pullbackLocalSection_smul]
  exact congrArg _ e

theorem Rat.tensor {s' : Γ(N, U)} {t' : Γ(N, U')} (h : Rat s t P z) (h' : Rat s' t' P z') :
    Rat (tensorSections s s') (tensorSections t t') P (z * z') := by
  obtain ⟨W, a, b, c, g, e, rfl⟩ := h
  obtain ⟨W', a', b', c', g', e', rfl⟩ := h'
  refine ⟨W ⊓ W', inf_le_left.trans a, inf_le_right.trans b', in_inf c c',
    A.presheaf.map (homOfLE inf_le_left).op g * A.presheaf.map (homOfLE inf_le_right).op g', ?_, ?_⟩
  · rw [rs, rs, map_homOfLE_tensorSections, map_homOfLE_tensorSections, mul_smul,
      ← tensorSections_smul_right, ← tensorSections_smul_left]
    exact congrArg₂ _ (restrict_trans_eq_smul e inf_le_left) (restrict_trans_eq_smul e' inf_le_right)
  · rw [map_mul, ev_res, ev_res]

theorem Rat.pow (h : Rat s t P z) (n : ℕ) : Rat (tensorPowSection s n) (tensorPowSection t n) P (z ^ n) := by
  induction n with
  | zero =>
    obtain ⟨W, a, b, c, -⟩ := h
    exact ⟨W, a, b, c, 1, by rw [one_smul]; exact (map_unitSection _).trans (map_unitSection _).symm,
      by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.tensor h

theorem Rat.comp_congr {X : Scheme.{0}} {T : A' ⟶ A} {g : A ⟶ X} {k : A' ⟶ X} (e : T ≫ g = k) (L : X.Modules)
    {V : X.Opens} (s : Γ(L, V)) {P : Spec (CommRingCat.of ℂ) ⟶ A'} (h : ⊤ ≤ (P ≫ k) ⁻¹ᵁ V) :
    Rat (((pullbackComp T g).app L ≪≫ (pullbackCongr e).app L).hom.app _
      (pullbackLocalSection T (pullbackLocalSection g s))) (pullbackLocalSection k s) P 1 := by
  subst e
  have : ((pullbackComp T g).app L ≪≫ (pullbackCongr rfl).app L).hom = (pullbackComp T g).hom.app L := by
    simp [pullbackCongr]
  rw [this, pullbackComp_hom_app_pullbackLocalSection]
  exact Rat.refl (U := (T ≫ g) ⁻¹ᵁ V) (P := P) h _

open Classical in
noncomputable def rho (s : Γ(M, U)) (t : Γ(M, U')) (P : Spec (CommRingCat.of ℂ) ⟶ A) : ℂ :=
  if h : ∃ z, Rat s t P z then h.choose else 0

theorem Rat.rho_eq (ht : IsFrameOn t U') (h : Rat s t P z) : rho s t P = z := by
  have h' : ∃ z, Rat s t P z := ⟨z, h⟩
  rw [rho, dif_pos h']; exact h'.choose_spec.uniq ht h

theorem exists_coef (ht : IsFrameOn t U') (s : Γ(M, U)) : ∃ g : Γ(A, U ⊓ U'), ∀ P (h : ⊤ ≤ P ⁻¹ᵁ (U ⊓ U')),
    Rat s t P (ev P _ h g) := by
  obtain ⟨g, hg⟩ := (ht (inf_le_right (a := U)) inf_le_right).2 (rs inf_le_left s)
  exact ⟨g, fun P h => ⟨_, inf_le_left, inf_le_right, h, g, hg.symm, rfl⟩⟩

theorem rat_rho (ht : IsFrameOn t U') (s : Γ(M, U)) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ P ⁻¹ᵁ U') :
    Rat s t P (rho s t P) := by
  obtain ⟨g, hg⟩ := exists_coef ht s
  have := hg P (in_inf h h')
  rwa [this.rho_eq ht]

theorem rho_ne (hs : IsFrameOn s U) (ht : IsFrameOn t U') (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ P ⁻¹ᵁ U') :
    rho s t P ≠ 0 :=
  left_ne_zero_of_mul_eq_one (((rat_rho ht s h h').trans (rat_rho hs t h' h)).uniq hs (Rat.refl h s))
end UnitarySimilitudeShimura.LineBundleFrames
end
section
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)}

theorem lat_rep (h : IsLat Λ) : ∃ (r : (Fin g → ℂ) → (Fin g → ℂ)) (R : ℝ), (∀ v, v - r v ∈ Λ) ∧
    (∀ v, ‖r v‖ ≤ R) ∧ ∀ v, ∀ a ∈ Λ, r (v + a) = r v := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨ZSpan.fract b, ∑ i, ‖b i‖, fun v => ?_, ZSpan.norm_fract_le b, fun v a ha => ?_⟩
  · rw [ZSpan.fract_apply, sub_sub_cancel]; exact (ZSpan.floor b v).2
  · rw [add_comm]; exact ZSpan.fract_zSpan_add b v ha

theorem lat_fin (h : IsLat Λ) (R : ℝ) : {a | a ∈ Λ ∧ ‖a‖ ≤ R}.Finite := by
  obtain ⟨b, rfl⟩ := h
  refine (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := 0) (r := R))).subset ?_
  rintro a ⟨h1, h2⟩
  exact ⟨by simpa using h2, h1⟩

theorem per_bdd (h : IsLat Λ) {F : Type*} [NormedAddCommGroup F] (f : (Fin g → ℂ) → F)
    (hc : Continuous f) (hp : ∀ a ∈ Λ, ∀ v, f (v + a) = f v) : ∃ M, ∀ v, ‖f v‖ ≤ M := by
  obtain ⟨r, R, h1, h2, -⟩ := lat_rep h
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin g → ℂ) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun v => ?_⟩
  have := hp _ (h1 v) (r v)
  rw [add_sub_cancel] at this
  rw [this]; exact hM _ (by simpa using h2 v)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem per_const (h : IsLat Λ) (f : (Fin g → ℂ) → F)
    (hc : Differentiable ℂ f) (hp : ∀ a ∈ Λ, ∀ v, f (v + a) = f v) (v w) : f v = f w := by
  obtain ⟨M, hM⟩ := per_bdd h f hc.continuous hp
  refine hc.apply_eq_apply_of_bounded ?_ v w
  exact isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

structure Coc (Λ : Submodule ℤ (Fin g → ℂ)) (A : (Fin g → ℂ) → (Fin g → ℂ) → F) (κ ε : ℂ)
    (c : (Fin g → ℂ) → F) : Prop where
  diff : ∀ a ∈ Λ, Differentiable ℂ (A a)
  additiveCocycle : ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ v, A (a + b) v = A a (v + b) + A b v
  dbl : ∀ a ∈ Λ, ∀ v, κ • A ((2 : ℂ) • a) ((2 : ℂ) • v) = c a + (3 : ℂ) • A a v + ε • A (-a) (-v)

variable {A : (Fin g → ℂ) → (Fin g → ℂ) → F} {κ ε : ℂ} {c : (Fin g → ℂ) → F}

theorem two_mem {a : Fin g → ℂ} (ha : a ∈ Λ) : (2 : ℂ) • a ∈ Λ := by
  rw [two_smul]; exact Λ.add_mem ha ha

theorem Coc.zero_of_const (h : Coc Λ A κ ε 0) (hc : ∀ a ∈ Λ, ∀ v w, A a v = A a w)
    (hk : 2 * κ - 3 + ε ≠ 0) : ∀ a ∈ Λ, ∀ v, A a v = 0 := by
  intro a ha v
  have h0 : A 0 v = 0 := by
    have := h.additiveCocycle 0 Λ.zero_mem 0 Λ.zero_mem v
    simpa using this
  have h1 : A (-a) (-v) = - A a v := by
    have := h.additiveCocycle (-a) (Λ.neg_mem ha) a ha v
    rw [neg_add_cancel, h0, hc _ (Λ.neg_mem ha) _ (-v)] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : A ((2 : ℂ) • a) ((2 : ℂ) • v) = (2 : ℂ) • A a v := by
    rw [two_smul ℂ a, h.additiveCocycle a ha a ha, two_smul ℂ (A a v), hc a ha _ v, hc a ha ((2 : ℂ) • v) v]
  have h3 := h.dbl a ha v
  rw [h1, h2] at h3
  have : (2 * κ - 3 + ε) • A a v = 0 := by
    simp only [Pi.zero_apply, zero_add] at h3
    linear_combination (norm := module) h3
  exact (smul_eq_zero.1 this).resolve_left hk

theorem Coc.cocycle_locally_bounded (hl : IsLat Λ) (h : Coc Λ A κ ε c) (R : ℝ) :
    ∃ M, ∀ a ∈ Λ, ∀ v, ‖a‖ ≤ R → ‖v‖ ≤ R → ‖A a v‖ ≤ M := by
  have hb : Bornology.IsBounded (⋃ a ∈ {a | a ∈ Λ ∧ ‖a‖ ≤ R}, A a '' Metric.closedBall 0 R) := by
    rw [Bornology.isBounded_biUnion (lat_fin hl R)]
    intro a ha
    exact ((isCompact_closedBall 0 R).image (h.diff a ha.1).continuous).isBounded
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
  refine ⟨M, fun a ha v h1 h2 => hM _ ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨a, ⟨ha, h1⟩, v, by simpa using h2, rfl⟩

theorem Coc.zero_of_eight (hl : IsLat Λ) (h : Coc Λ A 8 (-1) 0) : ∀ a ∈ Λ, ∀ v, A a v = 0 := by
  obtain ⟨r, R, h1, h2, h3⟩ := lat_rep hl
  have hR : 0 ≤ R := (norm_nonneg _).trans (h2 0)
  set ρ : (Fin g → ℂ) → F := fun v => A (v - r v) (r v) with hρ
  have key : ∀ a ∈ Λ, ∀ v, A a v = ρ (v + a) - ρ v := by
    intro a ha v
    have := h.additiveCocycle a ha _ (h1 v) (r v)
    rw [add_sub_cancel] at this
    simp only [hρ, h3 v a ha]
    rw [show v + a - r v = a + (v - r v) by abel, this]; abel
  obtain ⟨M, hM⟩ := h.cocycle_locally_bounded hl (3 * R + 1)
  have hM1 : ∀ v, ‖v‖ ≤ 2 * R + 1 → ‖ρ v‖ ≤ M := fun v hv =>
    hM _ (h1 v) _ ((norm_sub_le _ _).trans (by linarith [h2 v])) (by linarith [h2 v])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM1 0 (by simp; linarith))
  have step : ∀ v, ‖ρ v‖ ≤ 3 * M → ‖ρ (-v)‖ ≤ 3 * M → ‖ρ ((2 : ℂ) • v)‖ ≤ 3 * M := by
    intro v a1 a2
    have e := h.dbl _ (h1 v) (r v)
    rw [key _ (two_mem (h1 v)), key _ (Λ.neg_mem (h1 v)), ← smul_add, ← neg_add, add_sub_cancel] at e
    have e2 : (8 : ℂ) • ρ ((2 : ℂ) • v) = (8 : ℂ) • ρ ((2 : ℂ) • r v) + (3 : ℂ) • ρ v - ρ (-v) + ρ (-r v) := by
      simp only [Pi.zero_apply, zero_add] at e
      linear_combination (norm := module) e
    have b1 := hM1 ((2 : ℂ) • r v) (by rw [norm_smul]; simp; linarith [h2 v])
    have b2 := hM1 (-r v) (by rw [norm_neg]; linarith [h2 v])
    have b3 : ‖(8 : ℂ) • ρ ((2 : ℂ) • v)‖ ≤ ‖(8 : ℂ) • ρ ((2 : ℂ) • r v)‖ + ‖(3 : ℂ) • ρ v‖ + ‖ρ (-v)‖
        + ‖ρ (-r v)‖ := by
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    simp only [norm_smul, Complex.norm_ofNat] at b3
    linarith
  have ind : ∀ k : ℕ, ∀ v, ‖v‖ ≤ 2 ^ k → ‖ρ v‖ ≤ 3 * M := by
    intro k
    induction k with
    | zero => intro v hv; exact (hM1 v (by simp at hv; linarith)).trans (by linarith)
    | succ k ih =>
      intro v hv
      have hn : ‖(2 : ℂ)⁻¹ • v‖ ≤ 2 ^ k := by
        rw [norm_smul]; simp; rw [pow_succ] at hv; linarith
      have := step _ (ih _ hn) (ih _ (by rwa [norm_neg]))
      rwa [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at this
  have all : ∀ v, ‖ρ v‖ ≤ 3 * M := fun v => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖v‖ (one_lt_two (α := ℝ))
    exact ind k v hk.le
  refine h.zero_of_const (fun a ha v w => ?_) (by norm_num)
  refine (h.diff a ha).apply_eq_apply_of_bounded ?_ v w
  refine isBounded_iff_forall_norm_le.2 ⟨6 * M, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [key a ha]
  exact (norm_sub_le _ _).trans (by linarith [all (x + a), all x])
end UnitarySimilitudeShimura.LineBundleFrames
end
section
open Complex Metric Filter Topology
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {g : ℕ}

noncomputable def Tr (f : (Fin g → ℂ) → ℂ) (x : Fin g → ℂ) : ℂ :=
  3 * f ((2 : ℂ)⁻¹ • x) + f (-((2 : ℂ)⁻¹ • x))

theorem norm_half (x : Fin g → ℂ) : ‖(2 : ℂ)⁻¹ • x‖ = ‖x‖ / 2 := by
  rw [norm_smul]; simp; ring

theorem half_mem {r : ℝ} {x : Fin g → ℂ} (hx : x ∈ ball (0 : Fin g → ℂ) r) :
    (2 : ℂ)⁻¹ • x ∈ ball (0 : Fin g → ℂ) r ∧ -((2 : ℂ)⁻¹ • x) ∈ ball (0 : Fin g → ℂ) r := by
  simp only [mem_ball_zero_iff, norm_neg, norm_half] at *
  constructor <;> linarith [norm_nonneg x]

def HasQuadraticDerivBound (r K : ℝ) (f : (Fin g → ℂ) → ℂ) : Prop := f 0 = 0 ∧ ∀ x ∈ ball (0 : Fin g → ℂ) r,
  ∃ f' : (Fin g → ℂ) →L[ℂ] ℂ, HasFDerivAt f f' x ∧ ‖f'‖ ≤ K * ‖x‖ ^ 2

theorem HasQuadraticDerivBound.tr {r K : ℝ} {f : (Fin g → ℂ) → ℂ} (h : HasQuadraticDerivBound r K f) : HasQuadraticDerivBound r (K / 2) (Tr f) := by
  refine ⟨by simp [Tr, h.1], fun x hx => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h.2 _ (half_mem hx).1
  obtain ⟨b, hb, hb'⟩ := h.2 _ (half_mem hx).2
  have h1 := (ha.comp x ((hasFDerivAt_id x).const_smul (2 : ℂ)⁻¹)).const_mul 3
  have h2 := hb.comp x ((hasFDerivAt_id x).const_smul (2 : ℂ)⁻¹).neg
  refine ⟨(3 * 2⁻¹ : ℂ) • a - (2⁻¹ : ℂ) • b, ?_, ?_⟩
  · refine (h1.add h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_; simp; ring
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_half] at hb'
    rw [norm_half] at ha'
    simp only [norm_smul, norm_mul, norm_inv, Complex.norm_ofNat]
    nlinarith

theorem HasQuadraticDerivBound.solve {r K : ℝ} {G : (Fin g → ℂ) → ℂ} (hr : 0 < r) (hK : 0 ≤ K) (h : HasQuadraticDerivBound r K G) :
    ∃ u : (Fin g → ℂ) → ℂ, ∀ x ∈ ball (0 : Fin g → ℂ) r, DifferentiableAt ℂ u x ∧ u x = G x + Tr u x := by
  have hn : ∀ n : ℕ, HasQuadraticDerivBound r (K * (1 / 2) ^ n) (Tr^[n] G) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      convert ih.tr using 1; ring
  have hs : Summable fun n : ℕ => K * (1 / 2) ^ n * r ^ 2 :=
    (summable_geometric_two.mul_left K).mul_right _
  have hd : ∀ n x, x ∈ ball (0 : Fin g → ℂ) r → HasFDerivAt (Tr^[n] G) (fderiv ℂ (Tr^[n] G) x) x :=
    fun n x hx => by obtain ⟨a, ha, -⟩ := (hn n).2 x hx; exact ha.differentiableAt.hasFDerivAt
  have hb : ∀ n x, x ∈ ball (0 : Fin g → ℂ) r → ‖fderiv ℂ (Tr^[n] G) x‖ ≤ K * (1 / 2) ^ n * r ^ 2 :=
    fun n x hx => by
      obtain ⟨a, ha, ha'⟩ := (hn n).2 x hx
      rw [ha.fderiv]
      refine ha'.trans ?_
      have := (mem_ball_zero_iff.1 hx).le
      gcongr
  have h0 : Summable fun n => Tr^[n] G 0 := by simp only [fun n => (hn n).1]; exact summable_zero
  have hc := (convex_ball (0 : Fin g → ℂ) r).isPreconnected
  have hsum : ∀ x ∈ ball (0 : Fin g → ℂ) r, Summable fun n => Tr^[n] G x := fun x hx =>
    summable_of_summable_hasFDerivAt_of_isPreconnected hs isOpen_ball hc hd hb (mem_ball_self hr) h0 hx
  refine ⟨fun x => ∑' n, Tr^[n] G x, fun x hx => ⟨(hasFDerivAt_tsum_of_isPreconnected hs isOpen_ball hc hd hb
    (mem_ball_self hr) h0 hx).differentiableAt, ?_⟩⟩
  beta_reduce
  rw [(hsum x hx).tsum_eq_zero_add]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  congr 1
  simp only [Tr]
  rw [((hsum _ (half_mem hx).1).mul_left 3).tsum_add (hsum _ (half_mem hx).2), tsum_mul_left]

theorem taylor2 {w : (Fin g → ℂ) → ℂ} (hw : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ w x) :
    ∃ (r K : ℝ) (c : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ) (B : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) →L[ℂ] ℂ),
      0 < r ∧ 0 ≤ K ∧ HasQuadraticDerivBound r K (fun x => w x - (c + L x + 2⁻¹ * B x x)) := by
  obtain ⟨r0, hr0, h0⟩ := Metric.eventually_nhds_iff_ball.1 hw
  have hc := Complex.contDiffOn_infty_of_differentiableOn_pi isOpen_ball
    (fun x hx => (h0 x hx).differentiableWithinAt)
  have hc1 : ContDiffOn ℂ 2 (fderiv ℂ w) (ball 0 r0) :=
    hc.fderiv_of_isOpen isOpen_ball (WithTop.coe_le_coe.2 le_top)
  have hc2 : ContDiffOn ℂ 1 (fderiv ℂ (fderiv ℂ w)) (ball 0 r0) :=
    hc1.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hn := ball_mem_nhds (0 : Fin g → ℂ) hr0
  obtain ⟨K, t, ht, hK⟩ := (hc2.contDiffAt hn).exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hn)
  have hsy : IsSymmSndFDerivAt ℂ w 0 := (hc.contDiffAt hn).isSymmSndFDerivAt (by simp)
  set B := fderiv ℂ (fderiv ℂ w) 0
  refine ⟨r, K, w 0, fderiv ℂ w 0, B, hr, K.2, by simp, fun x hx => ⟨fderiv ℂ w x - fderiv ℂ w 0 - B x, ?_, ?_⟩⟩
  · have h1 : HasFDerivAt (fun x => B x x) _ x := B.hasFDerivAt.clm_apply (hasFDerivAt_id x)
    have h2 := (h0 x (hrt hx).2).hasFDerivAt.sub
      (((fderiv ℂ w 0).hasFDerivAt.const_add (w 0)).add (h1.const_mul 2⁻¹))
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_; have : B y x = B x y := hsy.eq y x; simp [this]; ring
  · have hsub : closedBall (0 : Fin g → ℂ) ‖x‖ ⊆ ball 0 r := closedBall_subset_ball (mem_ball_zero_iff.1 hx)
    have := (convex_closedBall (0 : Fin g → ℂ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ)
      (f := fderiv ℂ w) (φ := B) (C := K * ‖x‖) (x := 0) (y := x)
      (fun y hy => (hc1.contDiffAt (isOpen_ball.mem_nhds (hrt (hsub hy)).2)).differentiableAt two_ne_zero)
      (fun y hy => by
        have := hK.dist_le_mul y (hrt (hsub hy)).1 0 (mem_of_mem_nhds ht)
        rw [dist_eq_norm, dist_zero_right] at this
        refine this.trans ?_
        have := mem_closedBall_zero_iff.1 hy
        gcongr) (by simp) (by simp)
    simp only [sub_zero] at this
    refine this.trans (le_of_eq ?_); ring

theorem loc_solve {w : (Fin g → ℂ) → ℂ} (hw : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ w x) :
    ∃ (u : (Fin g → ℂ) → ℂ) (c : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ) (B : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) →L[ℂ] ℂ),
      ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ u x ∧ u x = w x - (c + L x + 2⁻¹ * B x x) + Tr u x := by
  obtain ⟨r, K, c, L, B, hr, hK, h⟩ := taylor2 hw
  obtain ⟨u, hu⟩ := h.solve hr hK
  exact ⟨u, c, L, B, mem_of_superset (ball_mem_nhds 0 hr) hu⟩
end UnitarySimilitudeShimura.LineBundleFrames
end
section
open Complex Metric Filter Topology
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {g : ℕ} {f f' f'' k k' : (Fin g → ℂ) → ℂ} {p : Fin g → ℂ}

def Rel (f f' : (Fin g → ℂ) → ℂ) (p : Fin g → ℂ) : Prop :=
  ∀ᶠ v in 𝓝 p, DifferentiableAt ℂ (fun x => f x / f' x) v ∧ f v ≠ 0 ∧ f' v ≠ 0

theorem Rel.ev (h : Rel f f' p) : ∀ᶠ q in 𝓝 p, Rel f f' q := Filter.Eventually.eventually_nhds h
theorem Rel.ne (h : Rel f f' p) : f p ≠ 0 := h.self_of_nhds.2.1
theorem Rel.ne' (h : Rel f f' p) : f' p ≠ 0 := h.self_of_nhds.2.2
theorem Rel.diff (h : Rel f f' p) : DifferentiableAt ℂ (fun x => f x / f' x) p := h.self_of_nhds.1

theorem Rel.symm (h : Rel f f' p) : Rel f' f p := by
  refine h.mono fun v hv => ⟨?_, hv.2.2, hv.2.1⟩
  have := hv.1.inv (div_ne_zero hv.2.1 hv.2.2)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp

theorem Rel.trans (h : Rel f f' p) (h' : Rel f' f'' p) : Rel f f'' p := by
  filter_upwards [h.ev, h'] with v h1 h2
  refine ⟨(h1.diff.mul h2.1).congr_of_eventuallyEq ?_, h1.ne, h2.2.2⟩
  filter_upwards [h1] with x hx
  have := hx.2.2
  simp only [Pi.mul_apply]
  rw [div_mul_div_cancel₀ this]

theorem Rel.mul (h : Rel f f' p) (h' : Rel k k' p) : Rel (fun x => f x * k x) (fun x => f' x * k' x) p := by
  filter_upwards [h, h'] with v h1 h2
  refine ⟨(h1.1.mul h2.1).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_),
    mul_ne_zero h1.2.1 h2.2.1, mul_ne_zero h1.2.2 h2.2.2⟩
  simp only [Pi.mul_apply]; rw [div_mul_div_comm]

theorem Rel.congr (h : Rel f f' p) (h1 : k =ᶠ[𝓝 p] f) (h2 : k' =ᶠ[𝓝 p] f') : Rel k k' p := by
  filter_upwards [h, h1.eventuallyEq_nhds, h2.eventuallyEq_nhds] with v a b c
  refine ⟨a.1.congr_of_eventuallyEq (b.div c), ?_, ?_⟩
  · rw [b.self_of_nhds]; exact a.2.1
  · rw [c.self_of_nhds]; exact a.2.2

theorem Rel.unit (h : ∀ᶠ v in 𝓝 p, DifferentiableAt ℂ k v ∧ k v ≠ 0) : Rel k (fun _ => 1) p :=
  h.mono fun v hv => ⟨by simpa using hv.1, hv.2, one_ne_zero⟩

theorem Rel.refl (h : ∀ᶠ v in 𝓝 p, k v ≠ 0) : Rel k k p := by
  filter_upwards [h.eventually_nhds] with v hv
  refine ⟨(differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_, hv.self_of_nhds, hv.self_of_nhds⟩
  filter_upwards [hv] with x hx using div_self hx

theorem Rel.pow (h : Rel f f' p) (n : ℕ) : Rel (fun x => f x ^ n) (fun x => f' x ^ n) p := by
  induction n with
  | zero => simpa using Rel.refl (k := fun _ => 1) (by simp)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Rel.comp {φ : (Fin g → ℂ) → Fin g → ℂ} (hφ : Differentiable ℂ φ) (h : Rel f f' (φ p)) :
    Rel (fun x => f (φ x)) (fun x => f' (φ x)) p := by
  filter_upwards [hφ.continuous.continuousAt.tendsto.eventually h] with v hv
  exact ⟨hv.1.comp v (hφ v), hv.2⟩

structure DoublingFrameData (c : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (Φ : (Fin g → ℂ) → ℂ) : Prop where
  loc : ∀ p, ∀ᶠ q in 𝓝 p, Rel (c p) (c q) q
  dbl : ∀ p, Rel (fun v => Φ v * c ((2 : ℂ) • p) ((2 : ℂ) • v)) (fun v => c p v ^ 3 * c (-p) (-v)) p

variable {c : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {Φ : (Fin g → ℂ) → ℂ}

theorem DoublingFrameData.ne (h : DoublingFrameData c Φ) (v) : Φ v ≠ 0 := left_ne_zero_of_mul (h.dbl v).ne

theorem DoublingFrameData.half (h : DoublingFrameData c Φ) (p) : Rel (fun v => Φ ((2 : ℂ)⁻¹ • v) * c p v)
    (fun v => c ((2 : ℂ)⁻¹ • p) ((2 : ℂ)⁻¹ • v) ^ 3 * c (-((2 : ℂ)⁻¹ • p)) (-((2 : ℂ)⁻¹ • v))) p := by
  have := (h.dbl ((2 : ℂ)⁻¹ • p)).comp (φ := fun v => (2 : ℂ)⁻¹ • v) (p := p) (by fun_prop)
  simpa [smul_smul] using this

noncomputable def Db (Φ U s : (Fin g → ℂ) → ℂ) (x : Fin g → ℂ) : ℂ :=
  U x * (Φ ((2 : ℂ)⁻¹ • x))⁻¹ * (s ((2 : ℂ)⁻¹ • x) ^ 3 * s (-((2 : ℂ)⁻¹ • x)))

theorem DoublingFrameData.step (h : DoublingFrameData c Φ) {U s : (Fin g → ℂ) → ℂ} (hU : Differentiable ℂ U) (hU' : ∀ x, U x ≠ 0)
    (h1 : Rel s (c ((2 : ℂ)⁻¹ • p)) ((2 : ℂ)⁻¹ • p))
    (h2 : Rel s (c (-((2 : ℂ)⁻¹ • p))) (-((2 : ℂ)⁻¹ • p))) : Rel (Db Φ U s) (c p) p := by
  have a1 := h1.comp (φ := fun v => (2 : ℂ)⁻¹ • v) (p := p) (by fun_prop)
  have a2 := h2.comp (φ := fun v => -((2 : ℂ)⁻¹ • v)) (p := p) (by fun_prop)
  have a3 := ((a1.pow 3).mul a2).trans (h.half p).symm
  have a4 : Rel U (fun _ => 1) p := Rel.unit (Eventually.of_forall fun v => ⟨hU v, hU' v⟩)
  have a5 : Rel (fun v => (Φ ((2 : ℂ)⁻¹ • v))⁻¹) _ p :=
    Rel.refl (Eventually.of_forall fun v => inv_ne_zero (h.ne _))
  refine ((a4.mul a5).mul a3).congr EventuallyEq.rfl (Eventually.of_forall fun v => ?_)
  have := h.ne ((2 : ℂ)⁻¹ • v)
  simp only [one_mul]; rw [inv_mul_cancel_left₀ this]

theorem DoublingFrameData.local (h : DoublingFrameData c Φ) : ∃ (s : (Fin g → ℂ) → ℂ) (R c₀ : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ)
    (B : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) →L[ℂ] ℂ), R ≠ 0 ∧ ∀ᶠ x in 𝓝 0, Rel s (c x) x ∧
      s x = Db Φ (fun x => R * exp (-(c₀ + L x + 2⁻¹ * B x x))) s x := by
  have h0 := h.half 0
  simp only [smul_zero, neg_zero] at h0
  set R : (Fin g → ℂ) → ℂ := fun v => Φ ((2 : ℂ)⁻¹ • v) * c 0 v /
    (c 0 ((2 : ℂ)⁻¹ • v) ^ 3 * c 0 (-((2 : ℂ)⁻¹ • v))) with hR
  have hR0 : R 0 ≠ 0 := div_ne_zero h0.ne h0.ne'
  have hsl : ∀ᶠ v in 𝓝 0, R v / R 0 ∈ slitPlane := by
    refine (h0.diff.continuousAt.div_const (R 0)).eventually (isOpen_slitPlane.mem_nhds ?_)
    change R 0 / R 0 ∈ _
    rw [div_self hR0]; exact one_mem_slitPlane
  obtain ⟨u, c₀, L, B, hu⟩ := loc_solve (w := fun v => - log (R v / R 0)) (by
    filter_upwards [h0, hsl] with v a b
    have a1 : DifferentiableAt ℂ R v := a.1
    have a2 : DifferentiableAt ℂ (fun v => R v / R 0) v := by
      simpa only [div_eq_mul_inv] using a1.mul_const _
    exact (a2.clog b).neg)
  refine ⟨fun x => exp (u x) * c 0 x, R 0, c₀, L, B, hR0, ?_⟩
  have a1 : Rel (fun x => exp (u x)) (fun _ => 1) 0 :=
    Rel.unit (hu.mono fun v hv => ⟨hv.1.cexp, exp_ne_zero _⟩)
  have a2 : Rel (fun x => exp (u x) * c 0 x) (c 0) 0 := by
    simpa using a1.mul (Rel.refl ((h.loc 0).self_of_nhds.mono fun v hv => hv.2.1))
  filter_upwards [a2.ev, h.loc 0, hu, h0, hsl] with x b1 b2 b3 b4 b5
  refine ⟨b1.trans b2, ?_⟩
  have e1 : exp (log (R x / R 0)) = R x / R 0 := exp_log (slitPlane_ne_zero b5)
  have e2 : exp (u x) = (R x / R 0)⁻¹ * exp (-(c₀ + L x + 2⁻¹ * B x x)) *
      (exp (u ((2 : ℂ)⁻¹ • x)) ^ 3 * exp (u (-((2 : ℂ)⁻¹ • x)))) := by
    rw [b3.2, ← e1, ← exp_neg, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, e1, Tr]
    congr 1
  simp only [Db]
  rw [e2]
  generalize R 0 = R0 at *
  have := h.ne ((2 : ℂ)⁻¹ • x)
  have := right_ne_zero_of_mul b4.2.1
  have := right_ne_zero_of_mul b4.2.2
  have := pow_ne_zero_iff (three_ne_zero) |>.1 (left_ne_zero_of_mul b4.2.2)
  simp only [hR]
  field_simp

theorem DoublingFrameData.global (h : DoublingFrameData c Φ) : ∃ (s : (Fin g → ℂ) → ℂ) (R c₀ : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ)
    (B : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) →L[ℂ] ℂ), R ≠ 0 ∧ ∀ x, Rel s (c x) x ∧
      s x = Db Φ (fun x => R * exp (-(c₀ + L x + 2⁻¹ * B x x))) s x := by
  obtain ⟨s, R, c₀, L, B, hR, hs⟩ := h.local
  set U : (Fin g → ℂ) → ℂ := fun x => R * exp (-(c₀ + L x + 2⁻¹ * B x x))
  have hU : Differentiable ℂ U := by fun_prop
  have hU' : ∀ x, U x ≠ 0 := fun x => mul_ne_zero hR (exp_ne_zero _)
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  have ind : ∀ k : ℕ, ∀ x, ‖x‖ < 2 ^ k * r → Rel ((Db Φ U)^[k] s) (c x) x ∧
      (Db Φ U)^[k] s x = (Db Φ U)^[k + 1] s x := by
    intro k
    induction k with
    | zero => intro x hx; exact hs x (by simpa using hx)
    | succ k ih =>
      intro x hx
      have h1 : ‖(2 : ℂ)⁻¹ • x‖ < 2 ^ k * r := by rw [norm_half]; rw [pow_succ] at hx; linarith
      have h2 : ‖-((2 : ℂ)⁻¹ • x)‖ < 2 ^ k * r := by rwa [norm_neg]
      rw [Function.iterate_succ_apply' _ (k + 1), Function.iterate_succ_apply' _ k]
      refine ⟨h.step hU hU' (ih _ h1).1 (ih _ h2).1, ?_⟩
      rw [Db, Db, (ih _ h1).2, (ih _ h2).2, Function.iterate_succ_apply']
  have mono : ∀ k l : ℕ, k ≤ l → ∀ x, ‖x‖ < 2 ^ k * r → (Db Φ U)^[k] s x = (Db Φ U)^[l] s x := by
    intro k l hl x hx
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      rw [ih]; refine (ind l x (hx.trans_le ?_)).2
      gcongr; norm_num
  have ex : ∀ x : Fin g → ℂ, ∃ k : ℕ, ‖x‖ < 2 ^ k * r := fun x => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x‖ / r) (one_lt_two (α := ℝ))
    exact ⟨k, by rwa [div_lt_iff₀ hr] at hk⟩
  choose κ hκ using ex
  have eq : ∀ (k : ℕ) x, ‖x‖ < 2 ^ k * r → (Db Φ U)^[κ x] s x = (Db Φ U)^[k] s x := fun k x hx =>
    (mono _ _ (le_max_left _ k) x (hκ x)).trans (mono _ _ (le_max_right _ k) x hx).symm
  refine ⟨fun x => (Db Φ U)^[κ x] s x, R, c₀, L, B, hR, fun x => ⟨?_, ?_⟩⟩
  · refine (ind _ x (hκ x)).1.congr ?_ EventuallyEq.rfl
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hκ x)] with y hy using eq _ y hy
  · have h1 : ‖(2 : ℂ)⁻¹ • x‖ < 2 ^ κ x * r := by rw [norm_half]; linarith [hκ x, norm_nonneg x]
    beta_reduce
    rw [(ind _ x (hκ x)).2, Function.iterate_succ_apply', Db, Db, eq _ _ h1, eq (κ x) _ (by rwa [norm_neg])]
end UnitarySimilitudeShimura.LineBundleFrames
end
section
open Complex
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem diff_fderiv {f : (Fin g → ℂ) → F} (hf : Differentiable ℂ f) : Differentiable ℂ (fderiv ℂ f) := by
  have h := Complex.contDiffOn_infty_of_differentiableOn_pi isOpen_univ hf.differentiableOn
  rw [contDiffOn_univ] at h
  exact (h.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero

theorem hasFDerivAt_comp_add_const {f : (Fin g → ℂ) → F} (hf : Differentiable ℂ f) (b v) :
    HasFDerivAt (fun v => f (v + b)) (fderiv ℂ f (v + b)) v := by
  exact ((hf (v + b)).hasFDerivAt.comp v ((hasFDerivAt_id v).add_const b)).congr_fderiv
    (ContinuousLinearMap.ext fun x => by simp)

theorem hasFDerivAt_comp_const_smul {f : (Fin g → ℂ) → F} (hf : Differentiable ℂ f) (c : ℂ) (v) :
    HasFDerivAt (fun v => f (c • v)) (c • fderiv ℂ f (c • v)) v := by
  have := (hf (c • v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul c)
  exact this.congr_fderiv (ContinuousLinearMap.ext fun x => by simp)

theorem hasFDerivAt_comp_neg {f : (Fin g → ℂ) → F} (hf : Differentiable ℂ f) (v) :
    HasFDerivAt (fun v => f (-v)) (- fderiv ℂ f (-v)) v := by
  exact ((hf (-v)).hasFDerivAt.comp v (hasFDerivAt_id v).neg).congr_fderiv
    (ContinuousLinearMap.ext fun x => by simp)

theorem Coc.deriv {A : (Fin g → ℂ) → (Fin g → ℂ) → F} {κ ε : ℂ} {c : (Fin g → ℂ) → F}
    (h : Coc Λ A κ ε c) : Coc Λ (fun a => fderiv ℂ (A a)) (2 * κ) (-ε) 0 where
  diff a ha := diff_fderiv (h.diff a ha)
  additiveCocycle a ha b hb v := by
    have : A (a + b) = fun v => A a (v + b) + A b v := funext (h.additiveCocycle a ha b hb)
    rw [this]
    exact ((hasFDerivAt_comp_add_const (h.diff a ha) b v).add (h.diff b hb v).hasFDerivAt).fderiv
  dbl a ha v := by
    have h1 := (hasFDerivAt_comp_const_smul (h.diff _ (two_mem ha)) 2 v).const_smul κ
    have h2 := (((h.diff a ha v).hasFDerivAt.const_smul (3 : ℂ)).const_add (c a)).add
      ((hasFDerivAt_comp_neg (h.diff _ (Λ.neg_mem ha)) v).const_smul ε)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => h.dbl a ha x))
    simp only [Pi.zero_apply, zero_add]
    linear_combination (norm := module) h3

theorem Coc.const_of_two (hl : IsLat Λ) {A : (Fin g → ℂ) → (Fin g → ℂ) → F} {c : (Fin g → ℂ) → F}
    (h : Coc Λ A 2 (-1) c) : ∀ a ∈ Λ, ∀ v w, A a v = A a w := by
  have h2 := h.deriv
  have h3 := h2.deriv
  rw [show (2 * (2 * 2) : ℂ) = 8 by norm_num, neg_neg] at h3
  have z3 := h3.zero_of_eight hl
  have z2 := h2.zero_of_const (fun a ha v w => is_const_of_fderiv_eq_zero (h2.diff a ha) (z3 a ha) v w)
    (by norm_num)
  exact fun a ha v w => is_const_of_fderiv_eq_zero (h.diff a ha) (z2 a ha) v w

theorem exp_of_dlog {e : (Fin g → ℂ) → ℂ} (hd : Differentiable ℂ e) (l : (Fin g → ℂ) →L[ℂ] ℂ)
    (h : ∀ v, fderiv ℂ e v = e v • l) (v) : e v = e 0 * exp (l v) := by
  have hh : ∀ v, HasFDerivAt (fun v => e v * exp (-l v)) (0 : (Fin g → ℂ) →L[ℂ] ℂ) v := by
    intro v
    have := (hd v).hasFDerivAt.mul (l.hasFDerivAt (x := v)).neg.cexp
    refine this.congr_fderiv ?_
    rw [h v]; ext x; simp; ring
  have := is_const_of_fderiv_eq_zero (fun v => (hh v).differentiableAt) (fun v => (hh v).fderiv) v 0
  simp only [map_zero, neg_zero, exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← exp_add]; simp

theorem factor_exp (hl : IsLat Λ) (e : (Fin g → ℂ) → (Fin g → ℂ) → ℂ)
    (ℓ : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ) (k : (Fin g → ℂ) → ℂ)
    (hd : ∀ a ∈ Λ, Differentiable ℂ (e a)) (hn : ∀ a ∈ Λ, ∀ v, e a v ≠ 0)
    (hc : ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ v, e (a + b) v = e a (v + b) * e b v)
    (h2 : ∀ a ∈ Λ, ∀ v, e ((2 : ℂ) • a) ((2 : ℂ) • v) = exp (ℓ a v + k a) * e a v ^ 3 * e (-a) (-v)) :
    ∀ a ∈ Λ, ∃ l : (Fin g → ℂ) →L[ℂ] ℂ, ∀ v, e a v = e a 0 * exp (l v) := by
  have hC : Coc Λ (fun a v => (e a v)⁻¹ • fderiv ℂ (e a) v) 2 (-1) ℓ := by
    refine ⟨fun a ha => ((hd a ha).inv (hn a ha)).smul (diff_fderiv (hd a ha)), ?_, ?_⟩
    · intro a ha b hb v
      have : e (a + b) = fun v => e a (v + b) * e b v := funext (hc a ha b hb)
      have h1 := ((hasFDerivAt_comp_add_const (hd a ha) b v).mul (hd b hb v).hasFDerivAt).fderiv
      simp only [this]
      erw [h1]
      have := hn a ha (v + b); have := hn b hb v
      ext x; simp; field_simp; ring
    · intro a ha v
      have h1 := hasFDerivAt_comp_const_smul (hd _ (two_mem ha)) 2 v
      have h3 := (((((ℓ a).hasFDerivAt (x := v)).add_const (k a)).cexp.mul
        ((hd a ha v).hasFDerivAt.pow 3)).mul (hasFDerivAt_comp_neg (hd _ (Λ.neg_mem ha)) v))
      have h4 := h1.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => h2 a ha x))
      rw [smul_comm, h4, h2 a ha v]
      have := hn a ha v; have := hn _ (Λ.neg_mem ha) (-v); have := exp_ne_zero (ℓ a v + k a)
      ext x; simp; field_simp; ring
  intro a ha
  refine ⟨(e a 0)⁻¹ • fderiv ℂ (e a) 0, exp_of_dlog (hd a ha) _ fun v => ?_⟩
  have := hC.const_of_two hl a ha v 0
  rw [← this, smul_smul, mul_inv_cancel₀ (hn a ha v), one_smul]
end UnitarySimilitudeShimura.LineBundleFrames
end
section
open Complex Metric Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)}

def Fac (Λ : Submodule ℤ (Fin g → ℂ)) (s : (Fin g → ℂ) → ℂ)
    (lam : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →L[ℂ] ℂ) : Prop :=
  (∀ v, s v ≠ 0) ∧ ∀ a ∈ Λ, ∃ C : ℂ, ∀ v, s (v + a) = C * exp (lam a v) * s v

theorem span_ind {ι : Type*} (b : ι → Fin g → ℂ) (P : (Fin g → ℂ) → Prop) (h0 : P 0) (hb : ∀ i, P (b i))
    (ha : ∀ x y, P x → P y → P (x + y)) (hn : ∀ x, P x → P (-x)) :
    ∀ a ∈ Submodule.span ℤ (Set.range b), P a := by
  intro a h
  let S : AddSubgroup (Fin g → ℂ) :=
    { carrier := {x | P x}, zero_mem' := h0, add_mem' := fun h h' => ha _ _ h h', neg_mem' := fun h => hn _ h }
  exact (Submodule.span_le (p := S.toIntSubmodule)).2 (by rintro _ ⟨i, rfl⟩; exact hb i) h

theorem fac_of_forall (hl : IsLat Λ) {s : (Fin g → ℂ) → ℂ} (hs : ∀ v, s v ≠ 0)
    (h : ∀ a ∈ Λ, ∃ (l : (Fin g → ℂ) →L[ℂ] ℂ) (C : ℂ), ∀ v, s (v + a) = C * exp (l v) * s v) :
    ∃ lam, Fac Λ s lam := by
  obtain ⟨b, rfl⟩ := hl
  choose l C hC using fun i => h (b i) (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨b.constr ℝ l, hs, span_ind b _ ⟨1, by simp⟩ (fun i => ⟨C i, by simpa using hC i⟩) ?_ ?_⟩
  · rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D * exp (b.constr ℝ l y x), fun v => ?_⟩
    rw [← add_assoc, hD, hC]
    simp only [map_add, ContinuousLinearMap.add_apply, exp_add]; ring
  · rintro x ⟨C, hC⟩
    refine ⟨C⁻¹ * exp (b.constr ℝ l x x), fun v => ?_⟩
    have h1 := hC (v + -x)
    have h2 : C ≠ 0 := by rintro rfl; exact hs (0 + x) (by rw [hC]; simp)
    rw [neg_add_cancel_right] at h1
    rw [h1]
    simp only [map_add, map_neg, ContinuousLinearMap.neg_apply, exp_add, exp_neg]
    have := exp_ne_zero (b.constr ℝ l x x); have := exp_ne_zero (b.constr ℝ l x v)
    field_simp

theorem DoublingFrameData.ah (hl : IsLat Λ) {c : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {Φ : (Fin g → ℂ) → ℂ} (h : DoublingFrameData c Φ)
    (p1 : ∀ a ∈ Λ, ∀ p v, c (p + a) (v + a) = c p v) (p2 : ∀ a ∈ Λ, ∀ v, Φ (v + a) = Φ v) :
    ∃ s lam, (∀ p, Rel s (c p) p) ∧ Fac Λ s lam := by
  obtain ⟨s, R, c₀, L, B, hR, hs⟩ := h.global
  have hne : ∀ v, s v ≠ 0 := fun v => (hs v).1.ne
  have hrel : ∀ a ∈ Λ, ∀ p, Rel (fun v => s (v + a)) s p := fun a ha p => by
    have := (hs (p + a)).1.comp (φ := fun v => v + a) (p := p) (by fun_prop)
    simp only [p1 a ha] at this
    exact this.trans (hs p).1.symm
  have := factor_exp hl (fun a v => s (v + a) / s v) (fun a => -(2 : ℂ) • (B a + B.flip a))
    (fun a => -(2 * L a + 2 * B a a)) (fun a ha v => (hrel a ha v).diff)
    (fun a ha v => div_ne_zero (hne _) (hne _))
    (fun a ha b hb v => by
      rw [div_mul_div_cancel₀ (hne _), show v + (a + b) = v + b + a by abel])
    (fun a ha v => by
      rw [← smul_add, (hs ((2 : ℂ) • (v + a))).2, (hs ((2 : ℂ) • v)).2]
      simp only [Db, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_smul, p2 a ha, ← neg_add]
      have e : exp (-(c₀ + L ((2 : ℂ) • (v + a)) + 2⁻¹ * B ((2 : ℂ) • (v + a)) ((2 : ℂ) • (v + a)))) =
          exp ((-(2 : ℂ) • (B a + B.flip a)) v + -(2 * L a + 2 * B a a)) *
          exp (-(c₀ + L ((2 : ℂ) • v) + 2⁻¹ * B ((2 : ℂ) • v) ((2 : ℂ) • v))) := by
        rw [← exp_add]; congr 1; simp; ring
      rw [e]
      have := exp_ne_zero (-(c₀ + L ((2 : ℂ) • v) + 2⁻¹ * B ((2 : ℂ) • v) ((2 : ℂ) • v)))
      have := hne v; have := hne (-v); have := h.ne v
      generalize exp (-(c₀ + L ((2 : ℂ) • v) + 2⁻¹ * B ((2 : ℂ) • v) ((2 : ℂ) • v))) = z at *
      field_simp)
  obtain ⟨lam, hlam⟩ := fac_of_forall hl hne fun a ha => by
    obtain ⟨l, hl⟩ := this a ha
    exact ⟨l, _, fun v => (div_eq_iff (hne v)).1 (hl v)⟩
  exact ⟨s, lam, fun p => (hs p).1, hlam⟩

variable {s : (Fin g → ℂ) → ℂ} {lam : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →L[ℂ] ℂ}

theorem Fac.int (h : Fac Λ s lam) {a b} (ha : a ∈ Λ) (hb : b ∈ Λ) : exp (lam a b) = exp (lam b a) := by
  obtain ⟨C, hC⟩ := h.2 a ha
  obtain ⟨D, hD⟩ := h.2 b hb
  have h1 : s (0 + a + b) = s (0 + b + a) := by rw [add_right_comm]
  have h2 := h.1 (0 + a + b)
  rw [hD, hC] at h2
  rw [hD, hC, hC, hD] at h1
  simp only [zero_add, map_zero, exp_zero, mul_one, ne_eq, mul_eq_zero, not_or] at h1 h2
  have : C * D * s 0 * exp (lam a b) = C * D * s 0 * exp (lam b a) := by linear_combination -h1
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2.2.1 h2.1.1) h2.2.2) this

noncomputable def reB (lam : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →L[ℂ] ℂ) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a v => (lam a v).re) (by simp) (by simp) (by simp)
    (fun c a v => by rw [(lam a).map_smul_of_tower]; simp)

theorem realPartForm_apply (a v) : reB lam a v = (lam a v).re := rfl

theorem Fac.symm (hl : IsLat Λ) (h : Fac Λ s lam) (a b) : (lam a b).re = (lam b a).re := by
  obtain ⟨b0, rfl⟩ := hl
  have : reB lam = (reB lam).flip := LinearMap.ext_basis b0 b0 fun i j => by
    have := congrArg norm (h.int (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩))
    simpa [norm_exp, realPartForm_apply] using this
  exact congrArg (fun B => B a b) this

theorem Fac.form (hl : IsLat Λ) (h : Fac Λ s lam) : ∃ E, NSForm Λ E ∧
    ∀ a b, lam a b - lam b a = 2 * π * I * E a b := by
  have him : ∀ a b, (lam a b).im = - (lam a (I • b)).re := fun a b => by simp
  let T : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a v => (lam a v).im) (by simp) (by simp) (by simp)
      (fun c a v => by rw [(lam a).map_smul_of_tower]; simp)
  have hE : ∀ a b, ((2 * π)⁻¹ • (T - T.flip)) a b = (2 * π)⁻¹ * ((lam a b).im - (lam b a).im) :=
    fun a b => rfl
  have key : ∀ a b, lam a b - lam b a = 2 * π * I * ((2 * π)⁻¹ • (T - T.flip)) a b := fun a b => by
    rw [hE]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    apply Complex.ext <;> simp [h.symm hl a b]
  refine ⟨(2 * π)⁻¹ • (T - T.flip), ⟨fun v => by rw [hE]; simp, fun v w => ?_, fun a ha b hb => ?_⟩, key⟩
  · rw [hE, hE, him v w, him w v, h.symm hl v, h.symm hl w]
    simp; ring
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h.int ha hb)
    refine ⟨n, ?_⟩
    have h1 := key a b
    rw [hn, add_sub_cancel_left, mul_comm] at h1
    exact_mod_cast (mul_left_cancel₀ two_pi_I_ne_zero h1).symm
end UnitarySimilitudeShimura.LineBundleFrames
end
section
open Complex Metric Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)}
variable {s : (Fin g → ℂ) → ℂ} {lam : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →L[ℂ] ℂ}

theorem Fac.shift (h : Fac Λ s lam) {a} (ha : a ∈ Λ) (v y) :
    s (v + a + y) / s (v + a) = exp (lam a y) * (s (v + y) / s v) := by
  obtain ⟨C, hC⟩ := h.2 a ha
  have h2 : C ≠ 0 := by rintro rfl; exact h.1 (0 + a) (by rw [hC]; simp)
  rw [add_right_comm, hC, hC, map_add, exp_add]
  have := exp_ne_zero (lam a v); have := h.1 v
  field_simp

theorem Fac.pair (hl : IsLat Λ) (h : Fac Λ s lam) (n : ℕ) (hn : 0 < n) {a b} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (β : (Fin g → ℂ) → ℂ) (hβ : ∀ a ∈ Λ, ∀ v, β (v + a) = β v)
    (hr : ∀ p, Rel (fun v => β v * s ((n : ℂ) • v + (n : ℂ)⁻¹ • b)) (fun v => s ((n : ℂ) • v)) p) (v) :
    β (v + (n : ℂ)⁻¹ • a) = exp ((lam b a - lam a b) / n) * β v := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set F : (Fin g → ℂ) → ℂ := fun v => β v * s ((n : ℂ) • v + (n : ℂ)⁻¹ • b) / s ((n : ℂ) • v) with hF
  have hd : Differentiable ℂ F := fun p => (hr p).diff
  have hc := per_const hl (fun v => F v * exp (-lam b v)) (by fun_prop) (fun a ha v => by
    have hna : (n : ℂ) • a ∈ Λ := by rw [Nat.cast_smul_eq_nsmul]; exact Λ.toAddSubgroup.nsmul_mem ha n
    have e : lam ((n : ℂ) • a) ((n : ℂ)⁻¹ • b) = lam a b := by
      rw [map_smul, Nat.cast_smul_eq_nsmul, map_nsmul]; simp; field_simp
    simp only [hF, smul_add, mul_div_assoc, h.shift hna, hβ a ha, e, h.int ha hb, map_add, neg_add, exp_add,
      exp_neg]
    have := exp_ne_zero (lam b a)
    field_simp) (v + (n : ℂ)⁻¹ • a) v
  simp only [hF, smul_add, smul_smul, mul_inv_cancel₀ hn', one_smul, mul_div_assoc, h.shift ha, map_add,
    neg_add, exp_add, exp_neg, map_smul, smul_eq_mul] at hc
  rw [sub_div, exp_sub, div_eq_inv_mul (lam b a), div_eq_inv_mul (lam a b)]
  have := exp_ne_zero ((n : ℂ)⁻¹ * lam b a); have := exp_ne_zero ((n : ℂ)⁻¹ * lam a b)
  have := exp_ne_zero (lam b v); have := h.1 ((n : ℂ) • v); have := h.1 ((n : ℂ) • v + (n : ℂ)⁻¹ • b)
  generalize exp ((n : ℂ)⁻¹ * lam b a) = x at *
  generalize exp ((n : ℂ)⁻¹ * lam a b) = y at *
  generalize s ((n : ℂ) • v + (n : ℂ)⁻¹ • b) = z at *
  field_simp at hc ⊢
  linear_combination hc

theorem Fac.norm (hl : IsLat Λ) (h : Fac Λ s lam) : ∃ ℓ : (Fin g → ℂ) →ₗ[ℝ] ℝ, ∀ a ∈ Λ, ∀ v,
    ‖s (v + a)‖ * Real.exp (-((lam (v + a) (v + a)).re / 2 + ℓ (v + a))) =
      ‖s v‖ * Real.exp (-((lam v v).re / 2 + ℓ v)) := by
  obtain ⟨b, hb⟩ := id hl
  choose C hC using fun i => h.2 (b i) (hb ▸ Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨b.constr ℝ fun i => Real.log ‖C i‖ - (lam (b i) (b i)).re / 2, ?_⟩
  rw [hb]
  refine span_ind b _ (by simp) (fun i v => ?_) (fun x y hx hy v => by rw [← add_assoc, hy, hx])
    (fun x hx v => by rw [← hx (v + -x), neg_add_cancel_right])
  have h2 : C i ≠ 0 := fun h0 => h.1 (0 + b i) (by rw [hC, h0]; simp)
  rw [hC, norm_mul, norm_mul, norm_exp, ← Real.exp_log (norm_pos_iff.2 h2), ← Real.exp_add, mul_comm _ ‖s v‖,
    mul_assoc, ← Real.exp_add]
  congr 2
  simp only [map_add, ContinuousLinearMap.add_apply, add_re, Module.Basis.constr_basis, Real.log_exp,
    h.symm hl v (b i)]
  ring

theorem Fac.pos (hl : IsLat Λ) (h : Fac Λ s lam) {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
    (hE : ∀ a b, lam a b - lam b a = 2 * π * I * E a b) {w} (hw : E (I • w) w ≤ 0)
    (θ : (Fin g → ℂ) → ℂ) (hp : ∀ a ∈ Λ, ∀ v, θ (v + a) = θ v)
    (hd : Differentiable ℂ fun v => θ v / s v) (h0 : θ 0 = 0) (z : ℂ) : θ (z • w) = 0 := by
  obtain ⟨ℓ, hℓ⟩ := h.norm hl
  have hc : Continuous fun v => (lam v v).re / 2 + ℓ v := by
    have h1 : Continuous lam := lam.continuous_of_finiteDimensional
    have h2 : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    fun_prop
  obtain ⟨M, hM⟩ := per_bdd hl (fun v => ‖θ v / s v‖ * Real.exp ((lam v v).re / 2 + ℓ v))
    (hd.continuous.norm.mul hc.rexp) (fun a ha v => by
      have := hℓ a ha v
      rw [Real.exp_neg, Real.exp_neg] at this
      rw [norm_div, norm_div, hp a ha, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
      congr 1
      rw [← inv_div, ← inv_div ‖s v‖]
      exact congrArg _ this)
  have hτ : 0 ≤ (lam w w).re + (lam (I • w) (I • w)).re := by
    have := congrArg im (hE (I • w) w)
    simp at this ⊢
    nlinarith [Real.pi_pos]
  set p := (lam w w).re
  set q := (lam w (I • w)).re with hq
  set r := (lam (I • w) (I • w)).re
  let G : ℂ → ℂ := fun z => θ (z • w) / s (z • w) *
    exp (((p - r) / 2 - I * q) * z ^ 2 / 2 + (ℓ w - I * ℓ (I • w)) * z)
  have hG : Differentiable ℂ G := (hd.comp (f := fun z : ℂ => z • w) (by fun_prop)).mul (by fun_prop)
  have hb : ∀ z, ‖G z‖ ≤ M := fun z => by
    refine le_trans ?_ ((le_abs_self _).trans (hM (z • w)))
    rw [norm_mul, norm_exp]
    gcongr
    have e : z • w = z.re • w + z.im • (I • w) := by
      conv_lhs => rw [← re_add_im z, add_smul, mul_smul]
      rfl
    have e1 : (lam (z • w) (z • w)).re = z.re ^ 2 * p + 2 * z.re * z.im * q + z.im ^ 2 * r := by
      rw [← realPartForm_apply, e]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [realPartForm_apply, realPartForm_apply, realPartForm_apply, realPartForm_apply, h.symm hl (I • w) w]; ring
    have e2 : ℓ (z • w) = z.re * ℓ w + z.im * ℓ (I • w) := by rw [e]; simp
    rw [e1, e2]
    simp [pow_two]
    nlinarith [mul_nonneg hτ (sq_nonneg z.re), mul_nonneg hτ (sq_nonneg z.im)]
  have := hG.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨x, rfl⟩; exact hb x⟩) z 0
  simpa [G, h0, h.1] using this
end UnitarySimilitudeShimura.LineBundleFrames
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Scheme.Modules Filter Topology
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of ℂ)} {L : RelativeGroupLaw ℂ f} {g : ℕ}
  {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

noncomputable def pt (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (v : Fin g → ℂ) : Spec (CommRingCat.of ℂ) ⟶ A := (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1

theorem pt_over (v) : pt e v ≫ f = 𝟙 _ := (e.symm _).2

theorem pt_eq_iff {v w} : pt e v = pt e w ↔ -v + w ∈ Λ := by
  rw [pt, pt, ← Subtype.ext_iff, e.symm.apply_eq_iff_eq, QuotientAddGroup.eq]; rfl

theorem pt_per {a} (ha : a ∈ Λ) (v) : pt e (v + a) = pt e v := (pt_eq_iff.2 (by simpa using ha)).symm

theorem u_mul (h : Unif f L g Λ e) (x y) : L.mul _ (e.symm x) (e.symm y) = e.symm (x + y) := by
  apply e.injective; rw [h.add]; simp

theorem u_one (h : Unif f L g Λ e) : L.one _ = e.symm 0 := by
  apply e.injective
  have := h.add (L.one _) (L.one _)
  rw [L.one_mul] at this
  simpa using this

theorem u_nsmul (h : Unif f L g Λ e) (n : ℕ) (x) : L.nsmul _ n (e.symm x) = e.symm (n • x) := by
  induction n with
  | zero => simpa using u_one h
  | succ n ih => rw [L.nsmul_succ, ih, u_mul h, succ_nsmul]

theorem pt_nsmul (h : Unif f L g Λ e) (n : ℕ) (v) : pt e v ≫ L.schemeNsmul n = pt e ((n : ℂ) • v) := by
  rw [pt, ← L.coe_nsmul_eq_comp_schemeNsmul, u_nsmul h, Nat.cast_smul_eq_nsmul]; rfl

theorem pt_neg (h : Unif f L g Λ e) (v) :
    pt e v ≫ (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1 = pt e (-v) := by
  have h1 := L.mul_natural f _ (pt e v) (pt_over v) (L.inv f ⟨𝟙 A, Category.id_comp f⟩) ⟨𝟙 A, Category.id_comp f⟩
  rw [L.inv_mul_cancel, L.one_natural, u_one h] at h1
  have h2 : schemeHomOverComp (pt e v) (pt_over v) (⟨𝟙 A, Category.id_comp f⟩ : SchemeHomOver f f) = e.symm v :=
    Subtype.ext (Category.comp_id _)
  have h3 := congrArg e h1
  rw [h2, h.add, e.apply_symm_apply, e.apply_symm_apply] at h3
  have h4 := e.eq_symm_apply.2 (eq_neg_of_add_eq_zero_left h3.symm)
  exact congrArg Subtype.val h4

theorem pt_trans (h : Unif f L g Λ e) (v y : Fin g → ℂ) :
    pt e v ≫ RiemannForm.translation f L (RiemannForm.ofUnitPt f (e.symm y)) = pt e (v + y) := by
  have h1 := L.mul_natural f _ (pt e v) (pt_over v) RelativeGroupLaw.idPoint
    (RiemannForm.constPt f (RiemannForm.ofUnitPt f (e.symm y)))
  have h2 : schemeHomOverComp (pt e v) (pt_over v) RelativeGroupLaw.idPoint = e.symm v :=
    Subtype.ext (Category.comp_id _)
  have h3 : schemeHomOverComp (pt e v) (pt_over v)
      (RiemannForm.constPt f (RiemannForm.ofUnitPt f (e.symm y))) = e.symm y := by
    apply Subtype.ext
    change pt e v ≫ f ≫ _ = _
    rw [← Category.assoc, pt_over, Category.id_comp]; rfl
  rw [h2, h3, u_mul h] at h1
  exact congrArg Subtype.val h1

theorem pt_tors (h : Unif f L g Λ e) {n : ℕ} (hn : 0 < n) {a} (ha : a ∈ Λ) :
    n • (RelativeGroupLaw.AlgPoints.ofPoint (RiemannForm.ofUnitPt f (e.symm ((n : ℂ)⁻¹ • a : Fin g → ℂ))) :
      L.AlgPoints h.comm ℂ) = 0 := by
  apply RelativeGroupLaw.AlgPoints.toPoint_injective
  rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul, RelativeGroupLaw.AlgPoints.toPoint_zero]
  apply Subtype.ext
  rw [L.coe_nsmul_eq_comp_schemeNsmul,
    ← L.one_natural (𝟙 _) _ (𝟙 _) (by rw [RiemannForm.specMap_algebraMap_self, Category.id_comp]), u_one h]
  change pt e _ ≫ _ = 𝟙 _ ≫ pt e 0
  rw [pt_nsmul h, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul, Category.id_comp,
    ← pt_per ha 0, zero_add]

theorem ev_const {P : Spec (CommRingCat.of ℂ) ⟶ A} (hP : P ≫ f = 𝟙 _) (U : A.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) (c : ℂ) :
    ev P U h (A.presheaf.map (homOfLE (le_top (a := U))).op
      (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))) = c := by
  rw [ev_res, ev_apply]
  have : P.appLE ⊤ ⊤ (in_mono h le_top) = P.appTop := (Scheme.Hom.app_eq_appLE P).symm
  rw [this, ← CommRingCat.comp_apply f.appTop, ← Scheme.Hom.comp_appTop, hP]
  simp

variable {M : A.Modules} {U U' : A.Opens} {p : Fin g → ℂ}

theorem in_ev (h : Unif f L g Λ e) (hp : ⊤ ≤ pt e p ⁻¹ᵁ U) : ∀ᶠ v in 𝓝 p, ⊤ ≤ pt e v ⁻¹ᵁ U :=
  (h.an U 0).1.mem_nhds hp

theorem rho_diff (h : Unif f L g Λ e) (s : Γ(M, U)) {t : Γ(M, U')} (ht : IsFrameOn t U')
    (hp : ⊤ ≤ pt e p ⁻¹ᵁ U) (hp' : ⊤ ≤ pt e p ⁻¹ᵁ U') :
    DifferentiableAt ℂ (fun v => rho s t (pt e v)) p := by
  obtain ⟨k, hk⟩ := exists_coef ht s
  obtain ⟨ho, F, hF, hF'⟩ := h.an (U ⊓ U') k
  refine (hF.differentiableAt (ho.mem_nhds (in_inf hp hp'))).congr_of_eventuallyEq ?_
  filter_upwards [in_ev h (in_inf hp hp')] with v hv
  rw [hF' v hv, (hk _ hv).rho_eq ht]; rfl

theorem rho_rel (h : Unif f L g Λ e) {s : Γ(M, U)} {t : Γ(M, U')} (hs : IsFrameOn s U) (ht : IsFrameOn t U')
    (hp : ⊤ ≤ pt e p ⁻¹ᵁ U) (hp' : ⊤ ≤ pt e p ⁻¹ᵁ U') :
    Rel (fun v => rho s t (pt e v)) (fun _ => 1) p := by
  refine Rel.unit ?_
  filter_upwards [in_ev h hp, in_ev h hp'] with v a b
  exact ⟨rho_diff h s ht a b, rho_ne hs ht a b⟩

end UnitarySimilitudeShimura.LineBundleFrames
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Scheme.Modules Filter Topology
open MonoidalCategory
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {A : Scheme.{0}} {M N : A.Modules} {P Q : Spec (CommRingCat.of ℂ) ⟶ A}

structure Fam (M : A.Modules) where
  U : (Spec (CommRingCat.of ℂ) ⟶ A) → A.Opens
  s : ∀ P, Γ(M, U P)
  fr : ∀ P, IsFrameOn (s P) (U P)
  mem : ∀ P, ⊤ ≤ P ⁻¹ᵁ U P

theorem exists_fam (h : IsInvertible M) : Nonempty (Fam M) := by
  choose U s hU hs using fun P : Spec (CommRingCat.of ℂ) ⟶ A =>
    h.exists_isFrameOn_monoidalV2 (P (IsLocalRing.closedPoint ℂ))
  refine ⟨⟨U, s, hs, fun P x _ => ?_⟩⟩
  have : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  rw [this]; exact hU P

noncomputable def Fam.c (a : Fam M) (P Q : Spec (CommRingCat.of ℂ) ⟶ A) : ℂ := rho (a.s P) (a.s Q) Q
noncomputable def Fam.val (a : Fam M) {U : A.Opens} (s : Γ(M, U)) (Q : Spec (CommRingCat.of ℂ) ⟶ A) : ℂ :=
  rho s (a.s Q) Q

theorem Fam.rat (a : Fam M) {U : A.Opens} (s : Γ(M, U)) (h : ⊤ ≤ Q ⁻¹ᵁ U) : Rat s (a.s Q) Q (a.val s Q) :=
  rat_rho (a.fr Q) s h (a.mem Q)

theorem top_le_preimage_preimage_iff {φ : A ⟶ A} {U : A.Opens} : ⊤ ≤ P ⁻¹ᵁ (φ ⁻¹ᵁ U) ↔ ⊤ ≤ (P ≫ φ) ⁻¹ᵁ U := by
  rw [Scheme.Hom.comp_preimage]

noncomputable def Fam.pb (a : Fam M) (φ : A ⟶ A) : Fam ((pullback φ).obj M) where
  U P := φ ⁻¹ᵁ a.U (P ≫ φ)
  s P := pullbackLocalSection (L := M) (U := a.U (P ≫ φ)) φ (a.s (P ≫ φ))
  fr P := (a.fr (P ≫ φ)).pullbackLocalSection φ
  mem P := by have := a.mem (P ≫ φ); exact top_le_preimage_preimage_iff.2 this

theorem Fam.pullbackFamily_cocycle (a : Fam M) (φ : A ⟶ A) (h : ⊤ ≤ Q ⁻¹ᵁ (a.pb φ).U P) :
    (a.pb φ).c P Q = a.c (P ≫ φ) (Q ≫ φ) :=
  ((a.rat (Q := Q ≫ φ) (a.s (P ≫ φ)) ((top_le_preimage_preimage_iff (P := Q) (φ := φ) (U := a.U (P ≫ φ))).1 h)).pb φ).rho_eq ((a.pb φ).fr Q)

noncomputable def Fam.map (a : Fam M) (β : M ≅ N) : Fam N :=
  ⟨a.U, fun P => β.hom.app _ (a.s P), fun P => (a.fr P).map_iso β, a.mem⟩

theorem Fam.map_c (a : Fam M) (β : M ≅ N) (h : ⊤ ≤ Q ⁻¹ᵁ a.U P) : (a.map β).c P Q = a.c P Q :=
  ((a.rat (a.s P) h).map β.hom).rho_eq ((a.map β).fr Q)

noncomputable def Fam.tensor (a : Fam M) (b : Fam N) : Fam (M ⊗ N) :=
  ⟨fun P => a.U P ⊓ b.U P, fun P => tensorSections (rs inf_le_left (a.s P)) (rs inf_le_right (b.s P)),
    fun P => IsFrameOn.tensorSections_monoidalV2 (((a.fr P).map _).mono inf_le_left)
      (((b.fr P).map _).mono inf_le_right), fun P => in_inf (a.mem P) (b.mem P)⟩

theorem Fam.tensor_c (a : Fam M) (b : Fam N) (h : ⊤ ≤ Q ⁻¹ᵁ (a.tensor b).U P) :
    (a.tensor b).c P Q = a.c P Q * b.c P Q := by
  have hQ := (a.tensor b).mem Q
  have h1 := ((Rat.ratio_restrict_left_one inf_le_left h (a.s P)).trans (a.rat (a.s P) (in_mono h inf_le_left))).trans
    (Rat.ratio_restrict_right_one inf_le_left hQ (a.s Q))
  have h2 := ((Rat.ratio_restrict_left_one inf_le_right h (b.s P)).trans (b.rat (b.s P) (in_mono h inf_le_right))).trans
    (Rat.ratio_restrict_right_one inf_le_right hQ (b.s Q))
  rw [one_mul, mul_one] at h1 h2
  exact (h1.tensor h2).rho_eq ((a.tensor b).fr Q)

theorem frame_pow {U : A.Opens} {s : Γ(M, U)} (h : IsFrameOn s U) (n : ℕ) :
    IsFrameOn (tensorPowSection s n) U := by
  induction n with
  | zero => exact isFrameOn_unitSection U
  | succ n ih => exact IsFrameOn.tensorSections_monoidalV2 ih h

noncomputable def Fam.pow (a : Fam M) (n : ℕ) : Fam (M.tensorPow n) :=
  ⟨a.U, fun P => tensorPowSection (a.s P) n, fun P => frame_pow (a.fr P) n, a.mem⟩

theorem Fam.pow_c (a : Fam M) (n : ℕ) (h : ⊤ ≤ Q ⁻¹ᵁ a.U P) : (a.pow n).c P Q = a.c P Q ^ n :=
  ((a.rat (a.s P) h).pow n).rho_eq ((a.pow n).fr Q)

variable {f : A ⟶ Spec (CommRingCat.of ℂ)} {L : RelativeGroupLaw ℂ f} {g : ℕ}
  {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

theorem Fam.val_eq (a : Fam M) {U U' : A.Opens} (s : Γ(M, U)) {t : Γ(M, U')} (ht : IsFrameOn t U')
    (h : ⊤ ≤ Q ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U') : a.val s Q = rho s t Q * a.val t Q :=
  ((rat_rho ht s h h').trans (a.rat t h')).rho_eq (a.fr Q)

theorem Fam.val_ne (a : Fam M) {U : A.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U) (h : ⊤ ≤ Q ⁻¹ᵁ U) :
    a.val s Q ≠ 0 := rho_ne hs (a.fr Q) h (a.mem Q)

theorem Fam.val_rel (h : Unif f L g Λ e) (a : Fam M) {U U' : A.Opens} {s : Γ(M, U)} {t : Γ(M, U')}
    (hs : IsFrameOn s U) (ht : IsFrameOn t U') {p} (hp : ⊤ ≤ pt e p ⁻¹ᵁ U) (hp' : ⊤ ≤ pt e p ⁻¹ᵁ U') :
    Rel (fun v => a.val s (pt e v)) (fun v => a.val t (pt e v)) p := by
  have h2 : Rel (fun v => a.val t (pt e v)) _ p := Rel.refl ((in_ev h hp').mono fun v hv => a.val_ne ht hv)
  refine ((rho_rel h hs ht hp hp').mul h2).congr ?_ (Eventually.of_forall fun v => (one_mul _).symm)
  filter_upwards [in_ev h hp, in_ev h hp'] with v ha hb using a.val_eq s ht ha hb

theorem Fam.rel (h : Unif f L g Λ e) (a b : Fam M) (p) :
    Rel (fun v => b.val (a.s (pt e v)) (pt e v) * a.c (pt e p) (pt e v)) (fun v => b.c (pt e p) (pt e v)) p := by
  refine (b.val_rel h (a.fr _) (b.fr _) (a.mem (pt e p)) (b.mem (pt e p))).congr ?_ EventuallyEq.rfl
  filter_upwards [in_ev h (a.mem (pt e p))] with v ha
  rw [mul_comm]; exact (b.val_eq _ (a.fr _) ha (a.mem _)).symm

def Fam.IsGlobalFrame (a : Fam M) (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (s : (Fin g → ℂ) → ℂ) : Prop := ∀ p, Rel s (fun v => a.c (pt e p) (pt e v)) p

theorem Fam.ah (h : Unif f L g Λ e) (hM : IsInvertible M) (a : Fam M) : ∃ s lam, a.IsGlobalFrame e s ∧ Fac Λ s lam := by
  obtain ⟨φ⟩ := L.nonempty_pullback_schemeNsmul_iso_tensorPow_tensor_pullback_inv_tensorPow_monoidalV2 ℂ f
    h.comm h.ab M hM 2
  let a1 := (a.pb (L.schemeNsmul 2)).map φ
  let a2 := (a.pow 3).tensor ((a.pb (L.inv f ⟨𝟙 A, Category.id_comp f⟩).1).pow 1)
  refine DoublingFrameData.ah h.lat (c := fun p v => a.c (pt e p) (pt e v)) (Φ := fun v => a2.val (a1.s (pt e v)) (pt e v))
    ⟨fun p => ?_, fun p => ?_⟩ (fun x hx p v => by simp only [pt_per hx]) (fun x hx v => by rw [pt_per hx])
  · filter_upwards [in_ev h (a.mem (pt e p))] with q hq
    exact a.val_rel h (a.fr _) (a.fr _) hq (a.mem _)
  · refine (a1.rel h a2 p).congr ?_ ?_
    · filter_upwards [in_ev h (a1.mem (pt e p))] with v hv
      rw [Fam.map_c (a.pb (L.schemeNsmul 2)) φ hv, Fam.pullbackFamily_cocycle a _ hv, pt_nsmul h, pt_nsmul h]; rfl
    · filter_upwards [in_ev h (a2.mem (pt e p))] with v hv
      rw [Fam.tensor_c _ _ hv, Fam.pow_c a _ (in_mono hv inf_le_left),
        Fam.pow_c (a.pb _) _ (in_mono hv inf_le_right), Fam.pullbackFamily_cocycle a _ (in_mono hv inf_le_right), pt_neg h, pt_neg h, pow_one]
end UnitarySimilitudeShimura.LineBundleFrames
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Scheme.Modules Filter Topology
open RiemannForm Complex
open scoped Real
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {A : Scheme.{0}} {M N : A.Modules} {Q : Spec (CommRingCat.of ℂ) ⟶ A}

theorem app_comp {K : A.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) {U : A.Opens} (s : Γ(M, U)) :
    (φ ≫ ψ).app U s = ψ.app U (φ.app U s) := by rw [Scheme.Modules.Hom.comp_app]; rfl

theorem app_inv (φ : M ≅ N) {U : A.Opens} (s : Γ(M, U)) : φ.inv.app U (φ.hom.app U s) = s := by
  rw [← app_comp, φ.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl

theorem scalar_rho {f : A ⟶ Spec (CommRingCat.of ℂ)} {T n : A ⟶ A} (hx : T ≫ n = n)
    (β : (pullback n).obj M ≅ (pullback n).obj N) {z : ℂ}
    (hz : IsConstScalar f (β.symm ≪≫ (transportIso hx M).symm ≪≫ (pullback T).mapIso β ≪≫
      transportIso hx N).hom z) (hQ : Q ≫ f = 𝟙 _) {U U' : A.Opens} (s : Γ(M, U)) {t : Γ(N, U')}
    (ht : IsFrameOn t U') (h : ⊤ ≤ (Q ≫ n) ⁻¹ᵁ U) (h' : ⊤ ≤ (Q ≫ n) ⁻¹ᵁ U') :
    rho (β.hom.app _ (pullbackLocalSection n s)) (pullbackLocalSection n t) (Q ≫ T) =
      z * rho (β.hom.app _ (pullbackLocalSection n s)) (pullbackLocalSection n t) Q := by
  have hf := ht.pullbackLocalSection n
  have k : (Q ≫ T) ≫ n = Q ≫ n := by rw [Category.assoc, hx]
  have r0 := rat_rho hf (β.hom.app _ (pullbackLocalSection n s)) (top_le_preimage_preimage_iff.2 h) (top_le_preimage_preimage_iff.2 h')
  have r1 := rat_rho (P := Q ≫ T) hf (β.hom.app _ (pullbackLocalSection n s))
    (top_le_preimage_preimage_iff.2 (by rw [k]; exact h)) (top_le_preimage_preimage_iff.2 (by rw [k]; exact h'))
  have r2 := (r1.pb T).map (transportIso hx N).hom
  have r3 : Rat ((transportIso hx N).hom.app _ _) _ Q 1 := Rat.comp_congr hx N t h'
  have r4 : Rat ((transportIso hx M).hom.app _ _) _ Q 1 := Rat.comp_congr hx M s h
  have r5 := ((r4.map (transportIso hx M).inv).map ((pullback T).map β.hom)).map (transportIso hx N).hom
  rw [app_inv, ← pullbackLocalSection_app] at r5
  have e1 := hz _ (β.hom.app _ (pullbackLocalSection n s))
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, app_comp, app_inv] at e1
  rw [e1] at r5
  have r6 := (r5.trans (Rat.smul (top_le_preimage_preimage_iff.2 h) _ _)).trans r0
  rw [ev_const hQ, one_mul] at r6
  simpa using (r2.trans r3).uniq hf r6

variable {f : A ⟶ Spec (CommRingCat.of ℂ)} {L : RelativeGroupLaw ℂ f} {g : ℕ}
  {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

theorem pair_of_fac (h : Unif f L g Λ e) (hM : IsInvertible M) (F : Fam M) {s lam} (hs : F.IsGlobalFrame e s)
    (hf : Fac Λ s lam) {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
    (hE : ∀ a b, lam a b - lam b a = 2 * π * I * E a b) : HasWeilPairingOfForm (-1) f L Λ e M E := by
  intro n hn a ha b hb
  have hx := translation_comp_schemeNsmul_of_nsmul_eq_zero ℂ f L h.comm _ n (pt_tors h hn ha)
  obtain ⟨β⟩ := nonempty_pullback_schemeNsmul_pullback_translation_iso ℂ f L h.comm h.ab M hM n _
    (pt_tors h hn hb)
  rw [RelativeGroupLaw.AlgPoints.toPoint_ofPoint] at hx β
  refine ⟨hx, β, ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_isConstScalar ℂ f h.ab _ (hM.pullback (L.schemeNsmul n))
    (β.symm ≪≫ (transportIso hx _).symm ≪≫ (pullback _).mapIso β ≪≫ transportIso hx M).hom
  convert hz
  let F0 := F.pb (translation f L (ofUnitPt f (e.symm ((n : ℂ)⁻¹ • b : Fin g → ℂ))))
  let F1 := (F0.pb (L.schemeNsmul n)).map β
  let F2 := F.pb (L.schemeNsmul n)
  have hp := hf.pair h.lat n hn ha hb (fun v => F2.val (F1.s (pt e v)) (pt e v))
    (fun x hx v => by rw [pt_per hx]) (fun p => by
      have r1 := (hs ((n : ℂ) • p + (n : ℂ)⁻¹ • b)).comp (φ := fun v => (n : ℂ) • v + (n : ℂ)⁻¹ • b)
        (p := p) (by fun_prop)
      have r2 := (hs ((n : ℂ) • p)).comp (φ := fun v => (n : ℂ) • v) (p := p) (by fun_prop)
      have r0 : Rel (fun v => F2.val (F1.s (pt e v)) (pt e v)) _ p :=
        Rel.refl (Eventually.of_forall fun v => F2.val_ne (F1.fr _) (F1.mem (pt e v)))
      refine ((r0.mul r1).trans ((F1.rel h F2 p).congr ?_ ?_)).trans r2.symm
      · filter_upwards [in_ev h (F1.mem (pt e p))] with v hv
        rw [Fam.map_c (F0.pb (L.schemeNsmul n)) β hv, Fam.pullbackFamily_cocycle F0 _ hv, Fam.pullbackFamily_cocycle F _ (top_le_preimage_preimage_iff.1 hv), pt_nsmul h,
          pt_nsmul h, pt_trans h, pt_trans h]
      · filter_upwards [in_ev h (F2.mem (pt e p))] with v hv
        rw [Fam.pullbackFamily_cocycle F _ hv, pt_nsmul h, pt_nsmul h]) 0
  have m0 := F0.mem (pt e 0 ≫ L.schemeNsmul n)
  have m1 := F.mem (pt e 0 ≫ L.schemeNsmul n)
  have hr := scalar_rho hx β hz (pt_over (e := e) 0) (F0.s _) (F.fr _) m0 m1
  have k : ∀ Q Q' : Spec (CommRingCat.of ℂ) ⟶ A, Q ≫ L.schemeNsmul n = Q' → F2.val (F1.s Q) Q =
      rho (β.hom.app _ (pullbackLocalSection (L.schemeNsmul n) (F0.s Q')))
        (pullbackLocalSection (L.schemeNsmul n) (F.s Q')) Q := by
    rintro Q _ rfl; rfl
  rw [← k _ _ rfl, ← k _ _ (by rw [Category.assoc, hx]), pt_trans h, hp] at hr
  rw [← mul_right_cancel₀ (F2.val_ne (F1.fr _) (F1.mem (pt e 0))) hr, ← neg_sub, hE]
  congr 1; push_cast; ring
end UnitarySimilitudeShimura.LineBundleFrames
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Scheme.Modules Filter Topology
open Complex MonoidalCategory
open scoped Real
namespace UnitarySimilitudeShimura.LineBundleFrames
variable {A : Scheme.{0}} {M : A.Modules} {P : Spec (CommRingCat.of ℂ) ⟶ A}

theorem restrict_section_refl {X : Scheme.{0}} {N : X.Modules} {U : X.Opens} (s : Γ(N, U)) : rs le_rfl s = s := by
  rw [rs]; simp

theorem restrict_zero_section {X : Scheme.{0}} {N : X.Modules} {U W : X.Opens} (h : W ≤ U) : rs h (0 : Γ(N, U)) = 0 :=
  map_zero (N.presheaf.map (homOfLE h).op).hom

theorem pullbackLocalSection_restrict {U W : A.Opens} (h : W ≤ U) (s : Γ(M, U)) : pullbackLocalSection P (rs h s) =
    rs (show P ⁻¹ᵁ W ≤ P ⁻¹ᵁ U from fun _ hx => h hx) (pullbackLocalSection P s) :=
  (map_homOfLE_pullbackLocalSection P h s).symm

theorem ev_eq_zero {W : A.Opens} (h : ⊤ ≤ P ⁻¹ᵁ W) (g : Γ(A, W)) : ev P W h g = 0 ↔ P.app W g = 0 := by
  rw [ev_apply, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1]
  constructor
  · intro h0
    rw [Scheme.Hom.app_eq_appLE, ← P.appLE_map h (homOfLE le_top).op, CommRingCat.comp_apply, h0, map_zero]
  · intro h0
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, h0, map_zero]

theorem Rat.pullbackLocalSection_eq_zero_iff {U U' : A.Opens} {s : Γ(M, U)} {t : Γ(M, U')} {z : ℂ} (ht : IsFrameOn t U')
    (h : Rat s t P z) : pullbackLocalSection P s = 0 ↔ z = 0 := by
  obtain ⟨W, a, b, c, g, e, rfl⟩ := h
  have e1 := congrArg (pullbackLocalSection P) e
  rw [pullbackLocalSection_smul, pullbackLocalSection_restrict, pullbackLocalSection_restrict] at e1
  rw [ev_eq_zero, ← (ht.pullbackLocalSection P).smul_eq_zero_iff (fun _ hx => b hx) (fun _ hx => b hx)]
  refine Iff.trans ⟨fun h0 => ?_, fun h0 => ?_⟩ (iff_of_eq (congrArg (· = 0) e1))
  · rw [h0, restrict_zero_section]
  · rw [← restrict_section_refl (pullbackLocalSection P s), ← restrict_restrict_section₂ (le_top.trans c) (fun _ hx => a hx), h0, restrict_zero_section]

theorem pullbackSection_eq_zero_iff₂ (σ : 𝟙_ A.Modules ⟶ M) :
    pullbackSection P σ = 0 ↔ pullbackLocalSection P (σ.app ⊤ (unitSection ⊤)) = 0 := by
  rw [pullbackSection_def, Preadditive.IsIso.comp_left_eq_zero]
  constructor
  · intro h0
    rw [pullbackLocalSection_app, h0]; rfl
  · intro h0
    refine pullback_hom_ext P fun U s => ?_
    have e1 : s = (show Γ(A, U) from s) • rs le_top (unitSection (X := A) ⊤) := by
      rw [rs, map_unitSection, smul_unitSection]
    rw [← pullbackLocalSection_app, e1, Scheme.Modules.Hom.app_smul, ← restrict_section_app, pullbackLocalSection_smul, pullbackLocalSection_restrict]
    erw [h0]
    rw [restrict_zero_section, smul_zero]; rfl

variable {f : A ⟶ Spec (CommRingCat.of ℂ)} {L : RelativeGroupLaw ℂ f} {g : ℕ}
  {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

theorem Fam.IsGlobalFrame.diff (h : Unif f L g Λ e) {F : Fam M} {s} (hs : F.IsGlobalFrame e s) (θ : Γ(M, ⊤)) :
    Differentiable ℂ fun v => F.val θ (pt e v) / s v := by
  intro p
  refine ((rho_diff h θ (F.fr _) le_top (F.mem (pt e p))).mul (hs p).symm.diff).congr_of_eventuallyEq ?_
  filter_upwards [in_ev h (F.mem (pt e p))] with v hv
  rw [F.val_eq θ (F.fr _) le_top hv, mul_div_assoc]; rfl

theorem line_not (hl : IsLat Λ) {w : Fin g → ℂ} (hw : w ≠ 0) : ∃ z : ℂ, z • w ∉ Λ := by
  by_contra! hc
  have hf := lat_fin hl ‖w‖
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹ • w) ?_ ?_ hf
  · intro m n hmn
    have := smul_left_injective ℂ hw hmn
    simpa using this
  · intro n
    refine ⟨hc _, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
    simp

theorem pos_of_fac (h : Unif f L g Λ e) (F : Fam M) {s lam} (hs : F.IsGlobalFrame e s)
    (hf : Fac Λ s lam) {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
    (hE : ∀ a b, lam a b - lam b a = 2 * π * I * E a b) (hc : ClosedImmersionBySections M f) (w) (hw : w ≠ 0) :
    0 < E (I • w) w := by
  by_contra! hle
  obtain ⟨N, 𝔓, h𝔓⟩ := hc
  obtain ⟨z, hz⟩ := line_not h.lat hw
  have := 𝔓.comp_toProj_eq_of_forall_pullbackSection_eq_zero_imp ℂ f M (pt e 0) (pt e (z • w)) (pt_over _)
    (pt_over _) fun σ h0 => by
      rw [pullbackSection_eq_zero_iff₂, (F.rat _ le_top).pullbackLocalSection_eq_zero_iff (F.fr _)] at h0 ⊢
      exact hf.pos h.lat hE hle (fun v => F.val _ (pt e v)) (fun a ha v => by rw [pt_per ha]) (hs.diff h _) h0 z
  rw [cancel_mono, pt_eq_iff] at this
  exact hz (by simpa using this)
end UnitarySimilitudeShimura.LineBundleFrames

theorem UnitarySimilitudeShimura.un1 : UnitarySimilitudeShimura.WeilPairingFromForm (-1) := by
  intro A f L g Λ e h M hM
  obtain ⟨F⟩ := LineBundleFrames.exists_fam hM
  obtain ⟨s, lam, hs, hf⟩ := F.ah h hM
  obtain ⟨E, hE, hl⟩ := hf.form h.lat
  exact ⟨E, hE, LineBundleFrames.pair_of_fac h hM F hs hf hl, fun hc => ⟨hE, LineBundleFrames.pos_of_fac h F hs hf hl hc⟩⟩
end
