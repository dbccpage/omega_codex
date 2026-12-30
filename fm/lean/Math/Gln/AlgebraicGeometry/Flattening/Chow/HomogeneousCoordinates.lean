import Gln.AlgebraicGeometry.Flattening.Chow.Defs
import Gln.AlgebraicGeometry.Flattening.AffineBlowup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Chow

structure Coord (T : Scheme.{u}) (τ : Type u) where
  D : τ → T.Opens
  Rep : ∀ {Y : Scheme.{u}}, (Y ⟶ T) → (τ → Γ(Y, ⊤)) → Prop
  cover : ∀ x : T, ∃ a, x ∈ D a
  pull : ∀ {Y' Y : Scheme.{u}} (k : Y' ⟶ Y) {g : Y ⟶ T} {z : τ → Γ(Y, ⊤)}, Rep g z →
    Rep (k ≫ g) fun a => k.appTop (z a)
  ex : ∀ {Y : Scheme.{u}} (z : τ → Γ(Y, ⊤)) (o : τ), z o = 1 → ∃ g, Rep g z
  prop : ∀ {Y : Scheme.{u}} {g : Y ⟶ T} {z z' : τ → Γ(Y, ⊤)}, Rep g z → Rep g z' →
    ∀ a b, z a * z' b = z b * z' a
  chart : ∀ {Y : Scheme.{u}} (g : Y ⟶ T) (c : τ), (∀ y, g y ∈ D c) → ∃ t, Rep g t ∧ t c = 1
  unit : ∀ {Y : Scheme.{u}} {g : Y ⟶ T} {z : τ → Γ(Y, ⊤)}, Rep g z → ∀ b, IsUnit (z b) →
    ∀ y, g y ∈ D b

noncomputable def ev {Y : Scheme.{u}} {R : CommRingCat.{u}} (l : Y ⟶ Spec R) : R ⟶ Γ(Y, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ l.appTop

lemma ev_comp {Y' Y : Scheme.{u}} {R : CommRingCat.{u}} (k : Y' ⟶ Y) (l : Y ⟶ Spec R) :
    ev (k ≫ l) = ev l ≫ k.appTop := by
  simp [ev]

lemma ev_map {Y : Scheme.{u}} {R R' : CommRingCat.{u}} (l : Y ⟶ Spec R) (φ : R' ⟶ R) :
    ev (l ≫ Spec.map φ) = φ ≫ ev l := by
  rw [ev, ev, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]

lemma ev_toSpecΓ (Y : Scheme.{u}) : ev Y.toSpecΓ = 𝟙 _ := by
  rw [ev, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]

lemma ev_unit {Y : Scheme.{u}} {R : CommRingCat.{u}} (l : Y ⟶ Spec R) (r : R)
    (h : IsUnit (ev l r)) (y : Y) : l y ∈ PrimeSpectrum.basicOpen r := by
  have h1 : y ∈ Y.basicOpen (l.appTop ((Scheme.ΓSpecIso R).inv r)) := by
    rw [Y.basicOpen_of_isUnit (show IsUnit (l.appTop ((Scheme.ΓSpecIso R).inv r)) from h)]
    trivial
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine] at h1
  exact h1

section
open HomogeneousLocalization
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] {τ : Type u} (x : τ → A) (hx : ∀ a, x a ∈ 𝒜 1)

noncomputable def frac (a o : τ) : Away 𝒜 (x o) :=
  Away.mk 𝒜 (hx o) 1 (x a) (by simpa using hx a)

lemma frac_self (o : τ) : frac 𝒜 x hx o o = 1 := by
  ext
  rw [frac, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

lemma frac_mul (a b o o' : τ) :
    awayMap 𝒜 (hx o') (rfl : x o * x o' = _) (frac 𝒜 x hx a o) *
      awayMap 𝒜 (hx o) (mul_comm (x o) (x o')) (frac 𝒜 x hx b o') =
    awayMap 𝒜 (hx o') (rfl : x o * x o' = _) (frac 𝒜 x hx b o) *
      awayMap 𝒜 (hx o) (mul_comm (x o) (x o')) (frac 𝒜 x hx a o') := by
  ext
  simp only [frac, awayMap_mk, val_mul, Away.val_mk, Localization.mk_mul]
  congr 1
  ring

noncomputable def projCoord (h1 : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤)
    (h2 : ∀ (B : CommRingCat.{u}) (z : τ → B), ∃ θ : A →+* B, ∀ a, θ (x a) = z a) :
    Coord (Proj 𝒜) τ where
  D a := Proj.basicOpen 𝒜 (x a)
  Rep {Y} g z := ∃ (o : τ) (l : Y ⟶ Spec (.of (Away 𝒜 (x o)))),
    l ≫ Proj.awayι 𝒜 (x o) (hx o) one_pos = g ∧ ∀ a, z a = ev l (frac 𝒜 x hx a o)
  cover p := Opens.mem_iSup.1
    ((Proj.iSup_basicOpen_eq_top' 𝒜 x (fun a => ⟨1, hx a⟩) h1).ge (Set.mem_univ p))
  pull k g z := by
    rintro ⟨o, l, rfl, hz⟩
    exact ⟨o, k ≫ l, Category.assoc _ _ _, fun a => by dsimp only; rw [ev_comp, hz]; rfl⟩
  ex {Y} z o ho := by
    obtain ⟨θ, hθ⟩ := h2 _ z
    have hu : IsUnit (θ (x o)) := by rw [hθ, ho]; exact isUnit_one
    let ψ : Away 𝒜 (x o) →+* Γ(Y, ⊤) :=
      (IsLocalization.Away.lift (S := Localization.Away (x o)) (x o) hu).comp (algebraMap _ _)
    refine ⟨_, o, Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ), rfl, fun a => ?_⟩
    rw [ev_map, ev_toSpecΓ, Category.comp_id]
    change z a = ψ _
    symm
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, frac, Away.val_mk,
      Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp [hθ, ho]
  prop {Y} g z z' := by
    rintro ⟨o, l, hl, hz⟩ ⟨o', l', hl', hz'⟩ a b
    let m := pullback.lift l l' (hl.trans hl'.symm) ≫
      (Proj.pullbackAwayιIso 𝒜 (hx o) one_pos (hx o') one_pos rfl).hom
    have e1 : l = m ≫ Spec.map (CommRingCat.ofHom (awayMap 𝒜 (hx o') rfl)) := by
      rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
    have e2 : l' = m ≫ Spec.map (CommRingCat.ofHom (awayMap 𝒜 (hx o) (mul_comm _ _))) := by
      rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]
    rw [hz, hz, hz', hz', e1, e2, ev_map, ev_map]
    have := congrArg (ev m).hom (frac_mul 𝒜 x hx a b o o')
    rw [map_mul, map_mul] at this
    exact this
  chart {Y} g c hc := by
    have H : Set.range g ⊆ Set.range (Proj.awayι 𝒜 (x c) (hx c) one_pos) := by
      rintro _ ⟨y, rfl⟩
      exact (Proj.opensRange_awayι 𝒜 (x c) (hx c) one_pos).ge (hc y)
    refine ⟨_, ⟨c, IsOpenImmersion.lift _ g H, IsOpenImmersion.lift_fac _ _ _, fun a => rfl⟩, ?_⟩
    rw [frac_self, map_one]
  unit {Y} g z := by
    rintro ⟨o, l, rfl, hz⟩ b hb y
    have h := ev_unit l _ (hz b ▸ hb) y
    have e : frac 𝒜 x hx b o = Away.isLocalizationElem (hx o) (hx b) := by
      ext
      simp [frac]
    rw [e] at h
    exact (Proj.awayι_preimage_basicOpen 𝒜 (hx o) one_pos (hx b) one_pos).ge h

end

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial in
lemma nonempty_coord_projectiveSpaceInt {τ : Type u} (n : ℕ) (e : τ ≃ Fin (n + 1)) :
    Nonempty (Coord (projectiveSpaceInt.{u} n) τ) := by
  refine ⟨projCoord (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (fun a => X (e a))
    (fun a => isHomogeneous_X _ _) ?_ fun B z => ?_⟩
  · refine top_le_iff.1 fun p hp => ?_
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (⟨C a, isHomogeneous_C _ _⟩ :
        homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)
  · exact ⟨eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (z ∘ e.symm),
      fun a => by simp⟩

open MvPolynomial in
instance proper_over (n : ℕ) (S : Scheme.{u}) : IsProper (projSpace.over n S) := by
  obtain ⟨τ, hτ⟩ := AffineBlowup₂.proper (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
    (by simp only [homogeneousSubmodule_zero])
  have : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have h : IsProper (τ ≫ terminal.from _) := inferInstance
  rw [terminal.comp_from] at h
  have : IsProper (terminal.from (projectiveSpaceInt.{u} n)) := h
  exact inferInstanceAs (IsProper (pullback.fst (terminal.from S) (terminal.from (projectiveSpaceInt.{u} n))))

end FlatteningTheory.Chow
