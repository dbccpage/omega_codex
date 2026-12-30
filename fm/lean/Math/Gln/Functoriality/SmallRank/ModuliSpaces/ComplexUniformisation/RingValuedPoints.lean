import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ValuesOfSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartPointsAgree
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitarySimilitudeShimura.RingValuedSectionValues
open UnitaryShimuraModels
variable {X Y : SmallScheme₄} {T T' : Type} [CommRing T] [CommRing T']

def evR (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* T :=
  (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom).hom

theorem evalAt_eq (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)) :
    evalAt x U h s = evR x U h s := rfl

theorem evalAt_mul (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s t : Γ(X, U)) :
    evalAt x U h (s * t) = evalAt x U h s * evalAt x U h t := map_mul (evR x U h) s t

theorem evalAt_pow (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)) (n : ℕ) :
    evalAt x U h (s ^ n) = evalAt x U h s ^ n := map_pow (evR x U h) s n

theorem evalAt_add (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s t : Γ(X, U)) :
    evalAt x U h (s + t) = evalAt x U h s + evalAt x U h t := map_add (evR x U h) s t

theorem evalAt_res (x : Sp T ⟶ X) {U V : X.Opens} (hV : V ≤ U) (h : ⊤ ≤ x ⁻¹ᵁ V) (h' : ⊤ ≤ x ⁻¹ᵁ U)
    (s : Γ(X, U)) : evalAt x V h (X.presheaf.map (homOfLE hV).op s) = evalAt x U h' s := by
  simp only [evalAt, ← CommRingCat.comp_apply]
  rw [Scheme.Hom.map_appLE]

theorem evalAt_spm_comp (u : T →+* T') (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ (spm u ≫ x) ⁻¹ᵁ U) (s : Γ(X, U)) : evalAt (spm u ≫ x) U h' s = u (evalAt x U h s) := by
  have h1 : (spm u ≫ x).appLE U ⊤ h' = x.appLE U ⊤ h ≫ (spm u).appTop := by
    have e : (⊤ : (Sp T').Opens) ≤ spm u ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top _).ge
    have hA : (spm u).appTop = (spm u).appLE ⊤ ⊤ e := (Scheme.Hom.appLE_eq_app (spm u)).symm
    rw [hA, Scheme.Hom.appLE_comp_appLE]
  have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom u)
  simp only [evalAt, h1]
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of T')).hom ((x.appLE U ⊤ h ≫ (spm u).appTop) s) =
      ((x.appLE U ⊤ h) ≫ ((spm u).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of T')).hom)) s := rfl
  rw [h3, h2]; rfl

theorem evalAt_comp (x : Sp T ⟶ X) (m : X ⟶ Y) {U : Y.Opens} {V : X.Opens} (e : V ≤ m ⁻¹ᵁ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (h' : ⊤ ≤ (x ≫ m) ⁻¹ᵁ U) (s : Γ(Y, U)) :
    evalAt (x ≫ m) U h' s = evalAt x V h (m.appLE U V e s) := by
  simp only [evalAt, ← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_comp_appLE]

theorem eq_spec' {U : X.Opens} (hU : IsAffineOpen U) (z : Sp T ⟶ X) (hz : ⊤ ≤ z ⁻¹ᵁ U) :
    z = Spec.map (CommRingCat.ofHom (evR z U hz)) ≫ hU.fromSpec := by
  have : CommRingCat.ofHom (evR z U hz) = z.appLE U ⊤ hz ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom := rfl
  rw [this, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec z hU (isAffineOpen_top (Sp T)), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc]
  simp

theorem hom_eq {x y : Sp T ⟶ X} {U : X.Opens} (hU : IsAffineOpen U) (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (H : ∀ s, evalAt x U hx s = evalAt y U hy s) : x = y := by
  have : evR x U hx = evR y U hy := RingHom.ext H
  rw [eq_spec' hU x hx, eq_spec' hU y hy, this]

theorem evalAt_spec {U : X.Opens} (hU : IsAffineOpen U) (ρ : Γ(X, U) →+* T)
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec) ⁻¹ᵁ U) (s : Γ(X, U)) :
    evalAt (Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec) U h s = ρ s := by
  have h1 := eq_spec' hU _ h
  rw [cancel_mono] at h1
  have h2 := Spec.map_injective h1
  have h3 : ρ = evR (Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec) U h := by
    have := congrArg CommRingCat.Hom.hom h2
    simpa using this
  rw [evalAt_eq, ← h3]

theorem top_le_spec {U : X.Opens} (hU : IsAffineOpen U) (ρ : Γ(X, U) →+* T) :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec) ⁻¹ᵁ U := by
  intro p _
  change (Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec) p ∈ U
  rw [Scheme.Hom.comp_apply]
  exact (hU.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (U : Set X))

theorem top_le_of_nil (u : T →+* T') (hu : Function.Surjective u) (hn : ∀ t, u t = 0 → IsNilpotent t)
    (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ (spm u ≫ x) ⁻¹ᵁ U) : ⊤ ≤ x ⁻¹ᵁ U := by
  intro p _
  have : p ∈ Set.range (PrimeSpectrum.comap u) := by
    rw [range_comap_of_surjective _ u hu]
    intro t ht
    obtain ⟨n, hn'⟩ := hn t ht
    exact (p.2).mem_of_pow_mem n (by rw [hn']; exact Ideal.zero_mem _)
  obtain ⟨q, hq⟩ := this
  let q' : ↥(Sp T') := q
  have h3 : (spm u) q' = p := hq
  have h2 : (spm u ≫ x) q' ∈ U := h (Set.mem_univ q')
  rw [Scheme.Hom.comp_apply, h3] at h2
  exact h2
end UnitarySimilitudeShimura.RingValuedSectionValues
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues
variable {Y : SmallScheme₄} (f : Y ⟶ Sp ℂ)

abbrev ComplexPointsOver : Type := {x : Sp ℂ ⟶ Y // x ≫ f = 𝟙 _}
variable {f}
def In (y : ComplexPointsOver f) (U : Y.Opens) : Prop := ⊤ ≤ y.1 ⁻¹ᵁ U
theorem in_iff (y : ComplexPointsOver f) (U : Y.Opens) : In y U ↔ y.1 (IsLocalRing.closedPoint ℂ) ∈ U := by
  constructor
  · intro h; exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h p _
    have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [this]; exact h
theorem In.mono {y : ComplexPointsOver f} {U V : Y.Opens} (h : In y U) (e : U ≤ V) : In y V :=
  (in_iff y V).2 (e ((in_iff y U).1 h))
theorem in_inf {y : ComplexPointsOver f} {U V : Y.Opens} : In y (U ⊓ V) ↔ In y U ∧ In y V := by
  simp only [in_iff]; exact Iff.rfl
theorem in_iSup {ι : Type} {y : ComplexPointsOver f} {U : ι → Y.Opens} : In y (⨆ i, U i) ↔ ∃ i, In y (U i) := by
  simp only [in_iff]; simp [TopologicalSpace.Opens.mem_iSup]

open Classical in
def ev (U : Y.Opens) (φ : Γ(Y, U)) (y : ComplexPointsOver f) : ℂ := if h : In y U then evalAt y.1 U h φ else 0
theorem ev_of {U : Y.Opens} (φ : Γ(Y, U)) {y : ComplexPointsOver f} (h : In y U) : ev U φ y = evalAt y.1 U h φ := dif_pos h
theorem ev_mul {U : Y.Opens} (φ ψ : Γ(Y, U)) {y : ComplexPointsOver f} (h : In y U) : ev U (φ * ψ) y = ev U φ y * ev U ψ y := by
  simp only [ev_of _ h]; exact evalAt_mul _ _ _ _ _
theorem ev_add {U : Y.Opens} (φ ψ : Γ(Y, U)) {y : ComplexPointsOver f} (h : In y U) : ev U (φ + ψ) y = ev U φ y + ev U ψ y := by
  simp only [ev_of _ h]; exact evalAt_add _ _ _ _ _
theorem ev_pow {U : Y.Opens} (φ : Γ(Y, U)) (n : ℕ) {y : ComplexPointsOver f} (h : In y U) : ev U (φ ^ n) y = ev U φ y ^ n := by
  simp only [ev_of _ h]; exact evalAt_pow _ _ _ _ _
theorem ev_one {U : Y.Opens} {y : ComplexPointsOver f} (h : In y U) : ev U (1 : Γ(Y, U)) y = 1 := by
  rw [ev_of _ h]; exact map_one (evR y.1 U h)
theorem ev_zero {U : Y.Opens} (y : ComplexPointsOver f) : ev U (0 : Γ(Y, U)) y = 0 := by
  by_cases h : In y U
  · rw [ev_of _ h]; exact map_zero (evR y.1 U h)
  · exact dif_neg h
theorem ev_res {U V : Y.Opens} (e : V ≤ U) (φ : Γ(Y, U)) {y : ComplexPointsOver f} (h : In y V) :
    ev V (Y.presheaf.map (homOfLE e).op φ) y = ev U φ y := by
  rw [ev_of _ h, ev_of _ (h.mono e)]; exact evalAt_res _ _ _ _ _
theorem in_basicOpen {U : Y.Opens} (φ : Γ(Y, U)) {y : ComplexPointsOver f} (h : In y U) :
    In y (Y.basicOpen φ) ↔ ev U φ y ≠ 0 := by
  have e1 := Scheme.basicOpen_appLE y.1 ⊤ U h φ
  rw [top_inf_eq] at e1
  rw [ev_of _ h]
  unfold In
  rw [← e1]
  have hs : evalAt y.1 U h φ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.1.appLE U ⊤ h φ) := rfl
  rw [hs]
  generalize y.1.appLE U ⊤ h φ = s
  constructor
  · intro h1 h0
    have : s = 0 := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) s
      rw [h0, map_zero] at h2
      exact h2.symm
    rw [this, Scheme.basicOpen_zero] at h1
    exact h1 (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h0
    have hu : IsUnit s := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) s
      rw [← h2]
      exact (isUnit_iff_ne_zero.2 h0).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu]

def rho (f : Y ⟶ Sp ℂ) (U : Y.Opens) : ℂ →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top).hom
theorem rho_res {U V : Y.Opens} (e : V ≤ U) (c : ℂ) : Y.presheaf.map (homOfLE e).op (rho f U c) = rho f V c := by
  have h := Scheme.Hom.appLE_map f (U := ⊤) (V := U) (V' := V) le_top (homOfLE e).op
  simp only [rho, CommRingCat.hom_comp, RingHom.comp_apply]
  exact ConcreteCategory.congr_hom h _
theorem evalAt_id_aux (z : Sp ℂ ⟶ Sp ℂ) (hz : z = 𝟙 _) (h' : ⊤ ≤ z ⁻¹ᵁ ⊤) (c : ℂ) :
    evalAt z ⊤ h' ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) = c := by
  subst hz
  have e : (Sp ℂ).presheaf.map (homOfLE h').op = 𝟙 _ := (Sp ℂ).presheaf.map_id (Opposite.op ⊤)
  have e2 : (𝟙 (Sp ℂ) : Sp ℂ ⟶ Sp ℂ).appLE ⊤ ⊤ h' = 𝟙 _ := (Category.id_comp _).trans e
  simp only [evalAt]
  erw [e2]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) c
theorem ev_rho {U : Y.Opens} (c : ℂ) {y : ComplexPointsOver f} (h : In y U) : ev U (rho f U c) y = c := by
  rw [ev_of _ h]
  have h' : ⊤ ≤ (y.1 ≫ f) ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top _).ge
  have := evalAt_comp y.1 f (U := ⊤) (V := U) le_top h h' ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
  rw [evalAt_id_aux _ y.2] at this
  exact this.symm

abbrev algOn (f : Y ⟶ Sp ℂ) (U : Y.Opens) : Algebra ℂ Γ(Y, U) := (rho f U).toAlgebra

def evA (y : ComplexPointsOver f) (U : Y.Opens) (h : In y U) : letI := algOn f U; Γ(Y, U) →ₐ[ℂ] ℂ :=
  letI := algOn f U
  { evR y.1 U h with
    commutes' := fun c => by
      have := ev_rho (f := f) c h
      rw [ev_of _ h] at this
      exact this }
theorem evA_apply (y : ComplexPointsOver f) (U : Y.Opens) (h : In y U) (φ : Γ(Y, U)) : evA y U h φ = ev U φ y := by
  rw [ev_of _ h]; rfl

def jp {W : Y.Opens} (hW : IsAffineOpen W) (σ : Γ(Y, W) →+* ℂ) (hσ : ∀ c, σ (rho f W c) = c) : ComplexPointsOver f :=
  ⟨Spec.map (CommRingCat.ofHom σ) ≫ hW.fromSpec, by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Sp ℂ)) hW (le_top : W ≤ f ⁻¹ᵁ ⊤)
    rw [Category.assoc, ← h1, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact hσ c⟩
theorem In_jp_of_isAffineOpen {W : Y.Opens} (hW : IsAffineOpen W) (σ : Γ(Y, W) →+* ℂ) (hσ : ∀ c, σ (rho f W c) = c) :
    In (jp hW σ hσ) W := top_le_spec hW σ
theorem eval_pointOfRingHom {W : Y.Opens} (hW : IsAffineOpen W) (σ : Γ(Y, W) →+* ℂ) (hσ : ∀ c, σ (rho f W c) = c)
    (b : Γ(Y, W)) : ev W b (jp hW σ hσ) = σ b := by
  rw [ev_of _ (In_jp_of_isAffineOpen hW σ hσ)]; exact evalAt_spec hW σ _ b
theorem complexPointsOver_ext_of_ev_eq {W : Y.Opens} (hW : IsAffineOpen W) {y y' : ComplexPointsOver f} (h : In y W) (h' : In y' W)
    (H : ∀ b : Γ(Y, W), ev W b y = ev W b y') : y = y' :=
  Subtype.ext (hom_eq hW h h' fun b => by rw [← ev_of b h, ← ev_of b h', H])

instance : TopologicalSpace (ComplexPointsOver f) := TopologicalSpace.generateFrom
  {S | ∃ (U : Y.Opens) (φ : Γ(Y, U)) (O : Set ℂ), IsOpen O ∧ S = {y | In y U ∧ ev U φ y ∈ O}}
theorem isOpen_gen (U : Y.Opens) (φ : Γ(Y, U)) {O : Set ℂ} (hO : IsOpen O) :
    IsOpen {y : ComplexPointsOver f | In y U ∧ ev U φ y ∈ O} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, φ, O, hO, rfl⟩
theorem isOpen_in (U : Y.Opens) : IsOpen {y : ComplexPointsOver f | In y U} := by
  simpa using isOpen_gen (f := f) U 0 isOpen_univ
theorem ev_cont {U : Y.Opens} (φ : Γ(Y, U)) {y : ComplexPointsOver f} (h : In y U) : ContinuousAt (ev U φ) y := by
  rw [ContinuousAt, tendsto_nhds]
  intro O hO hy
  exact Filter.mem_of_superset ((isOpen_gen U φ hO).mem_nhds ⟨h, hy⟩) fun z hz => hz.2
theorem ev_in {U : Y.Opens} {y : ComplexPointsOver f} (h : In y U) : ∀ᶠ z in 𝓝 y, In z U :=
  (isOpen_in U).mem_nhds h

theorem frac {W U : Y.Opens} (hW : IsAffineOpen W) (φ : Γ(Y, U)) {y : ComplexPointsOver f} (h1 : In y W) (h2 : In y U) :
    ∃ (g b : Γ(Y, W)) (n : ℕ), In y (Y.basicOpen g) ∧ Y.basicOpen g ≤ U ∧
      ∀ z : ComplexPointsOver f, In z (Y.basicOpen g) → ev U φ z * ev W g z ^ n = ev W b z := by
  obtain ⟨g, hg1, hg2⟩ := hW.exists_basicOpen_le (V := W ⊓ U)
    ⟨y.1 (IsLocalRing.closedPoint ℂ), (in_iff y _).1 (in_inf.2 ⟨h1, h2⟩)⟩ ((in_iff y _).1 h1)
  have hle : Y.basicOpen g ≤ U := hg1.trans inf_le_right
  have := hW.isLocalization_basicOpen g
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) (Y.presheaf.map (homOfLE hle).op φ)
  refine ⟨g, b, n, (in_iff y _).2 hg2, hle, fun z hz => ?_⟩
  have hzW : In z W := hz.mono (Y.basicOpen_le g)
  have h3 := congrArg (fun q => ev _ q z) hb
  have e : ∀ q : Γ(Y, W), algebraMap Γ(Y, W) Γ(Y, Y.basicOpen g) q =
      Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op q := fun _ => rfl
  simp only [e, ev_mul _ _ hz, ev_res _ _ hz, map_pow, ev_pow _ _ hz] at h3
  exact h3

theorem tendsto_of_aff {α : Type*} {l : Filter α} {p : α → ComplexPointsOver f} {y : ComplexPointsOver f} {W : Y.Opens} (hW : IsAffineOpen W)
    (hy : In y W) (h1 : ∀ᶠ a in l, In (p a) W)
    (h2 : ∀ b : Γ(Y, W), Tendsto (fun a => ev W b (p a)) l (𝓝 (ev W b y))) : Tendsto p l (𝓝 y) := by
  rw [show 𝓝 y = _ from TopologicalSpace.nhds_generateFrom]
  simp only [tendsto_iInf, tendsto_principal]
  rintro S ⟨hyS, U, φ, O, hO, rfl⟩
  obtain ⟨g, b, n, hy1, hle, hz⟩ := frac hW φ hy hyS.1
  have hg : ev W g y ≠ 0 := (in_basicOpen g hy).1 hy1
  have hv : ev W b y / ev W g y ^ n = ev U φ y := by
    rw [← hz y hy1, mul_div_assoc, div_self (pow_ne_zero _ hg), mul_one]
  have t := ((h2 b).div ((h2 g).pow n) (pow_ne_zero _ hg))
  rw [hv] at t
  filter_upwards [h1, (h2 g).eventually_ne hg, t (hO.mem_nhds hyS.2)] with a a1 a2 a3
  have i1 : In (p a) (Y.basicOpen g) := (in_basicOpen g a1).2 a2
  refine ⟨i1.mono hle, ?_⟩
  have := hz _ i1
  have a3' : ev W b (p a) / ev W g (p a) ^ n ∈ O := a3
  rwa [← this, mul_div_assoc, div_self (pow_ne_zero _ a2), mul_one] at a3'
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {N : ℕ}

theorem fromSpec_f {W : Y.Opens} (hW : IsAffineOpen W) : hW.fromSpec ≫ f = spm (rho f W) := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Sp ℂ)) hW (le_top : W ≤ f ⁻¹ᵁ ⊤)
  rw [← h1, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem exists_std {n : ℕ} (hs : SmoothOfRelativeDimension n f) {y₀ : ComplexPointsOver f} {V : Y.Opens} (h : In y₀ V) :
    ∃ (W : Y.Opens) (_ : IsAffineOpen W), In y₀ W ∧ W ≤ V ∧
      (rho f W).IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨U, hU, V', hV', hx, e, hst⟩ := hs.exists_isStandardSmoothOfRelativeDimension
    (y₀.1 (IsLocalRing.closedPoint ℂ))
  obtain rfl : U = ⊤ := by
    refine eq_top_iff.2 fun p _ => ?_
    have : p = f (y₀.1 (IsLocalRing.closedPoint ℂ)) := Subsingleton.elim _ _
    rw [this]; exact e hx
  have h0 : (rho f V').IsStandardSmoothOfRelativeDimension n := by
    have := RingHom.IsStandardSmoothOfRelativeDimension.comp hst
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm)
    rw [add_zero] at this
    exact this
  obtain ⟨g, hg1, hg2⟩ := hV'.exists_basicOpen_le (V := V' ⊓ V)
    ⟨y₀.1 (IsLocalRing.closedPoint ℂ), hx, (in_iff y₀ _).1 h⟩ hx
  refine ⟨Y.basicOpen g, hV'.basicOpen g, (in_iff y₀ _).2 hg2, hg1.trans inf_le_right, ?_⟩
  have := hV'.isLocalization_basicOpen g
  have h1 := RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (R := Γ(Y, V')) (Rᵣ := Γ(Y, Y.basicOpen g)) g
  have h2 := RingHom.IsStandardSmoothOfRelativeDimension.comp h1 h0
  have e2 : rho f (Y.basicOpen g) = (algebraMap Γ(Y, V') Γ(Y, Y.basicOpen g)).comp (rho f V') :=
    RingHom.ext fun c => (rho_res (Y.basicOpen_le g) c).symm
  rw [e2]
  simpa using h2

theorem pos_of_neg {Q : Matrix (Fin N) (Fin N) ℂ} {v : Fin N → ℂ} (h : v ∈ UnitarySimilitudeShimura.Neg Q) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h0
  · simp [UnitarySimilitudeShimura.Neg] at h
  · exact h0

variable {P : Per f N} {ω : Coc X} {a : Y ⟶ X}

abbrev PullbackCoverOpen (ω : Coc X) (a : Y ⟶ X) (i : ω.I) : Y.Opens := a ⁻¹ᵁ ω.U i
def cc (ω : Coc X) (a : Y ⟶ X) (i i' : ω.I) : Γ(Y, a ⁻¹ᵁ (ω.U i ⊓ ω.U i')) :=
  a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))

theorem exists_rep (τ : P.Taut ω a) (y : ComplexPointsOver f) {i : ω.I} (h : In y (PullbackCoverOpen ω a i)) :
    ∃ j v, τ.Fr i j v ∧ P.π j v = y.1 := by
  obtain ⟨j, v, hv, e⟩ := P.surj y.1 y.2
  have h' : ⊤ ≤ (P.π j v ≫ a) ⁻¹ᵁ ω.U i := by
    rw [e]; exact h
  obtain ⟨c, hc⟩ := τ.ex i j v hv h'
  have hc' := (τ.mem _ _ _ hc).1
  refine ⟨j, c • v, hc, ?_⟩
  rw [← e]
  exact ((P.eq_iff j j v hv _ hc').2 ⟨rfl, 1, one_mem _, c, by simp⟩).symm

open Classical in
def val (τ : P.Taut ω a) (F : P.J → (Fin N → ℂ) → ℂ) (i : ω.I) (y : ComplexPointsOver f) : ℂ :=
  if h : ∃ j v, τ.Fr i j v ∧ P.π j v = y.1 then F h.choose h.choose_spec.choose else 0

variable {m : ℕ} {F : P.J → (Fin N → ℂ) → ℂ}

theorem form_scale (hF : ∀ j, UnitarySimilitudeShimura.IsBallModularForm (P.Q j) (P.Γ j) (m * N) (F j)) {j : P.J} {v : Fin N → ℂ}
    (hv : v ∈ UnitarySimilitudeShimura.Neg (P.Q j)) {c : ℂ} (hc : c ≠ 0) : (c ^ N) ^ m * F j (c • v) = F j v := by
  rw [← pow_mul, mul_comm N m]; exact (hF j).2.1 v hv c hc

theorem val_eq (τ : P.Taut ω a) (hF : ∀ j, UnitarySimilitudeShimura.IsBallModularForm (P.Q j) (P.Γ j) (m * N) (F j)) {i : ω.I} {j : P.J}
    {v : Fin N → ℂ} {y : ComplexPointsOver f} (h : τ.Fr i j v) (e : P.π j v = y.1) : val τ F i y = F j v := by
  have hex : ∃ j v, τ.Fr i j v ∧ P.π j v = y.1 := ⟨j, v, h, e⟩
  rw [val, dif_pos hex]
  have hs := hex.choose_spec
  obtain ⟨hA, hB⟩ := hs.choose_spec
  set j₁ := hex.choose
  set v₁ := hs.choose
  have m₁ := (τ.mem _ _ _ hA).1
  have m₂ := (τ.mem _ _ _ h).1
  obtain ⟨rfl, γ, hγ, c, hc⟩ := (P.eq_iff _ _ v₁ m₁ v m₂).1 (hB.trans e.symm)
  have h3 := τ.inv _ _ _ hA γ hγ
  have h4 : τ.Fr i j₁ (c • (γ.val.mulVec v₁)) := hc ▸ h
  have h5 := (τ.uniq _ _ _ c h3).1 h4
  have hN := pos_of_neg m₁
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at h5
    exact zero_ne_one h5
  have h6 := form_scale hF (τ.mem _ _ _ h3).1 hc0
  rw [h5, one_pow, one_mul] at h6
  rw [hc, h6, (hF j₁).2.2 γ hγ v₁ m₁]

theorem val_trans (τ : P.Taut ω a) (hF : ∀ j, UnitarySimilitudeShimura.IsBallModularForm (P.Q j) (P.Γ j) (m * N) (F j)) {i i' : ω.I}
    {y : ComplexPointsOver f} (h : In y (a ⁻¹ᵁ (ω.U i ⊓ ω.U i'))) :
    val τ F i y = ev _ (cc ω a i i') y ^ m * val τ F i' y := by
  have hi : In y (PullbackCoverOpen ω a i) := h.mono (a.preimage_mono inf_le_left)
  obtain ⟨j, v, hv, e⟩ := exists_rep τ y hi
  have hN := pos_of_neg (τ.mem _ _ _ hv).1
  obtain ⟨y₁, hy₁⟩ := y
  dsimp only at e
  subst e
  have hX : ⊤ ≤ (P.π j v ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i') := h
  set d := evalAt _ _ hX (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))
  have hd : ev _ (cc ω a i i') ⟨P.π j v, hy₁⟩ = d := by
    have := evalAt_comp (P.π j v) a (le_refl _) h hX (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))
    rw [Scheme.Hom.appLE_eq_app] at this
    rw [ev_of _ h]
    exact this.symm
  have hd0 : d ≠ 0 := ((ω.c i i').isUnit.map (evR _ _ hX)).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq d hN
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hc
    exact hd0 hc.symm
  have h2 := τ.chg i i' j v c hX hv hc
  have m₁ := (τ.mem _ _ _ hv).1
  have m₂ := (τ.mem _ _ _ h2).1
  have e2 : P.π j (c • v) = P.π j v := by
    exact ((P.eq_iff j j v m₁ _ m₂).2 ⟨rfl, 1, one_mem _, c, by simp⟩).symm
  rw [val_eq τ hF hv (y := ⟨P.π j v, hy₁⟩) rfl, val_eq τ hF h2 (y := ⟨P.π j v, hy₁⟩) e2, hd, ← hc,
    form_scale hF m₁ hc0]

theorem val_loc (τ : P.Taut ω a) (hF : ∀ j, UnitarySimilitudeShimura.IsBallModularForm (P.Q j) (P.Γ j) (m * N) (F j)) {n : ℕ}
    (hs : SmoothOfRelativeDimension n f) {y₀ : ComplexPointsOver f} {i : ω.I} (h : In y₀ (PullbackCoverOpen ω a i)) :
    ∃ (W : Y.Opens) (_ : IsAffineOpen W) (t : Fin n → Γ(Y, W)) (r : ℝ) (G : (Fin n → ℂ) → ℂ),
      In y₀ W ∧ W ≤ PullbackCoverOpen ω a i ∧ 0 < r ∧ DifferentiableOn ℂ G (Metric.ball 0 r) ∧
      ∀ᶠ z in 𝓝 y₀, In z W ∧ (fun q => ev W (t q) z - ev W (t q) y₀) ∈ Metric.ball (0 : Fin n → ℂ) r ∧
        val τ F i z = G fun q => ev W (t q) z - ev W (t q) y₀ := by
  obtain ⟨W, hW, hy, hle, hst⟩ := exists_std hs h
  let := algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension n ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) n
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = spm (algebraMap ℂ Γ(Y, W)) := fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j, v, hv, hz⟩ := τ.hol i Γ(Y, W) n hW.fromSpec (evA y₀ W hy) hf hU
  obtain ⟨t, ht⟩ := c.crd
  refine ⟨W, hW, t, c.r, fun z => F j (v z), hy, hle, c.pos, ?_, ?_⟩
  · exact (hF j).1.comp hv fun z hz' => (τ.mem _ _ _ (hz z hz').1).1
  obtain ⟨S, ε, hε, hS⟩ := c.nhd c.r c.pos
  have e1 : ∀ᶠ z in 𝓝 y₀, ∀ s ∈ S, ‖ev W s z - ev W s y₀‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε hε
  filter_upwards [e1, ev_in hy] with z h1 h2
  obtain ⟨ζ, hζ, e⟩ := hS (evA z W h2) fun s hs' => by
    rw [evA_apply, evA_apply]; exact h1 s hs'
  have hζ' := Metric.ball_subset_ball (min_le_left _ _) hζ
  have e3 : ∀ q, ev W (t q) z - ev W (t q) y₀ = ζ q := fun q => by
    have := ht ζ hζ' q
    rw [e, evA_apply, evA_apply] at this
    rw [this]; ring
  have e4 : (fun q => ev W (t q) z - ev W (t q) y₀) = ζ := funext e3
  refine ⟨h2, by rw [e4]; exact hζ', ?_⟩
  rw [e4]
  obtain ⟨h5, h6⟩ := hz ζ hζ'
  refine val_eq τ hF h5 (h6.trans ?_)
  rw [e]
  exact (eq_spec' hW z.1 h2).symm
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues
attribute [local instance] MvPolynomial.gradedAlgebra
variable {M : ℕ}

abbrev AA (l : Fin (M + 1)) : Type :=
  HomogeneousLocalization.Away (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ)
abbrev ProjectiveCoordinateChart (l : Fin (M + 1)) : (PP ℂ M).Opens := Proj.basicOpen _ (X l : MvPolynomial (Fin (M + 1)) ℂ)
abbrev io (l : Fin (M + 1)) : Sp (AA l) ⟶ PP ℂ M :=
  Proj.awayι _ (X l : MvPolynomial (Fin (M + 1)) ℂ) (ProjSpace.X_mem_one ℂ M l) one_pos
def aw (l : Fin (M + 1)) : AA l →+* Γ(PP ℂ M, ProjectiveCoordinateChart l) := (Proj.awayToSection _ (X l)).hom

theorem isAffineOpen_Dl (l : Fin (M + 1)) : IsAffineOpen (ProjectiveCoordinateChart l) :=
  Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ M l) one_pos
theorem top_le_preimage_projectiveCoordinateChart (l : Fin (M + 1)) : ⊤ ≤ io l ⁻¹ᵁ ProjectiveCoordinateChart l := by
  intro p _
  have h2 : io l p ∈ (io l).opensRange := Set.mem_range_self p
  rwa [Proj.opensRange_awayι] at h2
theorem aw_bijective (l : Fin (M + 1)) : Function.Bijective (aw l) := by
  have := (Proj.basicOpenIsoAway _ (X l : MvPolynomial (Fin (M + 1)) ℂ) (ProjSpace.X_mem_one ℂ M l) one_pos).commRingCatIsoToRingEquiv.bijective
  exact this

theorem evalAt_tautologicalPoint_aw (l : Fin (M + 1)) (s : AA l) : evalAt (io l) (ProjectiveCoordinateChart l) (top_le_preimage_projectiveCoordinateChart l) (aw l s) = s := by
  have h0 := Proj.basicOpenToSpec_app_top (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ)
  have e1 : Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ) ≫ io l = (ProjectiveCoordinateChart l).ι :=
    (Proj.basicOpenIsoSpec _ (X l : MvPolynomial (Fin (M + 1)) ℂ) (ProjSpace.X_mem_one ℂ M l) one_pos).hom_inv_id_assoc _
  have e2 : (ProjectiveCoordinateChart l).ι.appLE (ProjectiveCoordinateChart l) ⊤ (by intro p _; exact p.2) = (ProjectiveCoordinateChart l).topIso.inv := by
    simp [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
    exact ((PP ℂ M).presheaf.map_comp _ _).symm
  have e3 := Scheme.Hom.appLE_comp_appLE (Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ)) (io l)
    (ProjectiveCoordinateChart l) ⊤ ⊤ (top_le_preimage_projectiveCoordinateChart l) le_top
  have e4 : (Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ)).appLE ⊤ ⊤ le_top =
      (Proj.basicOpenToSpec (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ)).app ⊤ := Scheme.Hom.appLE_eq_app _
  simp only [e1, e2, e4, h0] at e3
  have e6 : (io l).appLE (ProjectiveCoordinateChart l) ⊤ (top_le_preimage_projectiveCoordinateChart l) ≫ (Scheme.ΓSpecIso (CommRingCat.of (AA l))).hom ≫
      Proj.awayToSection (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l : MvPolynomial (Fin (M + 1)) ℂ) = 𝟙 _ := by
    rw [← cancel_mono (ProjectiveCoordinateChart l).topIso.inv]
    simp only [Category.assoc, Category.id_comp]
    exact e3
  exact (aw_bijective l).1 (ConcreteCategory.congr_hom e6 (aw l s))

theorem pt_fac (z : Sp ℂ ⟶ PP ℂ M) {l : Fin (M + 1)} (h : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l) :
    z = spm ((evR z (ProjectiveCoordinateChart l) h).comp (aw l)) ≫ io l := by
  have h' : ⊤ ≤ (spm ((evR z (ProjectiveCoordinateChart l) h).comp (aw l)) ≫ io l) ⁻¹ᵁ ProjectiveCoordinateChart l := by
    intro p _
    change (spm ((evR z (ProjectiveCoordinateChart l) h).comp (aw l)) ≫ io l) p ∈ ProjectiveCoordinateChart l
    rw [Scheme.Hom.comp_apply]
    exact top_le_preimage_projectiveCoordinateChart l (Set.mem_univ _)
  refine hom_eq (isAffineOpen_Dl l) h h' fun φ => ?_
  obtain ⟨s, rfl⟩ := (aw_bijective l).2 φ
  rw [evalAt_spm_comp _ _ _ (top_le_preimage_projectiveCoordinateChart l) h', evalAt_tautologicalPoint_aw]
  rfl

def chartPointAlgHom (z : Sp ℂ ⟶ PP ℂ M) (hz : z ≫ ProjSpace.π ℂ M = 𝟙 _) {l : Fin (M + 1)} (h : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l) :
    AA l →ₐ[ℂ] ℂ :=
  { (evR z (ProjectiveCoordinateChart l) h).comp (aw l) with
    commutes' := fun c => by
      have h1 := pt_fac z h
      have h2 := hz
      rw [h1, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ← Spec.map_id] at h2
      have h3 := Spec.map_injective h2
      exact ConcreteCategory.congr_hom h3 c }
theorem chartPointAlgHom_apply (z : Sp ℂ ⟶ PP ℂ M) (hz : z ≫ ProjSpace.π ℂ M = 𝟙 _) {l : Fin (M + 1)} (h : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l)
    (s : AA l) : chartPointAlgHom z hz h s = evalAt z (ProjectiveCoordinateChart l) h (aw l s) := rfl

theorem evalAt_fac {l : Fin (M + 1)} (ψ : AA l →+* ℂ) {z : Sp ℂ ⟶ PP ℂ M} (e : z = spm ψ ≫ io l)
    (h : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l) (s : AA l) : evalAt z (ProjectiveCoordinateChart l) h (aw l s) = ψ s := by
  subst e
  rw [evalAt_spm_comp _ _ _ (top_le_preimage_projectiveCoordinateChart l) h, evalAt_tautologicalPoint_aw]

theorem top_le_fac {l : Fin (M + 1)} {T : Type} [CommRing T] (ψ : AA l →+* T) {z : Sp T ⟶ PP ℂ M}
    (e : z = spm ψ ≫ io l) : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l := by
  subst e
  intro p _
  change (spm ψ ≫ io l) p ∈ ProjectiveCoordinateChart l
  rw [Scheme.Hom.comp_apply]
  exact top_le_preimage_projectiveCoordinateChart l (Set.mem_univ _)

theorem in_move' (z : Sp ℂ ⟶ PP ℂ M) (hz : z ≫ ProjSpace.π ℂ M = 𝟙 _) {l l' : Fin (M + 1)}
    (h : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l) (hr : chartPointAlgHom z hz h (ProjSpace.ratio ℂ M l l') ≠ 0) :
    ∃ h' : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l', ∀ q, chartPointAlgHom z hz h' (ProjSpace.ratio ℂ M l' q) * chartPointAlgHom z hz h (ProjSpace.ratio ℂ M l l') =
      chartPointAlgHom z hz h (ProjSpace.ratio ℂ M l q) := by
  set ρ := chartPointAlgHom z hz h with hρ
  have hr1 : ρ (ProjSpace.ratio ℂ M l l) = 1 := by rw [ProjSpace.ratio_self, map_one]
  obtain ⟨φ', hφ'⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq ℂ M l' (B := ℂ)
    (fun q => ρ (ProjSpace.ratio ℂ M l q) / ρ (ProjSpace.ratio ℂ M l l')) (div_self hr)
  have key := ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq ℂ M ℂ
    (fun q => ρ (ProjSpace.ratio ℂ M l q)) l l' (by simp only [hr1]; exact isUnit_one)
    (isUnit_iff_ne_zero.2 hr) ρ φ' (fun q => by simp only [hr1, mul_one])
    (fun q => by rw [hφ', div_mul_cancel₀ _ hr])
  have z1 : z = spm ρ.toRingHom ≫ io l := pt_fac z h
  have z2 : z = spm φ'.toRingHom ≫ io l' := z1.trans key
  have h' := top_le_fac _ z2
  refine ⟨h', fun q => ?_⟩
  rw [chartPointAlgHom_apply, evalAt_fac φ'.toRingHom z2 h']
  change φ' _ * _ = _
  rw [hφ', div_mul_cancel₀ _ hr]

theorem rat_ne (z : Sp ℂ ⟶ PP ℂ M) (hz : z ≫ ProjSpace.π ℂ M = 𝟙 _) {l l' : Fin (M + 1)}
    (h : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l) (h' : ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l') : chartPointAlgHom z hz h (ProjSpace.ratio ℂ M l l') ≠ 0 := by
  have f_deg := ProjSpace.X_mem_one ℂ M l
  have g_deg := ProjSpace.X_mem_one ℂ M l'
  have hx : (X l * X l' : MvPolynomial (Fin (M + 1)) ℂ) = X l * X l' := rfl
  have hxd : (X l * X l' : MvPolynomial (Fin (M + 1)) ℂ) ∈ homogeneousSubmodule (Fin (M + 1)) ℂ (1 + 1) :=
    SetLike.mul_mem_graded f_deg g_deg
  have e0 := Proj.opensRange_awayι _ _ hxd (by norm_num : 0 < 1 + 1)
  have hrange : Set.range z ⊆ Set.range (Proj.awayι _ _ hxd (by norm_num : 0 < 1 + 1)) := by
    rintro _ ⟨p, rfl⟩
    have h2 : z p ∈ Proj.basicOpen (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l * X l') := by
      rw [Proj.basicOpen_mul]
      exact ⟨h (Set.mem_univ p), h' (Set.mem_univ p)⟩
    rw [← e0] at h2
    exact h2
  have z1 := IsOpenImmersion.lift_fac _ z hrange
  obtain ⟨ρx, hρx⟩ : ∃ ρ, Spec.map ρ = IsOpenImmersion.lift _ z hrange :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  rw [← hρx] at z1
  have hSM := Proj.SpecMap_awayMap_awayι (homogeneousSubmodule (Fin (M + 1)) ℂ) f_deg one_pos g_deg hx
  have z2 : z = spm (ρx.hom.comp (HomogeneousLocalization.awayMap _ g_deg hx)) ≫ io l := by
    rw [← z1, ← hSM, ← Category.assoc, ← Spec.map_comp]
    rfl
  rw [chartPointAlgHom_apply, evalAt_fac _ z2 h]
  have hu : IsUnit (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (M + 1)) ℂ) g_deg hx (ProjSpace.ratio ℂ M l l')) := by
    let := (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (M + 1)) ℂ) g_deg hx).toAlgebra
    have := HomogeneousLocalization.Away.isLocalization_mul f_deg g_deg hx one_ne_zero
    have h3 := IsLocalization.Away.algebraMap_isUnit (S := HomogeneousLocalization.Away (homogeneousSubmodule (Fin (M + 1)) ℂ) (X l * X l' : MvPolynomial (Fin (M + 1)) ℂ)) (HomogeneousLocalization.Away.isLocalizationElem f_deg g_deg)
    have e5 : ProjSpace.ratio ℂ M l l' = HomogeneousLocalization.Away.isLocalizationElem f_deg g_deg := by
      simp only [ProjSpace.ratio, HomogeneousLocalization.Away.isLocalizationElem, pow_one]
    rw [e5]
    exact h3
  exact (hu.map ρx.hom).ne_zero

theorem exists_projectiveCoordinateChart (z : Sp ℂ ⟶ PP ℂ M) : ∃ l, ⊤ ≤ z ⁻¹ᵁ ProjectiveCoordinateChart l := by
  have h := Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin (M + 1)) ℂ)
    (fun j : Fin (M + 1) => (X j : MvPolynomial (Fin (M + 1)) ℂ)) (ProjSpace.irrelevant_le_span_X ℂ M)
  have h2 : z (IsLocalRing.closedPoint ℂ) ∈ (⨆ j, ProjectiveCoordinateChart j : (PP ℂ M).Opens) := by
    rw [h]; trivial
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 h2
  refine ⟨l, fun p _ => ?_⟩
  have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [this]; exact hl
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
