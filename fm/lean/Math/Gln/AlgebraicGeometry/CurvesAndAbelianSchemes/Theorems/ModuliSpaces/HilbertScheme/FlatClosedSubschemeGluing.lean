import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

noncomputable section

namespace IdealSheafGluing

section Maps

variable {X : Scheme.{u}}

theorem pmap_congr {U V : X.Opens} (i j : op U ⟶ op V) (s : Γ(X, U)) :
    X.presheaf.map i s = X.presheaf.map j s := by
  rw [Subsingleton.elim i j]

theorem pmap_pmap {U V W : X.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W) (s : Γ(X, U)) :
    X.presheaf.map j (X.presheaf.map i s) = X.presheaf.map (i ≫ j) s := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem pmap_self {U : X.Opens} (i : op U ⟶ op U) (s : Γ(X, U)) : X.presheaf.map i s = s := by
  rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]
  rfl

theorem ideal_cast (K : X.IdealSheafData) {U₁ U₂ : X.affineOpens} (e : U₁ = U₂)
    (i : op U₂.1 ⟶ op U₁.1) (x : Γ(X, U₂.1)) :
    X.presheaf.map i x ∈ K.ideal U₁ ↔ x ∈ K.ideal U₂ := by
  subst e
  rw [pmap_self]

theorem ideal_res (K : X.IdealSheafData) {U₁ U₂ : X.affineOpens} (h : U₁ ≤ U₂)
    (i : op U₂.1 ⟶ op U₁.1) {x : Γ(X, U₂.1)} (hx : x ∈ K.ideal U₂) :
    X.presheaf.map i x ∈ K.ideal U₁ := by
  have := K.ideal_le_comap_ideal h hx
  rw [Ideal.mem_comap] at this
  rw [pmap_congr i (homOfLE h).op]
  exact this

end Maps

section Locality

variable {X : Scheme.{u}}

theorem mem_ideal_of_forall_basicOpen (K : X.IdealSheafData) (V : X.affineOpens)
    {σ : Type*} (f : σ → Γ(X, V.1)) (hf : Ideal.span (Set.range f) = ⊤) (x : Γ(X, V.1))
    (hx : ∀ i, X.presheaf.map (homOfLE (X.basicOpen_le (f i))).op x ∈ K.ideal (X.affineBasicOpen (f i))) :
    x ∈ K.ideal V := by
  have inst := V.2.isLocalization_basicOpen
  refine Submodule.mem_of_isLocalized_span (Set.range f) hf (fun r => Γ(X, X.basicOpen r.1))
    (fun r => Algebra.linearMap Γ(X, V.1) Γ(X, X.basicOpen r.1)) ?_
  rintro ⟨_, i, rfl⟩
  simp +instances only [← Submodule.restrictScalars_localized' Γ(X, X.basicOpen (f i)),
    Ideal.localized'_eq_map, RingHom.algebraMap_toAlgebra, Submodule.restrictScalars_mem]
  erw [K.map_ideal (U := X.affineBasicOpen (f i)) (V := V) (X.basicOpen_le (f i))]
  exact hx i

theorem forall_basicOpen_of_mem_ideal (K : X.IdealSheafData) (V : X.affineOpens)
    (f : Γ(X, V.1)) {x : Γ(X, V.1)} (hx : x ∈ K.ideal V) :
    X.presheaf.map (homOfLE (X.basicOpen_le f)).op x ∈ K.ideal (X.affineBasicOpen f) :=
  ideal_res K (X.basicOpen_le f) _ hx

end Locality

section T

variable {Y : Scheme.{u}} {V : Y.Opens} (K : (V : Scheme.{u}).IdealSheafData)

def pre (W : Y.affineOpens) (h : W.1 ≤ V) : (V : Scheme.{u}).affineOpens :=
  ⟨V.ι ⁻¹ᵁ W.1, W.2.preimage_of_isOpenImmersion V.ι (by rw [Scheme.Opens.opensRange_ι]; exact h)⟩

def T (W : Y.affineOpens) (h : W.1 ≤ V) : Ideal Γ(Y, W.1) :=
  (K.ideal (pre W h)).comap (V.ι.app W.1).hom

theorem mem_T {W : Y.affineOpens} {h : W.1 ≤ V} {x : Γ(Y, W.1)} :
    x ∈ T K W h ↔ V.ι.app W.1 x ∈ K.ideal (pre W h) := Ideal.mem_comap

private theorem _root_.IdealSheafGluing.isIso_app (W : Y.affineOpens) (h : W.1 ≤ V) : IsIso (V.ι.app W.1) :=
  V.ι.isIso_app W.1 (by rw [Scheme.Opens.opensRange_ι]; exact h)

p2m_export "IdealSheafGluing" "isIso_app"

theorem app_pmap {W W' : Y.Opens} (i : op W ⟶ op W') (x : Γ(Y, W)) :
    V.ι.app W' (Y.presheaf.map i x) =
      (V : Scheme.{u}).presheaf.map (homOfLE (Scheme.Hom.preimage_mono V.ι (leOfHom i.unop))).op (V.ι.app W x) := by
  have h := ConcreteCategory.congr_hom (Scheme.Hom.naturality V.ι i) x
  change V.ι.app W' (Y.presheaf.map i x) = (V : Scheme.{u}).presheaf.map _ (V.ι.app W x) at h
  rw [h]
  exact pmap_congr _ _ _

theorem mem_T_cast {W₁ W₂ : Y.affineOpens} (e : W₁ = W₂) (h₁ : W₁.1 ≤ V) (h₂ : W₂.1 ≤ V)
    (i : op W₂.1 ⟶ op W₁.1) (x : Γ(Y, W₂.1)) :
    Y.presheaf.map i x ∈ T K W₁ h₁ ↔ x ∈ T K W₂ h₂ := by
  subst e
  rw [pmap_self]

theorem T_res {W₁ W₂ : Y.affineOpens} (hle : W₁ ≤ W₂) (h₁ : W₁.1 ≤ V) (h₂ : W₂.1 ≤ V)
    (i : op W₂.1 ⟶ op W₁.1) {x : Γ(Y, W₂.1)} (hx : x ∈ T K W₂ h₂) :
    Y.presheaf.map i x ∈ T K W₁ h₁ := by
  rw [mem_T] at hx ⊢
  rw [app_pmap]
  exact ideal_res K (show pre W₁ h₁ ≤ pre W₂ h₂ from Scheme.Hom.preimage_mono V.ι hle) _ hx

theorem T_basicOpen (W : Y.affineOpens) (h : W.1 ≤ V) (f : Γ(Y, W.1)) :
    T K (Y.affineBasicOpen f) ((Y.basicOpen_le f).trans h) =
      (T K W h).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by

  set φ := V.ι.app W.1 with hφ
  set ψ := V.ι.app (Y.basicOpen f) with hψ
  set r := Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op with hr
  have hle : pre (Y.affineBasicOpen f) ((Y.basicOpen_le f).trans h) ≤ pre W h :=
    Scheme.Hom.preimage_mono V.ι (Y.basicOpen_le f)
  set r' := (V : Scheme.{u}).presheaf.map (homOfLE hle).op with hr'
  haveI : IsIso φ := isIso_app W h
  haveI : IsIso ψ := isIso_app (Y.affineBasicOpen f) ((Y.basicOpen_le f).trans h)

  have sq : ∀ x, ψ (r x) = r' (φ x) := fun x => app_pmap _ x

  have hK : K.ideal (pre (Y.affineBasicOpen f) ((Y.basicOpen_le f).trans h)) = (K.ideal (pre W h)).map r'.hom :=
    (K.map_ideal hle).symm
  apply le_antisymm
  ·
    intro y hy
    rw [mem_T, hK] at hy
    have hyy : inv ψ (ψ y) = y := by
      have := ConcreteCategory.congr_hom (IsIso.hom_inv_id ψ) y
      exact this
    rw [← hyy]
    have hsub : (K.ideal (pre W h)).map r'.hom ≤ (((T K W h).map r.hom).comap (inv ψ).hom) := by
      refine Ideal.map_le_iff_le_comap.mpr fun z hz => ?_
      have hzz : φ (inv φ z) = z := ConcreteCategory.congr_hom (IsIso.inv_hom_id φ) z
      have h1 : r' z = ψ (r (inv φ z)) := by
        rw [sq, hzz]
      have h2 : inv ψ (ψ (r (inv φ z))) = r (inv φ z) := ConcreteCategory.congr_hom (IsIso.hom_inv_id ψ) _
      refine Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ?_)
      change inv ψ (r' z) ∈ (T K W h).map r.hom
      rw [h1, h2]
      exact Ideal.mem_map_of_mem _ ((mem_T K).mpr (by change φ (inv φ z) ∈ _; rw [hzz]; exact hz))
    exact hsub hy
  · refine Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr ((mem_T K).mpr ?_)
    rw [hK]
    change ψ (r x) ∈ _
    rw [sq]
    exact Ideal.mem_map_of_mem _ ((mem_T K).mp hx)

end T

section T2

variable {Y : Scheme.{u}} {V : Y.Opens} (K : (V : Scheme.{u}).IdealSheafData)

theorem resV_eq {A B : (V : Scheme.{u}).Opens} (hAB : A ≤ B) (i : op (V.ι ''ᵁ B) ⟶ op (V.ι ''ᵁ A))
    (x : Γ(Y, V.ι ''ᵁ B)) :
    Y.presheaf.map i x = (V : Scheme.{u}).presheaf.map (homOfLE hAB).op x := by
  rw [Scheme.Opens.toScheme_presheaf_map]
  exact pmap_congr _ _ _

theorem app_eq (W : Y.Opens) (x : Γ(Y, W)) (i : op W ⟶ op (V.ι ''ᵁ V.ι ⁻¹ᵁ W)) :
    V.ι.app W x = Y.presheaf.map i x := by
  rw [Scheme.Opens.ι_app]
  exact pmap_congr _ _ _

def toTop (W : Y.affineOpens) (x : Γ(Y, W.1)) : Γ(Y, W.1.ι ''ᵁ ⊤) :=
  Y.presheaf.map (homOfLE (W.1.ι_image_le ⊤)).op x

theorem isAffineOpen_top' (W : Y.affineOpens) : IsAffineOpen (⊤ : (W.1 : Scheme.{u}).Opens) :=
  @isAffineOpen_top (W.1 : Scheme.{u}) W.2

theorem mem_T_iff_comap_homOfLE (W : Y.affineOpens) (h : W.1 ≤ V) (x : Γ(Y, W.1)) :
    x ∈ T K W h ↔ toTop W x ∈ (K.comap (Y.homOfLE h)).ideal ⟨⊤, isAffineOpen_top' W⟩ := by

  have hA : V.ι ''ᵁ (Y.homOfLE h) ''ᵁ ⊤ = W.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.opensRange_homOfLE,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
    exact h
  have hB : W.1.ι ''ᵁ (Y.homOfLE h) ⁻¹ᵁ (Y.homOfLE h) ''ᵁ ⊤ = W.1 := by
    rw [Scheme.Hom.preimage_image_eq, Scheme.Opens.ι_image_top]
  have hpre : pre W h = ⟨(Y.homOfLE h) ''ᵁ ⊤, (isAffineOpen_top' W).image_of_isOpenImmersion _⟩ := by
    apply Subtype.ext
    change V.ι ⁻¹ᵁ W.1 = (Y.homOfLE h) ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.opensRange_homOfLE]
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, mem_T]

  have key : ((Y.homOfLE h).appIso ⊤).inv (toTop W x) = Y.presheaf.map (homOfLE hA.le).op x := by
    have h1 := ConcreteCategory.congr_hom (Scheme.Hom.appIso_inv_app (Y.homOfLE h) ⊤) (toTop W x)
    change (Y.homOfLE h).app ((Y.homOfLE h) ''ᵁ ⊤) (((Y.homOfLE h).appIso ⊤).inv (toTop W x)) =
      (W.1 : Scheme.{u}).presheaf.map _ (toTop W x) at h1
    rw [Scheme.homOfLE_app, Scheme.Opens.toScheme_presheaf_map] at h1

    have h2 := congrArg (Y.presheaf.map (homOfLE (hA.trans hB.symm).le).op) h1
    erw [pmap_pmap, pmap_self, pmap_pmap] at h2
    erw [h2, toTop, pmap_pmap]
    exact pmap_congr _ _ _
  have step : toTop W x ∈ Ideal.comap ((Y.homOfLE h).appIso ⊤).inv.hom
      (K.ideal ⟨(Y.homOfLE h) ''ᵁ ⊤, (isAffineOpen_top' W).image_of_isOpenImmersion _⟩) ↔
      Y.presheaf.map (homOfLE hA.le).op x ∈
        K.ideal ⟨(Y.homOfLE h) ''ᵁ ⊤, (isAffineOpen_top' W).image_of_isOpenImmersion _⟩ := by
    refine Ideal.mem_comap.trans ?_
    exact Iff.of_eq (congrArg (fun t => t ∈ K.ideal ⟨(Y.homOfLE h) ''ᵁ ⊤,
      (isAffineOpen_top' W).image_of_isOpenImmersion _⟩) key)
  have hpre1 : (pre W h).1 = (Y.homOfLE h) ''ᵁ ⊤ := congrArg Subtype.val hpre
  have hle1 : V.ι ''ᵁ (pre W h).1 ≤ V.ι ''ᵁ (Y.homOfLE h) ''ᵁ ⊤ := (congrArg (fun O => V.ι ''ᵁ O) hpre1).le
  have helt : V.ι.app W.1 x =
      (V : Scheme.{u}).presheaf.map (homOfLE hpre1.le).op (Y.presheaf.map (homOfLE hA.le).op x) := by
    rw [← resV_eq hpre1.le (homOfLE hle1).op, pmap_pmap]
    exact app_eq _ x _
  rw [step, helt]
  exact ideal_cast K hpre _ _

theorem T_congr {V' : Y.Opens} (K' : (V' : Scheme.{u}).IdealSheafData) (W : Y.affineOpens)
    (h : W.1 ≤ V) (h' : W.1 ≤ V')
    (e : K.comap (Y.homOfLE h) = K'.comap (Y.homOfLE h')) : T K W h = T K' W h' := by
  ext x
  rw [mem_T_iff_comap_homOfLE, mem_T_iff_comap_homOfLE, e]

theorem mem_T_image (W₁ : (V : Scheme.{u}).affineOpens) (x : Γ(Y, V.ι ''ᵁ W₁.1)) :
    x ∈ T K ⟨V.ι ''ᵁ W₁.1, W₁.2.image_of_isOpenImmersion V.ι⟩ (V.ι_image_le W₁.1) ↔
      x ∈ K.ideal W₁ := by
  have hpre : pre ⟨V.ι ''ᵁ W₁.1, W₁.2.image_of_isOpenImmersion V.ι⟩ (V.ι_image_le W₁.1) = W₁ :=
    Subtype.ext (V.ι.preimage_image_eq W₁.1)
  rw [mem_T, app_eq _ x (homOfLE (by rw [V.ι.preimage_image_eq])).op]
  erw [resV_eq (show (pre ⟨V.ι ''ᵁ W₁.1, W₁.2.image_of_isOpenImmersion V.ι⟩ (V.ι_image_le W₁.1)).1 ≤ W₁.1
      from hpre.le)]
  exact ideal_cast K hpre _ x

end T2

section Glue

variable {Y : Scheme.{u}} {ι : Type u} (𝒰 : ι → Y.Opens)
  (I : ∀ j, (𝒰 j : Scheme.{u}).IdealSheafData)

theorem basicOpen_pmap_le {U U' : Y.Opens} (i : op U ⟶ op U') (g : Γ(Y, U)) :
    Y.basicOpen (Y.presheaf.map i g) ≤ Y.basicOpen g := by
  rw [Scheme.basicOpen_res]
  exact inf_le_right

theorem pmap_pmap_congr {U V V' W : Y.Opens} (i : op U ⟶ op V) (j : op V ⟶ op W)
    (i' : op U ⟶ op V') (j' : op V' ⟶ op W) (s : Γ(Y, U)) :
    Y.presheaf.map j (Y.presheaf.map i s) = Y.presheaf.map j' (Y.presheaf.map i' s) := by
  rw [pmap_pmap, pmap_pmap]
  exact pmap_congr _ _ _

theorem T_compat
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k)))
    (W : Y.affineOpens) {j k : ι} (hj : W.1 ≤ 𝒰 j) (hk : W.1 ≤ 𝒰 k) :
    T (I j) W hj = T (I k) W hk := by
  apply T_congr
  have e1 : Y.homOfLE hj = Y.homOfLE (le_inf hj hk) ≫ Y.homOfLE inf_le_left :=
    (Y.homOfLE_homOfLE _ _).symm
  have e2 : Y.homOfLE hk = Y.homOfLE (le_inf hj hk) ≫ Y.homOfLE inf_le_right :=
    (Y.homOfLE_homOfLE _ _).symm
  rw [e1, e2, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hI]

def glueIdeal (U : Y.affineOpens) : Ideal Γ(Y, U.1) :=
  ⨅ (W : Y.affineOpens), ⨅ (j : ι), ⨅ (hWU : W ≤ U), ⨅ (hWj : W.1 ≤ 𝒰 j),
    (T (I j) W hWj).comap (Y.presheaf.map (homOfLE hWU).op).hom

theorem mem_glueIdeal {U : Y.affineOpens} {x : Γ(Y, U.1)} :
    x ∈ glueIdeal 𝒰 I U ↔ ∀ (W : Y.affineOpens) (j : ι) (hWU : W ≤ U) (hWj : W.1 ≤ 𝒰 j),
      Y.presheaf.map (homOfLE hWU).op x ∈ T (I j) W hWj := by
  refine Iff.trans (Submodule.mem_iInf _) (forall_congr' fun W => ?_)
  refine Iff.trans (Submodule.mem_iInf _) (forall_congr' fun j => ?_)
  refine Iff.trans (Submodule.mem_iInf _) (forall_congr' fun hWU => ?_)
  refine Iff.trans (Submodule.mem_iInf _) (forall_congr' fun hWj => ?_)
  exact Ideal.mem_comap

theorem exists_pow_mul_mem_T {V : Y.Opens} (K : (V : Scheme.{u}).IdealSheafData)
    (W : Y.affineOpens) (h : W.1 ≤ V) (r x : Γ(Y, W.1))
    (hx : Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op x ∈
      T K (Y.affineBasicOpen r) ((Y.basicOpen_le r).trans h)) :
    ∃ n : ℕ, r ^ n * x ∈ T K W h := by
  have inst := W.2.isLocalization_basicOpen r
  rw [T_basicOpen K W h r] at hx
  obtain ⟨m, hm, hmx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r)
      (S := Γ(Y, Y.basicOpen r)) (T K W h) x).mp hx
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp hm
  exact ⟨n, hn ▸ hmx⟩

theorem exists_finset_subordinate (h𝒰 : ⨆ j, 𝒰 j = ⊤) (U : Y.affineOpens) :
    ∃ s : Finset Γ(Y, U.1), Ideal.span (s : Set Γ(Y, U.1)) = ⊤ ∧
      ∀ f ∈ s, ∃ j, Y.basicOpen f ≤ 𝒰 j := by
  classical
  have hspan : Ideal.span {f : Γ(Y, U.1) | ∃ j, Y.basicOpen f ≤ 𝒰 j} = ⊤ := by
    rw [← U.2.self_le_iSup_basicOpen_iff]
    intro x hx
    have hx' : x ∈ ⨆ j, 𝒰 j := by rw [h𝒰]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx'
    obtain ⟨f, hf, hxf⟩ := U.2.exists_basicOpen_le (V := 𝒰 j) ⟨x, hj⟩ hx
    exact Opens.mem_iSup.mpr ⟨⟨f, j, hf⟩, hxf⟩
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  exact ⟨s, hs', fun f hf => hs hf⟩

theorem map_glueIdeal_le (U : Y.affineOpens) (g : Γ(Y, U.1)) :
    (glueIdeal 𝒰 I U).map (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom ≤
      glueIdeal 𝒰 I (Y.affineBasicOpen g) := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr ?_
  refine (mem_glueIdeal 𝒰 I).mpr fun W j hWU hWj => ?_
  have h := (mem_glueIdeal 𝒰 I).mp hx W j (le_trans hWU (Y.affineBasicOpen_le g)) hWj
  have e : Y.presheaf.map (homOfLE hWU).op (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op x) =
      Y.presheaf.map (homOfLE (le_trans hWU (Y.affineBasicOpen_le g))).op x :=
    (pmap_pmap _ _ _).trans (pmap_congr _ _ _)
  rw [← e] at h
  exact h

theorem exists_pow_mul_res_mem_T {U : Y.affineOpens} (g : Γ(Y, U.1))
    {y : Γ(Y, Y.basicOpen g)} (hy : y ∈ glueIdeal 𝒰 I (Y.affineBasicOpen g))
    {a₀ : Γ(Y, U.1)} {n : ℕ}
    (hy0 : y * Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op (g ^ n) =
      Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a₀)
    (f : Γ(Y, U.1)) {j : ι} (hf : Y.basicOpen f ≤ 𝒰 j) :
    ∃ e : ℕ, Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op (g ^ e * a₀) ∈
      T (I j) (Y.affineBasicOpen f) hf := by

  let rg : Γ(Y, (Y.affineBasicOpen f).1) := Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op g
  have hW₀U : Y.affineBasicOpen rg ≤ Y.affineBasicOpen g := basicOpen_pmap_le _ g
  have hW₀j : (Y.affineBasicOpen rg).1 ≤ 𝒰 j := (Y.basicOpen_le rg).trans hf
  have h1 := (mem_glueIdeal 𝒰 I).mp hy (Y.affineBasicOpen rg) j hW₀U hW₀j
  have h2 : Y.presheaf.map (homOfLE hW₀U).op (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a₀) ∈
      T (I j) (Y.affineBasicOpen rg) hW₀j := by
    rw [← hy0, map_mul]
    exact Ideal.mul_mem_right _ _ h1
  have h3 : Y.presheaf.map (homOfLE (Y.basicOpen_le rg)).op
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op a₀) ∈
      T (I j) (Y.affineBasicOpen rg) ((Y.basicOpen_le rg).trans hf) := by
    have e : Y.presheaf.map (homOfLE (Y.basicOpen_le rg)).op
        (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op a₀) =
        Y.presheaf.map (homOfLE hW₀U).op (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a₀) :=
      pmap_pmap_congr _ _ _ _ _
    rw [← e] at h2
    exact h2
  obtain ⟨e, he⟩ := exists_pow_mul_mem_T (I j) (Y.affineBasicOpen f) hf rg _ h3
  refine ⟨e, ?_⟩
  rw [map_mul, map_pow]
  exact he

theorem glueIdeal_basicOpen_le (h𝒰 : ⨆ j, 𝒰 j = ⊤)
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k)))
    (U : Y.affineOpens) (g : Γ(Y, U.1)) (y : Γ(Y, Y.basicOpen g))
    (hy : y ∈ glueIdeal 𝒰 I (Y.affineBasicOpen g)) :
    y ∈ (glueIdeal 𝒰 I U).map (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen g)) := by
  classical
  have inst := U.2.isLocalization_basicOpen g

  obtain ⟨⟨a₀, m⟩, hy0⟩ := IsLocalization.surj (Submonoid.powers g) (S := Γ(Y, Y.basicOpen g)) y
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.2
  dsimp only at hy0
  rw [← hn] at hy0
  have hy0' : y * Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op (g ^ n) =
      Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a₀ := hy0

  obtain ⟨s, hspan, hsub⟩ := exists_finset_subordinate 𝒰 h𝒰 U
  choose jOf hjOf using hsub
  have key : ∀ f (hf : f ∈ s), ∃ e : ℕ,
      Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op (g ^ e * a₀) ∈
        T (I (jOf f hf)) (Y.affineBasicOpen f) (hjOf f hf) :=
    fun f hf => exists_pow_mul_res_mem_T 𝒰 I g hy hy0' f (hjOf f hf)
  choose e he using key
  let M : ℕ := s.attach.sup fun f => e f.1 f.2
  have hMe : ∀ f (hf : f ∈ s), e f hf ≤ M := fun f hf =>
    Finset.le_sup (f := fun f : {x // x ∈ s} => e f.1 f.2) (Finset.mem_attach s ⟨f, hf⟩)

  have ha : g ^ M * a₀ ∈ glueIdeal 𝒰 I U := by
    refine (mem_glueIdeal 𝒰 I).mpr fun W j hWU hWj => ?_
    have hWU' : W.1 ≤ U.1 := hWU
    have hspanW : Ideal.span ((Y.presheaf.map (homOfLE hWU').op).hom '' (s : Set Γ(Y, U.1))) = ⊤ := by
      rw [← Ideal.map_span, hspan, Ideal.map_top]
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hspanW
    rintro ⟨_, f, hf, rfl⟩
    have hf' : f ∈ s := hf

    have haf : Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op (g ^ M * a₀) ∈
        T (I (jOf f hf')) (Y.affineBasicOpen f) (hjOf f hf') := by
      have : g ^ M * a₀ = g ^ (M - e f hf') * (g ^ (e f hf') * a₀) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hMe f hf')]
      rw [this, map_mul]
      exact Ideal.mul_mem_left _ _ (he f hf')

    let rf : Γ(Y, W.1) := Y.presheaf.map (homOfLE hWU').op f
    have hW'f : Y.affineBasicOpen rf ≤ Y.affineBasicOpen f := basicOpen_pmap_le _ f
    have hW'j : (Y.affineBasicOpen rf).1 ≤ 𝒰 j := (Y.basicOpen_le rf).trans hWj
    have hW'jf : (Y.affineBasicOpen rf).1 ≤ 𝒰 (jOf f hf') :=
      le_trans (show (Y.affineBasicOpen rf).1 ≤ (Y.affineBasicOpen f).1 from hW'f) (hjOf f hf')
    have h1 : Y.presheaf.map (homOfLE hW'f).op
        (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op (g ^ M * a₀)) ∈
        T (I (jOf f hf')) (Y.affineBasicOpen rf) hW'jf :=
      T_res (I (jOf f hf')) hW'f hW'jf (hjOf f hf') _ haf
    rw [T_compat 𝒰 I hI (Y.affineBasicOpen rf) hW'jf hW'j] at h1
    have h2 : Y.presheaf.map (homOfLE (Y.basicOpen_le rf)).op
        (Y.presheaf.map (homOfLE hWU').op (g ^ M * a₀)) ∈
        T (I j) (Y.affineBasicOpen rf) ((Y.basicOpen_le rf).trans hWj) := by
      have e' : Y.presheaf.map (homOfLE (Y.basicOpen_le rf)).op
          (Y.presheaf.map (homOfLE hWU').op (g ^ M * a₀)) =
          Y.presheaf.map (homOfLE hW'f).op
            (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op (g ^ M * a₀)) :=
        pmap_pmap_congr _ _ _ _ _
      rw [← e'] at h1
      exact h1
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_T (I j) W hWj rf _ h2
    exact ⟨k, by rw [smul_eq_mul]; exact hk⟩

  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)]
  refine ⟨⟨⟨g ^ M * a₀, ha⟩, ⟨g ^ (M + n), M + n, rfl⟩⟩, ?_⟩
  dsimp only
  rw [pow_add, map_mul, map_mul, ← hy0]
  ring

def glue (h𝒰 : ⨆ j, 𝒰 j = ⊤)
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k))) : Y.IdealSheafData where
  ideal := glueIdeal 𝒰 I
  map_ideal_basicOpen U g :=
    le_antisymm (map_glueIdeal_le 𝒰 I U g) (fun y hy => glueIdeal_basicOpen_le 𝒰 I h𝒰 hI U g y hy)

theorem comap_glue_ι (h𝒰 : ⨆ j, 𝒰 j = ⊤)
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k))) (j : ι) :
    (glue 𝒰 I h𝒰 hI).comap (𝒰 j).ι = I j := by
  refine Scheme.IdealSheafData.ext (funext fun W₁ => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hx : ∀ x : Γ(𝒰 j, W₁.1), ((𝒰 j).ι.appIso W₁.1).inv.hom x = x := fun x => by
    rw [Scheme.Opens.ι_appIso]
    rfl
  have hVj : (𝒰 j).ι ''ᵁ W₁.1 ≤ 𝒰 j := (𝒰 j).ι_image_le W₁.1
  ext x
  rw [Ideal.mem_comap, hx]
  change x ∈ glueIdeal 𝒰 I ⟨(𝒰 j).ι ''ᵁ W₁.1, W₁.2.image_of_isOpenImmersion (𝒰 j).ι⟩ ↔
    x ∈ (I j).ideal W₁
  constructor
  · intro h
    have h1 := (mem_glueIdeal 𝒰 I).mp h
      ⟨(𝒰 j).ι ''ᵁ W₁.1, W₁.2.image_of_isOpenImmersion (𝒰 j).ι⟩ j le_rfl hVj
    rw [pmap_self] at h1
    exact (mem_T_image (I j) W₁ x).mp h1
  · intro h
    have h0 := (mem_T_image (I j) W₁ x).mpr h
    refine (mem_glueIdeal 𝒰 I).mpr fun W k hWU hWk => ?_
    have hWj : W.1 ≤ 𝒰 j :=
      le_trans (show W.1 ≤ (𝒰 j).ι ''ᵁ W₁.1 from hWU) hVj
    have h1 := T_res (I j) hWU hWj hVj (homOfLE hWU).op h0
    rwa [T_compat 𝒰 I hI W hWj hWk] at h1

end Glue

end IdealSheafGluing
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.IdealSheafGluing"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.IdealSheafGluing"

theorem solution
    {Y : Scheme.{u}} {ι : Type u} (𝒰 : ι → Y.Opens) (h𝒰 : ⨆ j, 𝒰 j = ⊤)
    (I : ∀ j, (𝒰 j : Scheme.{u}).IdealSheafData)
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k))) :
    ∃ I₀ : Y.IdealSheafData, ∀ j, I₀.comap (𝒰 j).ι = I j :=
  ⟨IdealSheafGluing.glue 𝒰 I h𝒰 hI, IdealSheafGluing.comap_glue_ι 𝒰 I h𝒰 hI⟩
end S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_comap_iota_eq_of_iSup_eq_top
    {Y : Scheme.{u}} {ι : Type u} (𝒰 : ι → Y.Opens) (h𝒰 : ⨆ j, 𝒰 j = ⊤)
    (I : ∀ j, (𝒰 j : Scheme.{u}).IdealSheafData)
    (hI : ∀ j k, (I j).comap (Y.homOfLE (inf_le_left : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 j)) =
      (I k).comap (Y.homOfLE (inf_le_right : 𝒰 j ⊓ 𝒰 k ≤ 𝒰 k))) :
    ∃ I₀ : Y.IdealSheafData, ∀ j, I₀.comap (𝒰 j).ι = I j := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_forall_affineOpens_closedSubscheme_ker_comap_eq_of_forall_spec_point

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace AffineClosedSubschemeKernel

section bc

variable {X B T T' : Scheme.{u}} (f : X ⟶ B) (g : T ⟶ B) (g' : T' ⟶ B) (a : T' ⟶ T)

@[scoped simp]
theorem bcMap_fst (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ ≫ pullback.fst f g = pullback.fst f g' := by
  show pullback.lift _ _ _ ≫ _ = _
  rw [pullback.lift_fst, Category.comp_id]

@[scoped simp]
theorem bcMap_snd (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ ≫ pullback.snd f g = pullback.snd f g' ≫ a := by
  show pullback.lift _ _ _ ≫ _ = _
  rw [pullback.lift_snd]

theorem isPullback_bcMap (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    IsPullback (pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂) (pullback.snd f g') (pullback.snd f g) a := by
  have ha : a ≫ g = g' := by rw [← e₂, Category.comp_id]
  refine IsPullback.of_right (h₁₂ := pullback.fst f g) (h₂₂ := g) (v₁₃ := f) ?_ (bcMap_snd f g g' a e₁ e₂) ?_
  · rw [bcMap_fst, ha]
    exact IsPullback.of_hasPullback f g'
  · exact IsPullback.of_hasPullback f g

theorem isOpenImmersion_bcMap [IsOpenImmersion a] (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    IsOpenImmersion (pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂) :=
  MorphismProperty.of_isPullback (isPullback_bcMap f g g' a e₁ e₂).flip inferInstance

theorem range_bcMap (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    Set.range (pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂) = (pullback.snd f g) ⁻¹' Set.range a := by
  have h := isPullback_bcMap f g g' a e₁ e₂
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr, Set.image_univ, Scheme.Pullback.range_fst]
  exact (ConcreteCategory.bijective_of_isIso h.isoPullback.hom.base).2

theorem bcMap_comp {T'' : Scheme.{u}} (g'' : T'' ⟶ B) (a' : T'' ⟶ T') (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f)
    (e₂ : g' ≫ 𝟙 B = a ≫ g) (e₂' : g'' ≫ 𝟙 B = a' ≫ g') (e₂'' : g'' ≫ 𝟙 B = (a' ≫ a) ≫ g) :
    pullback.map f g'' f g' (𝟙 X) a' (𝟙 B) e₁ e₂' ≫ pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ =
      pullback.map f g'' f g (𝟙 X) (a' ≫ a) (𝟙 B) e₁ e₂'' := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, bcMap_fst, bcMap_fst]
  · rw [Category.assoc, bcMap_snd, ← Category.assoc, bcMap_snd, bcMap_snd, Category.assoc]

end bc

section chart

variable {S : Type u} [CommRing S] {X H : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))

noncomputable abbrev mV (V : H.affineOpens) : pullback f (V.2.fromSpec ≫ πH) ⟶ pullback f πH :=
  pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id])

scoped instance isOpenImmersion_mV (V : H.affineOpens) : IsOpenImmersion (mV f πH V) :=
  isOpenImmersion_bcMap _ _ _ _ _ _

theorem range_mV (V : H.affineOpens) :
    Set.range (mV f πH V) = Set.range ((pullback.snd f πH) ⁻¹ᵁ V.1).ι := by
  rw [range_bcMap, IsAffineOpen.range_fromSpec, Scheme.Opens.range_ι]
  rfl

noncomputable def eV (V : H.affineOpens) : pullback f (V.2.fromSpec ≫ πH) ≅ ↑((pullback.snd f πH) ⁻¹ᵁ V.1) :=
  IsOpenImmersion.isoOfRangeEq (mV f πH V) ((pullback.snd f πH) ⁻¹ᵁ V.1).ι (range_mV f πH V)

@[scoped simp]
theorem eV_hom_ι (V : H.affineOpens) : (eV f πH V).hom ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = mV f πH V :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem mV_snd (V : H.affineOpens) : mV f πH V ≫ pullback.snd f πH = pullback.snd _ _ ≫ V.2.fromSpec :=
  bcMap_snd _ _ _ _ _ _

noncomputable abbrev resH {V W : H.Opens} (h : W ≤ V) : Γ(H, V) ⟶ Γ(H, W) := H.presheaf.map (homOfLE h).op

theorem specMap_res_comp_fromSpec (V W : H.affineOpens) (h : W.1 ≤ V.1) :
    Spec.map (resH (H := H) h) ≫ V.2.fromSpec = W.2.fromSpec :=
  IsAffineOpen.map_fromSpec V.2 W.2 (homOfLE h).op

noncomputable abbrev nVW (V W : H.affineOpens) (h : W.1 ≤ V.1) :
    pullback f (W.2.fromSpec ≫ πH) ⟶ pullback f (V.2.fromSpec ≫ πH) :=
  pullback.map f (W.2.fromSpec ≫ πH) f (V.2.fromSpec ≫ πH) (𝟙 X) (Spec.map (CommRingCat.ofHom (resH (H := H) h).hom)) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, CommRingCat.ofHom_hom, ← Category.assoc, specMap_res_comp_fromSpec])

theorem chartTransition_comp_chartMap (V W : H.affineOpens) (h : W.1 ≤ V.1) : nVW f πH V W h ≫ mV f πH V = mV f πH W := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, bcMap_fst, bcMap_fst]
  · rw [Category.assoc, bcMap_snd, ← Category.assoc, bcMap_snd, bcMap_snd, Category.assoc, CommRingCat.ofHom_hom,
      specMap_res_comp_fromSpec]

theorem isPullback_chartTransition (V W : H.affineOpens) (h : W.1 ≤ V.1) :
    IsPullback (nVW f πH V W h) (pullback.snd _ _) (pullback.snd _ _) (Spec.map (CommRingCat.ofHom (resH (H := H) h).hom)) :=
  isPullback_bcMap _ _ _ _ _ _

theorem preimage_mono {V W : H.Opens} (h : W ≤ V) : (pullback.snd f πH) ⁻¹ᵁ W ≤ (pullback.snd f πH) ⁻¹ᵁ V :=
  fun _ hx => h hx

theorem eV_homOfLE (V W : H.affineOpens) (h : W.1 ≤ V.1) :
    (eV f πH W).hom ≫ (pullback f πH).homOfLE (preimage_mono f πH h) = nVW f πH V W h ≫ (eV f πH V).hom := by
  rw [← cancel_mono ((pullback.snd f πH) ⁻¹ᵁ V.1).ι, Category.assoc, Scheme.homOfLE_ι, eV_hom_ι, Category.assoc, eV_hom_ι,
    chartTransition_comp_chartMap]

end chart

section models

variable
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

theorem eV_hom_morphismRestrict (V : H.affineOpens) :
    (eV f πH V).hom ≫ (pullback.snd f πH ∣_ V.1) = pullback.snd f (V.2.fromSpec ≫ πH) ≫ V.2.isoSpec.inv := by
  rw [← cancel_mono V.1.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, eV_hom_ι, mV_snd, Category.assoc,
    IsAffineOpen.isoSpec_inv_ι]

include hnat in

theorem restrict_model (V W : H.affineOpens) (hWV : W.1 ≤ V.1)
    (Z : Scheme.{u}) (ι : Z ⟶ pullback f (V.2.fromSpec ≫ πH)) (hcl : IsClosedImmersion ι)
    (hfl : Flat (ι ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
    (hpt : pt Γ(H, V.1) (V.2.fromSpec ≫ πH) Z ι hcl hfl hfp = ⟨V.2.fromSpec, rfl⟩) :
    ∃ (Z' : Scheme.{u}) (ι' : Z' ⟶ pullback f (W.2.fromSpec ≫ πH)) (hcl' : IsClosedImmersion ι')
      (hfl' : Flat (ι' ≫ pullback.snd f (W.2.fromSpec ≫ πH)))
      (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f (W.2.fromSpec ≫ πH))),
      pt Γ(H, W.1) (W.2.fromSpec ≫ πH) Z' ι' hcl' hfl' hfp' = ⟨W.2.fromSpec, rfl⟩ ∧
      (ι ≫ (eV f πH V).hom).ker.comap ((pullback f πH).homOfLE (preimage_mono f πH hWV)) = (ι' ≫ (eV f πH W).hom).ker := by
  haveI := hcl
  let n := nVW f πH V W hWV
  let Z' := pullback n ι
  let ι' : Z' ⟶ pullback f (W.2.fromSpec ≫ πH) := pullback.fst n ι

  have P : IsPullback (pullback.snd n ι) (ι' ≫ pullback.snd f (W.2.fromSpec ≫ πH)) (ι ≫ pullback.snd f (V.2.fromSpec ≫ πH))
      (Spec.map (CommRingCat.ofHom (resH (H := H) hWV).hom)) :=
    (IsPullback.of_hasPullback n ι).flip.paste_vert (isPullback_chartTransition f πH V W hWV)
  have hcl' : IsClosedImmersion ι' := inferInstance
  have hfl' : Flat (ι' ≫ pullback.snd f (W.2.fromSpec ≫ πH)) := MorphismProperty.of_isPullback P hfl
  have hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f (W.2.fromSpec ≫ πH)) :=
    MorphismProperty.of_isPullback P hfp
  have hs : Spec.map (CommRingCat.ofHom (resH (H := H) hWV).hom) ≫ (V.2.fromSpec ≫ πH) = W.2.fromSpec ≫ πH := by
    rw [CommRingCat.ofHom_hom, ← Category.assoc, specMap_res_comp_fromSpec]
  have hn := hnat Γ(H, V.1) Γ(H, W.1) (resH (H := H) hWV).hom (V.2.fromSpec ≫ πH) (W.2.fromSpec ≫ πH) hs
    Z ι hcl hfl hfp Z' ι' hcl' hfl' hfp' (pullback.snd n ι) P pullback.condition
  refine ⟨Z', ι', hcl', hfl', hfp', ?_, ?_⟩
  · apply Subtype.ext
    rw [hn, hpt]
    show Spec.map (CommRingCat.ofHom (resH (H := H) hWV).hom) ≫ V.2.fromSpec = W.2.fromSpec
    rw [CommRingCat.ofHom_hom, specMap_res_comp_fromSpec]
  ·
    have Q : IsPullback (ι' ≫ (eV f πH W).hom) (pullback.snd n ι) ((pullback f πH).homOfLE (preimage_mono f πH hWV))
        (ι ≫ (eV f πH V).hom) := by
      refine IsPullback.of_iso (IsPullback.of_hasPullback n ι) (Iso.refl _) (eV f πH W) (Iso.refl _) (eV f πH V) ?_ ?_ ?_ ?_
      · simp [ι']
      · simp
      · exact (eV_homOfLE f πH V W hWV).symm
      · simp
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Q.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

end models

theorem idealSheafData_ext_of_opens {Y : Scheme.{u}} (O : Y.Opens) {κ : Type u} (Wf : κ → Y.Opens) (hWO : ∀ k, Wf k ≤ O)
    (hcov : ∀ y : Y, y ∈ O → ∃ k, y ∈ Wf k) (I J : (↑O : Scheme.{u}).IdealSheafData)
    (h : ∀ k, I.comap (Y.homOfLE (hWO k)) = J.comap (Y.homOfLE (hWO k))) : I = J := by
  classical
  let Uof : (Σ k : κ, (↑(Wf k) : Scheme.{u}).affineOpens) → (↑O : Scheme.{u}).affineOpens :=
    fun i => ⟨(Y.homOfLE (hWO i.1)) ''ᵁ i.2.1, i.2.2.image_of_isOpenImmersion _⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top Uof ?_ fun i => ?_
  · rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨k, hyk⟩ := hcov y hy
    obtain ⟨U₀, hU₀aff, hyU₀, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp ((↑(Wf k) : Scheme.{u}).isBasis_affineOpens))
      (show (⟨y, hyk⟩ : ↑(Wf k)) ∈ (⊤ : (↑(Wf k) : Scheme.{u}).Opens) from trivial)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨k, ⟨U₀, hU₀aff⟩⟩, ?_⟩
    exact ⟨⟨y, hyk⟩, hyU₀, show (Y.homOfLE (hWO k)) ⟨y, hyk⟩ = ⟨y, hy⟩ from Y.homOfLE_apply' _ y hyk⟩
  · have hk := congrArg (fun I' : (↑(Wf i.1) : Scheme.{u}).IdealSheafData => I'.ideal i.2) (h i.1)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hk
    exact Ideal.comap_injective_of_surjective _
      ((Y.homOfLE (hWO i.1)).appIso i.2.1).symm.commRingCatIsoToRingEquiv.surjective hk

section compat

variable
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

include hnat hinj in

theorem ker_comap_eq_of_le (Z : H.affineOpens → Scheme.{u}) (ι : ∀ V : H.affineOpens, Z V ⟶ pullback f (V.2.fromSpec ≫ πH))
    (hcl : ∀ V : H.affineOpens, IsClosedImmersion (ι V)) (hfl : ∀ V : H.affineOpens, Flat (ι V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
    (hfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ι V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
    (hpt : ∀ V : H.affineOpens, pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (Z V) (ι V) (hcl V) (hfl V) (hfp V) = ⟨V.2.fromSpec, rfl⟩)
    (V V' W : H.affineOpens) (hWV : W.1 ≤ V.1) (hWV' : W.1 ≤ V'.1) :
    (ι V ≫ (eV f πH V).hom).ker.comap ((pullback f πH).homOfLE (preimage_mono f πH hWV)) =
    (ι V' ≫ (eV f πH V').hom).ker.comap ((pullback f πH).homOfLE (preimage_mono f πH hWV')) := by
  obtain ⟨Z₁, ι₁, hcl₁, hfl₁, hfp₁, hpt₁, hker₁⟩ :=
    restrict_model S f πH pt hnat V W hWV (Z V) (ι V) (hcl V) (hfl V) (hfp V) (hpt V)
  obtain ⟨Z₂, ι₂, hcl₂, hfl₂, hfp₂, hpt₂, hker₂⟩ :=
    restrict_model S f πH pt hnat V' W hWV' (Z V') (ι V') (hcl V') (hfl V') (hfp V') (hpt V')
  rw [hker₁, hker₂]
  obtain ⟨e, he⟩ := hinj Γ(H, W.1) (W.2.fromSpec ≫ πH) Z₁ Z₂ ι₁ ι₂ hcl₁ hcl₂ hfl₁ hfl₂ hfp₁ hfp₂ (hpt₁.trans hpt₂.symm)
  rw [← he, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

include hnat hinj in

theorem ker_comap_inf_eq (Z : H.affineOpens → Scheme.{u}) (ι : ∀ V : H.affineOpens, Z V ⟶ pullback f (V.2.fromSpec ≫ πH))
    (hcl : ∀ V : H.affineOpens, IsClosedImmersion (ι V)) (hfl : ∀ V : H.affineOpens, Flat (ι V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
    (hfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ι V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
    (hpt : ∀ V : H.affineOpens, pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (Z V) (ι V) (hcl V) (hfl V) (hfp V) = ⟨V.2.fromSpec, rfl⟩)
    (V V' : H.affineOpens) :
    (ι V ≫ (eV f πH V).hom).ker.comap ((pullback f πH).homOfLE
        (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
    (ι V' ≫ (eV f πH V').hom).ker.comap ((pullback f πH).homOfLE
        (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)) := by
  refine idealSheafData_ext_of_opens ((pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1)
    (κ := {W : H.affineOpens // W.1 ≤ V.1 ⊓ V'.1}) (fun W => (pullback.snd f πH) ⁻¹ᵁ W.1.1)
    (fun W => le_inf (preimage_mono f πH (W.2.trans inf_le_left)) (preimage_mono f πH (W.2.trans inf_le_right)))
    (fun y hy => ?_) _ _ fun W => ?_
  · obtain ⟨W₀, hW₀aff, hyW₀, hW₀le⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.isBasis_affineOpens) (show pullback.snd f πH y ∈ V.1 ⊓ V'.1 from hy)
    exact ⟨⟨⟨W₀, hW₀aff⟩, hW₀le⟩, hyW₀⟩
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_homOfLE,
      Scheme.homOfLE_homOfLE]
    exact ker_comap_eq_of_le S f πH pt hnat hinj Z ι hcl hfl hfp hpt V V' W.1 (W.2.trans inf_le_left) (W.2.trans inf_le_right)

end compat

end AffineClosedSubschemeKernel
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_forall_affineOpens_closedSubscheme_ker_comap_eq_of_forall_spec_point.AffineClosedSubschemeKernel"

open AffineClosedSubschemeKernel in
theorem solution
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) :
    ∃ (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1)),
      (∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩) ∧
      (∀ V : H.affineOpens, IsClosedImmersion (jV V)) ∧
      (∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id])) ∧
      (∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1)) ∧
      (∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1)) ∧
      (∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1))) := by
  classical

  choose Z ι hcl hfl hfp hpt using fun V : H.affineOpens =>
    hsurj Γ(H, V.1) (V.2.fromSpec ≫ πH) ⟨V.2.fromSpec, rfl⟩
  refine ⟨Z, ι, hcl, hfl, hfp, fun V => ι V ≫ (eV f πH V).hom, hpt, fun V => ?_, fun V => ?_, fun V => ?_, fun V => ?_,
    fun V V' => ker_comap_inf_eq S f πH pt hnat hinj Z ι hcl hfl hfp hpt V V'⟩
  · haveI := hcl V; infer_instance
  · rw [Category.assoc, eV_hom_ι]
  · rw [Category.assoc, eV_hom_morphismRestrict, ← Category.assoc]
    haveI := hfl V; infer_instance
  · rw [Category.assoc, eV_hom_morphismRestrict, ← Category.assoc]
    haveI := hfp V; infer_instance
end S_AlgebraicGeometry_exists_forall_affineOpens_closedSubscheme_ker_comap_eq_of_forall_spec_point
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem AlgebraicGeometry.exists_forall_affineOpens_closedSubscheme_ker_comap_eq_of_forall_spec_point
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) :
    ∃ (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1)),
      (∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩) ∧
      (∀ V : H.affineOpens, IsClosedImmersion (jV V)) ∧
      (∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id])) ∧
      (∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1)) ∧
      (∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1)) ∧
      (∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_forall_affineOpens_closedSubscheme_ker_comap_eq_of_forall_spec_point.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IdealSheafData_flat_and_locallyOfFinitePresentation_subschemeInclusion_comp_of_forall_affineOpens_comap_eq_ker

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

namespace SubschemePropertyAffineLocal

open _root_.AlgebraicGeometry.Scheme in

theorem of_forall_affineOpens {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    {XH H : Scheme.{u}} (I₀ : XH.IdealSheafData) (p : XH ⟶ H)
    (ZV : H.affineOpens → Scheme.{u}) (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑(p ⁻¹ᵁ V.1))
    (hjcl : ∀ V, IsClosedImmersion (jV V))
    (hj : ∀ V, P (jV V ≫ p ∣_ V.1))
    (hI₀ : ∀ V : H.affineOpens, I₀.comap (p ⁻¹ᵁ V.1).ι = (jV V).ker) :
    P (I₀.subschemeι ≫ p) := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := P) (fun V : H.affineOpens => V.1) (iSup_affineOpens_eq_top H)
  intro V

  have hker : ∀ J : (↑(p ⁻¹ᵁ V.1) : Scheme.{u}).IdealSheafData, J = (jV V).ker → P (J.subschemeι ≫ p ∣_ V.1) := by
    rintro J rfl
    haveI := hjcl V
    have e : (jV V).toImage ≫ (jV V).ker.subschemeι = jV V := (jV V).toImage_imageι
    have : P ((jV V).toImage ≫ (jV V).ker.subschemeι ≫ p ∣_ V.1) := by
      rw [← Category.assoc, e]; exact hj V
    exact (P.cancel_left_of_respectsIso _ _).mp this
  have h1 := hker _ (hI₀ V)

  rw [morphismRestrict_comp]
  let e : (↑(I₀.subschemeι ⁻¹ᵁ p ⁻¹ᵁ V.1) : Scheme.{u}) ≅ (I₀.comap (p ⁻¹ᵁ V.1).ι).subscheme :=
    (pullbackRestrictIsoRestrict I₀.subschemeι (p ⁻¹ᵁ V.1)).symm ≪≫ pullbackSymmetry I₀.subschemeι (p ⁻¹ᵁ V.1).ι ≪≫
      (I₀.comapIso (p ⁻¹ᵁ V.1).ι).symm
  have hfac : I₀.subschemeι ∣_ p ⁻¹ᵁ V.1 = e.hom ≫ (I₀.comap (p ⁻¹ᵁ V.1).ι).subschemeι := by
    rw [← cancel_mono (p ⁻¹ᵁ V.1).ι]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, morphismRestrict_ι,
      Scheme.IdealSheafData.comapIso_inv_subschemeι, pullbackSymmetry_hom_comp_fst]
    rw [← pullback.condition, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rw [hfac, Category.assoc]
  exact (P.cancel_left_of_respectsIso e.hom _).mpr h1

end SubschemePropertyAffineLocal

open SubschemePropertyAffineLocal in
theorem solution
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

    (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1))

      (htaut : ∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩)

      (hjcl : ∀ V : H.affineOpens, IsClosedImmersion (jV V))
      (hjV : ∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]))

      (hjfl : ∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1))
      (hjfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1))

      (hcompat : ∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)))
    (I₀ : (pullback f πH).IdealSheafData)
    (hI₀ : ∀ V : H.affineOpens, I₀.comap ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = (jV V).ker) :
    Flat (I₀.subschemeι ≫ pullback.snd f πH) ∧ LocallyOfFinitePresentation (I₀.subschemeι ≫ pullback.snd f πH) := by
  exact ⟨of_forall_affineOpens (P := @Flat) I₀ (pullback.snd f πH) ZV jV hjcl hjfl hI₀,
    of_forall_affineOpens (P := @LocallyOfFinitePresentation) I₀ (pullback.snd f πH) ZV jV hjcl hjfp hI₀⟩
end S_AlgebraicGeometry_IdealSheafData_flat_and_locallyOfFinitePresentation_subschemeInclusion_comp_of_forall_affineOpens_comap_eq_ker
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem AlgebraicGeometry.IdealSheafData.flat_and_locallyOfFinitePresentation_subschemeInclusion_comp_of_forall_affineOpens_comap_eq_ker
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

    (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1))

      (htaut : ∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩)

      (hjcl : ∀ V : H.affineOpens, IsClosedImmersion (jV V))
      (hjV : ∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]))

      (hjfl : ∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1))
      (hjfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1))

      (hcompat : ∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)))
    (I₀ : (pullback f πH).IdealSheafData)
    (hI₀ : ∀ V : H.affineOpens, I₀.comap ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = (jV V).ker) :
    Flat (I₀.subschemeι ≫ pullback.snd f πH) ∧ LocallyOfFinitePresentation (I₀.subschemeι ≫ pullback.snd f πH) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IdealSheafData_flat_and_locallyOfFinitePresentation_subschemeInclusion_comp_of_forall_affineOpens_comap_eq_ker.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_IdealSheafData_comap_pullbackMap_eq_ker_of_forall_affineOpens_comap_eq_ker_of_forall_spec_point

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UScSol

section bc

variable {X B T T' : Scheme.{u}} (f : X ⟶ B) (g : T ⟶ B) (g' : T' ⟶ B) (a : T' ⟶ T)

@[scoped simp]
theorem bcMap_fst (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ ≫ pullback.fst f g = pullback.fst f g' := by
  show pullback.lift _ _ _ ≫ _ = _
  rw [pullback.lift_fst, Category.comp_id]

@[scoped simp]
theorem bcMap_snd (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ ≫ pullback.snd f g = pullback.snd f g' ≫ a := by
  show pullback.lift _ _ _ ≫ _ = _
  rw [pullback.lift_snd]

theorem isPullback_bcMap (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    IsPullback (pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂) (pullback.snd f g') (pullback.snd f g) a := by
  have ha : a ≫ g = g' := by rw [← e₂, Category.comp_id]
  refine IsPullback.of_right (h₁₂ := pullback.fst f g) (h₂₂ := g) (v₁₃ := f) ?_ (bcMap_snd f g g' a e₁ e₂) ?_
  · rw [bcMap_fst, ha]
    exact IsPullback.of_hasPullback f g'
  · exact IsPullback.of_hasPullback f g

theorem isOpenImmersion_bcMap [IsOpenImmersion a] (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    IsOpenImmersion (pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂) :=
  MorphismProperty.of_isPullback (isPullback_bcMap f g g' a e₁ e₂).flip inferInstance

theorem range_bcMap (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g) :
    Set.range (pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂) = (pullback.snd f g) ⁻¹' Set.range a := by
  have h := isPullback_bcMap f g g' a e₁ e₂
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr, Set.image_univ, Scheme.Pullback.range_fst]
  exact (ConcreteCategory.bijective_of_isIso h.isoPullback.hom.base).2

theorem bcMap_comp {T'' : Scheme.{u}} (g'' : T'' ⟶ B) (a' : T'' ⟶ T') (e₁ : f ≫ 𝟙 B = 𝟙 X ≫ f)
    (e₂ : g' ≫ 𝟙 B = a ≫ g) (e₂' : g'' ≫ 𝟙 B = a' ≫ g') (e₂'' : g'' ≫ 𝟙 B = (a' ≫ a) ≫ g) :
    pullback.map f g'' f g' (𝟙 X) a' (𝟙 B) e₁ e₂' ≫ pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ =
      pullback.map f g'' f g (𝟙 X) (a' ≫ a) (𝟙 B) e₁ e₂'' := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, bcMap_fst, bcMap_fst]
  · rw [Category.assoc, bcMap_snd, ← Category.assoc, bcMap_snd, bcMap_snd, Category.assoc]

theorem bcMap_congr {a a' : T' ⟶ T} (h : a = a') (e₁ e₁' : f ≫ 𝟙 B = 𝟙 X ≫ f) (e₂ : g' ≫ 𝟙 B = a ≫ g)
    (e₂' : g' ≫ 𝟙 B = a' ≫ g) :
    pullback.map f g' f g (𝟙 X) a (𝟙 B) e₁ e₂ = pullback.map f g' f g (𝟙 X) a' (𝟙 B) e₁' e₂' := by
  subst h; rfl

end bc

section chart

variable {S : Type u} [CommRing S] {X H : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))

noncomputable abbrev mV (V : H.affineOpens) : pullback f (V.2.fromSpec ≫ πH) ⟶ pullback f πH :=
  pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id])

scoped instance isOpenImmersion_mV (V : H.affineOpens) : IsOpenImmersion (mV f πH V) :=
  isOpenImmersion_bcMap _ _ _ _ _ _

theorem range_mV (V : H.affineOpens) :
    Set.range (mV f πH V) = Set.range ((pullback.snd f πH) ⁻¹ᵁ V.1).ι := by
  rw [range_bcMap, IsAffineOpen.range_fromSpec, Scheme.Opens.range_ι]
  rfl

noncomputable def eV (V : H.affineOpens) : pullback f (V.2.fromSpec ≫ πH) ≅ ↑((pullback.snd f πH) ⁻¹ᵁ V.1) :=
  IsOpenImmersion.isoOfRangeEq (mV f πH V) ((pullback.snd f πH) ⁻¹ᵁ V.1).ι (range_mV f πH V)

@[scoped simp]
theorem eV_hom_ι (V : H.affineOpens) : (eV f πH V).hom ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = mV f πH V :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem mV_snd (V : H.affineOpens) : mV f πH V ≫ pullback.snd f πH = pullback.snd _ _ ≫ V.2.fromSpec :=
  bcMap_snd _ _ _ _ _ _

end chart

theorem ker_comp_iso_comap {Z A B : Scheme.{u}} (i : Z ⟶ A) [IsClosedImmersion i] (e : A ≅ B) :
    (i ≫ e.hom).ker.comap e.hom = i.ker := by
  have sq : IsPullback i (𝟙 Z) e.hom (i ≫ e.hom) := IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have h := Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom (pullback.fst e.hom (i ≫ e.hom))
  rw [sq.isoPullback_hom_fst] at h
  exact h.symm

theorem idealSheafData_ext_of_openImmersions {Y : Scheme.{u}} {κ : Type u} (Yk : κ → Scheme.{u}) (nk : ∀ k, Yk k ⟶ Y)
    [hn : ∀ k, IsOpenImmersion (nk k)] (hcov : ∀ y : Y, ∃ k, y ∈ Set.range (nk k)) (I J : Y.IdealSheafData)
    (h : ∀ k, I.comap (nk k) = J.comap (nk k)) : I = J := by
  classical
  let Uof : (Σ k : κ, (Yk k).affineOpens) → Y.affineOpens :=
    fun i => ⟨(nk i.1) ''ᵁ i.2.1, i.2.2.image_of_isOpenImmersion _⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top Uof ?_ fun i => ?_
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨k, z, rfl⟩ := hcov y
    obtain ⟨U₀, hU₀aff, hzU₀, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp ((Yk k).isBasis_affineOpens))
      (show z ∈ (⊤ : (Yk k).Opens) from trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨k, ⟨U₀, hU₀aff⟩⟩, ⟨z, hzU₀, rfl⟩⟩
  · have hk := congrArg (fun I' : (Yk i.1).IdealSheafData => I'.ideal i.2) (h i.1)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hk
    exact Ideal.comap_injective_of_surjective _ ((nk i.1).appIso i.2.1).symm.commRingCatIsoToRingEquiv.surjective hk

section transport

variable
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

include hnat in
theorem transport_model {S' S'' : Type u} [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
    (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
    (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
    (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hcl : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) :
    ∃ (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hcl'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
      (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s'')),
      (pt S'' s'' Z'' ι'' hcl'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hcl hfl hfp).1 ∧
      ι.ker.comap (pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hs])) = ι''.ker := by
  haveI := hcl
  let n := pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hs])
  let Z'' := pullback n ι
  let ι'' : Z'' ⟶ pullback f s'' := pullback.fst n ι
  have P : IsPullback (pullback.snd n ι) (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) :=
    (IsPullback.of_hasPullback n ι).flip.paste_vert (isPullback_bcMap f s s'' _ _ _)
  have hcl'' : IsClosedImmersion ι'' := inferInstance
  have hfl'' : Flat (ι'' ≫ pullback.snd f s'') := MorphismProperty.of_isPullback P hfl
  have hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s'') := MorphismProperty.of_isPullback P hfp
  refine ⟨Z'', ι'', hcl'', hfl'', hfp'', ?_, ?_⟩
  · exact hnat S' S'' ψ s s'' hs Z ι hcl hfl hfp Z'' ι'' hcl'' hfl'' hfp'' (pullback.snd n ι) P pullback.condition
  · exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion ι n).symm

end transport

end UScSol
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_IdealSheafData_comap_pullbackMap_eq_ker_of_forall_affineOpens_comap_eq_ker_of_forall_spec_point.UScSol"

open UScSol in
theorem solution
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

    (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1))

      (htaut : ∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩)

      (hjcl : ∀ V : H.affineOpens, IsClosedImmersion (jV V))
      (hjV : ∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]))

      (hjfl : ∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1))
      (hjfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1))

      (hcompat : ∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)))
    (I₀ : (pullback f πH).IdealSheafData)
    (hI₀ : ∀ V : H.affineOpens, I₀.comap ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = (jV V).ker) :
    ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
      (Z : Scheme.{u}) (ιZ : Z ⟶ pullback f s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd f s))
      (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd f s)),
      I₀.comap (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2])) = ιZ.ker := by
  classical
  intro S' _ s Z ιZ hι hfl hfp
  haveI := hι

  set x := pt S' s Z ιZ hι hfl hfp with hx

  have hIV : ∀ V : H.affineOpens, I₀.comap (mV f πH V) = (ιV V).ker := by
    intro V
    haveI := hclV V
    have hj : jV V = ιV V ≫ (eV f πH V).hom := by
      rw [← cancel_mono ((pullback.snd f πH ⁻¹ᵁ V.1).ι), Category.assoc, eV_hom_ι]; exact hjV V
    rw [← eV_hom_ι, Scheme.IdealSheafData.comap_comp, hI₀, hj, ker_comp_iso_comap]

  let κ := Σ V : H.affineOpens, {g : S' // (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S')) ⊆ x.1.base ⁻¹' (V.1 : Set H)}
  let Sg : κ → Type u := fun k => Localization.Away k.2.1
  letI : ∀ k, CommRing (Sg k) := fun k => inferInstance
  let ψ : ∀ k : κ, S' →+* Sg k := fun k => algebraMap S' (Localization.Away k.2.1)
  let sg : ∀ k : κ, Spec (CommRingCat.of (Sg k)) ⟶ Spec (CommRingCat.of S) := fun k => Spec.map (CommRingCat.ofHom (ψ k)) ≫ s
  let nk : ∀ k : κ, pullback f (sg k) ⟶ pullback f s := fun k =>
    pullback.map f (sg k) f s (𝟙 X) (Spec.map (CommRingCat.ofHom (ψ k))) (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id])
  haveI : ∀ k, IsOpenImmersion (nk k) := fun k => isOpenImmersion_bcMap _ _ _ _ _ _
  have hrange : ∀ k : κ, Set.range (Spec.map (CommRingCat.ofHom (ψ k))) = (PrimeSpectrum.basicOpen k.2.1 : Set (PrimeSpectrum S')) :=
    fun k => PrimeSpectrum.localization_away_comap_range (Localization.Away k.2.1) k.2.1
  refine idealSheafData_ext_of_openImmersions (fun k => pullback f (sg k)) nk (fun y => ?_) _ _ fun k => ?_
  ·
    obtain ⟨V₀, hV₀aff, hyV₀, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.isBasis_affineOpens)
      (show x.1 (pullback.snd f s y) ∈ (⊤ : H.Opens) from trivial)
    have hopen : IsOpen (x.1.base ⁻¹' (V₀ : Set H)) := V₀.2.preimage x.1.base.hom.continuous
    obtain ⟨_, ⟨g, rfl⟩, hyg, hgV⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show pullback.snd f s y ∈ x.1.base ⁻¹' (V₀ : Set H) from hyV₀) hopen
    refine ⟨⟨⟨V₀, hV₀aff⟩, ⟨g, hgV⟩⟩, ?_⟩
    rw [range_bcMap, Set.mem_preimage, hrange]
    exact hyg
  ·
    obtain ⟨V, g, hg⟩ := k

    obtain ⟨Z₁, ι₁, hcl₁, hfl₁, hfp₁, hpt₁, hker₁⟩ :=
      transport_model S f πH pt hnat (ψ ⟨V, g, hg⟩) s (sg ⟨V, g, hg⟩) rfl Z ιZ hι hfl hfp

    have hsub : Set.range (Spec.map (CommRingCat.ofHom (ψ ⟨V, g, hg⟩)) ≫ x.1) ⊆ Set.range V.2.fromSpec := by
      rw [IsAffineOpen.range_fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hrange]
      exact Set.image_subset_iff.mpr hg
    let l : Spec (CommRingCat.of (Sg ⟨V, g, hg⟩)) ⟶ Spec Γ(H, V.1) := IsOpenImmersion.lift V.2.fromSpec _ hsub
    have hl : l ≫ V.2.fromSpec = Spec.map (CommRingCat.ofHom (ψ ⟨V, g, hg⟩)) ≫ x.1 := IsOpenImmersion.lift_fac _ _ hsub
    let φ : Γ(H, V.1) →+* Sg ⟨V, g, hg⟩ := (Spec.preimage l).hom
    have hφ : Spec.map (CommRingCat.ofHom φ) = l := by rw [CommRingCat.ofHom_hom]; exact Spec.map_preimage l
    have hs' : Spec.map (CommRingCat.ofHom φ) ≫ (V.2.fromSpec ≫ πH) = sg ⟨V, g, hg⟩ := by
      rw [hφ, ← Category.assoc, hl, Category.assoc, x.2]

    obtain ⟨Z₂, ι₂, hcl₂, hfl₂, hfp₂, hpt₂, hker₂⟩ :=
      transport_model S f πH pt hnat φ (V.2.fromSpec ≫ πH) (sg ⟨V, g, hg⟩) hs' (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V)

    have hpteq : pt _ (sg ⟨V, g, hg⟩) Z₁ ι₁ hcl₁ hfl₁ hfp₁ = pt _ (sg ⟨V, g, hg⟩) Z₂ ι₂ hcl₂ hfl₂ hfp₂ := by
      apply Subtype.ext
      rw [hpt₁, hpt₂, htaut V, hφ]
      exact hl.symm
    obtain ⟨e, he⟩ := hinj _ (sg ⟨V, g, hg⟩) Z₁ Z₂ ι₁ ι₂ hcl₁ hcl₂ hfl₁ hfl₂ hfp₁ hfp₂ hpteq
    have hk12 : ι₁.ker = ι₂.ker := by rw [← he, Scheme.Hom.ker_comp_of_isIso]

    have hnm : nk ⟨V, g, hg⟩ ≫ pullback.map f s f πH (𝟙 X) x.1 (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, x.2]) =
        pullback.map f (sg ⟨V, g, hg⟩) f (V.2.fromSpec ≫ πH) (𝟙 X) (Spec.map (CommRingCat.ofHom φ)) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hs']) ≫ mV f πH V := by
      rw [bcMap_comp f πH s x.1 (sg ⟨V, g, hg⟩) (Spec.map (CommRingCat.ofHom (ψ ⟨V, g, hg⟩))) _ _ _
          (by rw [Category.comp_id, Category.assoc, x.2]),
        bcMap_comp f πH (V.2.fromSpec ≫ πH) V.2.fromSpec (sg ⟨V, g, hg⟩) (Spec.map (CommRingCat.ofHom φ)) _ _ _
          (by rw [Category.comp_id, Category.assoc, hs'])]
      exact bcMap_congr f πH (sg ⟨V, g, hg⟩) (by rw [hφ]; exact hl.symm) _ _ _ _
    rw [← Scheme.IdealSheafData.comap_comp, hnm, Scheme.IdealSheafData.comap_comp, hIV, hker₂, ← hk12]
    exact hker₁.symm
end S_AlgebraicGeometry_IdealSheafData_comap_pullbackMap_eq_ker_of_forall_affineOpens_comap_eq_ker_of_forall_spec_point
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem AlgebraicGeometry.IdealSheafData.comap_pullbackMap_eq_ker_of_forall_affineOpens_comap_eq_ker_of_forall_spec_point
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

    (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1))

      (htaut : ∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩)

      (hjcl : ∀ V : H.affineOpens, IsClosedImmersion (jV V))
      (hjV : ∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]))

      (hjfl : ∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1))
      (hjfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1))

      (hcompat : ∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)))
    (I₀ : (pullback f πH).IdealSheafData)
    (hI₀ : ∀ V : H.affineOpens, I₀.comap ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = (jV V).ker) :
    ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
      (Z : Scheme.{u}) (ιZ : Z ⟶ pullback f s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd f s))
      (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd f s)),
      I₀.comap (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2])) = ιZ.ker := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_IdealSheafData_comap_pullbackMap_eq_ker_of_forall_affineOpens_comap_eq_ker_of_forall_spec_point.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_closedSubscheme_pullback_flat_of_idealSheafData_comap_ker_eq

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

namespace UnivSubAsm

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc

theorem isPullback_map {X B W W' : Scheme.{u}} (f : X ⟶ B) (t : W ⟶ B) (d : W' ⟶ W) (t' : W' ⟶ B) (hd : t' = d ≫ t)
    (h : t' ≫ 𝟙 B = d ≫ t) :
    IsPullback (pullback.map f t' f t (𝟙 X) d (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h)
      (pullback.snd f t') (pullback.snd f t) d := by
  refine IsPullback.of_right ?_ (by simp [pullback.map]) (IsPullback.of_hasPullback f t)
  have e : pullback.map f t' f t (𝟙 X) d (𝟙 B) (by rw [Category.comp_id, Category.id_comp]) h ≫ pullback.fst f t =
      pullback.fst f t' := by simp [pullback.map]
  rw [e, ← hd]
  exact IsPullback.of_hasPullback f t'

end UnivSubAsm

open UnivSubAsm

theorem solution
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

    (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1))

      (htaut : ∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩)

      (hjcl : ∀ V : H.affineOpens, IsClosedImmersion (jV V))
      (hjV : ∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]))

      (hjfl : ∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1))
      (hjfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1))

      (hcompat : ∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)))
    (I₀ : (pullback f πH).IdealSheafData)
    (hI₀ : ∀ V : H.affineOpens, I₀.comap ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = (jV V).ker) :
    ∃ (𝒵 : Scheme.{u}) (ι : 𝒵 ⟶ pullback f πH), IsClosedImmersion ι ∧ Flat (ι ≫ pullback.snd f πH) ∧
      LocallyOfFinitePresentation (ι ≫ pullback.snd f πH) ∧
      ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ιZ : Z ⟶ pullback f s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd f s))
        (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd f s)),
        ∃ e : Z ⟶ 𝒵,
          IsPullback e (ιZ ≫ pullback.snd f s) (ι ≫ pullback.snd f πH) (pt S' s Z ιZ hι hfl hfp).1 ∧
          ιZ ≫ pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _)
              (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]) = e ≫ ι := by
  classical
  obtain ⟨hflat, hlfp⟩ := AlgebraicGeometry.IdealSheafData.flat_and_locallyOfFinitePresentation_subschemeInclusion_comp_of_forall_affineOpens_comap_eq_ker S f πH pt hnat hsurj hinj ZV ιV hclV hflV hfpV jV htaut hjcl hjV hjfl hjfp hcompat I₀ hI₀
  refine ⟨I₀.subscheme, I₀.subschemeι, inferInstance, hflat, hlfp, ?_⟩
  intro S' _ s Z ιZ hι hfl hfp
  haveI := hι
  have hK : I₀.comap (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2])) = ιZ.ker := AlgebraicGeometry.IdealSheafData.comap_pullbackMap_eq_ker_of_forall_affineOpens_comap_eq_ker_of_forall_spec_point S f πH pt hnat hsurj hinj ZV ιV hclV hflV hfpV jV htaut hjcl hjV hjfl hjfp hcompat I₀ hI₀ S' s Z ιZ hι hfl hfp
  have hker : (I₀.comap (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]))).subschemeι.ker = ιZ.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hK]
  haveI : IsIso (IsClosedImmersion.lift _ ιZ hker.le) := IsClosedImmersion.isIso_lift _ _ hker
  let i : Z ≅ pullback (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2])) I₀.subschemeι :=
    asIso (IsClosedImmersion.lift _ ιZ hker.le) ≪≫ I₀.comapIso _
  have hi₁ : i.hom ≫ pullback.fst _ _ = ιZ := by
    simp [i, Scheme.IdealSheafData.comapIso_hom_fst]
  have hcomm : ιZ ≫ pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]) = (i.hom ≫ pullback.snd _ _) ≫ I₀.subschemeι := by
    have h0 : (i.hom ≫ pullback.fst _ _) ≫ pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]) = (i.hom ≫ pullback.snd _ _) ≫ I₀.subschemeι := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    rwa [hi₁] at h0
  refine ⟨i.hom ≫ pullback.snd _ _, ?_, hcomm⟩
  have sq : IsPullback ιZ (i.hom ≫ pullback.snd _ _) (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2])) I₀.subschemeι :=
    IsPullback.of_iso_pullback ⟨hcomm⟩ i hi₁ rfl
  have sqB : IsPullback (pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2])) (pullback.snd f s) (pullback.snd f πH) (pt S' s Z ιZ hι hfl hfp).1 :=
    isPullback_map f πH (pt S' s Z ιZ hι hfl hfp).1 s (pt S' s Z ιZ hι hfl hfp).2.symm _
  exact sq.flip.paste_vert sqB
end S_AlgebraicGeometry_exists_closedSubscheme_pullback_flat_of_idealSheafData_comap_ker_eq
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem AlgebraicGeometry.exists_closedSubscheme_pullback_flat_of_idealSheafData_comap_ker_eq
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι)

    (ZV : H.affineOpens → Scheme.{u})
      (ιV : ∀ V : H.affineOpens, ZV V ⟶ pullback f (V.2.fromSpec ≫ πH))
      (hclV : ∀ V : H.affineOpens, IsClosedImmersion (ιV V))
      (hflV : ∀ V : H.affineOpens, Flat (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (hfpV : ∀ V : H.affineOpens, LocallyOfFinitePresentation (ιV V ≫ pullback.snd f (V.2.fromSpec ≫ πH)))
      (jV : ∀ V : H.affineOpens, ZV V ⟶ ↑((pullback.snd f πH) ⁻¹ᵁ V.1))

      (htaut : ∀ V : H.affineOpens,
        pt Γ(H, V.1) (V.2.fromSpec ≫ πH) (ZV V) (ιV V) (hclV V) (hflV V) (hfpV V) = ⟨V.2.fromSpec, rfl⟩)

      (hjcl : ∀ V : H.affineOpens, IsClosedImmersion (jV V))
      (hjV : ∀ V : H.affineOpens,
        jV V ≫ ((pullback.snd f πH) ⁻¹ᵁ V.1).ι =
          ιV V ≫ pullback.map f (V.2.fromSpec ≫ πH) f πH (𝟙 X) V.2.fromSpec (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]))

      (hjfl : ∀ V : H.affineOpens, Flat (jV V ≫ (pullback.snd f πH) ∣_ V.1))
      (hjfp : ∀ V : H.affineOpens, LocallyOfFinitePresentation (jV V ≫ (pullback.snd f πH) ∣_ V.1))

      (hcompat : ∀ V V' : H.affineOpens,
        (jV V).ker.comap ((pullback f πH).homOfLE
            (inf_le_left : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V.1)) =
        (jV V').ker.comap ((pullback f πH).homOfLE
            (inf_le_right : (pullback.snd f πH) ⁻¹ᵁ V.1 ⊓ (pullback.snd f πH) ⁻¹ᵁ V'.1 ≤ (pullback.snd f πH) ⁻¹ᵁ V'.1)))
    (I₀ : (pullback f πH).IdealSheafData)
    (hI₀ : ∀ V : H.affineOpens, I₀.comap ((pullback.snd f πH) ⁻¹ᵁ V.1).ι = (jV V).ker) :
    ∃ (𝒵 : Scheme.{u}) (ι : 𝒵 ⟶ pullback f πH), IsClosedImmersion ι ∧ Flat (ι ≫ pullback.snd f πH) ∧
      LocallyOfFinitePresentation (ι ≫ pullback.snd f πH) ∧
      ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ιZ : Z ⟶ pullback f s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd f s))
        (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd f s)),
        ∃ e : Z ⟶ 𝒵,
          IsPullback e (ιZ ≫ pullback.snd f s) (ι ≫ pullback.snd f πH) (pt S' s Z ιZ hι hfl hfp).1 ∧
          ιZ ≫ pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _)
              (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]) = e ≫ ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_closedSubscheme_pullback_flat_of_idealSheafData_comap_ker_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_closedSubscheme_pullback_flat_forall_isPullback_of_forall_spec_point

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem solution
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) :
    ∃ (𝒵 : Scheme.{u}) (ι : 𝒵 ⟶ pullback f πH), IsClosedImmersion ι ∧ Flat (ι ≫ pullback.snd f πH) ∧
      LocallyOfFinitePresentation (ι ≫ pullback.snd f πH) ∧
      ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ιZ : Z ⟶ pullback f s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd f s))
        (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd f s)),
        ∃ e : Z ⟶ 𝒵,
          IsPullback e (ιZ ≫ pullback.snd f s) (ι ≫ pullback.snd f πH) (pt S' s Z ιZ hι hfl hfp).1 ∧
          ιZ ≫ pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _)
              (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]) = e ≫ ι := by

  obtain ⟨ZV, ιV, hclV, hflV, hfpV, jV, htaut, hjcl, hjV, hjfl, hjfp, hcompat⟩ :=
    AlgebraicGeometry.exists_forall_affineOpens_closedSubscheme_ker_comap_eq_of_forall_spec_point S f πH pt hnat hsurj hinj

  have hcov : ⨆ V : H.affineOpens, (pullback.snd f πH) ⁻¹ᵁ V.1 = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, AlgebraicGeometry.iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  obtain ⟨I₀, hI₀⟩ := AlgebraicGeometry.Scheme.IdealSheafData.exists_forall_comap_iota_eq_of_iSup_eq_top
    (fun V : H.affineOpens => (pullback.snd f πH) ⁻¹ᵁ V.1) hcov (fun V => (jV V).ker) (fun V V' => hcompat V V')

  exact AlgebraicGeometry.exists_closedSubscheme_pullback_flat_of_idealSheafData_comap_ker_eq S f πH pt hnat hsurj hinj ZV ιV hclV hflV hfpV jV htaut hjcl hjV hjfl hjfp hcompat I₀ hI₀
end S_AlgebraicGeometry_exists_closedSubscheme_pullback_flat_forall_isPullback_of_forall_spec_point
end FermatProofs
end
section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u

theorem AlgebraicGeometry.exists_closedSubscheme_pullback_flat_forall_isPullback_of_forall_spec_point
    (S : Type u) [CommRing S] {X H : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (πH : H ⟶ Spec (CommRingCat.of S))
    (pt : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ι : Z ⟶ pullback f s), IsClosedImmersion ι → Flat (ι ≫ pullback.snd f s) →
          LocallyOfFinitePresentation (ι ≫ pullback.snd f s) → SchemeHomOver s πH)

    (hnat : ∀ (S' S'' : Type u) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s))
          (Z'' : Scheme.{u}) (ι'' : Z'' ⟶ pullback f s'') (hι'' : IsClosedImmersion ι'') (hfl'' : Flat (ι'' ≫ pullback.snd f s''))
          (hfp'' : LocallyOfFinitePresentation (ι'' ≫ pullback.snd f s''))
          (e : Z'' ⟶ Z),
          IsPullback e (ι'' ≫ pullback.snd f s'') (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom ψ)) →
          ι'' ≫ pullback.map f s'' f s (𝟙 X) (Spec.map (CommRingCat.ofHom ψ)) (𝟙 _)
              (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, hs]) = e ≫ ι →
          (pt S'' s'' Z'' ι'' hι'' hfl'' hfp'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s Z ι hι hfl hfp).1)

    (hsurj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)),
          pt S' s Z ι hι hfl hfp = x)

    (hinj : ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (Z Z' : Scheme.{u}) (ι : Z ⟶ pullback f s) (ι' : Z' ⟶ pullback f s)
          (hι : IsClosedImmersion ι) (hι' : IsClosedImmersion ι')
          (hfl : Flat (ι ≫ pullback.snd f s)) (hfl' : Flat (ι' ≫ pullback.snd f s))
          (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) (hfp' : LocallyOfFinitePresentation (ι' ≫ pullback.snd f s)),
        pt S' s Z ι hι hfl hfp = pt S' s Z' ι' hι' hfl' hfp' → ∃ e : Z ≅ Z', e.hom ≫ ι' = ι) :
    ∃ (𝒵 : Scheme.{u}) (ι : 𝒵 ⟶ pullback f πH), IsClosedImmersion ι ∧ Flat (ι ≫ pullback.snd f πH) ∧
      LocallyOfFinitePresentation (ι ≫ pullback.snd f πH) ∧
      ∀ (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (Z : Scheme.{u}) (ιZ : Z ⟶ pullback f s) (hι : IsClosedImmersion ιZ) (hfl : Flat (ιZ ≫ pullback.snd f s))
        (hfp : LocallyOfFinitePresentation (ιZ ≫ pullback.snd f s)),
        ∃ e : Z ⟶ 𝒵,
          IsPullback e (ιZ ≫ pullback.snd f s) (ι ≫ pullback.snd f πH) (pt S' s Z ιZ hι hfl hfp).1 ∧
          ιZ ≫ pullback.map f s f πH (𝟙 X) (pt S' s Z ιZ hι hfl hfp).1 (𝟙 _)
              (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, (pt S' s Z ιZ hι hfl hfp).2]) = e ≫ ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_closedSubscheme_pullback_flat_forall_isPullback_of_forall_spec_point.solution
end
