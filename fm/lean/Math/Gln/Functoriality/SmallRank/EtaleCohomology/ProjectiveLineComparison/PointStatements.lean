import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.IntegrallyClosedRoots
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Places
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SpecialFibre
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
def relAlgebraicClosureAdjoin {L : Type} [Field L] [Algebra ℂ L] (x : L) : IntermediateField ℂ L :=
  (algebraicClosure (IntermediateField.adjoin ℂ ({x} : Set L)) L).restrictScalars ℂ
def LocalRingIsValuationRing : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (z : L), Transcendental ℂ z →
  ∀ (φ : AdjoinIntegralClosure₂ ℂ ({z} : Set L) →+* ℂ), (∀ c : ℂ, φ (algebraMap ℂ _ c) = c) → ∀ a : L,
    IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set L)) a → a ≠ 0 →
    (∃ b s : AdjoinIntegralClosure₂ ℂ ({z} : Set L), φ s ≠ 0 ∧ a * s = b) ∨ (∃ b s : AdjoinIntegralClosure₂ ℂ ({z} : Set L), φ s ≠ 0 ∧ a⁻¹ * s = b)
def PtFn : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra ℂ L] (x : L), Transcendental ℂ x →
  FnFld (relAlgebraicClosureAdjoin x) ∧ ∃ y : relAlgebraicClosureAdjoin x, (y : L) = x ∧ Transcendental ℂ y ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({y} : Set (relAlgebraicClosureAdjoin x))) (relAlgebraicClosureAdjoin x)
def PtMk : Prop := ∀ (Y : SmallScheme₂) (f : Y ⟶ Sp ℂ) (O : Y.Opens), IsAffineOpen O → ∀ (φ : Γ(Y, O) →+* ℂ),
  (∀ c, φ (Y.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) = c) →
  ∃ x : Pts f, x.pt ∈ O ∧ ∀ r : Γ(Y, O), x.Val O r (φ r)
def PtExt : Prop := ∀ (Y : SmallScheme₂) (f : Y ⟶ Sp ℂ) (O : Y.Opens), IsAffineOpen O → ∀ x x' : Pts f,
  x.pt ∈ O → x'.pt ∈ O → (∀ (r : Γ(Y, O)) (c : ℂ), x.Val O r c → x'.Val O r c) → x = x'
def ConstantCoordinateOnePoint : Prop := ∀ (P : SmallScheme₂) (p : P ⟶ Sp ℂ) (Y : SmallScheme₂) (L : Type) [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ P),
  IsAbsolutelyIntegrallyClosed η → ∀ (Aₛ : SmallScheme₂) (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)), IsAffineLineOver (j ≫ p) t →
  ∀ (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) (c : ℂ), iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t)) =
    iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) →
  ∃ q : P, ∀ y ∈ ν ⁻¹ᵁ (j ''ᵁ ⊤), ν y = q
def PtFin : Prop := ∀ (Q : P1 (Sp ℂ)) (Y : SmallScheme₂) (L : Type) [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ Q.P)
  [IsIntegralHom ν], IsAbsolutelyIntegrallyClosed η → (Set.range ν).Finite → ∃ g : Y ⟶ Sp ℂ, IsIntegralHom g ∧ g = ν ≫ Q.p
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace PointValues₂
variable {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}

theorem pt_mem (x : Pts f) (U : Y.Opens) : x.pt ∈ U ↔ ⊤ ≤ x.1 ⁻¹ᵁ U := by
  constructor
  · intro hx q _
    rw [Subsingleton.elim q (IsLocalRing.closedPoint ℂ)]; exact hx
  · intro h; exact h (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Sp ℂ).Opens) from trivial)

theorem appLE_eq_of_hom_eq {X Z : SmallScheme₂} {g g' : X ⟶ Z} (hg : g = g') (U : Z.Opens) (V : X.Opens) (e e') :
    g.appLE U V e = g'.appLE U V e' := by subst hg; rfl

theorem val_pt {x : Pts f} {U : Y.Opens} {r : Γ(Y, U)} {c : ℂ} (hv : x.Val U r c) : x.pt ∈ U :=
  (pt_mem x U).2 hv.1

theorem val_res (x : Pts f) {U U' : Y.Opens} (hle : U' ≤ U) (r : Γ(Y, U)) (c : ℂ) (hx : x.pt ∈ U')
    (hv : x.Val U r c) : x.Val U' (Y.presheaf.map (homOfLE hle).op r) c := by
  obtain ⟨h, hc⟩ := hv
  refine ⟨(pt_mem x U').1 hx, ?_⟩
  rw [← hc]
  exact congrArg (fun φ => (Scheme.ΓSpecIso (.of ℂ)).hom (φ r))
    (Scheme.Hom.map_appLE x.1 ((pt_mem x U').1 hx) (homOfLE hle).op)

theorem val_uniq {x : Pts f} {U : Y.Opens} {r : Γ(Y, U)} {c c' : ℂ} (hv : x.Val U r c)
    (hv' : x.Val U r c') : c = c' := by
  obtain ⟨h, rfl⟩ := hv; obtain ⟨h', rfl⟩ := hv'; rfl

theorem val_ex {x : Pts f} {U : Y.Opens} (r : Γ(Y, U)) (hx : x.pt ∈ U) : ∃ c, x.Val U r c :=
  ⟨_, (pt_mem x U).1 hx, rfl⟩

theorem val_add {x : Pts f} {U : Y.Opens} {r r' : Γ(Y, U)} {c c' : ℂ} (hv : x.Val U r c)
    (hv' : x.Val U r' c') : x.Val U (r + r') (c + c') := by
  obtain ⟨h, rfl⟩ := hv; obtain ⟨h', rfl⟩ := hv'
  exact ⟨h, by rw [map_add, map_add]⟩

theorem val_mul {x : Pts f} {U : Y.Opens} {r r' : Γ(Y, U)} {c c' : ℂ} (hv : x.Val U r c)
    (hv' : x.Val U r' c') : x.Val U (r * r') (c * c') := by
  obtain ⟨h, rfl⟩ := hv; obtain ⟨h', rfl⟩ := hv'
  exact ⟨h, by rw [map_mul, map_mul]⟩

theorem val_one {x : Pts f} {U : Y.Opens} (hx : x.pt ∈ U) : x.Val U 1 1 :=
  ⟨(pt_mem x U).1 hx, by rw [map_one, map_one]⟩

variable (η) in
def regularWithValue (x : Pts f) (a : L) (c : ℂ) : Prop :=
  ∃ (U : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ U) (r : Γ(Y, U)), iota η U e r = a ∧ x.Val U r c

theorem regularWithValue_exists_common_open (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a b : L} {c d : ℂ} (ha : regularWithValue η x a c) (hb : regularWithValue η x b d) :
    ∃ (W : Y.Opens) (e : ⊤ ≤ η ⁻¹ᵁ W) (r r' : Γ(Y, W)), iota η W e r = a ∧ x.Val W r c ∧
      iota η W e r' = b ∧ x.Val W r' d := by
  obtain ⟨U, e, r, rfl, hr⟩ := ha
  obtain ⟨U', e', r', rfl, hr'⟩ := hb
  have hx : x.pt ∈ U ⊓ U' := ⟨val_pt hr, val_pt hr'⟩
  have eW : ⊤ ≤ η ⁻¹ᵁ (U ⊓ U') := fun q hq => ⟨e hq, e' hq⟩
  exact ⟨U ⊓ U', eW, _, _, iota_res η inf_le_left e eW r, val_res x inf_le_left r c hx hr,
    iota_res η inf_le_right e' eW r', val_res x inf_le_right r' d hx hr'⟩

theorem regularWithValue_unique (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a : L} {c c' : ℂ} (ha : regularWithValue η x a c) (ha' : regularWithValue η x a c') :
    c = c' := by
  obtain ⟨W, e, r, r', h1, h2, h3, h4⟩ := regularWithValue_exists_common_open h ha ha'
  have : r = r' := h.injective W e (h1.trans h3.symm)
  subst this; exact val_uniq h2 h4

theorem regularWithValue_add (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a b : L} {c d : ℂ} (ha : regularWithValue η x a c) (hb : regularWithValue η x b d) :
    regularWithValue η x (a + b) (c + d) := by
  obtain ⟨W, e, r, r', h1, h2, h3, h4⟩ := regularWithValue_exists_common_open h ha hb
  exact ⟨W, e, r + r', by rw [map_add, h1, h3], val_add h2 h4⟩

theorem regularWithValue_mul (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a b : L} {c d : ℂ} (ha : regularWithValue η x a c) (hb : regularWithValue η x b d) :
    regularWithValue η x (a * b) (c * d) := by
  obtain ⟨W, e, r, r', h1, h2, h3, h4⟩ := regularWithValue_exists_common_open h ha hb
  exact ⟨W, e, r * r', by rw [map_mul, h1, h3], val_mul h2 h4⟩

theorem regularWithValue_one (x : Pts f) : regularWithValue η x 1 1 :=
  ⟨⊤, fun _ _ => trivial, 1, map_one _, val_one (show x.pt ∈ (⊤ : Y.Opens) from trivial)⟩

theorem regularWithValue_const (x : Pts f) (c : ℂ) :
    regularWithValue η x (iota η ⊤ (fun _ _ => trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) c := by
  refine ⟨⊤, fun _ _ => trivial, _, rfl, (pt_mem x ⊤).1 trivial, ?_⟩
  have e1 : f.appTop ≫ x.1.appLE ⊤ ⊤ ((pt_mem x ⊤).1 trivial) = (x.1 ≫ f).appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.comp_appLE _ _ _ _ _).symm
  have e2 : x.1.appLE ⊤ ⊤ ((pt_mem x ⊤).1 trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
      (Scheme.ΓSpecIso (.of ℂ)).inv c := by
    have e3 := congrArg (fun φ => φ ((Scheme.ΓSpecIso (.of ℂ)).inv c))
      (e1.trans (appLE_eq_of_hom_eq x.2 ⊤ ⊤ le_top le_top))
    refine e3.trans ?_
    simp [Scheme.Hom.appLE]
  rw [e2, Iso.inv_hom_id_apply]

theorem regularWithValue_inv (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a : L} {c : ℂ} (ha : regularWithValue η x a c) (hc : c ≠ 0) :
    regularWithValue η x a⁻¹ c⁻¹ := by
  obtain ⟨U, e, r, rfl, hv⟩ := ha
  have hv0 := hv
  obtain ⟨hh, hcv⟩ := hv
  have hu : IsUnit (x.1.appLE U ⊤ hh r) := by
    have h1 : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom (x.1.appLE U ⊤ hh r)) := isUnit_iff_ne_zero.2 (hcv ▸ hc)
    exact (isUnit_map_iff (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv _).1 h1
  have hxD : x.pt ∈ Y.basicOpen r := by
    have h2 := Scheme.basicOpen_appLE x.1 ⊤ U hh r
    rw [Scheme.basicOpen_of_isUnit _ hu] at h2
    have h3 : IsLocalRing.closedPoint ℂ ∈ (⊤ : (Sp ℂ).Opens) := trivial
    rw [h2] at h3; exact h3.2
  have hle : Y.basicOpen r ≤ U := Y.basicOpen_le r
  have eD : ⊤ ≤ η ⁻¹ᵁ (Y.basicOpen r) := h.top_le _ ⟨_, hxD⟩
  have hU : IsUnit (Y.presheaf.map (homOfLE hle).op r) := Y.toRingedSpace.isUnit_res_basicOpen r
  obtain ⟨u, hu'⟩ := hU
  have hvD := val_res x hle r c hxD hv0
  obtain ⟨d, hd⟩ := val_ex (x := x) (↑u⁻¹ : Γ(Y, Y.basicOpen r)) hxD
  have h1 : x.Val (Y.basicOpen r) 1 (c * d) := by
    have := val_mul hvD hd; rwa [← hu', Units.mul_inv] at this
  have hcd : c * d = 1 := val_uniq h1 (val_one hxD)
  refine ⟨Y.basicOpen r, eD, ↑u⁻¹, ?_, ?_⟩
  · have h4 : iota η _ eD (Y.presheaf.map (homOfLE hle).op r) * iota η _ eD ↑u⁻¹ = 1 := by
      rw [← map_mul, ← hu', Units.mul_inv, map_one]
    rw [iota_res η hle e eD] at h4
    exact eq_inv_of_mul_eq_one_right h4
  · rwa [← eq_inv_of_mul_eq_one_right hcd]

end PointValues₂
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace PlaceOfPoint₂
open PointValues₂
variable {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}

open scoped Classical in
variable (η) in
def pv (x : Pts f) (a : L) : OnePoint ℂ :=
  if h : ∃ c, regularWithValue η x a c then ((Classical.choose h : ℂ) : OnePoint ℂ) else OnePoint.infty

theorem pv_eq_of_regularWithValue (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a : L} {c : ℂ} (ha : regularWithValue η x a c) : pv η x a = c := by
  have hx : ∃ c, regularWithValue η x a c := ⟨c, ha⟩
  rw [pv, dif_pos hx, regularWithValue_unique h (Classical.choose_spec hx) ha]

theorem pv_eq_infty_of_not_regularWithValue {x : Pts f} {a : L} (ha : ¬ ∃ c, regularWithValue η x a c) : pv η x a = OnePoint.infty := by
  rw [pv, dif_neg ha]

theorem regV_of_pv_eq_coe (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a : L} {c : ℂ} (ha : pv η x a = c) : regularWithValue η x a c := by
  by_cases hx : ∃ c, regularWithValue η x a c
  · obtain ⟨d, hd⟩ := hx; rw [pv_eq_of_regularWithValue h hd] at ha; rwa [← OnePoint.coe_injective ha]
  · rw [pv_eq_infty_of_not_regularWithValue hx] at ha; exact absurd ha.symm (OnePoint.coe_ne_infty c)

theorem not_exists_regV_of_pv_eq_infty (h : IsAbsolutelyIntegrallyClosed η) {x : Pts f} {a : L} (ha : pv η x a = OnePoint.infty) : ¬ ∃ c, regularWithValue η x a c :=
  fun ⟨c, hc⟩ => OnePoint.coe_ne_infty c ((pv_eq_of_regularWithValue h hc).symm.trans ha)

variable [Algebra ℂ L]
  (hφ : ∀ c : ℂ, algebraMap ℂ L c = iota η ⊤ (fun _ _ => trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
include hφ

theorem isPlace_of_valuationRing (h : IsAbsolutelyIntegrallyClosed η) (K : IntermediateField ℂ L) (x : Pts f)
    (hVR : ∀ a : L, a ∈ K → a ≠ 0 → (¬ ∃ c, regularWithValue η x a c) → ∃ c, regularWithValue η x a⁻¹ c) :
    IsPlace₂ K (fun a : K => pv η x (a : L)) where
  alg c := by
    show pv η x (algebraMap ℂ L c) = c
    rw [hφ]; exact pv_eq_of_regularWithValue h (regularWithValue_const x c)
  add a b c d ha hb := by
    show pv η x ((a : L) + b) = _
    exact pv_eq_of_regularWithValue h (regularWithValue_add h (regV_of_pv_eq_coe h ha) (regV_of_pv_eq_coe h hb))
  mul a b c d ha hb := by
    show pv η x ((a : L) * b) = _
    exact pv_eq_of_regularWithValue h (regularWithValue_mul h (regV_of_pv_eq_coe h ha) (regV_of_pv_eq_coe h hb))
  inv a ha := by
    show pv η x ((a : L)⁻¹) = sphereInv (pv η x a)
    have ha' : (a : L) ≠ 0 := fun h0 => ha (Subtype.ext h0)
    by_cases hr : ∃ c, regularWithValue η x (a : L) c
    · obtain ⟨c, hc⟩ := hr
      rw [pv_eq_of_regularWithValue h hc]
      by_cases hc0 : c = 0
      · subst hc0
        rw [pv_eq_infty_of_not_regularWithValue]
        · show _ = if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)
          rw [if_pos rfl]
        rintro ⟨d, hd⟩
        have := regularWithValue_mul h hc hd
        rw [mul_inv_cancel₀ ha', zero_mul] at this
        exact zero_ne_one (regularWithValue_unique h this (regularWithValue_one x))
      · rw [pv_eq_of_regularWithValue h (regularWithValue_inv h hc hc0)]
        show _ = if c = 0 then OnePoint.infty else ((c⁻¹ : ℂ) : OnePoint ℂ)
        rw [if_neg hc0]
    · rw [pv_eq_infty_of_not_regularWithValue hr]
      obtain ⟨d, hd⟩ := hVR a a.2 ha' hr
      have hd0 : d = 0 := by
        by_contra hd0
        exact hr ⟨d⁻¹, by simpa using regularWithValue_inv h hd hd0⟩
      subst hd0; rw [pv_eq_of_regularWithValue h hd]; rfl

end PlaceOfPoint₂
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace PointValuationSubring
open PointValues₂ PlaceOfPoint₂
variable {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}

theorem val_basic {x : Pts f} {U : Y.Opens} {r : Γ(Y, U)} {c : ℂ} (hv : x.Val U r c) (hc : c ≠ 0) :
    x.pt ∈ Y.basicOpen r := by
  obtain ⟨hh, hcv⟩ := hv
  have hu : IsUnit (x.1.appLE U ⊤ hh r) := by
    have h1 : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom (x.1.appLE U ⊤ hh r)) := isUnit_iff_ne_zero.2 (hcv ▸ hc)
    exact (isUnit_map_iff (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv _).1 h1
  have h2 := Scheme.basicOpen_appLE x.1 ⊤ U hh r
  rw [Scheme.basicOpen_of_isUnit _ hu] at h2
  have h3 : IsLocalRing.closedPoint ℂ ∈ (⊤ : (Sp ℂ).Opens) := trivial
  rw [h2] at h3; exact h3.2

variable [Algebra ℂ L]

theorem chart_phi (h : IsAbsolutelyIntegrallyClosed η) {O : Y.Opens} (e : ⊤ ≤ η ⁻¹ᵁ O) {z : L}
    (rz : ∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({z} : Set L) ↔ ∃ r, iota η O e r = y) (x : Pts f) (hx : x.pt ∈ O) :
    ∃ φ : AdjoinIntegralClosure₂ ℂ ({z} : Set L) →+* ℂ, ∀ b : AdjoinIntegralClosure₂ ℂ ({z} : Set L), regularWithValue η x (b : L) (φ b) := by
  let ψ := reOf (AdjoinIntegralClosure₂ ℂ ({z} : Set L)) (iota η O e) (h.injective O e) rz
  have hh := (pt_mem x O).1 hx
  refine ⟨((Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp (x.1.appLE O ⊤ hh).hom).comp ψ.symm.toRingHom,
    fun b => ⟨O, e, ψ.symm b, ?_, hh, rfl⟩⟩
  rw [← reOf_apply (AdjoinIntegralClosure₂ ℂ ({z} : Set L)) (iota η O e) (h.injective O e) rz]
  exact congrArg Subtype.val (ψ.apply_symm_apply b)

def vsub {K : Type} [Field K] [Algebra ℂ K] (v : Pl K) : ValuationSubring K where
  carrier := {a | v.1 a ≠ OnePoint.infty}
  add_mem' {a b} ha hb := by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 ha
    obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.1 hb
    show v.1 (a + b) ≠ _
    rw [v.2.add a b c d hc.symm hd.symm]; exact OnePoint.coe_ne_infty _
  mul_mem' {a b} ha hb := by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 ha
    obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.1 hb
    show v.1 (a * b) ≠ _
    rw [v.2.mul a b c d hc.symm hd.symm]; exact OnePoint.coe_ne_infty _
  zero_mem' := by
    show v.1 0 ≠ _
    rw [← map_zero (algebraMap ℂ K), v.2.alg]; exact OnePoint.coe_ne_infty _
  one_mem' := by
    show v.1 1 ≠ _
    rw [← map_one (algebraMap ℂ K), v.2.alg]; exact OnePoint.coe_ne_infty _
  neg_mem' {a} ha := by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 ha
    show v.1 (-a) ≠ _
    rw [show -a = algebraMap ℂ K (-1) * a by simp, v.2.mul _ a (-1) c (v.2.alg _) hc.symm]
    exact OnePoint.coe_ne_infty _
  mem_or_inv_mem' a := by
    by_cases ha : v.1 a = OnePoint.infty
    · right
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← map_zero (algebraMap ℂ K), v.2.alg] at ha; exact OnePoint.coe_ne_infty _ ha
      show v.1 a⁻¹ ≠ _
      rw [v.2.inv a ha0, ha]; exact OnePoint.coe_ne_infty _
    · exact Or.inl ha

theorem mem_vsub {K : Type} [Field K] [Algebra ℂ K] (v : Pl K) (a : K) :
    a ∈ vsub v ↔ v.1 a ≠ OnePoint.infty := Iff.rfl

theorem fin_of_int (K : IntermediateField ℂ L) (v : Pl K) (z : K) (hz : v.1 z ≠ OnePoint.infty)
    (b : K) (hb : IsIntegral (Algebra.adjoin ℂ ({(z : L)} : Set L)) (b : L)) : v.1 b ≠ OnePoint.infty := by
  let T : Subalgebra ℂ K := { (vsub v).toSubring with
    algebraMap_mem' := fun c => by
      show v.1 (algebraMap ℂ K c) ≠ _
      rw [v.2.alg]; exact OnePoint.coe_ne_infty _ }
  have hle : Algebra.adjoin ℂ ({(z : L)} : Set L) ≤ T.map K.val :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨z, hz, rfl⟩)
  let ι : vsub v →+* L := K.val.toRingHom.comp (vsub v).subtype
  obtain ⟨q, hq, hq0⟩ := int_range ι _ (fun y hy => by
    obtain ⟨r, hr, rfl⟩ := hle hy; exact ⟨⟨r, hr⟩, rfl⟩) (b : L) hb
  have hI : IsIntegral (vsub v) b := by
    refine ⟨q, hq, Subtype.val_injective ?_⟩
    show K.val _ = K.val 0
    rw [map_zero, ← hq0]
    exact Polynomial.hom_eval₂ q (algebraMap (vsub v) K) K.val.toRingHom b
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hI
  rw [← hy]; exact y.2

end PointValuationSubring
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SpecMapFunctoriality₂
open EvaluationPointContinuity ComplexPointsHausdorff

theorem spm_injective₃ {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : specMapOfRingHom₂ a = specMapOfRingHom₂ b) : a = b := by
  have h1 := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom h1

theorem specMap_comp_specMap₁₉ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ (b.comp a) := by
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp]
  rfl

theorem spm_id₂ : specMapOfRingHom₂ (RingHom.id ℂ) = 𝟙 (Sp ℂ) := by
  unfold specMapOfRingHom₂
  rw [← Spec.map_id]
  rfl

end SpecMapFunctoriality₂
open EvaluationPointContinuity ComplexPointsHausdorff SpecMapFunctoriality₂

theorem ptExt : PtExt := by
  intro Y f O hO x x' hx hx' hv
  have h := top_le_of_mem x.1 O hx
  have h' := top_le_of_mem x'.1 O hx'
  have e : evalAt x.1 O h = evalAt x'.1 O h' := by
    ext r
    obtain ⟨_, hc⟩ := hv r (evalAt x.1 O h r) ⟨h, rfl⟩
    exact hc.symm
  apply Subtype.ext
  rw [← factor x.1 hO h, ← factor x'.1 hO h', e]

theorem ptMk : PtMk := by
  intro Y f O hO φ hφ
  have hc : φ.comp (constR f O) = RingHom.id ℂ := by
    ext c
    exact hφ c
  let z : Sp ℂ ⟶ Y := specMapOfRingHom₂ φ ≫ hO.fromSpec
  have hz : z ≫ f = 𝟙 _ := by
    simp only [z, Category.assoc]
    rw [fromSpec_over, specMap_comp_specMap₁₉, hc, spm_id₂]
  have hmem : z (IsLocalRing.closedPoint ℂ) ∈ O := by
    have hr : z (IsLocalRing.closedPoint ℂ) ∈ Set.range hO.fromSpec := ⟨specMapOfRingHom₂ φ (IsLocalRing.closedPoint ℂ), rfl⟩
    rw [hO.range_fromSpec] at hr
    exact hr
  have h := top_le_of_mem z O hmem
  have e : evalAt z O h = φ := by
    apply spm_injective₃
    rw [← cancel_mono hO.fromSpec]
    exact factor z hO h
  refine ⟨⟨z, hz⟩, hmem, fun r => ⟨h, ?_⟩⟩
  exact congr($e r)
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace PlaceFieldRestriction
variable {L : Type} [Field L] [Algebra ℂ L]
theorem mem_KF {x a : L} : a ∈ relAlgebraicClosureAdjoin x ↔ IsAlgebraic (IntermediateField.adjoin ℂ ({x} : Set L)) a := by
  unfold relAlgebraicClosureAdjoin
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
theorem x_mem (x : L) : x ∈ relAlgebraicClosureAdjoin x := by
  rw [mem_KF]
  have h : x ∈ IntermediateField.adjoin ℂ ({x} : Set L) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : IntermediateField.adjoin ℂ ({x} : Set L))
theorem relClosed (F E : Type) [Field F] [Field E] [Algebra F E] [IsAlgClosed E] :
    IsAlgClosed (algebraicClosure F E) :=
  (inferInstance : IsAlgClosure F (algebraicClosure F E)).isAlgClosed
theorem algClosed [IsAlgClosed L] (x : L) : IsAlgClosed (relAlgebraicClosureAdjoin x) := by
  have h := relClosed (IntermediateField.adjoin ℂ ({x} : Set L)) L
  let e : algebraicClosure (IntermediateField.adjoin ℂ ({x} : Set L)) L ≃+* relAlgebraicClosureAdjoin x := RingEquiv.refl _
  exact IsAlgClosed.of_ringEquiv _ _ e
def gen (x : L) : relAlgebraicClosureAdjoin x := ⟨x, x_mem x⟩
theorem gen_trans {x : L} (hx : Transcendental ℂ x) : Transcendental ℂ (gen x) := fun h =>
  hx ((isAlgebraic_algHom_iff (relAlgebraicClosureAdjoin x).val Subtype.val_injective).2 h)
theorem fwd (x : L) (b : IntermediateField.adjoin ℂ ({gen x} : Set (relAlgebraicClosureAdjoin x))) :
    ((b : relAlgebraicClosureAdjoin x) : L) ∈ IntermediateField.adjoin ℂ ({x} : Set L) := by
  have h : IntermediateField.adjoin ℂ ({gen x} : Set (relAlgebraicClosureAdjoin x)) ≤
      (IntermediateField.adjoin ℂ ({x} : Set L)).comap (relAlgebraicClosureAdjoin x).val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)
  exact h b.2
theorem bwd (x : L) : IntermediateField.adjoin ℂ ({x} : Set L) ≤
    (IntermediateField.adjoin ℂ ({gen x} : Set (relAlgebraicClosureAdjoin x))).map (relAlgebraicClosureAdjoin x).val := by
  rw [IntermediateField.adjoin_le_iff]
  exact Set.singleton_subset_iff.2 ⟨gen x, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _), rfl⟩
def res (x : L) : IntermediateField.adjoin ℂ ({gen x} : Set (relAlgebraicClosureAdjoin x)) →+*
    IntermediateField.adjoin ℂ ({x} : Set L) :=
  RingHom.codRestrict (((relAlgebraicClosureAdjoin x).val.toRingHom).comp
    (algebraMap (IntermediateField.adjoin ℂ ({gen x} : Set (relAlgebraicClosureAdjoin x))) (relAlgebraicClosureAdjoin x)))
    (IntermediateField.adjoin ℂ ({x} : Set L)) (fun b => fwd x b)
theorem res_surj (x : L) : Function.Surjective (res x) := by
  rintro ⟨c, hc⟩
  obtain ⟨b, hb, rfl⟩ := bwd x hc
  exact ⟨⟨b, hb⟩, rfl⟩
theorem alg_over (x : L) : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({gen x} : Set (relAlgebraicClosureAdjoin x))) (relAlgebraicClosureAdjoin x) := by
  refine ⟨fun a => ?_⟩
  have h : IsAlgebraic (IntermediateField.adjoin ℂ ({x} : Set L)) ((relAlgebraicClosureAdjoin x).val.toRingHom a) := mem_KF.1 a.2
  exact h.of_ringHom_of_comp_eq (res x) (relAlgebraicClosureAdjoin x).val.toRingHom (res_surj x)
    Subtype.val_injective (RingHom.ext fun _ => rfl)
end PlaceFieldRestriction
open PlaceFieldRestriction in
theorem ptFn : PtFn := fun _ _ _ _ x hx =>
  ⟨⟨algClosed x, gen x, gen_trans hx, alg_over x⟩, gen x, rfl, gen_trans hx, alg_over x⟩
end UniformisedCohomology
end
end
section
open Polynomial EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace UniformisedCohomology
namespace IntegralClosurePrimitivePolynomial
variable {L : Type} [Field L] [Algebra ℂ L]
theorem mem_Bc_of_isIntegral (z : L) (x : L) (h : IsIntegral (AdjoinIntegralClosure₂ ℂ ({z} : Set L)) x) : x ∈ AdjoinIntegralClosure₂ ℂ ({z} : Set L) := by
  have h' : IsIntegral (integralClosure (Algebra.adjoin ℂ ({z} : Set L)) L) x := h
  exact isIntegral_trans (A := integralClosure (Algebra.adjoin ℂ ({z} : Set L)) L) x h'
theorem exists_prim {z a : L} (hz : Transcendental ℂ z) (ha : IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set L)) a) :
    ∃ g : ℂ[X][X], g.IsPrimitive ∧ eval₂ (aeval z : ℂ[X] →ₐ[ℂ] L).toRingHom a g = 0 := by
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid ℂ[X]
  have ha' : IsAlgebraic (Algebra.adjoin ℂ ({z} : Set L)) a :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin ℂ ({z} : Set L)) (IntermediateField.adjoin ℂ ({z} : Set L)) L).2 ha
  obtain ⟨p, hp, hpa⟩ := ha'
  let e := Polynomial.algEquivOfTranscendental ℂ z hz
  have he : ∀ q : ℂ[X], algebraMap _ L (e q) = aeval z q := fun q => by
    simp [e]
  let g : ℂ[X][X] := p.map e.symm.toRingEquiv.toRingHom
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff e.symm.toRingEquiv.injective).2 hp
  have hga : eval₂ (aeval z : ℂ[X] →ₐ[ℂ] L).toRingHom a g = 0 := by
    have hc : (aeval z : ℂ[X] →ₐ[ℂ] L).toRingHom.comp e.symm.toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin ℂ ({z} : Set L)) L := by
      ext u
      have := he (e.symm u)
      simp only [AlgEquiv.apply_symm_apply] at this
      exact this.symm
    rw [eval₂_map, hc]
    exact hpa
  refine ⟨g.primPart, g.isPrimitive_primPart, ?_⟩
  have hc0 : g.content ≠ 0 := content_eq_zero_iff.not.2 hg
  have hi : (aeval z : ℂ[X] →ₐ[ℂ] L).toRingHom g.content ≠ 0 := fun h =>
    hc0 ((transcendental_iff_injective.1 hz) (h.trans (map_zero _).symm))
  have := hga
  rw [g.eq_C_content_mul_primPart, eval₂_mul, eval₂_C] at this
  exact (mul_eq_zero.1 this).resolve_left hi
end IntegralClosurePrimitivePolynomial
theorem localRingIsValuationRing_holds : LocalRingIsValuationRing := by
  intro L _ _ z hz φ hφ a ha ha0
  obtain ⟨g, hg, hga⟩ := IntegralClosurePrimitivePolynomial.exists_prim hz ha
  let zB : AdjoinIntegralClosure₂ ℂ ({z} : Set L) := ⟨z, adjoin_le_adjoinIntegralClosure _ (Algebra.subset_adjoin rfl)⟩
  let ι : ℂ[X] →+* AdjoinIntegralClosure₂ ℂ ({z} : Set L) := (aeval zB : ℂ[X] →ₐ[ℂ] _).toRingHom
  have hι : (algebraMap (AdjoinIntegralClosure₂ ℂ ({z} : Set L)) L).comp ι = (aeval z : ℂ[X] →ₐ[ℂ] L).toRingHom := by
    ext u
    · simp [ι]
    · simp [ι, zB]
  have hφι : φ.comp ι = evalRingHom (φ zB) := by
    ext u
    · simpa [ι] using hφ u
    · simp [ι]
  obtain ⟨k, hk⟩ : ∃ k, ¬ (X - C (φ zB)) ∣ g.coeff k := by
    by_contra h
    push Not at h
    exact not_isUnit_X_sub_C _ (hg _ ((C_dvd_iff_dvd_coeff _ _).2 h))
  refine UnitCoefficientRootIntegral.core (IntegralClosurePrimitivePolynomial.mem_Bc_of_isIntegral z) φ (g.map ι) ha0 ?_ k ?_
  · rw [aeval_def, eval₂_map, hι]; exact hga
  · rw [coeff_map]
    have := congrArg (fun r => r (g.coeff k)) hφι
    simp only [RingHom.comp_apply] at this
    rw [this, coe_evalRingHom]
    exact fun h => hk (dvd_iff_isRoot.2 h)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace FunctionFieldIntegrality
open PointValues₂ PlaceOfPoint₂ PointValuationSubring
variable {L : Type} [Field L] [Algebra ℂ L]

theorem mem_KF (x a : L) : a ∈ relAlgebraicClosureAdjoin x ↔ IsAlgebraic (IntermediateField.adjoin ℂ ({x} : Set L)) a :=
  mem_algebraicClosure_iff

theorem adj_inv (x : L) : IntermediateField.adjoin ℂ ({x⁻¹} : Set L) = IntermediateField.adjoin ℂ ({x} : Set L) :=
  le_antisymm (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self ℂ x)))
    (IntermediateField.adjoin_simple_le_iff.2 (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ x⁻¹)))

theorem int_alg {z b : L} (hb : IsIntegral (Algebra.adjoin ℂ ({z} : Set L)) b) :
    IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set L)) b := by
  letI : Algebra (Algebra.adjoin ℂ ({z} : Set L)) (IntermediateField.adjoin ℂ ({z} : Set L)) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℂ ({z} : Set L))).toRingHom.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℂ ({z} : Set L)) (IntermediateField.adjoin ℂ ({z} : Set L)) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hb.tower_top.isAlgebraic

theorem mem_placeField_of_mem_Bc {z x b : L} (hzx : IntermediateField.adjoin ℂ ({z} : Set L) = IntermediateField.adjoin ℂ ({x} : Set L))
    (hb : b ∈ AdjoinIntegralClosure₂ ℂ ({z} : Set L)) : b ∈ relAlgebraicClosureAdjoin x := by
  rw [mem_KF, ← hzx]; exact int_alg (mem_adjoinIntegralClosure.1 hb)

variable {Y : SmallScheme₂} {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}
  (hφ : ∀ c : ℂ, algebraMap ℂ L c = iota η ⊤ (fun _ _ => trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
include hφ

theorem regularWithValue_of_mul_eq (h : IsAbsolutelyIntegrallyClosed η) {x₀ : Pts f} {z : L} (φ : AdjoinIntegralClosure₂ ℂ ({z} : Set L) →+* ℂ)
    (hr : ∀ b : AdjoinIntegralClosure₂ ℂ ({z} : Set L), regularWithValue η x₀ (b : L) (φ b)) {a : L} (b s : AdjoinIntegralClosure₂ ℂ ({z} : Set L)) (hs : φ s ≠ 0)
    (hab : a * s = b) : regularWithValue η x₀ a (φ b * (φ s)⁻¹) := by
  have hs0 : (s : L) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0, map_zero])
  have : a = b * (s : L)⁻¹ := by rw [← hab, mul_inv_cancel_right₀ hs0]
  rw [this]; exact regularWithValue_mul h (hr b) (regularWithValue_inv h (hr s) hs)

theorem exists_regularWithValue_inv_of_not_regular (h : IsAbsolutelyIntegrallyClosed η) {O : Y.Opens} (e : ⊤ ≤ η ⁻¹ᵁ O) {z : L}
    (rz : ∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({z} : Set L) ↔ ∃ r, iota η O e r = y) (hz : Transcendental ℂ z) {x : L}
    (hzx : IntermediateField.adjoin ℂ ({z} : Set L) = IntermediateField.adjoin ℂ ({x} : Set L))
    (x₀ : Pts f) (hx₀ : x₀.pt ∈ O) (a : L) (ha : a ∈ relAlgebraicClosureAdjoin x) (ha0 : a ≠ 0) (hnr : ¬ ∃ c, regularWithValue η x₀ a c) :
    ∃ c, regularWithValue η x₀ a⁻¹ c := by
  obtain ⟨φ, hr⟩ := chart_phi h e rz x₀ hx₀
  have hcL : ∀ c : ℂ, (((algebraMap ℂ (AdjoinIntegralClosure₂ ℂ ({z} : Set L))) c : AdjoinIntegralClosure₂ ℂ ({z} : Set L)) : L) =
      algebraMap ℂ L c := fun _ => rfl
  have hc : ∀ c, φ (algebraMap ℂ _ c) = c := fun c => regularWithValue_unique h (hr _) (by
    rw [hcL, hφ]; exact regularWithValue_const x₀ c)
  have haz : IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set L)) a := by rw [hzx]; exact (mem_KF x a).1 ha
  rcases localRingIsValuationRing_holds L z hz φ hc a haz ha0 with ⟨b, s, hs, hab⟩ | ⟨b, s, hs, hab⟩
  · exact absurd ⟨_, regularWithValue_of_mul_eq hφ h φ hr b s hs hab⟩ hnr
  · exact ⟨_, regularWithValue_of_mul_eq hφ h φ hr b s hs hab⟩

end FunctionFieldIntegrality
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace PlaceMapInjective
open PointValues₂ PlaceOfPoint₂ PointValuationSubring FunctionFieldIntegrality
variable {Y : SmallScheme₂} {L : Type} [Field L] [Algebra ℂ L]

structure Dat (η : Sp L ⟶ Y) where
  openFinite : Y.Opens
  openInfinity : Y.Opens
  gen1 : ⊤ ≤ η ⁻¹ᵁ openFinite
  gen2 : ⊤ ≤ η ⁻¹ᵁ openInfinity
  crd : L
  sec1 : Γ(Y, openFinite)
  sec2 : Γ(Y, openInfinity)
  aff1 : IsAffineOpen openFinite
  aff2 : IsAffineOpen openInfinity
  iota_sec1_eq_coord : iota η openFinite gen1 sec1 = crd
  iota_sec2_eq_coord_inv : iota η openInfinity gen2 sec2 = crd⁻¹
  coordinateTranscendental : Transcendental ℂ crd
  rng1 : ∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({crd} : Set L) ↔ ∃ r, iota η openFinite gen1 r = y
  rng2 : ∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({crd⁻¹} : Set L) ↔ ∃ r, iota η openInfinity gen2 r = y
  cover : ∀ y, y ∈ openFinite ∨ y ∈ openInfinity
  basic2 : Y.basicOpen sec2 ≤ openFinite

variable {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}
  (hφ : ∀ c : ℂ, algebraMap ℂ L c = iota η ⊤ (fun _ _ => trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
  (h : IsAbsolutelyIntegrallyClosed η) (D : Dat η)
include hφ h

theorem transcendental_crd_inv : Transcendental ℂ D.crd⁻¹ := fun ha => D.coordinateTranscendental (IsAlgebraic.inv_iff.1 ha)

theorem vr (x₀ : Pts f) (a : L) (ha : a ∈ relAlgebraicClosureAdjoin D.crd) (ha0 : a ≠ 0) (hnr : ¬ ∃ c, regularWithValue η x₀ a c) :
    ∃ c, regularWithValue η x₀ a⁻¹ c :=
  (D.cover x₀.pt).elim (fun h1 => exists_regularWithValue_inv_of_not_regular hφ h D.gen1 D.rng1 D.coordinateTranscendental rfl x₀ h1 a ha ha0 hnr)
    (fun h2 => exists_regularWithValue_inv_of_not_regular hφ h D.gen2 D.rng2 (transcendental_crd_inv hφ h D) (adj_inv _) x₀ h2 a ha ha0 hnr)

def phi (x₀ : Pts f) : Pl (relAlgebraicClosureAdjoin D.crd) :=
  ⟨fun a => pv η x₀ (a : L), isPlace_of_valuationRing hφ h (relAlgebraicClosureAdjoin D.crd) x₀ (vr hφ h D x₀)⟩

theorem phi_apply (x₀ : Pts f) (a : relAlgebraicClosureAdjoin D.crd) : (phi hφ h D x₀).1 a = pv η x₀ (a : L) := rfl

omit hφ in
theorem crd_ne_zero : D.crd ≠ 0 := fun h0 => D.coordinateTranscendental (by rw [h0]; exact isAlgebraic_zero)

omit hφ in
theorem mem1_iff (x₀ : Pts f) : x₀.pt ∈ D.openFinite ↔ pv η x₀ D.crd ≠ OnePoint.infty := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := val_ex D.sec1 hx
    rw [pv_eq_of_regularWithValue h ⟨D.openFinite, D.gen1, D.sec1, D.iota_sec1_eq_coord, hc⟩]; exact OnePoint.coe_ne_infty c
  · intro hne
    by_contra hx
    have hx2 := (D.cover _).resolve_left hx
    obtain ⟨d, hd⟩ := val_ex D.sec2 hx2
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hne
      have h1 := regularWithValue_mul h (regV_of_pv_eq_coe h hc.symm) ⟨D.openInfinity, D.gen2, D.sec2, D.iota_sec2_eq_coord_inv, hd⟩
      rw [mul_inv_cancel₀ (crd_ne_zero h D), mul_zero] at h1
      exact zero_ne_one (regularWithValue_unique h h1 (regularWithValue_one x₀))
    · exact hx (D.basic2 (val_basic hd hd0))

omit hφ in
theorem ext_chart {O : Y.Opens} (e : ⊤ ≤ η ⁻¹ᵁ O) (hO : IsAffineOpen O) {z : L}
    (rz : ∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({z} : Set L) ↔ ∃ r, iota η O e r = y)
    (hzx : IntermediateField.adjoin ℂ ({z} : Set L) = IntermediateField.adjoin ℂ ({D.crd} : Set L))
    (x₀ x₁ : Pts f) (h₀ : x₀.pt ∈ O) (h₁ : x₁.pt ∈ O)
    (hv : ∀ a ∈ relAlgebraicClosureAdjoin D.crd, pv η x₀ a = pv η x₁ a) : x₀ = x₁ := by
  refine ptExt Y f O hO x₀ x₁ h₀ h₁ (fun r c hc => ?_)
  have hb : iota η O e r ∈ relAlgebraicClosureAdjoin D.crd := mem_placeField_of_mem_Bc hzx ((rz _).2 ⟨r, rfl⟩)
  have e1 := regV_of_pv_eq_coe h ((hv _ hb).symm.trans (pv_eq_of_regularWithValue h ⟨O, e, r, rfl, hc⟩))
  obtain ⟨c', hc'⟩ := val_ex r h₁
  rwa [regularWithValue_unique h e1 ⟨O, e, r, rfl, hc'⟩]

theorem phi_inj : Function.Injective (phi hφ h D (f := f)) := by
  intro x₀ x₁ hE
  have hv : ∀ a ∈ relAlgebraicClosureAdjoin D.crd, pv η x₀ a = pv η x₁ a := fun a ha =>
    congrFun (congrArg Subtype.val hE) ⟨a, ha⟩
  have hc : D.crd ∈ relAlgebraicClosureAdjoin D.crd := mem_placeField_of_mem_Bc rfl ((D.rng1 _).2 ⟨D.sec1, D.iota_sec1_eq_coord⟩)
  by_cases h₀ : x₀.pt ∈ D.openFinite
  · have h₁ : x₁.pt ∈ D.openFinite := (mem1_iff h D x₁).2 (hv _ hc ▸ (mem1_iff h D x₀).1 h₀)
    exact ext_chart h D D.gen1 D.aff1 D.rng1 rfl x₀ x₁ h₀ h₁ hv
  · have h₁ : x₁.pt ∉ D.openFinite := fun h₁ => h₀ ((mem1_iff h D x₀).2 (hv _ hc ▸ (mem1_iff h D x₁).1 h₁))
    exact ext_chart h D D.gen2 D.aff2 D.rng2 (adj_inv _) x₀ x₁ ((D.cover _).resolve_left h₀)
      ((D.cover _).resolve_left h₁) hv

end PlaceMapInjective
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace PlaceChartSurjective
open PointValues₂ PlaceOfPoint₂ PointValuationSubring FunctionFieldIntegrality PlaceMapInjective

section pl
variable {K : Type} [Field K] [Algebra ℂ K]

theorem place_apply_zero (P : Pl K) : P.1 0 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [← map_zero (algebraMap ℂ K)]; exact P.2.alg 0

theorem place_apply_eq_cv_of_ne_infty (P : Pl K) {a : K} (ha : P.1 a ≠ OnePoint.infty) : P.1 a = (Pl.cv P a : OnePoint ℂ) := by
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 ha
  rw [Pl.cv, Pl.val, ← hc]; rfl

theorem place_apply_eq_of_mul_eq (P : Pl K) {a b s : K} {β σ : ℂ} (hb : P.1 b = β) (hs : P.1 s = σ) (hσ : σ ≠ 0)
    (hab : a * s = b) : P.1 a = ((β * σ⁻¹ : ℂ) : OnePoint ℂ) := by
  by_cases ha : P.1 a = OnePoint.infty
  · exfalso
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, place_apply_zero] at ha; exact OnePoint.coe_ne_infty _ ha
    have h1 : P.1 a⁻¹ = ((0 : ℂ) : OnePoint ℂ) := by rw [P.2.inv a ha0, ha]; rfl
    have h2 : s = a⁻¹ * b := by rw [← hab, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    have h3 := P.2.mul a⁻¹ b 0 β h1 hb
    rw [← h2, zero_mul, hs] at h3; exact hσ (OnePoint.coe_injective h3)
  · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 ha
    have h3 := P.2.mul a s c σ hc.symm hs
    rw [hab, hb] at h3
    rw [← hc, OnePoint.coe_injective h3, mul_inv_cancel_right₀ hσ]

def ev (P : Pl K) : vsub P →+* ℂ where
  toFun a := Pl.cv P a
  map_one' := by
    have h1 : P.1 1 = ((1 : ℂ) : OnePoint ℂ) := by rw [← map_one (algebraMap ℂ K)]; exact P.2.alg 1
    show Pl.cv P 1 = 1
    exact OnePoint.coe_injective ((place_apply_eq_cv_of_ne_infty P (a := 1) (by rw [h1]; exact OnePoint.coe_ne_infty _)).symm.trans h1)
  map_mul' a b := by
    have h := P.2.mul a b _ _ (place_apply_eq_cv_of_ne_infty P a.2) (place_apply_eq_cv_of_ne_infty P b.2)
    exact OnePoint.coe_injective ((place_apply_eq_cv_of_ne_infty P (a * b).2).symm.trans h)
  map_zero' := by
    show Pl.cv P 0 = 0
    exact OnePoint.coe_injective ((place_apply_eq_cv_of_ne_infty P (a := 0) (by rw [place_apply_zero]; exact OnePoint.coe_ne_infty _)).symm.trans
      (place_apply_zero P))
  map_add' a b := by
    have h := P.2.add a b _ _ (place_apply_eq_cv_of_ne_infty P a.2) (place_apply_eq_cv_of_ne_infty P b.2)
    exact OnePoint.coe_injective ((place_apply_eq_cv_of_ne_infty P (a + b).2).symm.trans h)

theorem ev_spec (P : Pl K) (a : vsub P) : P.1 a = (ev P a : OnePoint ℂ) := place_apply_eq_cv_of_ne_infty P a.2

end pl

variable {Y : SmallScheme₂} {L : Type} [Field L] [Algebra ℂ L] {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}
  (hφ : ∀ c : ℂ, algebraMap ℂ L c = iota η ⊤ (fun _ _ => trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
  (h : IsAbsolutelyIntegrallyClosed η) (D : Dat η)
include hφ h

theorem surj_chart {O : Y.Opens} (e : ⊤ ≤ η ⁻¹ᵁ O) (hO : IsAffineOpen O) {z : L}
    (rz : ∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({z} : Set L) ↔ ∃ r, iota η O e r = y) (hz : Transcendental ℂ z)
    (hzx : IntermediateField.adjoin ℂ ({z} : Set L) = IntermediateField.adjoin ℂ ({D.crd} : Set L))
    (v : Pl (relAlgebraicClosureAdjoin D.crd)) (zK : relAlgebraicClosureAdjoin D.crd) (hzK : (zK : L) = z) (hvz : v.1 zK ≠ OnePoint.infty) :
    ∃ x₀ : Pts f, phi hφ h D x₀ = v := by
  have hB : ∀ r : Γ(Y, O), iota η O e r ∈ relAlgebraicClosureAdjoin D.crd := fun r => mem_placeField_of_mem_Bc hzx ((rz _).2 ⟨r, rfl⟩)
  have hfin : ∀ r, (⟨iota η O e r, hB r⟩ : relAlgebraicClosureAdjoin D.crd) ∈ vsub v := fun r =>
    fin_of_int (relAlgebraicClosureAdjoin D.crd) v zK hvz _ (by rw [hzK]; exact mem_adjoinIntegralClosure.1 ((rz _).2 ⟨r, rfl⟩))
  let ψ : Γ(Y, O) →+* ℂ := (ev v).comp (((iota η O e).codRestrict (relAlgebraicClosureAdjoin D.crd) hB).codRestrict (vsub v) hfin)
  have hψ : ∀ r, v.1 ⟨iota η O e r, hB r⟩ = (ψ r : OnePoint ℂ) := fun r => ev_spec v ⟨_, hfin r⟩
  have hc : ∀ c, ψ (Y.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) = c := by
    intro c
    have e1 : iota η O e (Y.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) =
        algebraMap ℂ L c := by rw [iota_res η le_top (fun _ _ => trivial) e, hφ]
    have e2 := hψ (Y.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
    rw [show (⟨_, hB _⟩ : relAlgebraicClosureAdjoin D.crd) = algebraMap ℂ (relAlgebraicClosureAdjoin D.crd) c from Subtype.ext e1, v.2.alg] at e2
    exact (OnePoint.coe_injective e2).symm
  obtain ⟨x₀, hx₀, hval⟩ := ptMk Y f O hO ψ hc
  refine ⟨x₀, Subtype.ext (funext fun a => ?_)⟩
  obtain ⟨φ, hr⟩ := chart_phi h e rz x₀ hx₀
  have key : ∀ b : AdjoinIntegralClosure₂ ℂ ({z} : Set L), v.1 ⟨b, mem_placeField_of_mem_Bc hzx b.2⟩ = (φ b : OnePoint ℂ) := by
    intro b
    obtain ⟨r, hrb⟩ := (rz _).1 b.2
    have e3 : φ b = ψ r := regularWithValue_unique h (hr b) ⟨O, e, r, hrb, hval r⟩
    rw [e3, ← hψ r]; exact congrArg v.1 (Subtype.ext hrb.symm)
  have hcL : ∀ c : ℂ, (((algebraMap ℂ (AdjoinIntegralClosure₂ ℂ ({z} : Set L))) c : AdjoinIntegralClosure₂ ℂ ({z} : Set L)) : L) =
      algebraMap ℂ L c := fun _ => rfl
  have hcφ : ∀ c, φ (algebraMap ℂ _ c) = c := fun c => regularWithValue_unique h (hr _) (by
    rw [hcL, hφ]; exact regularWithValue_const x₀ c)
  change pv η x₀ (a : L) = v.1 a
  by_cases ha0 : a = 0
  · subst ha0
    rw [place_apply_zero]
    exact pv_eq_of_regularWithValue h (by simpa [map_zero] using regularWithValue_const (η := η) x₀ 0 |> fun h' => by rwa [← hφ, map_zero] at h')
  have ha0' : (a : L) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
  have haz : IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set L)) (a : L) := by
    rw [hzx]; exact (mem_KF _ _).1 a.2
  have hvf : ∀ (a : relAlgebraicClosureAdjoin D.crd) (b s : AdjoinIntegralClosure₂ ℂ ({z} : Set L)), φ s ≠ 0 → (a : L) * s = b →
      pv η x₀ (a : L) = v.1 a := fun a b s hs hab => by
    rw [pv_eq_of_regularWithValue h (regularWithValue_of_mul_eq hφ h φ hr b s hs hab),
      place_apply_eq_of_mul_eq v (key b) (key s) hs (b := ⟨b, _⟩) (s := ⟨s, _⟩) (Subtype.ext hab)]
  rcases localRingIsValuationRing_holds L z hz φ hcφ (a : L) haz ha0' with ⟨b, s, hs, hab⟩ | ⟨b, s, hs, hab⟩
  · exact hvf a b s hs hab
  · have e4 := hvf a⁻¹ b s hs hab
    have e5 := (phi hφ h D x₀).2.inv a⁻¹ (inv_ne_zero ha0)
    have e6 := v.2.inv a⁻¹ (inv_ne_zero ha0)
    rw [inv_inv] at e5 e6
    rw [e6, ← e4]; exact e5

end PlaceChartSurjective
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace PlacePointHomeomorph
open PointValues₂ PlaceOfPoint₂ PointValuationSubring FunctionFieldIntegrality PlaceMapInjective PlaceChartSurjective

variable {Y : SmallScheme₂} {L : Type} [Field L] [Algebra ℂ L] {η : Sp L ⟶ Y} {f : Y ⟶ Sp ℂ}
  (hφ : ∀ c : ℂ, algebraMap ℂ L c = iota η ⊤ (fun _ _ => trivial) (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
  (h : IsAbsolutelyIntegrallyClosed η) (D : Dat η)
include hφ h

theorem crd_mem_placeField : D.crd ∈ relAlgebraicClosureAdjoin D.crd := mem_placeField_of_mem_Bc rfl ((D.rng1 _).2 ⟨D.sec1, D.iota_sec1_eq_coord⟩)

theorem phi_surj : Function.Surjective (phi hφ h D (f := f)) := by
  intro v
  let xK : relAlgebraicClosureAdjoin D.crd := ⟨D.crd, crd_mem_placeField hφ h D⟩
  have hx0 : xK ≠ 0 := fun h0 => crd_ne_zero h D (congrArg Subtype.val h0)
  by_cases hv : v.1 xK = OnePoint.infty
  · have hvz : v.1 xK⁻¹ ≠ OnePoint.infty := by
      rw [v.2.inv xK hx0, hv]; exact OnePoint.coe_ne_infty _
    exact surj_chart hφ h D D.gen2 D.aff2 D.rng2 (transcendental_crd_inv hφ h D) (adj_inv _) v xK⁻¹ rfl hvz
  · exact surj_chart hφ h D D.gen1 D.aff1 D.rng1 D.coordinateTranscendental rfl v xK rfl hv

omit hφ in
theorem cont_reg {a : L} {x₀ : Pts f} {c : ℂ} (hc : regularWithValue η x₀ a c) :
    ContinuousAt (fun x : Pts f => pv η x a) x₀ := by
  obtain ⟨U, e, r, hra, hv⟩ := hc
  rw [ContinuousAt, pv_eq_of_regularWithValue h ⟨U, e, r, hra, hv⟩]
  refine Filter.tendsto_def.2 fun W hW => ?_
  have hV : (fun d : ℂ => (d : OnePoint ℂ)) ⁻¹' W ∈ nhds c := OnePoint.continuous_coe.continuousAt hW
  obtain ⟨V', hV'W, hV'o, hcV'⟩ := mem_nhds_iff.1 hV
  refine Filter.mem_of_superset (IsOpen.mem_nhds
    (TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, r, V', hV'o, rfl⟩) ⟨c, hcV', hv⟩) ?_
  rintro x ⟨d, hd, hxd⟩
  show pv η x a ∈ W
  rw [pv_eq_of_regularWithValue h ⟨U, e, r, hra, hxd⟩]; exact hV'W hd

theorem cont_a (a : relAlgebraicClosureAdjoin D.crd) : Continuous (fun x : Pts f => pv η x (a : L)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases hr : ∃ c, regularWithValue η x₀ (a : L) c
  · obtain ⟨c, hc⟩ := hr; exact cont_reg h hc
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h0 := regularWithValue_const (η := η) x₀ 0
    rw [← hφ, map_zero] at h0
    exact hr ⟨0, h0⟩
  obtain ⟨d, hd⟩ := vr hφ h D x₀ a a.2 (fun h0 => ha0 (Subtype.ext h0)) hr
  have e1 : (fun x : Pts f => pv η x (a : L)) = sphereInv ∘ (fun x : Pts f => pv η x ((a⁻¹ : relAlgebraicClosureAdjoin D.crd) : L)) := by
    funext x
    have := (phi hφ h D x).2.inv a⁻¹ (inv_ne_zero ha0)
    rw [inv_inv] at this; exact this
  rw [e1]
  exact PlaceTopology.continuous_sphereInv.continuousAt.comp (cont_reg h (a := ((a⁻¹ : relAlgebraicClosureAdjoin D.crd) : L)) hd)

theorem phi_cont : Continuous (phi hφ h D (f := f)) :=
  Continuous.subtype_mk (continuous_pi fun a => cont_a hφ h D a) _

theorem homeo [CompactSpace (Pts f)] [T2Space (Pl (relAlgebraicClosureAdjoin D.crd))] : Nonempty (Pts f ≃ₜ Pl (relAlgebraicClosureAdjoin D.crd)) :=
  ⟨(phi_cont hφ h D).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨phi_inj hφ h D, phi_surj hφ h D⟩)⟩

end PlacePointHomeomorph
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace AffineLinePullback

abbrev cst' {A : SmallScheme₂} (f : A ⟶ Sp ℂ) (c : ℂ) : Γ(A, ⊤) := f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)

theorem a1_pt {A : SmallScheme₂} (f : A ⟶ Sp ℂ) (t : Γ(A, ⊤)) (ha : IsAffineLineOver f t) (c : ℂ) :
    ∃ w : A, (∀ w', w' ∉ A.basicOpen (t - cst' f c) → w' = w) ∧
      w ∉ A.basicOpen (t - cst' f c) ∧ ∀ c', c' ≠ c → w ∈ A.basicOpen (t - cst' f c') := by
  obtain ⟨a₀, ⟨h1, h2⟩, -⟩ := ha (Sp ℂ) (𝟙 _) (fun _ => (Scheme.ΓSpecIso (.of ℂ)).inv c)
  have h2' : a₀.appTop t = (Scheme.ΓSpecIso (.of ℂ)).inv c := h2 ()
  have h3 : ∀ c', a₀.appTop (t - cst' f c') = (Scheme.ΓSpecIso (.of ℂ)).inv (c - c') := fun c' => by
    rw [map_sub, map_sub, h2']
    have : a₀.appTop (cst' f c') = (a₀ ≫ f).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c') := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [this, h1]; simp
  refine ⟨a₀ (IsLocalRing.closedPoint ℂ), fun w' hw' => ?_, fun hb => ?_, fun c' hc => ?_⟩
  · let b := A.fromSpecResidueField w'
    have hb : b (IsLocalRing.closedPoint (A.residueField w')) = w' := by
      exact A.fromSpecResidueField_apply w' _
    have hz := iota_zero (L := A.residueField w') b ⊤ (fun _ _ => trivial) (t - cst' f c) (by rw [hb]; exact hw')
    have hz' : b.appTop (t - cst' f c) = 0 := by
      apply (Scheme.ΓSpecIso (.of (A.residueField w'))).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact hz
    obtain ⟨a, -, hu⟩ := ha _ (b ≫ f) (fun _ => fn b t)
    have e1 : b = a := hu b ⟨rfl, fun _ => rfl⟩
    have e2 : (b ≫ f) ≫ a₀ = a := hu _ ⟨by simp [h1], fun _ => by
      have h3 : b.appTop t = b.appTop (cst' f c) := by
        rw [map_sub, sub_eq_zero] at hz'; exact hz'
      change ((b ≫ f) ≫ a₀).appTop t = b.appTop t
      rw [h3, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2', Scheme.Hom.comp_appTop]
      rfl⟩
    have e3 : b = (b ≫ f) ≫ a₀ := e1.trans e2.symm
    have e4 : ∀ z, b z = a₀ ((b ≫ f) z) := fun z => by
      conv_lhs => rw [e3]
      exact Scheme.Hom.comp_apply _ _ _
    exact hb.symm.trans ((e4 _).trans (congrArg a₀ (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)))
  · have h5 : a₀ ⁻¹ᵁ (A.basicOpen (t - cst' f c)) = ⊥ := by
      rw [Scheme.preimage_basicOpen]
      change (Sp ℂ).basicOpen (a₀.appTop (t - cst' f c)) = ⊥
      rw [h3, sub_self, map_zero, Scheme.basicOpen_zero]
    have h6 : (IsLocalRing.closedPoint ℂ : Sp ℂ) ∈ a₀ ⁻¹ᵁ (A.basicOpen (t - cst' f c)) := hb
    rw [h5] at h6
    exact h6
  · have h4 : IsUnit (a₀.appTop (t - cst' f c')) := by
      rw [h3]
      exact ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hc.symm)).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom)
    have h5 : a₀ ⁻¹ᵁ (A.basicOpen (t - cst' f c')) = ⊤ := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ h4
    have h6 : (IsLocalRing.closedPoint ℂ : Sp ℂ) ∈ (⊤ : (Sp ℂ).Opens) := trivial
    rw [← h5] at h6
    exact h6

abbrev pull {Y P Aₛ : SmallScheme₂} (ν : Y ⟶ P) (j : Aₛ ⟶ P) [IsOpenImmersion j] (u : Γ(Aₛ, ⊤)) : Γ(Y, ν ⁻¹ᵁ (j ''ᵁ ⊤)) :=
  ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv u)

theorem pull_sub {Y P Aₛ : SmallScheme₂} (ν : Y ⟶ P) (j : Aₛ ⟶ P) [IsOpenImmersion j] (u v : Γ(Aₛ, ⊤)) :
    pull ν j (u - v) = pull ν j u - pull ν j v := by
  simp only [pull, map_sub]

end AffineLinePullback
open AffineLinePullback

theorem ptZer : ConstantCoordinateOnePoint := by
  intro P p Y L _ η ν h Aₛ j _ t ha e c hx
  obtain ⟨w, hw, -, -⟩ := a1_pt (j ≫ p) t ha c
  let _ : Algebra ℂ L := ((iota η ⊤ (fun _ _ => trivial)).comp
    ((ν ≫ p).appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)).toAlgebra
  have hφ : ∀ z, algebraMap ℂ L z =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv z)) := fun _ => rfl
  have h0 : pull ν j (t - cst' (j ≫ p) c) = 0 := by
    have inj : Function.Injective (iota η _ e) := IsAbsolutelyIntegrallyClosed.injective h _ e
    apply inj
    rw [pull_sub, map_sub, map_zero, sub_eq_zero]
    exact hx.trans ((hφ c).symm.trans (chart_alg p ν hφ j e c).symm)
  refine ⟨j w, fun y hy => ?_⟩
  obtain ⟨w', hw'⟩ := (mem_chart ν j y).1 hy
  have : w' = w := hw _ fun hb => by
    have := (chart_basic ν j _ y).2 ⟨w', hw', hb⟩
    rw [show ν.app (j ''ᵁ ⊤) _ = 0 from h0, Scheme.basicOpen_zero] at this
    exact this
  rw [← hw', this]

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace ConstantCoordinateChart
open AffineLinePullback

theorem inv_not_int {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x) (c : ℂ) :
    ¬ IsIntegral (Algebra.adjoin ℂ ({x} : Set L)) (x - algebraMap ℂ L c)⁻¹ := by
  intro hi
  have hxc : x - algebraMap ℂ L c ≠ 0 := fun h0 => hx (by
    rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
  let R := Algebra.adjoin ℂ ({x} : Set L)
  let S := integralClosure R L
  let u : R := ⟨x - algebraMap ℂ L c, sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ _)⟩
  let z : S := ⟨_, hi⟩
  have hu : IsUnit (algebraMap R S u) := IsUnit.of_mul_eq_one z (Subtype.ext (mul_inv_cancel₀ hxc))
  have hl : IsLocalHom (algebraMap R S) := RingHom.IsIntegral.isLocalHom (algebraMap_isIntegral_iff.2 inferInstance)
    (fun a b hab => Subtype.ext (congrArg (fun s : S => (s : L)) hab))
  have hu' : IsUnit u := (isUnit_map_iff (algebraMap R S) u).1 hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu'
  have hv' : (x - algebraMap ℂ L c) * (v : L) = 1 := congrArg Subtype.val hv
  have hm : (v : L) ∈ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval ℂ x]; exact v.2
  obtain ⟨q, hq⟩ := hm
  have h0 : Polynomial.aeval x ((Polynomial.X - Polynomial.C c) * q - 1) = 0 := by
    have hq' : Polynomial.aeval x q = (v : L) := hq
    simp [hq', hv']
  have h1 := (transcendental_iff.1 hx) _ h0
  have h2 := congrArg (Polynomial.eval c) h1
  simp at h2

section
variable {L : Type} [Field L] [Algebra ℂ L] {Y : SmallScheme₂} {η : Sp L ⟶ Y}
  (h : IsAbsolutelyIntegrallyClosed η) {P : SmallScheme₂} (p : P ⟶ Sp ℂ) (ν : Y ⟶ P) [IsIntegralHom ν]
  (hφ : ∀ z, algebraMap ℂ L z = iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv z)))
  {Aₛ : SmallScheme₂} (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (ha : IsAffineLineOver (j ≫ p) t)
include h hφ ha

theorem hit (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) (hx : Transcendental ℂ (iota η _ e (pull ν j t))) (c : ℂ)
    (w : Aₛ) (hw : ∀ w', w' ∉ Aₛ.basicOpen (t - cst' (j ≫ p) c) → w' = w) : j w ∈ Set.range ν := by
  by_contra hn
  set s := pull ν j (t - cst' (j ≫ p) c) with hs
  have hO : ν ⁻¹ᵁ (j ''ᵁ ⊤) ≤ Y.basicOpen s := fun y hy => by
    by_contra hyb
    obtain ⟨w', hw'⟩ := (mem_chart ν j y).1 hy
    have : w' = w := hw _ fun hb => hyb ((chart_basic ν j _ y).2 ⟨w', hw', hb⟩)
    exact hn ⟨y, by rw [← hw', this]⟩
  have hB : Y.basicOpen s = ν ⁻¹ᵁ (j ''ᵁ ⊤) := le_antisymm (Y.basicOpen_le s) hO
  have e' : ⊤ ≤ η ⁻¹ᵁ (Y.basicOpen s) := by rw [hB]; exact e
  have hv : iota η _ e s = iota η _ e (pull ν j t) - algebraMap ℂ L c := by
    rw [hs, pull_sub, map_sub]
    congr 1
    exact chart_alg p ν hφ j e c
  have hu : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op s) := RingedSpace.isUnit_res_basicOpen _ s
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.1 hu
  have hr' := congrArg (iota η _ e') hr
  rw [map_mul, map_one, iota_res η _ e e', hv] at hr'
  have hm : ∃ r, iota η _ e r = (iota η _ e (pull ν j t) - algebraMap ℂ L c)⁻¹ :=
    (range_of_eq η hB e' e _).1 ⟨r, (eq_inv_of_mul_eq_one_right hr')⟩
  exact inv_not_int _ hx c (mem_adjoinIntegralClosure.1 ((chart_range h p ν hφ j t ha e _).2 hm))

theorem chart_const (hf : (Set.range ν).Finite) (e : ⊤ ≤ η ⁻¹ᵁ (ν ⁻¹ᵁ (j ''ᵁ ⊤))) :
    ∃ c, iota η _ e (pull ν j t) = algebraMap ℂ L c := by
  by_cases hx : IsAlgebraic ℂ (iota η _ e (pull ν j t))
  · have hi := hx.isIntegral
    have hd := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ hd
    exact ⟨c, hc.symm⟩
  · exfalso
    choose W hW1 hW2 hW3 using a1_pt (j ≫ p) t ha
    refine (Set.infinite_of_injective_forall_mem (f := fun c => j (W c)) (fun c c' hc => ?_)
      (fun c => hit h p ν hφ j t ha e hx c (W c) (hW1 c))) hf
    by_contra hne
    have hc' : W c = W c' := j.isOpenEmbedding.injective hc
    exact hW2 c' (hc' ▸ hW3 c c' (Ne.symm hne))

theorem chart_one (hf : (Set.range ν).Finite) (y : Y) (hy : ν y ∈ Set.range j) :
    ν y = ν (η (IsLocalRing.closedPoint L)) := by
  have := h.int
  have hg : η (IsLocalRing.closedPoint L) ∈ ν ⁻¹ᵁ (j ''ᵁ ⊤) := by
    rw [h.gen]
    exact ((genericPoint_spec Y).mem_open_set_iff (ν ⁻¹ᵁ (j ''ᵁ ⊤)).isOpen).2 ⟨y, trivial, (mem_chart ν j y).2 hy⟩
  have e := gen_le η _ hg
  obtain ⟨c, hc⟩ := chart_const h p ν hφ j t ha hf e
  obtain ⟨q, hq⟩ := ptZer P p Y L η ν h Aₛ j t ha e c (hc.trans (hφ c))
  rw [hq y ((mem_chart ν j y).2 hy), hq _ hg]

theorem chart_fin (hf : (Set.range ν).Finite) (hall : ∀ y, ν y ∈ Set.range j) (hg : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range j) :
    IsIntegralHom (ν ≫ p) := by
  have e := gen_le η (ν ⁻¹ᵁ (j ''ᵁ ⊤)) ((mem_chart ν j _).2 hg)
  obtain ⟨c, hc⟩ := chart_const h p ν hφ j t ha hf e
  have hO : ν ⁻¹ᵁ (j ''ᵁ ⊤) = ⊤ := top_le_iff.1 fun y _ => (mem_chart ν j y).2 (hall y)
  have hA : IsAffine Y := by
    have h0 := chart_aff p ν j t ha
    rw [hO] at h0
    have : IsAffine (⊤ : Y.Opens).toScheme := h0
    exact IsAffine.of_isIso Y.topIso.inv
  refine (@HasAffineProperty.iff_of_isAffine _ _ IsIntegralHom.hasAffineProperty _ _ (ν ≫ p) _).2 ⟨hA, ?_⟩
  let ι₀ := iota η ⊤ (fun _ _ => trivial)
  have inj : Function.Injective ι₀ := IsAbsolutelyIntegrallyClosed.injective h _ _
  have hI : (cA (ν ≫ p)).IsIntegral := fun r => by
    have h1 := chart_int p ν hφ j t ha e (Y.presheaf.map (homOfLE le_top).op r)
    rw [iota_res η le_top (fun _ _ => trivial) e] at h1
    have h2 : Algebra.IsIntegral ℂ (Algebra.adjoin ℂ ({iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t))} : Set L)) :=
      Algebra.IsIntegral.adjoin fun y hy => by
        rw [Set.mem_singleton_iff.1 hy]
        exact hc ▸ isIntegral_algebraMap
    obtain ⟨q, hq, hq0⟩ := isIntegral_trans (R := ℂ) _ h1
    refine ⟨q, hq, inj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    rw [show ι₀.comp (cA (ν ≫ p)) = algebraMap ℂ L from RingHom.ext fun z => (hφ z).symm]
    exact hq0
  exact RingHom.IsIntegral.tower_top _ _ hI

end
end ConstantCoordinateChart
open ConstantCoordinateChart

theorem ptFin : PtFin := by
  intro Q Y L _ η ν _ h hf
  let _ : Algebra ℂ L := ((iota η ⊤ (fun _ _ => trivial)).comp
    ((ν ≫ Q.p).appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)).toAlgebra
  have hφ : ∀ z, algebraMap ℂ L z =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv z)) := fun _ => rfl
  have := h.cl
  have one : ∀ y, ν y = ν (η (IsLocalRing.closedPoint L)) := fun y =>
    (Q.cov (ν y)).elim (chart_one h Q.p ν hφ Q.j Q.t Q.a1 hf y) (chart_one h Q.p ν hφ Q.j' Q.t' Q.a1' hf y)
  refine ⟨ν ≫ Q.p, ?_, rfl⟩
  rcases Q.cov (ν (η (IsLocalRing.closedPoint L))) with hg | hg
  · exact chart_fin h Q.p ν hφ Q.j Q.t Q.a1 hf (fun y => by rw [one y]; exact hg) hg
  · exact chart_fin h Q.p ν hφ Q.j' Q.t' Q.a1' hf (fun y => by rw [one y]; exact hg) hg

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace TwoChartSetup

theorem chart_le {Y : SmallScheme₂} (Q : P1 (Sp ℂ)) (ν : Y ⟶ Q.P) :
    Y.basicOpen (ν.app (Q.j' ''ᵁ ⊤) ((Q.j'.appIso ⊤).inv Q.t')) ≤ ν ⁻¹ᵁ (Q.j ''ᵁ ⊤) ∧
    Y.basicOpen (ν.app (Q.j ''ᵁ ⊤) ((Q.j.appIso ⊤).inv Q.t)) ≤ ν ⁻¹ᵁ (Q.j' ''ᵁ ⊤) := by
  constructor
  · intro y hy
    obtain ⟨w, hw, hwt⟩ := (chart_basic ν Q.j' Q.t' y).1 hy
    exact (mem_chart ν Q.j y).2 (hw ▸ (Q.ov' w).2 hwt)
  · intro y hy
    obtain ⟨w, hw, hwt⟩ := (chart_basic ν Q.j Q.t y).1 hy
    exact (mem_chart ν Q.j' y).2 (hw ▸ (Q.ov w).2 hwt)

variable (Q : P1 (Sp ℂ)) {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (ν : Y ⟶ Q.P)
  [IsIntegralHom ν] [Algebra ℂ L]
  (hφ : ∀ c : ℂ, algebraMap ℂ L c = iota η ⊤ (fun _ _ => trivial) ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
  (hg₁ : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j)
  (hg₂ : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j')
include h hφ hg₁ hg₂

theorem setup : ∃ (O₁ O₂ : Y.Opens) (e₁ : ⊤ ≤ η ⁻¹ᵁ O₁) (e₂ : ⊤ ≤ η ⁻¹ᵁ O₂) (x : L) (s₁ : Γ(Y, O₁))
    (s₂ : Γ(Y, O₂)), IsAffineOpen O₁ ∧ IsAffineOpen O₂ ∧ iota η O₁ e₁ s₁ = x ∧ iota η O₂ e₂ s₂ = x⁻¹ ∧
    x ≠ 0 ∧ (∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({x} : Set L) ↔ ∃ r, iota η O₁ e₁ r = y) ∧
    (∀ y, y ∈ AdjoinIntegralClosure₂ ℂ ({x⁻¹} : Set L) ↔ ∃ r, iota η O₂ e₂ r = y) ∧ (∀ y, y ∈ O₁ ∨ y ∈ O₂) ∧
    Y.basicOpen s₂ ≤ O₁ ∧ Y.basicOpen s₁ ≤ O₂ ∧
    (∀ c : ℂ, x = algebraMap ℂ L c → ∃ q, ∀ y ∈ O₁, ν y = q) ∧
    (∀ c : ℂ, x⁻¹ = algebraMap ℂ L c → ∃ q, ∀ y ∈ O₂, ν y = q) := by
  have e₁ := gen_le η (ν ⁻¹ᵁ (Q.j ''ᵁ ⊤)) ((mem_chart ν Q.j _).2 hg₁)
  have e₂ := gen_le η (ν ⁻¹ᵁ (Q.j' ''ᵁ ⊤)) ((mem_chart ν Q.j' _).2 hg₂)
  have hr : ∀ (Aₛ : SmallScheme₂) (j : Aₛ ⟶ Q.P), ν (η (IsLocalRing.closedPoint L)) ∈ Set.range j →
      Set.range (η ≫ ν) ⊆ Set.range j := by
    rintro Aₛ j hj _ ⟨q, rfl⟩
    rw [Subsingleton.elim q (IsLocalRing.closedPoint L)]; exact hj
  let a₁ := IsOpenImmersion.lift Q.j (η ≫ ν) (hr _ _ hg₁)
  let a₂ := IsOpenImmersion.lift Q.j' (η ≫ ν) (hr _ _ hg₂)
  have f₁ : a₁ ≫ Q.j = η ≫ ν := IsOpenImmersion.lift_fac _ _ _
  have f₂ : a₂ ≫ Q.j' = η ≫ ν := IsOpenImmersion.lift_fac _ _ _
  have hxx : iota η _ e₁ (ν.app (Q.j ''ᵁ ⊤) ((Q.j.appIso ⊤).inv Q.t)) *
      iota η _ e₂ (ν.app (Q.j' ''ᵁ ⊤) ((Q.j'.appIso ⊤).inv Q.t')) = 1 := by
    rw [x_eq η ν Q.j Q.t a₁ f₁, x_eq η ν Q.j' Q.t' a₂ f₂, ← map_mul,
      Q.inv (Sp L) a₁ a₂ (by rw [f₁, f₂]), map_one]
  have hx : iota η _ e₁ (ν.app (Q.j ''ᵁ ⊤) ((Q.j.appIso ⊤).inv Q.t)) ≠ 0 := left_ne_zero_of_mul_eq_one hxx
  have hx' := (inv_eq_of_mul_eq_one_right hxx).symm
  have r₁ := chart_range h Q.p ν hφ Q.j Q.t Q.a1 e₁
  have r₂ := chart_range h Q.p ν hφ Q.j' Q.t' Q.a1' e₂
  rw [hx'] at r₂
  refine ⟨_, _, e₁, e₂, _, _, _, chart_aff Q.p ν Q.j Q.t Q.a1, chart_aff Q.p ν Q.j' Q.t' Q.a1', rfl, hx', hx,
    r₁, r₂, fun y => (Q.cov (ν y)).imp (mem_chart ν Q.j y).2 (mem_chart ν Q.j' y).2,
    (chart_le Q ν).1, (chart_le Q ν).2, fun c hc => ?_, fun c hc => ?_⟩
  · rw [hφ] at hc
    exact ptZer Q.P Q.p Y L η ν h Q.A Q.j Q.t Q.a1 e₁ c hc
  · rw [hφ, ← hx'] at hc
    exact ptZer Q.P Q.p Y L η ν h Q.A' Q.j' Q.t' Q.a1' e₂ c hc

end TwoChartSetup
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology
namespace GenericPointChart

theorem gen_mem {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (O : Y.Opens) (y : Y)
    (hy : y ∈ O) : η (IsLocalRing.closedPoint L) ∈ O := by
  have := h.int
  rw [h.gen]; exact ((genericPoint_spec Y).mem_open_set_iff O.isOpen).2 ⟨y, trivial, hy⟩

theorem one_chart {P : SmallScheme₂} (p : P ⟶ Sp ℂ) {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η)
    (ν : Y ⟶ P) {Aₛ Aₛ' : SmallScheme₂} (j : Aₛ ⟶ P) [IsOpenImmersion j] (t : Γ(Aₛ, ⊤)) (ha : IsAffineLineOver (j ≫ p) t)
    (j' : Aₛ' ⟶ P) [IsOpenImmersion j'] (ov : ∀ w, j w ∈ Set.range j' ↔ w ∈ Aₛ.basicOpen t)
    (cov : ∀ q, q ∈ Set.range j ∨ q ∈ Set.range j')
    (hg : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range j)
    (hng : ν (η (IsLocalRing.closedPoint L)) ∉ Set.range j') : (Set.range ν).Finite := by
  have e := gen_le η (ν ⁻¹ᵁ (j ''ᵁ ⊤)) ((mem_chart ν j _).2 hg)
  have hz : iota η _ e (ν.app (j ''ᵁ ⊤) ((j.appIso ⊤).inv t)) =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv 0)) := by
    rw [map_zero, map_zero, map_zero]
    refine iota_zero η _ e _ fun hb => hng ?_
    obtain ⟨w, hw, hwt⟩ := (chart_basic ν j t _).1 hb
    exact hw ▸ (ov w).2 hwt
  obtain ⟨q, hq⟩ := ptZer P p Y L η ν h Aₛ j t ha e 0 hz
  refine (Set.finite_singleton q).subset ?_
  rintro _ ⟨y, rfl⟩
  refine hq y ((mem_chart ν j y).2 ((cov (ν y)).resolve_right fun hy => hng ?_))
  exact (mem_chart ν j' _).1 (gen_mem h _ y ((mem_chart ν j' y).2 hy))

theorem gen_in (Q : P1 (Sp ℂ)) {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (ν : Y ⟶ Q.P)
    (hinf : (Set.range ν).Infinite) : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j ∧
      ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j' := by
  have c' : ∀ q, q ∈ Set.range Q.j' ∨ q ∈ Set.range Q.j := fun q => (Q.cov q).symm
  by_cases h1 : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j <;>
    by_cases h2 : ν (η (IsLocalRing.closedPoint L)) ∈ Set.range Q.j'
  · exact ⟨h1, h2⟩
  · exact absurd (one_chart Q.p h ν Q.j Q.t Q.a1 Q.j' Q.ov Q.cov h1 h2) hinf
  · exact absurd (one_chart Q.p h ν Q.j' Q.t' Q.a1' Q.j Q.ov' c' h2 h1) hinf
  · exact ((Q.cov _).elim h1 h2).elim

theorem alg_const {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : IsAlgebraic ℂ x) :
    ∃ c : ℂ, x = algebraMap ℂ L c := by
  haveI := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin ℂ ({x} : Set L))
  have hm := IntermediateField.mem_adjoin_simple_self ℂ x
  rw [hb, IntermediateField.mem_bot] at hm
  obtain ⟨c, hc⟩ := hm; exact ⟨c, hc.symm⟩

end GenericPointChart
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleCohomologyTheory.AffineLineCharts
noncomputable section
namespace UniformisedCohomology

theorem stPT_of_homeo_of_placesCompactHausdorff (hHomeo : StHomeo) (hPlC : PlacesCompactHausdorff) : ComplexPointsArePlaces := by
  intro Q Y L _ η ν _ h
  refine ⟨fun hfin => ptFin Q Y L η ν h hfin, fun hinf T _ _ ε hε => ?_⟩
  letI : Algebra ℂ L := ((iota η ⊤ (fun _ _ => trivial)).comp
    ((ν ≫ Q.p).appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)).toAlgebra
  have hφ : ∀ c : ℂ, algebraMap ℂ L c =
      iota η ⊤ (fun _ _ => trivial) ((ν ≫ Q.p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) := fun _ => rfl
  obtain ⟨hg₁, hg₂⟩ := GenericPointChart.gen_in Q h ν hinf
  obtain ⟨O₁, O₂, e₁, e₂, x, s₁, s₂, a₁, a₂, h₁, h₂, -, r₁, r₂, hcov, b₂, -, z₁, z₂⟩ :=
    TwoChartSetup.setup Q h ν hφ hg₁ hg₂
  have htr : Transcendental ℂ x := by
    intro halg
    obtain ⟨c, hc⟩ := GenericPointChart.alg_const halg
    obtain ⟨q₁, hq₁⟩ := z₁ c hc
    obtain ⟨q₂, hq₂⟩ := z₂ c⁻¹ (by rw [hc, map_inv₀])
    refine hinf ((Set.toFinite {q₁, q₂}).subset ?_)
    rintro _ ⟨y, rfl⟩
    rcases hcov y with hy | hy
    · exact Or.inl (hq₁ y hy)
    · exact Or.inr (hq₂ y hy)
  let D : PlaceMapInjective.Dat η := ⟨O₁, O₂, e₁, e₂, x, s₁, s₂, a₁, a₂, h₁, h₂, htr, r₁, r₂, hcov, b₂⟩
  let E₁ : T ≃ₜ Pts (ν ≫ Q.p) := (hHomeo T Y (ν ≫ Q.p) ε hε).homeomorph
  haveI : CompactSpace (Pts (ν ≫ Q.p)) := E₁.compactSpace
  haveI := hPlC (relAlgebraicClosureAdjoin x)
  haveI : IsAlgClosed L := h.cl
  obtain ⟨E₂⟩ := PlacePointHomeomorph.homeo hφ h D
  exact ⟨relAlgebraicClosureAdjoin x, inferInstance, inferInstance, (ptFn L x htr).1, ⟨E₁.trans E₂⟩⟩


end UniformisedCohomology
end
end
