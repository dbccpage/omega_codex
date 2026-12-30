import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.KummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.InductionLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂}
section
variable {n : ℕ} [Tor Λ n]
theorem extendedKummer_comp_eq_negOnePow_smul {g : Y' ⟶ Y} {m : ℤ} {U U' : SmallScheme₂} {j : U ⟶ Y} {j' : U' ⟶ Y'} [IsOpenImmersion j] {gU : U' ⟶ U}
    (sq : IsPullback j' gU g j) {J' : D Λ Y'} {J : D Λ Y} {A' : D Λ U'} {A : D Λ U} (e : DerivedArrowOver j 0 A J)
    (he : e.IsExt0) (e' : DerivedArrowOver j' 0 A' J') (he' : e'.IsCartesianOfDegree) (χ : DerivedArrowOver g m J' J) {ζ u : Γ(U, ⊤)} {ζ' u' : Γ(U', ⊤)}
    (hζ : Prim n ζ) (hu : IsUnit u) (hζ' : Prim n ζ') (hu' : IsUnit u') (e₁ : ζ' = fn gU ζ) (e₂ : u' = fn gU u)
    (k : DerivedArrowOver (𝟙 Y) 1 J J) (hk : e.comp k j 1 = (kap n hζ hu A).comp e j 1)
    (k' : DerivedArrowOver (𝟙 Y') 1 J' J') (hk' : e'.comp k' j' 1 = (kap n hζ' hu' A').comp e' j' 1) :
    k'.comp χ g (m + 1) = m.negOnePow • χ.comp k g (m + 1) := by
  obtain ⟨θ, hθ⟩ := (he.1.bij gU (j' ≫ g) sq.w.symm m m (by omega) A').2 (e'.comp χ (j' ≫ g) m)
  simp only at hθ
  have y₁ : e'.comp (k'.comp χ g (m + 1)) (j' ≫ g) (m + 1) =
      ((kap n hζ' hu' A').comp θ gU (m + 1)).comp e (j' ≫ g) (m + 1) sq.w.symm :=
    calc e'.comp (k'.comp χ g (m + 1)) (j' ≫ g) (m + 1)
        = (e'.comp k' j' 1).comp χ (j' ≫ g) (m + 1) := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = ((kap n hζ' hu' A').comp e' j' 1).comp χ (j' ≫ g) (m + 1) := by rw [hk']
      _ = (kap n hζ' hu' A').comp (e'.comp χ (j' ≫ g) m) (j' ≫ g) (m + 1) := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = (kap n hζ' hu' A').comp (θ.comp e (j' ≫ g) m sq.w.symm) (j' ≫ g) (m + 1) := by rw [hθ]
      _ = _ := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
  have y₂ : e'.comp (m.negOnePow • χ.comp k g (m + 1)) (j' ≫ g) (m + 1) =
      ((kap n hζ' hu' A').comp θ gU (m + 1)).comp e (j' ≫ g) (m + 1) sq.w.symm :=
    calc e'.comp (m.negOnePow • χ.comp k g (m + 1)) (j' ≫ g) (m + 1)
        = m.negOnePow • e'.comp (χ.comp k g (m + 1)) (j' ≫ g) (m + 1) := DerivedArrowOver.hm_comp_units_smul _ _ _ _ _
      _ = m.negOnePow • (e'.comp χ (j' ≫ g) m).comp k (j' ≫ g) (m + 1) :=
          congrArg _ (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = m.negOnePow • (θ.comp e (j' ≫ g) m sq.w.symm).comp k (j' ≫ g) (m + 1) := by rw [hθ]
      _ = m.negOnePow • θ.comp (e.comp k j 1) (j' ≫ g) (m + 1) sq.w.symm :=
          congrArg _ (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _)
      _ = m.negOnePow • θ.comp ((kap n hζ hu A).comp e j 1) (j' ≫ g) (m + 1) sq.w.symm := by rw [hk]
      _ = m.negOnePow • (θ.comp (kap n hζ hu A) gU (m + 1)).comp e (j' ≫ g) (m + 1) sq.w.symm :=
          congrArg _ (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = (m.negOnePow • θ.comp (kap n hζ hu A) gU (m + 1)).comp e (j' ≫ g) (m + 1) sq.w.symm :=
          (DerivedArrowOver.hm_units_smul_comp _ _ _ _ _).symm
      _ = _ := by rw [kap_nat hζ hu θ hζ' hu' e₁ e₂]
  exact (he.bij sq e' he' (m + 1) ((kap n hζ' hu' A').comp θ gU (m + 1))).unique y₁ y₂
theorem triangle_extendedKummer_comp_comm {g : Y' ⟶ Y} {m c : ℤ} (hc : m + 2 = c) {J' K' P' : D Λ Y'} {J K P : D Λ Y} (R' : Tri J' K' P')
    (R : Tri J K P) (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m P' P) (w : ψ.comp R.b g m = R'.b.comp φ g m)
    (k : DerivedArrowOver (𝟙 Y) 1 J J) (k' : DerivedArrowOver (𝟙 Y') 1 J' J')
    (H : ∀ χ : DerivedArrowOver g m J' J, k'.comp χ g (m + 1) = m.negOnePow • χ.comp k g (m + 1)) :
    (R'.a.comp (k'.comp R'.c (𝟙 Y') 2) (𝟙 Y') 2).comp ψ g c = φ.comp (R.a.comp (k.comp R.c (𝟙 Y) 2) (𝟙 Y) 2) g c := by
  obtain ⟨χ, h1, h2⟩ := triangle_arrow_comm_negOnePow R' R φ ψ w
  have s1 : (k'.comp R'.c (𝟙 Y') 2).comp ψ g c = k'.comp (R'.c.comp ψ g (m + 1)) g c :=
    DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  have s2 : k'.comp (χ.comp R.c g (m + 1)) g c = (k'.comp χ g (m + 1)).comp R.c g c :=
    (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
  have s3 : (χ.comp k g (m + 1)).comp R.c g c = χ.comp (k.comp R.c (𝟙 Y) 2) g c :=
    DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  calc (R'.a.comp (k'.comp R'.c (𝟙 Y') 2) (𝟙 Y') 2).comp ψ g c
      = R'.a.comp ((k'.comp R'.c (𝟙 Y') 2).comp ψ g c) g c := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = R'.a.comp (χ.comp (k.comp R.c (𝟙 Y) 2) g c) g c := by
        rw [s1, h2, DerivedArrowOver.hm_comp_units_smul, s2, H, DerivedArrowOver.hm_units_smul_comp, s3, DerivedArrowOver.hm_comp_units_smul, DerivedArrowOver.hm_comp_units_smul,
          smul_smul, Int.units_mul_self, one_smul]
    _ = (R'.a.comp χ g m).comp (k.comp R.c (𝟙 Y) 2) g c := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = (φ.comp R.a g m).comp (k.comp R.c (𝟙 Y) 2) g c := by rw [h1]
    _ = _ := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
end
theorem fn_comp_apply_kummer {Z : SmallScheme₂} (a : Z ⟶ Y') (b : Y' ⟶ Y) (x : Γ(Y, ⊤)) : fn (a ≫ b) x = fn a (fn b x) := by
  simp only [fn, Scheme.Hom.comp_appTop]; rfl
theorem isUnit_fn_of_mem_basicOpen {U : SmallScheme₂} (j : U ⟶ Y) (t : Γ(Y, ⊤)) (h : ∀ x, j x ∈ Y.basicOpen t) : IsUnit (fn j t) := by
  refine RingedSpace.isUnit_of_isUnit_germ _ _ _ (fun x _ => ?_)
  have : x ∈ U.basicOpen (fn j t) := by
    rw [← Scheme.preimage_basicOpen_top]
    exact h x
  exact (Scheme.mem_basicOpen_top _ _ _).1 this
theorem exists_isPullback_of_range_eq_basicOpen {g : Y' ⟶ Y} {U U' : SmallScheme₂} (j : U ⟶ Y) (j' : U' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j']
    {t : Γ(Y, ⊤)} {t' : Γ(Y', ⊤)} (hj : Set.range j = Y.basicOpen t) (hj' : Set.range j' = Y'.basicOpen t')
    (e : t' = fn g t) : ∃ gU : U' ⟶ U, IsPullback j' gU g j := by
  have hr : Set.range j' = Set.range (pullback.fst g j) := by
    rw [Scheme.Pullback.range_fst, hj, hj', e, ← Scheme.preimage_basicOpen_top]
    rfl
  let i := IsOpenImmersion.isoOfRangeEq j' (pullback.fst g j) hr
  refine ⟨i.hom ≫ pullback.snd g j, IsPullback.of_iso_pullback ⟨?_⟩ i ?_ rfl⟩
  · rw [← IsOpenImmersion.isoOfRangeEq_hom_fac j' (pullback.fst g j) hr, Category.assoc, Category.assoc,
      pullback.condition]
  · exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂}
theorem existsUnique_extension_comp_eq {U : SmallScheme₂} {j : U ⟶ Y} [IsOpenImmersion j] {A : D Λ U} {J : D Λ Y} {e : DerivedArrowOver j 0 A J} (he : e.IsExt0)
    (b : DerivedArrowOver (𝟙 U) 1 A A) : ∃! k : DerivedArrowOver (𝟙 Y) 1 J J, e.comp k j 1 = b.comp e j 1 := by
  have H : ∀ (fg : U ⟶ Y) (h₁ : j ≫ 𝟙 Y = fg) (h₂ : 𝟙 U ≫ j = fg),
      ∃! k : DerivedArrowOver (𝟙 Y) 1 J J, e.comp k fg 1 h₁ = b.comp e fg 1 h₂ := by
    intro fg h₁ h₂
    subst h₁
    exact he.bij (IsPullback.of_vert_isIso ⟨by simp⟩) e he.1 1 b
  exact H j (by simp) (by simp)
section
variable (n : ℕ) [Tor Λ n]
def isKummerGysinMap {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (t : Γ(Y, ⊤)) {K P : D Λ Y} (ρ : DerivedArrowOver (𝟙 Y) 0 P K) (b : DerivedArrowOver (𝟙 Y) 2 K P) :
    Prop :=
  ∃ (J : D Λ Y) (R : Tri J K P) (U : SmallScheme₂) (j : U ⟶ Y) (_ : IsOpenImmersion j) (hu : IsUnit (fn j t)) (A : D Λ U)
    (e : DerivedArrowOver j 0 A J) (k : DerivedArrowOver (𝟙 Y) 1 J J), R.b = ρ ∧ IsRes (SectionZeroSet t) ρ ∧ Set.range j = Y.basicOpen t ∧ e.IsCartesianOfDegree ∧
    e.comp k j 1 = (kap n (hζ.fn j) hu A).comp e j 1 ∧ b = R.a.comp (k.comp R.c (𝟙 Y) 2) (𝟙 Y) 2
theorem exists_isKummerGysinMap {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (t : Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (hρ : IsRes (SectionZeroSet t) ρ) : ∃ b, isKummerGysinMap n hζ t ρ b := by
  obtain ⟨J, R, rfl⟩ := Tri.exists_fiber ρ
  have hs : IsSub (SectionZeroSet t) R.a := R.isSub_iff_isRes.2 hρ
  have hj : Set.range (Y.basicOpen t).ι = Y.basicOpen t := Scheme.Opens.range_ι _
  have hu : IsUnit (fn (Y.basicOpen t).ι t) := isUnit_fn_of_mem_basicOpen _ t fun x => by
    have : (Y.basicOpen t).ι x ∈ Set.range (Y.basicOpen t).ι := ⟨x, rfl⟩
    rwa [hj] at this
  have he : (DerivedArrowOver.cartesianArrow (Y.basicOpen t).ι J).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, by rw [hj]; exact hs.1⟩
  obtain ⟨k, hk, -⟩ := existsUnique_extension_comp_eq he (kap n (hζ.fn _) hu _)
  exact ⟨_, J, R, _, _, inferInstance, hu, _, _, k, rfl, hρ, hj, he.1, hk, rfl⟩
variable {n}
theorem isKummerGysinMap.nat {g : Y' ⟶ Y} {m c : ℤ} (hc : m + 2 = c) {K' P' : D Λ Y'} {K P : D Λ Y} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'}
    {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m P' P) (w : ψ.comp ρ g m = ρ'.comp φ g m)
    {ζ t : Γ(Y, ⊤)} {ζ' t' : Γ(Y', ⊤)} {hζ : Prim n ζ} {hζ' : Prim n ζ'} (e₁ : ζ' = fn g ζ) (e₂ : t' = fn g t)
    {b' : DerivedArrowOver (𝟙 Y') 2 K' P'} {b : DerivedArrowOver (𝟙 Y) 2 K P} (h' : isKummerGysinMap n hζ' t' ρ' b') (h : isKummerGysinMap n hζ t ρ b) :
    b'.comp ψ g c = φ.comp b g c := by
  obtain ⟨J', R', U', j', _, hu', A', e', k', rfl, hρ', hj', he', hk', rfl⟩ := h'
  obtain ⟨J, R, U, j, _, hu, A, e, k, rfl, hρ, hj, he, hk, rfl⟩ := h
  obtain ⟨gU, sq⟩ := exists_isPullback_of_range_eq_basicOpen j j' hj hj' e₂
  refine triangle_extendedKummer_comp_comm hc R' R φ ψ w k k' (fun χ => ?_)
  have hs : IsSub (SectionZeroSet t) R.a := R.isSub_iff_isRes.2 hρ
  have heE : e.IsExt0 := ⟨he, by rw [hj]; exact hs.1⟩
  refine extendedKummer_comp_eq_negOnePow_smul sq e heE e' he' χ (hζ.fn j) hu (hζ'.fn j') hu' ?_ ?_ k hk k' hk'
  · rw [e₁, ← fn_comp_apply_kummer, ← fn_comp_apply_kummer, sq.w]
  · rw [e₂, ← fn_comp_apply_kummer, ← fn_comp_apply_kummer, sq.w]
theorem isKummerGysinMap.unique {ζ t : Γ(Y, ⊤)} {hζ : Prim n ζ} {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} {b b' : DerivedArrowOver (𝟙 Y) 2 K P}
    (h : isKummerGysinMap n hζ t ρ b) (h' : isKummerGysinMap n hζ t ρ b') : b = b' := by
  have := isKummerGysinMap.nat (g := 𝟙 Y) (m := 0) (c := 2) (by norm_num) (DerivedArrowOver.id K) (DerivedArrowOver.id P)
    (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) (by simp [fn]) (by simp [fn]) h h'
  rwa [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at this
theorem kap_congr_root {U : SmallScheme₂} {ζ₁ ζ₂ u : Γ(U, ⊤)} (e : ζ₁ = ζ₂) (h₁ : Prim n ζ₁) (h₂ : Prim n ζ₂) (hu : IsUnit u)
    (A : D Λ U) : kap n h₁ hu A = kap n h₂ hu A := by
  subst e; rfl
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
section bet
variable (n : ℕ) [Tor Λ n]
def kummerGysinArrow {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (t : Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes (SectionZeroSet t) ρ) :
    DerivedArrowOver (𝟙 Y) 2 K P := (exists_isKummerGysinMap n hζ t hρ).choose
theorem isKummerGysinMap_bet {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (t : Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (hρ : IsRes (SectionZeroSet t) ρ) : isKummerGysinMap n hζ t ρ (kummerGysinArrow n hζ t hρ) := (exists_isKummerGysinMap n hζ t hρ).choose_spec
def thomClass {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) : (d : ℕ) → (t : Fin d → Γ(Y, ⊤)) → {K P : D Λ Y} →
    {ρ : DerivedArrowOver (𝟙 Y) 0 P K} → IsRes (Zer t) ρ → DerivedArrowOver (𝟙 Y) (2 * (d : ℤ)) K P
  | 0, t, _, _, _, hρ => (exists_inverse_of_isRes_zer t hρ).choose
  | d + 1, t, _, _, _, hρ =>
    (kummerGysinArrow n hζ (t 0) (Classical.choice (nonempty_zeroSetRestrictionSteps t hρ)).h₁).comp
      (thomClass hζ d (Fin.tail t) (Classical.choice (nonempty_zeroSetRestrictionSteps t hρ)).h₂) (𝟙 Y) (2 * (d + 1 : ℕ))
      (Category.id_comp _) (by push_cast; ring)
def thom {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) {d : ℕ} (t : Fin d → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (hρ : IsRes (Zer t) ρ) : DerivedArrowOver (𝟙 Y) (2 * d) K P := thomClass n hζ d t hρ
variable {n} {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ)
theorem bet_eq_triangle_comp (t : Γ(Y, ⊤)) {J K P : D Λ Y} (R : Tri J K P) (hρ : IsRes (SectionZeroSet t) R.b) {U : SmallScheme₂} (j : U ⟶ Y)
    [IsOpenImmersion j] (hj : Set.range j = Y.basicOpen t) (hu : IsUnit (fn j t)) {K' : D Λ U} (e : DerivedArrowOver j 0 K' J)
    (he : e.IsCartesianOfDegree) (k : DerivedArrowOver (𝟙 Y) 1 J J) (hk : e.comp k j 1 = (kap n (hζ.fn j) hu K').comp e j 1) :
    kummerGysinArrow n hζ t hρ = R.a.comp (k.comp R.c (𝟙 Y) 2) (𝟙 Y) 2 :=
  (isKummerGysinMap_bet n hζ t hρ).unique ⟨J, R, U, j, inferInstance, hu, K', e, k, rfl, hρ, hj, he, hk, rfl⟩
theorem comp_comm_of_inverse_restriction {g : Y' ⟶ Y} {c : ℤ} {K' P' : D Λ Y'} {K P : D Λ Y} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (φ : DerivedArrowOver g c K' K) (ψ : DerivedArrowOver g c P' P) (w : ψ.comp ρ g c = ρ'.comp φ g c) (b' : DerivedArrowOver (𝟙 Y') (2 * ((0 : ℕ) : ℤ)) K' P')
    (b : DerivedArrowOver (𝟙 Y) (2 * ((0 : ℕ) : ℤ)) K P) (h₁ : b'.comp ρ' (𝟙 Y') 0 = DerivedArrowOver.id K') (h₂ : ρ.comp b (𝟙 Y) 0 = DerivedArrowOver.id P) :
    b'.comp ψ g c = φ.comp b g c := by
  have s1 : ψ.comp (ρ.comp b (𝟙 Y) 0) g c = (ψ.comp ρ g c).comp b g c := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
  have s2 : (ρ'.comp φ g c).comp b g c = ρ'.comp (φ.comp b g c) g c := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  calc b'.comp ψ g c = b'.comp (ψ.comp (DerivedArrowOver.id P) g c) g c := by rw [DerivedArrowOver.comp_id]
    _ = b'.comp (ρ'.comp (φ.comp b g c) g c) g c := by rw [← h₂, s1, w, s2]
    _ = (b'.comp ρ' (𝟙 Y') 0).comp (φ.comp b g c) g c := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = φ.comp b g c := by rw [h₁, DerivedArrowOver.id_comp]
theorem bet_comp_thomClass_succ {g : Y' ⟶ Y} {m : ℤ} {ζ' : Γ(Y', ⊤)} (hζ' : Prim n ζ') (e₁ : ζ' = fn g ζ) {d : ℕ}
    {t : Fin (d + 1) → Γ(Y, ⊤)} {t' : Fin (d + 1) → Γ(Y', ⊤)} (e₂ : ∀ i, t' i = fn g (t i))
    (N : ∀ {K' P' : D Λ Y'} {K P : D Λ Y} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (φ : DerivedArrowOver g m K' K)
      (ψ : DerivedArrowOver g m P' P) (_ : ψ.comp ρ g m = ρ'.comp φ g m) (hρ' : IsRes (Zer (Fin.tail t')) ρ')
      (hρ : IsRes (Zer (Fin.tail t)) ρ), (thomClass n hζ' d _ hρ').comp ψ g (m + 2 * d) =
        φ.comp (thomClass n hζ d _ hρ) g (m + 2 * d))
    {K' P' : D Λ Y'} {K P : D Λ Y} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m P' P)
    (w : ψ.comp ρ g m = ρ'.comp φ g m) (hρ' : IsRes (Zer t') ρ') (D' : zeroSetRestrictionSteps t' ρ') (D : zeroSetRestrictionSteps t ρ) (c : ℤ)
    (hc : m + 2 * (d + 1 : ℕ) = c) :
    ((kummerGysinArrow n hζ' (t' 0) D'.h₁).comp (thomClass n hζ' d _ D'.h₂) (𝟙 Y') (2 * (d + 1 : ℕ)) (Category.id_comp _)
      (by push_cast; ring)).comp ψ g c =
    φ.comp ((kummerGysinArrow n hζ (t 0) D.h₁).comp (thomClass n hζ d _ D.h₂) (𝟙 Y) (2 * (d + 1 : ℕ)) (Category.id_comp _)
      (by push_cast; ring)) g c := by
  obtain ⟨ξ, hξ, -⟩ := IsRes.lift φ D'.h₁ D.h₁ (isClosed_sectionZeroSet _) (sectionZeroSet_subset_preimage (e₂ 0))
  have wb := isKummerGysinMap.nat rfl φ ξ hξ e₁ (e₂ 0) (isKummerGysinMap_bet n hζ' _ D'.h₁) (isKummerGysinMap_bet n hζ _ D.h₁)
  have w2 : ψ.comp D.ρ₂ g m = D'.ρ₂.comp ξ g m := by
    refine (IsRes.lift φ hρ' D.h₁ (isClosed_zer _) fun y hy => sectionZeroSet_subset_preimage (e₂ 0) (hy 0)).unique ?_ ?_
    · calc (ψ.comp D.ρ₂ g m).comp D.ρ₁ g m = ψ.comp (D.ρ₂.comp D.ρ₁ (𝟙 Y) 0) g m := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = ψ.comp ρ g m := by rw [D.w]
        _ = _ := w
    · calc (D'.ρ₂.comp ξ g m).comp D.ρ₁ g m = D'.ρ₂.comp (ξ.comp D.ρ₁ g m) g m := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = D'.ρ₂.comp (D'.ρ₁.comp φ g m) g m := by rw [hξ]
        _ = (D'.ρ₂.comp D'.ρ₁ (𝟙 Y') 0).comp φ g m := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = _ := by rw [D'.w]
  have N' := N ξ ψ w2 D'.h₂ D.h₂
  have hc2 : 2 + (m + 2 * (d : ℤ)) = c := by push_cast at hc; omega
  have hc3 : m + 2 + 2 * (d : ℤ) = c := by omega
  calc _ = (kummerGysinArrow n hζ' (t' 0) D'.h₁).comp ((thomClass n hζ' d _ D'.h₂).comp ψ g (m + 2 * d)) g c :=
        DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = (kummerGysinArrow n hζ' (t' 0) D'.h₁).comp (ξ.comp (thomClass n hζ d _ D.h₂) g (m + 2 * d)) g c := by rw [N']
    _ = ((kummerGysinArrow n hζ' (t' 0) D'.h₁).comp ξ g (m + 2)).comp (thomClass n hζ d _ D.h₂) g c :=
        (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = (φ.comp (kummerGysinArrow n hζ (t 0) D.h₁) g (m + 2)).comp (thomClass n hζ d _ D.h₂) g c := by rw [wb]
    _ = _ := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
theorem thomClass_nat {g : Y' ⟶ Y} {m : ℤ} {ζ' : Γ(Y', ⊤)} (hζ' : Prim n ζ') (e₁ : ζ' = fn g ζ) (d : ℕ) :
    ∀ (t : Fin d → Γ(Y, ⊤)) (t' : Fin d → Γ(Y', ⊤)) (_ : ∀ i, t' i = fn g (t i)) {K' P' : D Λ Y'} {K P : D Λ Y}
      {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m P' P)
      (_ : ψ.comp ρ g m = ρ'.comp φ g m) (hρ' : IsRes (Zer t') ρ') (hρ : IsRes (Zer t) ρ) (c : ℤ)
      (_ : m + 2 * d = c), (thomClass n hζ' d t' hρ').comp ψ g c = φ.comp (thomClass n hζ d t hρ) g c := by
  induction d with
  | zero =>
    intro t t' e₂ K' P' K P ρ' ρ φ ψ w hρ' hρ c hc
    obtain rfl : c = m := by omega
    exact comp_comm_of_inverse_restriction φ ψ w _ _ (exists_inverse_of_isRes_zer t' hρ').choose_spec.1 (exists_inverse_of_isRes_zer t hρ).choose_spec.2
  | succ d ih =>
    intro t t' e₂ K' P' K P ρ' ρ φ ψ w hρ' hρ c hc
    exact bet_comp_thomClass_succ hζ hζ' e₁ e₂ (fun φ ψ w hρ' hρ => ih _ _ (fun i => e₂ i.succ) φ ψ w hρ' hρ _ rfl) φ ψ w hρ'
      (Classical.choice (nonempty_zeroSetRestrictionSteps t' hρ')) (Classical.choice (nonempty_zeroSetRestrictionSteps t hρ)) c hc
section nat
variable {g : Y' ⟶ Y} {m : ℤ} {K' P' : D Λ Y'} {K P : D Λ Y} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
  (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m P' P) (w : ψ.comp ρ g m = ρ'.comp φ g m) {ζ' : Γ(Y', ⊤)} (hζ' : Prim n ζ')
  (e₁ : ζ' = fn g ζ)
include w e₁
theorem bet_naturality {t : Γ(Y, ⊤)} {t' : Γ(Y', ⊤)} (e₂ : t' = fn g t) (hρ' : IsRes (SectionZeroSet t') ρ') (hρ : IsRes (SectionZeroSet t) ρ) :
    (kummerGysinArrow n hζ' t' hρ').comp ψ g (m + 2) = φ.comp (kummerGysinArrow n hζ t hρ) g (m + 2) :=
  isKummerGysinMap.nat rfl φ ψ w e₁ e₂ (isKummerGysinMap_bet n hζ' t' hρ') (isKummerGysinMap_bet n hζ t hρ)
theorem thom_nat {d : ℕ} {t : Fin d → Γ(Y, ⊤)} {t' : Fin d → Γ(Y', ⊤)} (e₂ : ∀ i, t' i = fn g (t i))
    (hρ' : IsRes (Zer t') ρ') (hρ : IsRes (Zer t) ρ) :
    (thom n hζ' t' hρ').comp ψ g (m + 2 * d) = φ.comp (thom n hζ t hρ) g (m + 2 * d) :=
  thomClass_nat hζ hζ' e₁ d t t' e₂ φ ψ w hρ' hρ _ rfl
end nat
theorem thom_zero (t : Fin 0 → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes (Zer t) ρ) :
    (thom n hζ t hρ).comp ρ (𝟙 Y) 0 = DerivedArrowOver.id K ∧ ρ.comp (thom n hζ t hρ) (𝟙 Y) 0 = DerivedArrowOver.id P :=
  (exists_inverse_of_isRes_zer t hρ).choose_spec
theorem thom_succ {d : ℕ} (t : Fin (d + 1) → Γ(Y, ⊤)) {K P₁ P : D Λ Y} {ρ₁ : DerivedArrowOver (𝟙 Y) 0 P₁ K} {ρ₂ : DerivedArrowOver (𝟙 Y) 0 P P₁}
    (h₁ : IsRes (SectionZeroSet (t 0)) ρ₁) (h₂ : IsRes (Zer (Fin.tail t)) ρ₂) (h : IsRes (Zer t) (ρ₂.comp ρ₁ (𝟙 Y) 0)) :
    thom n hζ t h = (kummerGysinArrow n hζ (t 0) h₁).comp (thom n hζ (Fin.tail t) h₂) (𝟙 Y) (2 * (d + 1 : ℕ))
      (Category.id_comp _) (by push_cast; ring) := by
  have hf : ∀ x : Γ(Y, ⊤), x = fn (𝟙 Y) x := fun x => by simp [fn]
  have := bet_comp_thomClass_succ (m := 0) (g := 𝟙 Y) hζ hζ (hf ζ) (t := t) (t' := t) (fun i => hf _)
    (fun φ ψ w hρ' hρ => thomClass_nat hζ hζ (hf ζ) d _ _ (fun i => hf _) φ ψ w hρ' hρ _ rfl)
    (DerivedArrowOver.id K) (DerivedArrowOver.id P) (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) h (Classical.choice (nonempty_zeroSetRestrictionSteps t h))
    ⟨P₁, ρ₁, ρ₂, h₁, h₂, rfl⟩ (2 * (d + 1 : ℕ)) (by omega)
  rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at this
  exact this
theorem smul_bet_pow_eq_bet (a : ℕ) (ha : Prim n (ζ ^ a)) (t : Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (hρ : IsRes (SectionZeroSet t) ρ) : (a : Λ) • kummerGysinArrow n ha t hρ = kummerGysinArrow n hζ t hρ := by
  obtain ⟨J, R, U, j, _, hu, A, e, k, rfl, -, hj, he, hk, hb⟩ := isKummerGysinMap_bet n hζ t hρ
  rw [hb]
  have hs : IsSub (SectionZeroSet t) R.a := R.isSub_iff_isRes.2 hρ
  have heE : e.IsExt0 := ⟨he, by rw [hj]; exact hs.1⟩
  obtain ⟨k₂, hk₂, -⟩ := existsUnique_extension_comp_eq heE (kap n (ha.fn j) hu A)
  rw [bet_eq_triangle_comp ha t R hρ j hj hu e he k₂ hk₂]
  have ep : fn j (ζ ^ a) = (fn j ζ) ^ a := map_pow j.appTop.hom ζ a
  have ha' : Prim n ((fn j ζ) ^ a) := ep ▸ ha.fn j
  have hkk : (a : Λ) • k₂ = k := (existsUnique_extension_comp_eq heE (kap n (hζ.fn j) hu A)).unique (by
    rw [DerivedArrowOver.comp_smul, hk₂, ← DerivedArrowOver.smul_comp, kap_congr_root ep (ha.fn j) ha' hu A, kap_pow (hζ.fn j) hu a ha' A]) hk
  rw [← hkk, DerivedArrowOver.smul_comp, DerivedArrowOver.comp_smul]
theorem thom_pow (a : ℕ) (ha : Prim n (ζ ^ a)) {d : ℕ} (t : Fin d → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (hρ : IsRes (Zer t) ρ) : ((a : Λ) ^ d) • thom n ha t hρ = thom n hζ t hρ := by
  induction d generalizing K P ρ with
  | zero =>
    rw [pow_zero, one_smul]
    have hc : ρ.IsCartesianOfDegree := isCartesianOfDegree_of_isRes_univ (fun y i => i.elim0) hρ
    refine (hc.bij (𝟙 Y) (𝟙 Y) (by simp) _ 0 (by omega) K).1 ?_
    simp only
    rw [(thom_zero ha t hρ).1, (thom_zero hζ t hρ).1]
  | succ d ih =>
    obtain ⟨⟨P₁, ρ₁, ρ₂, h₁, h₂, rfl⟩⟩ := nonempty_zeroSetRestrictionSteps t hρ
    rw [thom_succ ha t h₁ h₂ hρ, thom_succ hζ t h₁ h₂ hρ, ← smul_bet_pow_eq_bet hζ a ha _ h₁, ← ih _ h₂, DerivedArrowOver.smul_comp,
      DerivedArrowOver.comp_smul, smul_smul, pow_succ']
end bet
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}
def PerfOn (T : Set X) {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) : Prop :=
  ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b], VanOn B Tᶜ → ∀ (i m : ℤ) (h : m + i = e),
    Function.Bijective fun v : DerivedArrowOver (𝟙 X) m J B => (t ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology B i))
def IsChart {V S : SmallScheme₂} (f : V ⟶ S) {d : ℕ} (h : Fin d → Γ(V, ⊤)) : Prop :=
  ∃ (A : SmallScheme₂) (a : A ⟶ S) (t : Fin d → Γ(A, ⊤)) (c : V ⟶ A), IsAff a t ∧ Etale c ∧ c ≫ a = f ∧ ∀ i, fn c (t i) = h i
def cn {κ : Type} [Field κ] (f : X ⟶ Sp κ) (a : κ) : Γ(X, ⊤) := fn f ((Scheme.ΓSpecIso (.of κ)).inv a)
theorem Prim.cn {κ : Type} [Field κ] {n : ℕ} {ζ : κ} (h : Prim n ζ) (f : X ⟶ Sp κ) : Prim n (cn f ζ) :=
  (h.map (Scheme.ΓSpecIso (.of κ)).inv.hom).fn f
def IsPtCl (n : ℕ) [Tor Λ n] {κ : Type} [Field κ] {ζ : κ} (hζ : Prim n ζ) {j : U ⟶ X} (f : X ⟶ Sp κ) {J : D Λ X}
    (e : DerivedArrowOver j 0 (done Λ U) J) {V : SmallScheme₂} (v : V ⟶ U) {d : ℕ} (h : Fin d → Γ(V, ⊤)) (x : Sp κ ⟶ V)
    (w : EtaleHypercohomology J (2 * d)) : Prop :=
  IsOpenImmersion v ∧ x ≫ v ≫ j ≫ f = 𝟙 _ ∧ IsChart (v ≫ j ≫ f) h ∧ Zer h = Set.range x ∧
  ∃ (P : D Λ V) (ρ : DerivedArrowOver (𝟙 V) 0 P (done Λ V)) (hρ : IsRes (Zer h) ρ) (P' : D Λ X) (e' : DerivedArrowOver (v ≫ j) 0 P P')
    (b : DerivedArrowOver (𝟙 X) (2 * d) J P') (c : EtaleHypercohomology P' 0), e'.IsCartesianOfDegree ∧ VanOn P' (Set.range (x ≫ v ≫ j))ᶜ ∧
    ((DerivedArrowOver.u v).comp e (v ≫ j) 0).comp b (v ≫ j) (2 * d) =
      (thom n (hζ.cn (v ≫ j ≫ f)) h hρ).comp e' (v ≫ j) (2 * d) ∧ e'.act c 0 = ρ ∧ w = b.act c (2 * d)
def Norm (n : ℕ) [Tor Λ n] {κ : Type} [Field κ] {ζ : κ} (hζ : Prim n ζ) {j : U ⟶ X} (f : X ⟶ Sp κ) {J : D Λ X}
    (e : DerivedArrowOver j 0 (done Λ U) J) (d : ℕ) (t : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ) : Prop :=
  ∀ ⦃V : SmallScheme₂⦄ (v : V ⟶ U) (h : Fin d → Γ(V, ⊤)) (x : Sp κ ⟶ V) (w : EtaleHypercohomology J (2 * d)), IsPtCl n hζ f e v h x w → t w = 1
def TrLe {κ : Type} [Field κ] (f : X ⟶ Sp κ) (T : Set X) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
    Set.range x ⊆ T → Algebra.trdeg κ Ω ≤ d
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem ind_exists_chart_at {κ : Type} [Field κ] [IsAlgClosed κ] {U : SmallScheme₂} {d : ℕ} (g : U ⟶ Sp κ)
    [SmoothOfRelativeDimension d g] (x : Sp κ ⟶ U) (hx : x ≫ g = 𝟙 _) :
    ∃ (V : SmallScheme₂) (v : V ⟶ U) (_ : IsOpenImmersion v) (_ : IsAffine V) (h : Fin d → Γ(V, ⊤)) (y : Sp κ ⟶ V),
      y ≫ v = x ∧ IsChart (v ≫ g) h ∧ Zer h = Set.range y := by
  obtain ⟨A, a, t, hA⟩ := exists_isAff (Sp κ) (Fin d)
  let o : Sp κ := IsLocalRing.closedPoint κ
  have ho : ∀ w : Sp κ, w = o := fun w => Subsingleton.elim _ _
  obtain ⟨U₀, e, hxU₀, -, he, hea⟩ := exists_chart g hA (x o)
  have hr : Set.range x ⊆ Set.range U₀.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι, ho w]; exact hxU₀
  let y₀ := IsOpenImmersion.lift U₀.ι x hr
  have hy₀ : y₀ ≫ U₀.ι = x := IsOpenImmersion.lift_fac _ _ _
  let p := y₀ ≫ e
  have hp : p ≫ a = 𝟙 _ := by
    simp only [p, Category.assoc, hea]; rw [← Category.assoc, hy₀, hx]
  let t' : Fin d → Γ(A, ⊤) := fun i => t i - fn a (fn p (t i))
  have hA' : IsAff a t' := ind_isAff_shift hA _
  have hp0 : ∀ i, fn p (t' i) = 0 := fun i => by
    simp only [t']; rw [ind_fn_sub, ← ind_fn_comp, hp, ind_fn_id, sub_self]
  have hZ : Zer t' = Set.range p := zer_eq_range_of_section hA' hp hp0
  have hmem : y₀ o ∈ e ⁻¹' {p o} := by simp [p, ind_comp_apply]
  haveI := (e.isDiscrete_preimage_singleton (p o)).to_subtype
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨y₀ o, hmem⟩} : Set (e ⁻¹' {p o})))
  have hyO : y₀ o ∈ O := by
    have : (⟨y₀ o, hmem⟩ : e ⁻¹' {p o}) ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
    exact this
  obtain ⟨_, ⟨(W : U₀.toScheme.Opens), hW, rfl⟩, hyW, hWO⟩ := U₀.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hyO hO
  have hr' : Set.range y₀ ⊆ Set.range W.ι := by
    rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι, ho w]; exact hyW
  let y := IsOpenImmersion.lift W.ι y₀ hr'
  have hy : y ≫ W.ι = y₀ := IsOpenImmersion.lift_fac _ _ _
  haveI : IsAffine W.toScheme := hW
  let c := W.ι ≫ e
  refine ⟨W.toScheme, W.ι ≫ U₀.ι, inferInstance, inferInstance, fun i => fn c (t' i), y, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hy, hy₀]
  · exact ⟨A, a, t', c, hA', inferInstance, by simp only [c, Category.assoc, hea], fun i => rfl⟩
  · rw [zer_fn_eq_preimage, hZ]
    ext z
    simp only [Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨w, hw⟩
      have h1 : W.ι z ∈ e ⁻¹' {p o} := by
        show e (W.ι z) = p o
        rw [← ind_comp_apply, ← hw, ho w]
      have h2 : W.ι z ∈ O := by
        apply hWO
        have : W.ι z ∈ Set.range W.ι := ⟨z, rfl⟩
        rwa [Scheme.Opens.range_ι] at this
      have h3 : (⟨W.ι z, h1⟩ : e ⁻¹' {p o}) ∈ Subtype.val ⁻¹' O := h2
      rw [hOe] at h3
      have h4 : W.ι z = W.ι (y o) := by
        rw [← ind_comp_apply, hy]; exact congrArg Subtype.val h3
      exact ⟨o, (W.ι.isOpenEmbedding.injective h4).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, by rw [← ind_comp_apply]; simp only [c, ← Category.assoc, hy]; rfl⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y V : SmallScheme₂}

theorem ind_thom_comp {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) {d : ℕ} (t : Fin d → Γ(Y, ⊤)) {K P₁ P₂ : D Λ Y}
    {ρ₁ : DerivedArrowOver (𝟙 Y) 0 P₁ K} {ρ₂ : DerivedArrowOver (𝟙 Y) 0 P₂ K} (h₁ : IsRes (Zer t) ρ₁) (h₂ : IsRes (Zer t) ρ₂)
    (ψ : DerivedArrowOver (𝟙 Y) 0 P₁ P₂) (w : ψ.comp ρ₂ (𝟙 Y) 0 = ρ₁) :
    (thom n hζ t h₁).comp ψ (𝟙 Y) (2 * d) = thom n hζ t h₂ := by
  have := thom_nat hζ (DerivedArrowOver.id K) ψ (by rw [w, DerivedArrowOver.comp_id]) hζ (by simp [fn]) (fun i => by simp [fn]) h₁ h₂
  have := ind_comp_congr _ _ _ _ rfl (zero_add _) _ _ _ _ (by simp) (by simp) (by simp) (by simp) this
  rw [this, DerivedArrowOver.id_comp]

theorem ind_exists_data {κ : Type} [Field κ] (g : V ⟶ X) [IsOpenImmersion g] (x : Sp κ ⟶ V)
    [IsClosedImmersion x] [IsClosedImmersion (x ≫ g)] :
    ∃ (P : D Λ V) (ρ : DerivedArrowOver (𝟙 V) 0 P (done Λ V)) (_ : IsRes (Set.range x) ρ) (P' : D Λ X) (e' : DerivedArrowOver g 0 P P')
      (c : EtaleHypercohomology P' 0), e'.IsCartesianOfDegree ∧ VanOn P' (Set.range (x ≫ g))ᶜ ∧ e'.act c 0 = ρ := by
  obtain ⟨P', φ', -, hφ'⟩ := DerivedArrowOver.exists_push (x ≫ g) (done Λ (Sp κ)) 0
  have he' := DerivedArrowOver.cart_isCartesianOfDegree g P'
  obtain ⟨φV, hφV⟩ := (he'.bij x (x ≫ g) rfl 0 0 (by simp) _).2 φ'
  have hpV : φV.IsPush := baseChangeAlong_etale (x ≫ g) g φV φ' (DerivedArrowOver.id _) (DerivedArrowOver.cartesianArrow g P')
    ⟨ind_isPullback_mono x g, DerivedArrowOver.id_isCartesianOfDegree _, he',
      ind_comp_congr _ _ _ _ (Category.id_comp _).symm rfl _ _ _ _ _ _ _ _ (hφV.trans (DerivedArrowOver.id_comp _).symm)⟩
    ⟨0, inferInstance⟩ hφ'
  obtain ⟨ρ, hρ⟩ := (hpV 0 0 (by simp) (done Λ V)).2 (DerivedArrowOver.u x)
  obtain ⟨c, hc⟩ := (hφ' 0 0 (by simp) (done Λ X)).2 (DerivedArrowOver.u (x ≫ g))
  beta_reduce at hφV hρ hc
  refine ⟨_, ρ, isRes_of_push (DerivedArrowOver.cst_isCartesianOfDegree _) hpV hρ, P', DerivedArrowOver.cartesianArrow g P', c, he', DerivedArrowOver.IsPush.vanOn_closed hφ', ?_⟩
  apply (hpV 0 0 (by simp) (done Λ V)).1
  beta_reduce
  rw [hρ]
  apply ((DerivedArrowOver.cst_isCartesianOfDegree (f := g) _).bij x (x ≫ g) rfl 0 0 (by simp) _).1
  beta_reduce
  rw [DerivedArrowOver.comp_assoc φV _ (DerivedArrowOver.u g) (ef := x) (fg := g) (efg := x ≫ g) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.act_comp_u _ c (by simp),
    ← DerivedArrowOver.comp_assoc φV _ c (ef := x ≫ g) (fg := g) (efg := x ≫ g) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hφV, hc, DerivedArrowOver.cst_comp _ rfl]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ

omit [IsAlgClosed κ] in
theorem bdd_of_isExt0 (he : e.IsExt0) : Bdd J := ind_bdd j (fun _ h => h) he.1 he.2 ⟨0, inferInstance⟩

omit [IsAlgClosed κ] in
theorem ind_exists_ptCl (he : e.IsExt0) {V : SmallScheme₂} (v : V ⟶ U) [IsOpenImmersion v] (h : Fin d → Γ(V, ⊤))
    (x : Sp κ ⟶ V) (hx : x ≫ v ≫ j ≫ f = 𝟙 _) (hh : IsChart (v ≫ j ≫ f) h) (hz : Zer h = Set.range x) :
    ∃! w, IsPtCl (l ^ k) hζ f e v h x w := by
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id (v ≫ j ≫ f) x hx
  have : IsClosedImmersion (x ≫ v ≫ j) :=
    isClosedImmersion_of_comp_eq_id f (x ≫ v ≫ j) (by simp only [Category.assoc]; exact hx)
  have hJ : Bdd J := bdd_of_isExt0 he
  obtain ⟨P, ρ, hρ, P', e', c, he', hv', hc⟩ := ind_exists_data (Λ := Λ) (v ≫ j) x
  have hρ' : IsRes (Zer h) ρ := by rw [hz]; exact hρ
  have hE : ((DerivedArrowOver.u v).comp e (v ≫ j) 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) he.1 rfl (by simp)
  have hT : IsClosed (Set.range (x ≫ v ≫ j)) := (x ≫ v ≫ j).isClosedEmbedding.isClosed_range
  have hr : Set.range (x ≫ v ≫ j) ⊆ Set.range (v ≫ j) := by
    rintro _ ⟨p, rfl⟩; exact ⟨x p, by simp⟩
  have hg : ∀ y : GPt X, y.pt ∈ Set.range (x ≫ v ≫ j) → ∃! z : Sp y.Ω ⟶ V, z ≫ (v ≫ j) = y.x :=
    fun y hy => ind_lift_open _ y (hr hy)
  obtain ⟨b, hb, -⟩ := excision hT hg hv' hJ he' hE (2 * d) (thom (l ^ k) (hζ.cn (v ≫ j ≫ f)) h hρ')
  refine ⟨b.act c (2 * d), ⟨inferInstance, hx, hh, hz, P, ρ, hρ', P', e',
    b, c, he', hv', hb, hc, rfl⟩, ?_⟩
  rintro w ⟨-, -, -, -, P₂, ρ₂, hρ₂, P'₂, e'₂, b₂, c₂, he'₂, hv'₂, hb₂, hc₂, rfl⟩
  exact ind_uniq (v ≫ j) (isClosed_zer₂ h) hT hr _ hE hJ hρ₂ hρ' _ _
    (fun ψ w => ind_thom_comp (hζ.cn (v ≫ j ≫ f)) h hρ' hρ₂ ψ w) he'₂ he' hv'₂ hv' hb₂ hb hc₂ hc

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
theorem exists_isProper_isPullback_baseChange {S Z Y W : SmallScheme₂} {g : Z ⟶ S} {h : Y ⟶ S} [IsProper g] [IsProper h] (hg : UniversalPushforwardBaseChange Λ g)
    (hh : UniversalPushforwardBaseChange Λ h) (w : W ⟶ Z) [IsOpenImmersion w] [QuasiCompact w] (c : W ⟶ Y) (hw : w ≫ g = c ≫ h) :
    ∃ (Zb : SmallScheme₂) (j' : W ⟶ Zb) (p : Zb ⟶ Z) (q : Zb ⟶ Y), IsOpenImmersion j' ∧ QuasiCompact j' ∧
      IsPullback j' (𝟙 W) p w ∧ j' ≫ q = c ∧ UniversalPushforwardBaseChange Λ p ∧ UniversalPushforwardBaseChange Λ q ∧ IsProper q := by
  set γ : W ⟶ pullback g h := pullback.lift w c hw with hγ
  have e1 : γ ≫ pullback.fst g h = w := pullback.lift_fst _ _ _
  have e2 : γ ≫ pullback.snd g h = c := pullback.lift_snd _ _ _
  have : IsImmersion (γ ≫ pullback.fst g h) := by rw [e1]; infer_instance
  have : IsImmersion γ := .of_comp γ (pullback.fst g h)
  have : QuasiCompact (γ ≫ pullback.fst g h) := by rw [e1]; infer_instance
  have : QuasiCompact γ := .of_comp γ (pullback.fst g h)
  have hp : UniversalPushforwardBaseChange Λ (γ.imageι ≫ pullback.fst g h) :=
    UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (hh.bc (IsPullback.of_hasPullback g h).flip)
  have hq : UniversalPushforwardBaseChange Λ (γ.imageι ≫ pullback.snd g h) :=
    UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (hg.bc (IsPullback.of_hasPullback g h))
  refine ⟨γ.image, γ.toImage, γ.imageι ≫ pullback.fst g h, γ.imageι ≫ pullback.snd g h, inferInstance, inferInstance,
    ?_, ?_, hp, hq, inferInstance⟩
  · apply isPullback_of_isDominant_of_universallyClosed
    rw [Scheme.Hom.toImage_imageι_assoc, e1, Category.id_comp]
  · rw [Scheme.Hom.toImage_imageι_assoc, e2]
theorem fn_comp_apply (a : X ⟶ Y) (b : Y ⟶ Z) (u : Γ(Z, ⊤)) : fn (a ≫ b) u = fn a (fn b u) := rfl
theorem fn_id_apply₂ (u : Γ(X, ⊤)) : fn (𝟙 X) u = u := by show (𝟙 X : X ⟶ X).appTop u = u; simp
theorem fn_map_sub (p : X ⟶ Y) (a b : Γ(Y, ⊤)) : fn p (a - b) = fn p a - fn p b := map_sub p.appTop.hom a b
theorem exists_etale_of_isChart {U A S : SmallScheme₂} {d : ℕ} {a : A ⟶ S} {t : Fin d → Γ(A, ⊤)} (ha : IsAff a t) {g : U ⟶ S}
    {h : Fin d → Γ(U, ⊤)} (hh : IsChart g h) : ∃ c : U ⟶ A, Etale c ∧ c ≫ a = g := by
  obtain ⟨A', a', t', c, ha', hc, w, -⟩ := hh
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := ha A' a' t'
  obtain ⟨ψ, ⟨h3, h4⟩, -⟩ := ha' A a t
  have : IsIso φ := ⟨ψ, (ha' A' a' t').unique ⟨by rw [Category.assoc, h3, h1], fun i => by rw [fn_comp_apply, h4, h2]⟩
      ⟨by simp, fun i => fn_id_apply₂ _⟩,
    (ha A a t).unique ⟨by rw [Category.assoc, h1, h3], fun i => by rw [fn_comp_apply, h2, h4]⟩
      ⟨by simp, fun i => fn_id_apply₂ _⟩⟩
  exact ⟨c ≫ φ, inferInstance, by rw [Category.assoc, h1, w]⟩
theorem isAff_sub_fn {A S : SmallScheme₂} {ι : Type} {a : A ⟶ S} {t : ι → Γ(A, ⊤)} (ha : IsAff a t) (s : ι → Γ(S, ⊤)) :
    IsAff a fun i => t i - fn a (s i) := by
  intro T g u
  obtain ⟨φ, ⟨h1, h2⟩, hu⟩ := ha T g fun i => u i + fn g (s i)
  refine ⟨φ, ⟨h1, fun i => by rw [fn_map_sub, h2, ← fn_comp_apply, h1]; simp⟩, fun ψ ⟨h3, h4⟩ => hu ψ ⟨h3, fun i => ?_⟩⟩
  have := h4 i
  rw [fn_map_sub, ← fn_comp_apply, h3] at this
  rw [← this]; simp
theorem fn_eq_zero_of_notMem_basicOpen {T A : SmallScheme₂} [IsReduced T] (p : T ⟶ A) (u : Γ(A, ⊤)) (h : ∀ z, p z ∉ A.basicOpen u) :
    fn p u = 0 := by
  have e : p ⁻¹ᵁ A.basicOpen u = ⊥ := by ext z; exact ⟨fun hz => (h z hz).elim, fun hz => by simp at hz⟩
  rw [Scheme.preimage_basicOpen_top] at e
  exact (AlgebraicGeometry.basicOpen_eq_bot_iff _).1 e
theorem zeroSet_sub_fn_eq_range_section {A S : SmallScheme₂} {ι : Type} {f : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff f t) (σ : S ⟶ A)
    (hσ : σ ≫ f = 𝟙 S) (s : ι → Γ(S, ⊤)) (hs : ∀ i, fn σ (t i) = s i) :
    Zer (fun i => t i - fn f (s i)) = Set.range σ := by
  ext y; constructor
  · intro hy
    let p := A.fromSpecResidueField y
    have h0 : ∀ i, fn p (t i - fn f (s i)) = 0 := fun i =>
      fn_eq_zero_of_notMem_basicOpen p _ (fun z => by rw [Scheme.fromSpecResidueField_apply]; exact hy i)
    obtain ⟨a, -, ha⟩ := h _ (p ≫ f) (fun i => fn (p ≫ f) (s i))
    have e1 : p = a := ha p ⟨rfl, fun i => by
      have := h0 i; rw [fn_map_sub, sub_eq_zero] at this; rw [this, fn_comp_apply]⟩
    have e2 : (p ≫ f) ≫ σ = a := ha _ ⟨by rw [Category.assoc, hσ, Category.comp_id], fun i => by
      rw [fn_comp_apply, hs, fn_comp_apply]⟩
    refine ⟨(p ≫ f) (IsLocalRing.closedPoint _), ?_⟩
    show ((p ≫ f) ≫ σ) (IsLocalRing.closedPoint _) = y
    rw [e2, ← e1]; exact Scheme.fromSpecResidueField_apply y _
  · rintro ⟨z, rfl⟩ i hz
    have : z ∈ σ ⁻¹ᵁ A.basicOpen (t i - fn f (s i)) := hz
    rw [Scheme.preimage_basicOpen_top] at this
    have e : σ.appTop (t i - fn f (s i)) = 0 := by
      show fn σ (t i - fn f (s i)) = 0
      rw [fn_map_sub, hs, ← fn_comp_apply, hσ]; show s i - (𝟙 S : S ⟶ S).appTop (s i) = 0; simp
    rw [e, Scheme.basicOpen_zero] at this
    exact this
theorem isClosed_zeroSet_family {ι : Type} (t : ι → Γ(Y, ⊤)) : IsClosed (Zer t) := by
  have : Zer t = ⋂ i, ((Y.basicOpen (t i) : Set Y))ᶜ := by ext y; simp [Zer]
  rw [this]; exact isClosed_iInter fun i => (Y.basicOpen (t i)).isOpen.isClosed_compl
theorem zeroSet_fn_eq_preimage {ι : Type} (g : X ⟶ Y) (t : ι → Γ(Y, ⊤)) : Zer (fun i => fn g (t i)) = g ⁻¹' Zer t := by
  ext x
  simp only [Zer, Set.mem_ofPred_eq, Set.mem_preimage]
  refine forall_congr' fun i => not_congr ?_
  rw [← Scheme.preimage_basicOpen_top]; rfl
theorem isClosedImmersion_of_section {S : SmallScheme₂} (y : S ⟶ X) (f : X ⟶ S) [IsSeparated f] (h : y ≫ f = 𝟙 S) : IsClosedImmersion y := by
  have : IsClosedImmersion (y ≫ f) := by rw [h]; infer_instance
  exact .of_comp y f
theorem exists_nhds_isolated_in_fibre_of_etale {U A S : SmallScheme₂} (c : U ⟶ A) [Etale c] (y : S ⟶ U) [IsClosedImmersion (y ≫ c)] :
    ∃ (V : SmallScheme₂) (v : V ⟶ U) (_ : IsOpenImmersion v) (y₀ : S ⟶ V), y₀ ≫ v = y ∧
      (v ≫ c) ⁻¹' Set.range (y ≫ c) = Set.range y₀ := by
  let s : S ⟶ pullback c (y ≫ c) := pullback.lift y (𝟙 S) (by simp)
  have h1 : s ≫ pullback.fst _ _ = y := pullback.lift_fst _ _ _
  have h2 : s ≫ pullback.snd _ _ = 𝟙 S := pullback.lift_snd _ _ _
  have : Etale (s ≫ pullback.snd _ _) := by rw [h2]; infer_instance
  have : Etale s := Etale.of_comp s (pullback.snd _ _)
  have ho : IsOpen (Set.range s) := s.isOpenMap.isOpen_range
  obtain ⟨O, hO, hO'⟩ := (pullback.fst c (y ≫ c)).isEmbedding.isInducing.isOpen_iff.1 ho
  let O' : U.Opens := ⟨O, hO⟩
  have hr : Set.range y ⊆ Set.range O'.ι := by
    rintro _ ⟨z, rfl⟩
    have : s z ∈ pullback.fst c (y ≫ c) ⁻¹' O := by rw [hO']; exact ⟨z, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, h1] at this
    rw [Scheme.Opens.range_ι]; exact this
  have hl := IsOpenImmersion.lift_fac O'.ι y hr
  refine ⟨O', O'.ι, inferInstance, IsOpenImmersion.lift O'.ι y hr, hl, ?_⟩
  ext z; constructor
  · intro hz
    have : O'.ι z ∈ Set.range (pullback.fst c (y ≫ c)) := by
      rw [Scheme.Pullback.range_fst]; simpa using hz
    obtain ⟨u, hu⟩ := this
    have : u ∈ Set.range s := by rw [← hO', Set.mem_preimage, hu]; exact z.2
    obtain ⟨r, rfl⟩ := this
    refine ⟨r, O'.ι.isOpenEmbedding.injective ?_⟩
    rw [← hu, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h1, hl]
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, hl]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem PerfOn.perfOn_mono {S T : Set X} {J : D Λ X} {e₀ : ℤ} {t : EtaleHypercohomology J e₀ →ₗ[Λ] Λ} (hP : PerfOn S t) (hT : T ⊆ S) :
    PerfOn T t := fun B a b _ _ hB => hP B a b (fun x hx => hB x (fun h => hx (hT h)))

theorem perfOn_range_of_act_eq {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} [IsOpenImmersion jW] {g : W ⟶ W'}
    {hg : g ≫ jW' = jW} {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'} (he' : e'.IsCartesianOfDegree)
    {e : DerivedArrowOver jW 0 (done Λ W) J} (he : e.IsExt0) {κ : DerivedArrowOver (𝟙 X) 0 J' J} (hκ : IsKap g hg e' e κ) {e₀ : ℤ}
    {t : EtaleHypercohomology J e₀ →ₗ[Λ] Λ} {t' : EtaleHypercohomology J' e₀ →ₗ[Λ] Λ} (ht : ∀ c, t' (κ.act c e₀ (zero_add _)) = t c)
    (hP : PerfOn (Set.range jW) t) : PerfOn (Set.range jW) t' := by
  intro B a b _ _ hB i m h
  have hb := bijective_comp_of_isKap_of_vanOn he' he hκ hB m
  have hf := hP B a b hB i m h
  have : ((fun v' : DerivedArrowOver (𝟙 X) m J' B => (t' ∘ₗ v'.actLinearMap i e₀ h : Module.Dual Λ (EtaleHypercohomology B i))) ∘
      fun v : DerivedArrowOver (𝟙 X) m J B => κ.comp v (𝟙 X) m (by simp) (by omega)) =
      fun v : DerivedArrowOver (𝟙 X) m J B => (t ∘ₗ v.actLinearMap i e₀ h : Module.Dual Λ (EtaleHypercohomology B i)) := by
    funext v; ext c
    simp only [Function.comp_apply, LinearMap.coe_comp, DerivedArrowOver.actLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← DerivedArrowOver.act_act (ef := 𝟙 X) κ v c (by simp) h (zero_add _) (zero_add _), ht]
  rw [← this] at hf
  exact (Function.Bijective.of_comp_iff _ hb).1 hf

theorem thom_congr_prim {Y : SmallScheme₂} {n : ℕ} [Tor Λ n] {ζ ζ' : Γ(Y, ⊤)} (hz : ζ = ζ') (hζ : Prim n ζ) (hζ' : Prim n ζ')
    {d : ℕ} (t : Fin d → Γ(Y, ⊤)) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (hρ : IsRes (Zer t) ρ) :
    thom n hζ t hρ = thom n hζ' t hρ := by
  subst hz; rfl

theorem hasPerfectNormalisedTrace_pointClass_kap {n : ℕ} [Tor Λ n] {κ' : Type} [Field κ'] {ζ : κ'} (hζ : Prim n ζ) (f : X ⟶ Sp κ')
    {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} {g : W ⟶ W'} [IsOpenImmersion g] {hg : g ≫ jW' = jW}
    {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'} {e : DerivedArrowOver jW 0 (done Λ W) J} {κ : DerivedArrowOver (𝟙 X) 0 J' J}
    (hκ : IsKap g hg e' e κ) {V : SmallScheme₂} {v : V ⟶ W} {d : ℕ} {h : Fin d → Γ(V, ⊤)} {x : Sp κ' ⟶ V}
    {w : EtaleHypercohomology J (2 * d)} (H : IsPtCl n hζ f e v h x w) :
    IsPtCl n hζ f e' (v ≫ g) h x (κ.act w (2 * d) (zero_add _)) := by
  subst hg
  obtain ⟨hv, hx, hch, hz, P, ρ, hρ, P', e₀, b, c, he₀, hvan, heq, hact, hw⟩ := H
  have hvg : IsOpenImmersion (v ≫ g) := by have := hv; infer_instance
  refine ⟨hvg, by simpa using hx, by simpa using hch, hz, P, ρ, hρ, P',
    (DerivedArrowOver.id P).comp e₀ _ 0 (by simp), κ.comp b (𝟙 X) (2 * d) (by simp) (by simp), c, ?_, by simpa using hvan,
    ?_, ?_, ?_⟩
  · exact (DerivedArrowOver.id_isCartesianOfDegree P).comp he₀ _ _
  · rw [thom_congr_prim (show cn ((v ≫ g) ≫ jW' ≫ f) ζ = cn (v ≫ (g ≫ jW') ≫ f) ζ by simp) _
      (hζ.cn (v ≫ (g ≫ jW') ≫ f))]
    rw [← u_comp_u₂ v g]
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u v) (DerivedArrowOver.u g) e' (fg := g ≫ jW') (b := 0) rfl rfl rfl (zero_add 0) (zero_add 0)
      (zero_add 0)]
    rw [← DerivedArrowOver.comp_assoc ((DerivedArrowOver.u v).comp ((DerivedArrowOver.u g).comp e' (g ≫ jW') 0 rfl) ((v ≫ g) ≫ jW') 0 (by simp)) κ b
      (ef := (v ≫ g) ≫ jW') (a := 0) (by simp) (by simp) (by simp) (zero_add 0) (zero_add _) (zero_add _)]
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u v) ((DerivedArrowOver.u g).comp e' (g ≫ jW') 0 rfl) κ (fg := g ≫ jW') (b := 0) (by simp) (by simp)
      (by simp) (zero_add 0) (zero_add 0) (zero_add 0)]
    rw [hκ]
    rw [← DerivedArrowOver.comp_assoc (thom n (hζ.cn (v ≫ (g ≫ jW') ≫ f)) h hρ) (DerivedArrowOver.id P) e₀ (ef := 𝟙 V) (a := 2 * (d : ℤ))
      (by simp) (by simp) (by simp) (add_zero _) (zero_add 0) (add_zero _), DerivedArrowOver.comp_id]
    have key : ∀ (γ : V ⟶ X) (_ : γ = v ≫ g ≫ jW') h1 h2 h3 h4 h5 h6,
        ((DerivedArrowOver.u v).comp e γ 0 h1 h2).comp b γ (2 * d) h3 h4 =
          (thom n (hζ.cn (v ≫ (g ≫ jW') ≫ f)) h hρ).comp e₀ γ (2 * d) h5 h6 := by
      intro γ hγ; subst hγ; intros; exact heq
    exact key _ (Category.assoc _ _ _) _ _ _ _ _ _
  · rw [← DerivedArrowOver.act_act (ef := (v ≫ g) ≫ jW') (DerivedArrowOver.id P) e₀ c (by simp) (zero_add 0) (zero_add 0) (zero_add 0), DerivedArrowOver.act_id_map,
      DerivedArrowOver.id_comp, hact]
  · rw [hw, DerivedArrowOver.act_act (ef := 𝟙 X) κ b c (by simp) (add_zero _) (zero_add _) (zero_add _)]

theorem norm_comp_actL {n : ℕ} [Tor Λ n] {κ' : Type} [Field κ'] {ζ : κ'} (hζ : Prim n ζ) (f : X ⟶ Sp κ')
    {W W' : SmallScheme₂} {jW : W ⟶ X} {jW' : W' ⟶ X} {g : W ⟶ W'} [IsOpenImmersion g] {hg : g ≫ jW' = jW}
    {J J' : D Λ X} {e' : DerivedArrowOver jW' 0 (done Λ W') J'} {e : DerivedArrowOver jW 0 (done Λ W) J} {κ : DerivedArrowOver (𝟙 X) 0 J' J}
    (hκ : IsKap g hg e' e κ) {d : ℕ} {t : EtaleHypercohomology J' (2 * d) →ₗ[Λ] Λ} (ht : Norm n hζ f e' d t) :
    Norm n hζ f e d (t ∘ₗ κ.actLinearMap (2 * d) (2 * d) (zero_add _)) := by
  intro V v h x w H
  exact ht (v ≫ g) h x _ (hasPerfectNormalisedTrace_pointClass_kap hζ f hκ H)

end EtaleCohomologyTheory
end
end
