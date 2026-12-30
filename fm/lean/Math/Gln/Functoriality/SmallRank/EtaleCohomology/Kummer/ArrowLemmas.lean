import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
theorem h1_acyc_id {n : ℤ} {K L : D Λ X} (φ : DerivedArrowOver (𝟙 X) n K L) (h : φ.IsCartesianOfDegree) : φ.Acyc :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 h).acyc
theorem h1_act_zero {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k = 0 :=
  (φ.actLinearMap n k h).map_zero
theorem h1_zero_act {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  rw [zero_smul, zero_smul] at this; exact this
theorem h1_act_act {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver f 0 K L) (φ : DerivedArrowOver g 0 L M) (n : ℤ) (c : EtaleHypercohomology M n) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    α.act (φ.act c n) n = (α.comp φ fg 0).act c n :=
  DerivedArrowOver.act_act α φ c h (by omega) (by omega) (by omega)
theorem exists_cartesian_factor₃ {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    (φ' : DerivedArrowOver f 0 K' L) (hφ' : φ'.IsCartesianOfDegree) : ∃ β : DerivedArrowOver (𝟙 X) 0 K' K, β.IsCartesianOfDegree ∧ β.comp φ f 0 = φ' := by
  obtain ⟨β, hβ⟩ := (hφ.bij (𝟙 X) f (by simp) 0 0 (by simp) K').2 φ'
  refine ⟨β, DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) (by simp) (hβ ▸ hφ') hφ, hβ⟩
theorem h1_act_zero_iff {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    {φ' : DerivedArrowOver f 0 K' L} (hφ' : φ'.IsCartesianOfDegree) (n : ℤ) (c : EtaleHypercohomology L n) : φ.act c n = 0 ↔ φ'.act c n = 0 := by
  obtain ⟨β, hβ, rfl⟩ := exists_cartesian_factor₃ hφ φ' hφ'
  rw [← h1_act_act β φ n c f (by simp)]
  constructor
  · intro h; rw [h, h1_act_zero]
  · intro h
    exact (h1_acyc_id β hβ n n (by simp)).1 (h.trans (h1_act_zero β (by simp)).symm)
theorem h1_bij_iff {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    {φ' : DerivedArrowOver f 0 K' L} (hφ' : φ'.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective (fun c : EtaleHypercohomology L n => φ.act c n) ↔ Function.Bijective (fun c : EtaleHypercohomology L n => φ'.act c n) := by
  obtain ⟨β, hβ, rfl⟩ := exists_cartesian_factor₃ hφ φ' hφ'
  have e : (fun c : EtaleHypercohomology L n => (β.comp φ f 0).act c n) = (fun c => β.act c n) ∘ (fun c => φ.act c n) := by
    funext c; exact (h1_act_act β φ n c f (by simp)).symm
  rw [e]
  have hb := h1_acyc_id β hβ n n (by simp)
  exact ⟨fun h => hb.comp h, fun h => (Function.Bijective.of_comp_iff' hb _).1 h⟩
theorem h1_u_id (f : X ⟶ Y) : (DerivedArrowOver.u f).act (DerivedArrowOver.id (done Λ Y)) 0 = DerivedArrowOver.id (done Λ X) := by
  apply (lcEquiv X (ModuleCat.of Λ Λ)).injective
  ext x
  rw [lcEquiv_act, lcEquiv_id, lcEquiv_id]
theorem h1_h0_conn [ConnectedSpace X] (c : EtaleHypercohomology (done Λ X) 0) : ∃ r : Λ, c = r • DerivedArrowOver.id (done Λ X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨lcEquiv X (ModuleCat.of Λ Λ) c x, ?_⟩
  apply (lcEquiv X (ModuleCat.of Λ Λ)).injective
  ext y
  rw [map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id, smul_eq_mul, mul_one]
  exact (lcEquiv X (ModuleCat.of Λ Λ) c).apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
section tri
variable {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
theorem h1_tri_ex₁ (n k : ℤ) (hk : 1 + n = k) (ξ : EtaleHypercohomology K₁ k) (h : T.a.act ξ k = 0) :
    ∃ y : EtaleHypercohomology K₃ n, T.c.act y k = ξ := by
  rw [DerivedArrowOver.act_id_map _ _ (by omega)] at h
  obtain ⟨y, hy⟩ := T.ex₁ n k hk _ ξ h
  exact ⟨y, (DerivedArrowOver.act_id_map _ _ hk).trans hy⟩
theorem h1_tri_ex₃ (n k : ℤ) (hk : 1 + n = k) (y : EtaleHypercohomology K₃ n) (h : T.c.act y k = 0) :
    ∃ w : EtaleHypercohomology K₂ n, T.b.act w n = y := by
  rw [DerivedArrowOver.act_id_map _ _ hk] at h
  obtain ⟨w, hw⟩ := T.ex₃ n k hk _ y h
  exact ⟨w, (DerivedArrowOver.act_id_map _ _ (by omega)).trans hw⟩
theorem h1_tri_ex₂ (n : ℤ) (x : EtaleHypercohomology K₂ n) (h : T.b.act x n = 0) :
    ∃ y : EtaleHypercohomology K₁ n, T.a.act y n = x := by
  rw [DerivedArrowOver.act_id_map _ _ (by omega)] at h
  obtain ⟨y, hy⟩ := T.ex₂ n _ x h
  exact ⟨y, (DerivedArrowOver.act_id_map _ _ (by omega)).trans hy⟩
theorem tri_c_act_b_act (n k : ℤ) (hk : 1 + n = k) (w : EtaleHypercohomology K₂ n) : T.c.act (T.b.act w n) k = 0 := by
  rw [DerivedArrowOver.act_act T.c T.b w (Category.comp_id _) (by omega) hk (by omega : (1 : ℤ) + 0 = 1), T.c_b, h1_zero_act]
theorem tri_b_act_a_act (n : ℤ) (w : EtaleHypercohomology K₁ n) : T.b.act (T.a.act w n) n = 0 := by
  rw [DerivedArrowOver.act_act T.b T.a w (Category.comp_id _) (by omega) (by omega) (by omega : (0 : ℤ) + 0 = 0), T.b_a,
    h1_zero_act]
end tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
theorem isCartesianOfDegree_of_comp_right {f : X ⟶ Y} {K L : D Λ X} {M : D Λ Y} {φ : DerivedArrowOver (𝟙 X) 0 K L} (hφ : φ.IsCartesianOfDegree)
    (ψ : DerivedArrowOver f 0 L M) (h : (φ.comp ψ f 0).IsCartesianOfDegree) : ψ.IsCartesianOfDegree := by
  apply DerivedArrowOver.isCartesianOfDegree_of_bij
  intro m k hk J
  have h1 := hφ.bij (𝟙 X) (𝟙 X) (by simp) m m (by omega) J
  have h2 := h.bij (𝟙 X) f (by simp) m k hk J
  have e : (fun β : DerivedArrowOver (𝟙 X) m J K => β.comp (φ.comp ψ f 0) f k) =
      (fun α : DerivedArrowOver (𝟙 X) m J L => α.comp ψ f k) ∘ (fun β => β.comp φ (𝟙 X) m) := by
    funext β
    exact (DerivedArrowOver.comp_assoc β φ ψ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (by omega) (by omega) (by omega)).symm
  rw [e] at h2
  exact (Function.Bijective.of_comp_iff _ h1).1 h2
section setup
variable {U V : SmallScheme₂} (j : V ⟶ U) [IsOpenImmersion j] {P : D Λ U} {φ : DerivedArrowOver j 0 (done Λ V) P}
theorem h1_push_restrict (hφ : φ.IsPush) : ∃ φV : DerivedArrowOver (𝟙 V) 0 (done Λ V) ((derivedEtalePullback Λ j).obj P), φV.IsCartesianOfDegree ∧
    φV.comp (DerivedArrowOver.cartesianArrow j P) (𝟙 V ≫ j) 0 = (DerivedArrowOver.id _).comp φ (𝟙 V ≫ j) 0 := by
  have sq : IsPullback (𝟙 V) (𝟙 V) j j := IsKernelPair.id_of_mono j
  obtain ⟨φV, hφV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j P).bij (𝟙 V) (𝟙 V ≫ j) rfl 0 0 (by norm_num) (done Λ V)).2
    ((DerivedArrowOver.id _).comp φ (𝟙 V ≫ j) 0)
  have hbc : IsBC φV φ (DerivedArrowOver.id (done Λ V)) (DerivedArrowOver.cartesianArrow j P) := ⟨sq, DerivedArrowOver.id_isCartesianOfDegree _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hφV⟩
  have hp : φV.IsPush := baseChangeAlong_etale j j φV φ _ _ hbc (bounded_single₂ _) hφ
  exact ⟨φV, (DerivedArrowOver.isPush_iff_isCartesianOfDegree φV).1 hp, hφV⟩
variable {C : D Λ U} {α : DerivedArrowOver (𝟙 U) 0 P (done Λ U)} (T : Tri (done Λ U) P C)
theorem h1_van (hφ : φ.IsPush) (hα : φ.comp α j 0 = DerivedArrowOver.u j) (hT : T.a = α) : VanOn C (Set.range j) := by
  obtain ⟨φV, hφV, hw⟩ := h1_push_restrict j hφ
  obtain ⟨TV, A⟩ := Tri.exists_pull T j (DerivedArrowOver.cartesianArrow j _) (DerivedArrowOver.cartesianArrow j _) (DerivedArrowOver.cartesianArrow j _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have key : (φV.comp TV.a (𝟙 V) 0).comp (DerivedArrowOver.cartesianArrow j (done Λ U)) j 0 = DerivedArrowOver.u j := by
    rw [DerivedArrowOver.comp_assoc φV TV.a (DerivedArrowOver.cartesianArrow j (done Λ U)) (Category.id_comp (𝟙 V)) (Category.id_comp j)
      (Category.id_comp j) (a := 0) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num), A.a,
      ← DerivedArrowOver.comp_assoc φV (DerivedArrowOver.cartesianArrow j P) T.a (rfl : 𝟙 V ≫ j = 𝟙 V ≫ j) (Category.comp_id j) (by simp)
        (a := 0) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num), hw,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.id _) φ T.a (rfl : 𝟙 V ≫ j = 𝟙 V ≫ j) (Category.comp_id j) (by simp)
        (a := 0) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num), hT, hα, DerivedArrowOver.id_comp]
  have h1 : (φV.comp TV.a (𝟙 V) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := j) (k := 0) (by simp) (by norm_num) (by rw [key]; exact DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hz : IsZero ((derivedEtalePullback Λ j).obj C) := TV.isCartesianOfDegree_a_iff.1 (isCartesianOfDegree_of_comp_right hφV _ h1)
  intro y hy
  have hsub : Set.range y.x ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    have : p = IsLocalRing.closedPoint y.Ω := Subsingleton.elim (α := PrimeSpectrum y.Ω) _ _
    rw [this]; exact hy
  have e := (derivedPullbackCompIso Λ (IsOpenImmersion.lift j y.x hsub) j y.x (IsOpenImmersion.lift_fac _ _ _)).app C
  exact IsZero.of_iso (Functor.map_isZero _ hz) e.symm
end setup
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
theorem h1_act_smul {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k)
    (c : Λ) (x : EtaleHypercohomology L n) : φ.act (c • x) k = c • φ.act x k :=
  (φ.actLinearMap n k h).map_smul c x
theorem h1_sh_van {Ω : Type} [Field Ω] [IsAlgClosed Ω] {O : Type} [CommRing O] [SH O] {U : SmallScheme₂} (g : Sp O ⟶ U)
    (r : IsLocalRing.ResidueField O →+* Ω) (m : ℤ) (hm : 0 < m) :
    Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ g).obj (done Λ U)) m) := by
  obtain ⟨β, hβ, -⟩ := exists_cartesian_factor₃ (DerivedArrowOver.cart_isCartesianOfDegree g (done Λ U)) (DerivedArrowOver.u (Λ := Λ) g) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hb := h1_acyc_id β hβ m m (by simp)
  have hs : (DerivedArrowOver.u (Λ := Λ) (specMapOfRingHom₂ (r.comp (IsLocalRing.residue O)))).Acyc :=
    AcycMap.acyc (acycMap_sh O r) (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)
  have h0 : Subsingleton (EtaleHypercohomology (done Λ (Sp Ω)) m) := (isLE_iff_hypercohomology (done Λ (Sp Ω)) 0).1 inferInstance m hm
  refine ⟨fun a b => hb.1 ((hs m m (by simp)).1 (Subsingleton.elim _ _))⟩
section loc
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {U V : SmallScheme₂} [IsQuasiCompactSeparated U] [IsQuasiCompactSeparated V] {j : V ⟶ U} [IsOpenImmersion j]
  {x : Sp Ω ⟶ U} [IsClosedImmersion x] (hjx : Set.range j = (Set.range x)ᶜ)
  {O : Type} [CommRing O] [SH O] {g : Sp O ⟶ U} (hg : IsProEt g) {r : IsLocalRing.ResidueField O →+* Ω}
  (hs : specMapOfRingHom₂ (r.comp (IsLocalRing.residue O)) ≫ g = x)
  {P C : D Λ U} {φ : DerivedArrowOver j 0 (done Λ V) P} (hφ : φ.IsPush) {α : DerivedArrowOver (𝟙 U) 0 P (done Λ U)}
  (hα : φ.comp α j 0 = DerivedArrowOver.u j) (T : Tri (done Λ U) P C) (hT : T.a = α)
omit [IsQuasiCompactSeparated U] [IsQuasiCompactSeparated V] in
include hjx hs hφ hα hT in
theorem h1_cone_bij (m : ℤ) : Function.Bijective fun c : EtaleHypercohomology C m => (DerivedArrowOver.cartesianArrow g C).act c m := by
  have hC : Bdd C := T.bdd₃ (bounded_single₂ _) (hφ.bdd (bounded_single₂ _))
  have hv : VanOn C (Set.range x)ᶜ := hjx ▸ h1_van j T hφ hα hT
  have hx : (DerivedArrowOver.cartesianArrow x C).Acyc := (DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree x C) hv).acyc
  have htr : (DerivedArrowOver.tr C (specMapOfRingHom₂ (r.comp (IsLocalRing.residue O))) g x hs).Acyc :=
    AcycMap.acyc (acycMap_sh O r) (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) ((DerivedArrowOver.cart_isCartesianOfDegree g C).bdd hC)
  have e : (fun c : EtaleHypercohomology C m => (DerivedArrowOver.cartesianArrow x C).act c m) =
      (fun c => (DerivedArrowOver.tr C _ g x hs).act c m) ∘ (fun c : EtaleHypercohomology C m => (DerivedArrowOver.cartesianArrow g C).act c m) := by
    funext c
    simp only [Function.comp_apply]
    rw [h1_act_act _ _ m c x hs, DerivedArrowOver.tr_comp_cart_eq_cart]
  have := hx m m (by simp)
  rw [e] at this
  exact (Function.Bijective.of_comp_iff' (htr m m (by simp)) _).1 this
variable {F : Type} [Field F] {g' : Sp F ⟶ V} {p' : Sp F ⟶ Sp O} (sq : IsPullback g' p' j g)
omit [IsOpenImmersion j] [SH O] in
include hg sq hφ in
theorem exists_isPush_baseChange_strictLocalization : ∃ φ' : DerivedArrowOver p' 0 (done Λ (Sp F)) ((derivedEtalePullback Λ g).obj P), φ'.IsPush ∧
    φ'.comp (DerivedArrowOver.cartesianArrow g P) (g' ≫ j) 0 sq.w.symm = (DerivedArrowOver.u g').comp φ (g' ≫ j) 0 := by
  obtain ⟨φ', hφ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g P).bij p' (g' ≫ j) sq.w.symm 0 0 (by norm_num) _).2
    ((DerivedArrowOver.u g').comp φ (g' ≫ j) 0)
  have hbc : IsBC φ' φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g P) := ⟨sq, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hφ'⟩
  exact ⟨φ', bcAlong_of_isProEt j g hg φ' φ _ _ hbc (bounded_single₂ _) hφ, hφ'⟩
end loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
section loc
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {U V : SmallScheme₂} [IsQuasiCompactSeparated U] [IsQuasiCompactSeparated V] {j : V ⟶ U} [IsOpenImmersion j]
  {x : Sp Ω ⟶ U} [IsClosedImmersion x] (hjx : Set.range j = (Set.range x)ᶜ)
  {O : Type} [CommRing O] [SH O] {g : Sp O ⟶ U} (hg : IsProEt g) {r : IsLocalRing.ResidueField O →+* Ω}
  (hs : specMapOfRingHom₂ (r.comp (IsLocalRing.residue O)) ≫ g = x)
  {F : Type} [Field F] {g' : Sp F ⟶ V} {p' : Sp F ⟶ Sp O} (sq : IsPullback g' p' j g)
  (hcd : ∀ m : ℤ, 1 < m → Subsingleton (EtaleHypercohomology (done Λ (Sp F)) m))
  (hkum : ∀ z : EtaleHypercohomology (done Λ (Sp F)) 1, ∃ v : EtaleHypercohomology (done Λ V) 1, (DerivedArrowOver.u g').act v 1 = z)
include hjx hg hs sq hcd hkum
theorem h1_inj_step (q : ℤ) (hq : 0 < q) :
    Function.Injective fun c : EtaleHypercohomology (done Λ U) q => (DerivedArrowOver.u j).act c q := by
  obtain ⟨P, φ, -, hφ⟩ := DerivedArrowOver.exists_push j (done Λ V) 0
  obtain ⟨α, hα⟩ := (hφ.bij (𝟙 U) j (Category.comp_id j) 0 0 (by norm_num) (done Λ U)).2 (DerivedArrowOver.u j)
  replace hα : φ.comp α j 0 = DerivedArrowOver.u j := hα
  obtain ⟨C, T, hT⟩ := Tri.exists_cone α
  obtain ⟨φ', hφ', hw⟩ := exists_isPush_baseChange_strictLocalization hg hφ sq
  obtain ⟨TO, A⟩ := Tri.exists_pull T g (DerivedArrowOver.cartesianArrow g _) (DerivedArrowOver.cartesianArrow g _) (DerivedArrowOver.cartesianArrow g _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hcone := h1_cone_bij hjx hs hφ hα T hT
  have F1 : ∀ m : ℤ, 0 < m → Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ g).obj (done Λ U)) m) := h1_sh_van g r
  have key4 : φ'.comp (TO.a.comp (DerivedArrowOver.cartesianArrow g (done Λ U)) g 0) (p' ≫ g) 0 = (DerivedArrowOver.u p').comp (DerivedArrowOver.u g) (p' ≫ g) 0 := by
    rw [A.a, ← DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.cartesianArrow g P) T.a sq.w.symm (Category.comp_id g) (by simp [sq.w])
      (a := 0) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num), hw,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.u g') φ T.a rfl (Category.comp_id j) (by simp [sq.w])
      (a := 0) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num), hT, hα, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  have F2 : ∀ m : ℤ, m = 0 → ∀ z : EtaleHypercohomology ((derivedEtalePullback Λ g).obj P) m, ∃ w : EtaleHypercohomology ((derivedEtalePullback Λ g).obj (done Λ U)) m, TO.a.act w m = z := by
    intro m hm z; subst hm
    obtain ⟨c, hc⟩ := h1_h0_conn (φ'.act z 0)
    refine ⟨c • (DerivedArrowOver.cartesianArrow g (done Λ U)).act (DerivedArrowOver.id _) 0, (hφ'.acyc 0 0 (by simp)).1 ?_⟩
    show φ'.act (TO.a.act _ 0) 0 = φ'.act z 0
    rw [hc, h1_act_smul _ (by simp), h1_act_smul _ (by simp), h1_act_act TO.a (DerivedArrowOver.cartesianArrow g _) 0 _ g (by simp),
      h1_act_act φ' _ 0 _ (p' ≫ g) rfl, key4, ← h1_act_act (DerivedArrowOver.u p') (DerivedArrowOver.u g) 0 _ (p' ≫ g) rfl, h1_u_id,
      h1_u_id]
  have F3 : ∀ m : ℤ, 1 < m → ∀ w : EtaleHypercohomology ((derivedEtalePullback Λ g).obj P) m, w = 0 := by
    intro m hm w
    haveI := hcd m hm
    exact (hφ'.acyc m m (by simp)).1 (Subsingleton.elim _ _)
  have F4 : ∀ m : ℤ, 0 ≤ m → m ≠ 1 → ∀ y : EtaleHypercohomology ((derivedEtalePullback Λ g).obj C) m, y = 0 := by
    intro m hm0 hm1 y
    haveI := F1 (1 + m) (by omega)
    obtain ⟨w, rfl⟩ := h1_tri_ex₃ TO m (1 + m) rfl y (Subsingleton.elim _ _)
    rcases (show m = 0 ∨ 1 < m by omega) with h | h
    · obtain ⟨w', rfl⟩ := F2 m h w
      exact tri_b_act_a_act TO m w'
    · rw [F3 m h w, h1_act_zero]
  have F5 : ∀ z : EtaleHypercohomology ((derivedEtalePullback Λ g).obj P) 1, ∃ w : EtaleHypercohomology P 1, (DerivedArrowOver.cartesianArrow g P).act w 1 = z := by
    intro z
    obtain ⟨v, hv⟩ := hkum (φ'.act z 1)
    obtain ⟨w, hw2⟩ := (hφ.acyc 1 1 (by simp)).2 v
    replace hw2 : φ.act w 1 = v := hw2
    refine ⟨w, (hφ'.acyc 1 1 (by simp)).1 ?_⟩
    show φ'.act ((DerivedArrowOver.cartesianArrow g P).act w 1) 1 = φ'.act z 1
    rw [h1_act_act φ' (DerivedArrowOver.cartesianArrow g P) 1 w (g' ≫ j) sq.w.symm, hw, ← h1_act_act (DerivedArrowOver.u g') φ 1 w (g' ≫ j) rfl, hw2, hv]
  have F6 : ∀ m : ℤ, m = 1 → ∀ y : EtaleHypercohomology C m, ∃ w : EtaleHypercohomology P m, T.b.act w m = y := by
    intro m hm y; subst hm
    haveI := F1 2 (by norm_num)
    obtain ⟨w', hw'⟩ := h1_tri_ex₃ TO 1 2 (by norm_num) ((DerivedArrowOver.cartesianArrow g C).act y 1) (Subsingleton.elim _ _)
    obtain ⟨w, rfl⟩ := F5 w'
    refine ⟨w, (hcone 1).1 ?_⟩
    show (DerivedArrowOver.cartesianArrow g C).act (T.b.act w 1) 1 = (DerivedArrowOver.cartesianArrow g C).act y 1
    rw [← hw', h1_act_act (DerivedArrowOver.cartesianArrow g C) T.b 1 w g (Category.comp_id g),
      h1_act_act TO.b (DerivedArrowOver.cartesianArrow g P) 1 w g (Category.id_comp g), A.b]
  show Function.Injective ((DerivedArrowOver.u j).actLinearMap q q)
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  have h1 : T.a.act ξ q = 0 := by
    apply (hφ.acyc q q (by simp)).1
    show φ.act (T.a.act ξ q) q = φ.act 0 q
    rw [h1_act_zero, hT, h1_act_act φ α q ξ j (Category.comp_id j), hα]; exact hξ
  obtain ⟨y, rfl⟩ := h1_tri_ex₁ T (q - 1) q (by omega) ξ h1
  rcases (show q - 1 = 1 ∨ q - 1 ≠ 1 by omega) with h | h
  · obtain ⟨w, rfl⟩ := F6 (q - 1) h y
    exact tri_c_act_b_act T (q - 1) q (by omega) w
  · have : y = 0 := (hcone (q - 1)).1 ((F4 (q - 1) (by omega) h _).trans (F4 (q - 1) (by omega) h _).symm)
    rw [this, h1_act_zero]
end loc
end EtaleCohomologyTheory
end
end
