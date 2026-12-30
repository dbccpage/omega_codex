import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleLocal
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.QuadricGenericFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.AffineLineHomotopy

def AffineLineHomotopyInvariance : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (E C : SmallScheme₂) [IsQuasiCompactSeparated C], Inv l C →
  ∀ (pr : E ⟶ C) (t : Γ(E, ⊤)), IsAffineLineOver pr t → ∀ (V : SmallScheme₂) (s₀ s₁ : V ⟶ E), s₀ ≫ pr = s₁ ≫ pr →
    ∀ (n : ℤ) (x : EtaleHypercohomology (done Λ E) n), puL Λ s₀ n x = puL Λ s₁ n x

def AffineLineContraction : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (E C S : SmallScheme₂) [IsQuasiCompactSeparated C], Inv l C →
  ∀ (pr : E ⟶ C) (t : Γ(E, ⊤)), IsAffineLineOver pr t → ∀ (i₀ i₁ : C ⟶ E), i₀ ≫ pr = 𝟙 C → i₁ ≫ pr = 𝟙 C →
  ∀ (h : E ⟶ C) (c : C ⟶ S) (z : S ⟶ C), z ≫ c = 𝟙 S → i₁ ≫ h = 𝟙 C → i₀ ≫ h = c ≫ z →
    ∀ n : ℤ, Function.Bijective (puL Λ c n)

namespace CohomologyPullbackAction

theorem cohomologyPullback_eq_act {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂} (f : X ⟶ Y) (n : ℤ) (x : EtaleHypercohomology (done Λ Y) n) :
    puL Λ f n x = (DerivedArrowOver.u f).act x n := rfl

end CohomologyPullbackAction

open CohomologyPullbackAction in
theorem htpy : AffineLineHomotopyInvariance := by
  intro Λ _ l k _ E C _ hl pr t hA V s₀ s₁ hs n x
  have hp : (DerivedArrowOver.u pr : DerivedArrowOver pr 0 (done Λ E) (done Λ C)).IsPush :=
    hA.isPush hl (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)
  obtain ⟨b, rfl⟩ := (hp.acyc n n (zero_add n)).2 x
  show puL Λ s₀ n (puL Λ pr n b) = puL Λ s₁ n (puL Λ pr n b)
  rw [← puL_comp, ← puL_comp, hs]

theorem contr : AffineLineContraction := by
  intro Λ _ l k _ E C S _ hl pr t hA i₀ i₁ h₀ h₁ h c z hz hh₁ hh₀ n
  constructor
  · intro a b e
    have := congrArg (puL Λ z n) e
    rwa [← puL_comp, ← puL_comp, hz, puL_id, puL_id] at this
  · intro x
    refine ⟨puL Λ z n x, ?_⟩
    calc puL Λ c n (puL Λ z n x) = puL Λ i₀ n (puL Λ h n x) := by rw [← puL_comp, ← puL_comp, hh₀]
      _ = puL Λ i₁ n (puL Λ h n x) := htpy Λ l k E C hl pr t hA C i₀ i₁ (by rw [h₀, h₁]) n _
      _ = x := by rw [← puL_comp, hh₁, puL_id]

end DworkFamily.DworkPicardLefschetz.AffineLineHomotopy
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LocalCohomologyReduction

theorem cyc_alg {Λ H N : Type*} [CommRing Λ] [IsPrincipalIdealRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (δ : H →ₗ[Λ] N) (c0 : N) (hc : Submodule.span Λ {c0} = ⊤) :
    ∃ c : H, ∀ a : H, ∃ lam : Λ, a - lam • c ∈ LinearMap.ker δ := by
  let I : Ideal Λ := (LinearMap.range δ).comap (LinearMap.toSpanSingleton Λ N c0)
  obtain ⟨a0, ha0⟩ := (IsPrincipalIdealRing.principal I).principal
  have hmem : ∀ r : Λ, r • c0 ∈ LinearMap.range δ ↔ r ∈ I := fun r => by
    simp [I, Submodule.mem_comap]
  have h0 : a0 ∈ I := by rw [ha0]; exact Submodule.mem_span_singleton_self a0
  obtain ⟨c, hc'⟩ := (hmem a0).2 h0
  refine ⟨c, fun a => ?_⟩
  have ha : δ a ∈ Submodule.span Λ {c0} := by rw [hc]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ha
  have hrI : r ∈ I := (hmem r).1 ⟨a, hr.symm⟩
  rw [ha0] at hrI
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.1 hrI
  refine ⟨lam, ?_⟩
  rw [LinearMap.mem_ker, map_sub, map_smul, hc', ← hr, smul_eq_mul, mul_smul, sub_self]

theorem of_coef (Λ : Type) [CommRing Λ] (l k : ℕ) [h : Coef Λ l k] : IsPrincipalIdealRing Λ := by
  obtain ⟨e⟩ := h.iso
  exact IsPrincipalIdealRing.of_surjective ((e.symm : ZMod (l ^ k) →+* Λ).comp (Int.castRingHom _))
    (e.symm.surjective.comp (ZMod.intCast_surjective))

theorem mem_pre {X Y : SmallScheme₂} (f : X ⟶ Y) (V : Y.Opens) (w : X) (h : f.base ⁻¹' (V : Set Y)ᶜ = {w}) (x : X) :
    x ∈ f ⁻¹ᵁ V ↔ x ≠ w := by
  have := Set.ext_iff.1 h x
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at this
  rw [Ne, ← this, not_not]
  exact Iff.rfl

theorem localCohomology_congr (Λ : Type) [CommRing Λ] {X : SmallScheme₂} {V V' : X.Opens} (h : V = V') (i : ℤ) :
    Nonempty (LocalCohomology₂ Λ V.ι i ≃ₗ[Λ] LocalCohomology₂ Λ V'.ι i) := by
  subst h; exact ⟨LinearEquiv.refl _ _⟩

end DworkFamily.DworkPicardLefschetz.LocalCohomologyReduction

namespace DworkFamily.DworkPicardLefschetz
open LocalCohomologyReduction

theorem nodeLocalStep_of_excision_of_doublePoint (hE : LocalCohomologyEtaleExcision) (hQ : DoublePointLocalCohomology) : NodeLocalStep := by
  intro Λ _ l k _ O K _ _ _ _ h2 π h0 h1 m hm Y _ U y hU hy W _ e _ w hw φ _ hφ
  have key : ∀ i : ℤ, i + 1 = 2 * (m : ℤ) → ∃ c : EtaleHypercohomology (done Λ U.toScheme) i, ∀ a : EtaleHypercohomology (done Λ U.toScheme) i,
      ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ Y) i), a = lam • c + puL Λ U.ι i b := by
    intro i hi
    obtain ⟨δ, ρ, hδ, -, -⟩ := localCohomologyLongExact_holds₂ Λ l k U.toScheme Y U.ι i
    haveI : IsQuasiCompactSeparated (Sp (affineQuadricFamilyRing O m π)) := ⟨inferInstance, inferInstance⟩
    haveI : IsAlgClosed (IsLocalRing.ResidueField O) := Trait.cl' (O := O) (K := K)
    haveI := of_coef Λ l k
    have hrU : (Set.range U.ι)ᶜ = {y} := by rw [Scheme.Opens.range_ι]; exact hU
    obtain ⟨E1⟩ := hE Λ l k U Y (e ⁻¹ᵁ U) W U.ι (e ⁻¹ᵁ U).ι e (e ∣_ U)
      (isPullback_morphismRestrict e U) y w hrU hw hy (i + 1)
    have hq := compl_puncturedQuadric_eq_singleton (m := m) K h0 h1
    have hrq : (Set.range (puncturedQuadricFamily O m π).ι)ᶜ = {qpt (gq O m π h1)} := by
      rw [Scheme.Opens.range_ι]; exact hq
    have hφ' : φ ⁻¹' {qpt (gq O m π h1)} = {w} := by rw [← hq]; exact hφ
    obtain ⟨E2⟩ := hE Λ l k (puncturedQuadricFamily O m π) (Sp (affineQuadricFamilyRing O m π)) (φ ⁻¹ᵁ puncturedQuadricFamily O m π) W (puncturedQuadricFamily O m π).ι (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι φ
      (φ ∣_ puncturedQuadricFamily O m π) (isPullback_morphismRestrict φ _) _ w hrq hφ'
      (resField_alg _ (gq_surjective O m π h1)) (i + 1)
    have hop : e ⁻¹ᵁ U = φ ⁻¹ᵁ puncturedQuadricFamily O m π := by
      ext x
      have a1 := mem_pre e U w (by rw [hU]; exact hw) x
      have a2 := mem_pre φ (puncturedQuadricFamily O m π) w hφ x
      exact a1.trans a2.symm
    obtain ⟨E3⟩ := localCohomology_congr Λ hop (i + 1)
    have hcyc : ∃ c : LocalCohomology₂ Λ (puncturedQuadricFamily O m π).ι (i + 1), Submodule.span Λ {c} = ⊤ := by
      rw [hi]; exact qloc' hQ Λ l k O K h2 π h0 h1 m hm
    obtain ⟨c0, hc0⟩ := hcyc
    let D := E1.trans (E3.trans E2.symm)
    obtain ⟨c, hc⟩ := cyc_alg (D.toLinearMap ∘ₗ δ) c0 hc0
    refine ⟨c, fun a => ?_⟩
    obtain ⟨lam, hl⟩ := hc a
    have hk : a - lam • c ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker] at hl ⊢
      exact (LinearEquiv.map_eq_zero_iff D).1 hl
    rw [hδ] at hk
    obtain ⟨b, hb⟩ := hk
    exact ⟨lam, b, by rw [hb]; abel⟩
  exact key _ (by omega)

end DworkFamily.DworkPicardLefschetz

end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MayerVietorisVanishing
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem isIso_of_pts {A B : D Λ X} (e : A ⟶ B) (h : ∀ x : GPt X, IsIso ((derivedEtalePullback Λ x.x).map e)) : IsIso e := by
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle e
  have hz : IsZero Z := isZero_of_vanOn_univ fun x _ => by
    have hT' := (derivedEtalePullback Λ x.x).map_distinguished _ hT
    exact (Triangle.isZero₃_iff_isIso₁ _ hT').2 (h x)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hz

theorem geometricPoint_lift_openImmersion (j : Y ⟶ X) [IsOpenImmersion j] (x : GPt X) (hx : x.pt ∈ Set.range j) :
    ∃ y : Sp x.Ω ⟶ Y, y ≫ j = x.x := by
  have hr : Set.range x.x ⊆ Set.range j := by rw [range_geomPoint_eq_singleton]; simpa using hx
  exact ⟨IsOpenImmersion.lift j x.x hr, IsOpenImmersion.lift_fac _ _ _⟩

theorem van_of_open (j : Y ⟶ X) [IsOpenImmersion j] {K : D Λ X} (hz : IsZero ((derivedEtalePullback Λ j).obj K)) :
    VanOn K (Set.range j) := fun x hx => by
  obtain ⟨y, hy⟩ := geometricPoint_lift_openImmersion j x hx
  exact Loc.isZero_pullback_comp j y x.x hy hz

theorem shriek_adjunction_degree_zero {h : Y ⟶ X} {K : D Λ Y} {L : D Λ X} {η : K ⟶ (derivedEtalePullback Λ h).obj L} (hs : IsEtaleShriek η) (M : D Λ X)
    (t : K ⟶ (derivedEtalePullback Λ h).obj M) : ∃ e : L ⟶ M, η ≫ (derivedEtalePullback Λ h).map e = t := by
  obtain ⟨ε, hε⟩ := (hs 0 M).2 (ShiftedHom.mk₀ 0 rfl t)
  obtain ⟨e, rfl⟩ := (ShiftedHom.homEquiv 0 rfl).surjective ε
  refine ⟨e, (ShiftedHom.homEquiv (C := D Λ Y) (0 : ℤ) rfl).injective ?_⟩
  refine Eq.trans ?_ hε
  show ShiftedHom.mk₀ 0 rfl _ = (ShiftedHom.mk₀ 0 rfl η).comp ((ShiftedHom.mk₀ 0 rfl e).map (derivedEtalePullback Λ h)) (add_zero 0)
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀]

theorem excision_hom_ext (k : W ⟶ X) [IsOpenImmersion k] {C M : D Λ X} {n : ℤ} (hC : VanOn C (Set.range k)ᶜ)
    (a a' : ShiftedHom C M n) (ha : a.map (derivedEtalePullback Λ k) = a'.map (derivedEtalePullback Λ k)) : a = a' := by
  obtain ⟨L, η, hs, hi, hv, -, -⟩ := exists_isEtaleShriek_of_isOpenImmersion k ((derivedEtalePullback Λ k).obj C)
  obtain ⟨e, he⟩ := shriek_adjunction_degree_zero hs C (𝟙 _)
  have i1 : IsIso ((derivedEtalePullback Λ k).map e) := by
    have : IsIso (η ≫ (derivedEtalePullback Λ k).map e) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left η _
  have ie : IsIso e := isIso_of_pts e fun x => by
    by_cases hx : x.pt ∈ Set.range k
    · obtain ⟨y, hy⟩ := geometricPoint_lift_openImmersion k x hx
      have hn := (derivedPullbackCompIso Λ y k x.x hy).hom.naturality e
      have : IsIso ((derivedEtalePullback Λ k ⋙ derivedEtalePullback Λ y).map e) := by
        show IsIso ((derivedEtalePullback Λ y).map ((derivedEtalePullback Λ k).map e)); infer_instance
      have h2 : (derivedEtalePullback Λ x.x).map e = (derivedPullbackCompIso Λ y k x.x hy).inv.app L ≫ (derivedEtalePullback Λ k ⋙ derivedEtalePullback Λ y).map e ≫
          (derivedPullbackCompIso Λ y k x.x hy).hom.app C := by
        rw [hn, Iso.inv_hom_id_app_assoc]
      rw [h2]; infer_instance
    · exact IsZero.isIso (hv x hx) (hC x hx) _
  have h2 : e ≫ a = e ≫ a' := by
    refine (hs n M).1 ?_
    have m : ∀ b : ShiftedHom C M n, ShiftedHom.map (X := L) (Y := M) (a := n) (e ≫ b) (derivedEtalePullback Λ k) =
        (derivedEtalePullback Λ k).map e ≫ b.map (derivedEtalePullback Λ k) := fun b => by simp [ShiftedHom.map]
    dsimp only
    rw [m, m, ha]
  exact (cancel_epi e).1 h2

theorem hm_eq_of_unit_comp_eq (k : W ⟶ Y) [IsOpenImmersion k] (j : Y ⟶ Z) (T : W ⟶ Z) (hT : k ≫ j = T) {L : D Λ Z} {n : ℤ}
    (hv : VanOn ((derivedEtalePullback Λ j).obj L) (Set.range k)ᶜ) {d d' : DerivedArrowOver j n (done Λ Y) L}
    (h : (DerivedArrowOver.u k).comp d T n hT (zero_add n) = (DerivedArrowOver.u k).comp d' T n hT (zero_add n)) : d = d' := by
  apply DerivedArrowOver.derivedArrowOver_ext
  refine excision_hom_ext k hv _ _ ?_
  have h' := congrArg DerivedArrowOver.hom h
  rw [DerivedArrowOver.derivedArrowOver_comp_hom, DerivedArrowOver.derivedArrowOver_comp_hom, DerivedArrowOver.u_hom, ShiftedHom.comp_mk₀, ShiftedHom.comp_mk₀] at h'
  have h3 := (cancel_epi _).1 h'
  exact (cancel_mono _).1 h3

theorem exists_hom_extend_of_shriek_open (j : Y ⟶ X) {J : D Λ X} {η : done Λ Y ⟶ (derivedEtalePullback Λ j).obj J} (hs : IsEtaleShriek η) [IsIso η] {n : ℤ}
    (w : DerivedArrowOver j n (done Λ Y) J) : ∃ Φ : DerivedArrowOver (𝟙 X) n (done Λ X) J, (DerivedArrowOver.u j).comp Φ j n = w := by
  obtain ⟨a, ha⟩ := (hs n (done Λ X)).2 (η ≫ w.hom ≫ (uIso Λ j).inv⟦n⟧')
  refine ⟨DerivedArrowOver.ofD a, DerivedArrowOver.derivedArrowOver_ext ?_⟩
  rw [DerivedArrowOver.comp_ofD_hom _ _ (zero_add n), DerivedArrowOver.u_hom, ShiftedHom.comp_mk₀]
  have h1 : a.map (derivedEtalePullback Λ j) = w.hom ≫ (uIso Λ j).inv⟦n⟧' := by
    rw [← cancel_epi η]
    rw [← ha]; exact (ShiftedHom.mk₀_comp 0 rfl η _).symm
  rw [h1, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

theorem pull_Φ (k : W ⟶ Y) (j : Y ⟶ X) (T : W ⟶ X) (hT : k ≫ j = T) {J : D Λ X} {n : ℤ}
    (Φ : DerivedArrowOver (𝟙 X) n (done Λ X) J) : (DerivedArrowOver.u k).comp ((DerivedArrowOver.u j).comp Φ j n) T n = (DerivedArrowOver.u T).comp Φ T n := by
  rw [← DerivedArrowOver.comp_assoc (ef := T) (fg := j) (efg := T) (DerivedArrowOver.u k) (DerivedArrowOver.u j) Φ hT (by simp) (by simp) (add_zero 0)
    (zero_add n) (zero_add n), DerivedArrowOver.cst_comp _ hT]

theorem pull_b (k : W ⟶ Y) (j : Y ⟶ X) (T : W ⟶ X) (hT : k ≫ j = T) {J : D Λ X} {n : ℤ}
    (b : EtaleHypercohomology (done Λ Y) n) (Q : DerivedArrowOver (𝟙 X) 0 (done Λ X) J) :
    (DerivedArrowOver.u k).comp (b.comp ((DerivedArrowOver.u j).comp Q j 0) j n) T n = (puL Λ k n b).comp ((DerivedArrowOver.u T).comp Q T 0) T n := by
  rw [← DerivedArrowOver.comp_assoc (ef := k) (fg := j) (efg := T) (DerivedArrowOver.u k) b ((DerivedArrowOver.u j).comp Q j 0) (by simp) (by simp)
    (by simpa using hT) (zero_add n) (add_zero n) (add_zero n), ← DerivedArrowOver.act_comp_u (DerivedArrowOver.u k) b (zero_add n),
    DerivedArrowOver.comp_assoc (ef := k) (fg := T) (efg := T) _ (DerivedArrowOver.u k) ((DerivedArrowOver.u j).comp Q j 0) (by simp) hT hT (add_zero n)
    (add_zero 0) (add_zero n), pull_Φ k j T hT]
  rfl

end DworkFamily.DworkPicardLefschetz.MayerVietorisVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.MayerVietorisVanishing
variable {Λ : Type} [CommRing Λ]

theorem ofD₀c {X : SmallScheme₂} {K L M : D Λ X} (a : L ⟶ K) (b : M ⟶ L) :
    (DerivedArrowOver.ofD₀ a).comp (DerivedArrowOver.ofD₀ b) (𝟙 X) 0 = DerivedArrowOver.ofD₀ (b ≫ a) := by
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀]

theorem ofD₀z {X : SmallScheme₂} {K L : D Λ X} : DerivedArrowOver.ofD₀ (0 : L ⟶ K) = 0 := by
  unfold DerivedArrowOver.ofD₀
  rw [ShiftedHom.mk₀_zero]
  exact Tri.ofD_zero'

theorem isCartesianOfDegree_unit_comp_of_isIso {X Y : SmallScheme₂} (j : Y ⟶ X) {J : D Λ X} (jc : J ⟶ done Λ X) (h : IsIso ((derivedEtalePullback Λ j).map jc)) :
    ((DerivedArrowOver.u j).comp (DerivedArrowOver.ofD₀ jc) j 0 : DerivedArrowOver j 0 (done Λ Y) J).IsCartesianOfDegree := by
  have e : ((DerivedArrowOver.u j).comp (DerivedArrowOver.ofD₀ jc) j 0 : DerivedArrowOver j 0 (done Λ Y) J).hom =
      ShiftedHom.mk₀ 0 rfl ((derivedEtalePullback Λ j).map jc ≫ (uIso Λ j).hom) := by
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.comp_ofD_hom _ _ (zero_add 0), ShiftedHom.map_mk₀, DerivedArrowOver.u_hom, ShiftedHom.mk₀_comp_mk₀]
  unfold DerivedArrowOver.IsCartesianOfDegree
  rw [e]
  dsimp only [ShiftedHom.mk₀]
  infer_instance

theorem mv_core {X U₁ U₂ U : SmallScheme₂} (j₁ : U₁ ⟶ X) (j₂ : U₂ ⟶ X) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (k₁ : U ⟶ U₁) (k₂ : U ⟶ U₂) [IsOpenImmersion k₁] (T : U ⟶ X) (e₁ : k₁ ≫ j₁ = T) (e₂ : k₂ ≫ j₂ = T)
    (hcov : ∀ x : X, x ∉ Set.range j₁ → x ∈ Set.range j₂)
    (hint : ∀ y : U₁, j₁ y ∈ Set.range j₂ → y ∈ Set.range k₁) (i : ℤ) (a : EtaleHypercohomology (done Λ U) i)
    (b₁ : EtaleHypercohomology (done Λ U₁) i) (b₂ : EtaleHypercohomology (done Λ U₂) i) (h₁ : puL Λ k₁ i b₁ = a) (h₂ : puL Λ k₂ i b₂ = a) :
    ∃ c : EtaleHypercohomology (done Λ X) i, puL Λ T i c = a := by
  obtain ⟨J, η, hs, hi, hv, -, -⟩ := exists_isEtaleShriek_of_isOpenImmersion j₂ (done Λ U₂)
  have := hi
  obtain ⟨jc, hjc⟩ := shriek_adjunction_degree_zero hs (done Λ X) (uIso Λ j₂).inv
  have ijc : IsIso ((derivedEtalePullback Λ j₂).map jc) := by
    have : IsIso (η ≫ (derivedEtalePullback Λ j₂).map jc) := by rw [hjc]; infer_instance
    exact IsIso.of_isIso_comp_left η _
  have hP := isCartesianOfDegree_unit_comp_of_isIso j₂ jc ijc
  obtain ⟨Φ, hΦ⟩ := exists_hom_extend_of_shriek_open j₂ hs (b₂.comp ((DerivedArrowOver.u j₂).comp (DerivedArrowOver.ofD₀ jc) j₂ 0) j₂ i)
  have hT : (DerivedArrowOver.u T).comp Φ T i = a.comp ((DerivedArrowOver.u T).comp (DerivedArrowOver.ofD₀ jc) T 0) T i := by
    rw [← pull_Φ k₂ j₂ T e₂, hΦ, pull_b k₂ j₂ T e₂, h₂]
  have hv1 : VanOn ((derivedEtalePullback Λ j₁).obj J) (Set.range k₁)ᶜ := fun x hx =>
    Loc.isZero_pb' j₁ x.x _ rfl (hv (x.map j₁) fun h => hx (hint _ h))
  have hB : (DerivedArrowOver.u j₁).comp Φ j₁ i = b₁.comp ((DerivedArrowOver.u j₁).comp (DerivedArrowOver.ofD₀ jc) j₁ 0) j₁ i := by
    apply hm_eq_of_unit_comp_eq k₁ j₁ T e₁ hv1
    rw [pull_Φ k₁ j₁ T e₁, pull_b k₁ j₁ T e₁, h₁, hT]
  obtain ⟨C, v, w, hTr⟩ := distinguished_cocone_triangle₁ jc
  have hz2 : IsZero ((derivedEtalePullback Λ j₂).obj C) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((derivedEtalePullback Λ j₂).map_distinguished _ hTr)).2 ijc
  have hC : VanOn ((derivedEtalePullback Λ (𝟙 X)).obj C) (Set.range j₁)ᶜ := fun x hx =>
    Loc.isZero_pb' (𝟙 X) x.x x.x (by simp) (van_of_open j₂ hz2 x (hcov _ hx))
  obtain ⟨φ, rfl⟩ := (DerivedArrowOver.ofD_bijective _ _ _).2 Φ
  have hvj : v ≫ jc = 0 := comp_distTriang_mor_zero₁₂ _ hTr
  have hd : (DerivedArrowOver.ofD φ).comp (DerivedArrowOver.ofD₀ v) (𝟙 X) i = DerivedArrowOver.ofD (X := X) (K := done Λ X) (L := C) (n := i) (v ≫ φ) := by
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.ofD_comp _ _ (add_zero i)]
    exact congrArg _ (ShiftedHom.mk₀_comp 0 rfl v φ)
  have hz : (DerivedArrowOver.u j₁).comp ((DerivedArrowOver.ofD φ).comp (DerivedArrowOver.ofD₀ v) (𝟙 X) i) j₁ i = (DerivedArrowOver.u j₁).comp (0 : DerivedArrowOver (𝟙 X) i (done Λ X) C) j₁ i := by
    rw [← DerivedArrowOver.comp_assoc (ef := j₁) (fg := 𝟙 X) (efg := j₁) (DerivedArrowOver.u j₁) (DerivedArrowOver.ofD φ) (DerivedArrowOver.ofD₀ v) (by simp) (by simp)
      (by simp) (zero_add i) (add_zero i) (add_zero i), hB,
      DerivedArrowOver.comp_assoc (ef := j₁) (fg := j₁) (efg := j₁) b₁ ((DerivedArrowOver.u j₁).comp (DerivedArrowOver.ofD₀ jc) j₁ 0) (DerivedArrowOver.ofD₀ v) (by simp)
      (by simp) (by simp) (add_zero i) (add_zero 0) (add_zero i),
      DerivedArrowOver.comp_assoc (ef := j₁) (fg := 𝟙 X) (efg := j₁) (DerivedArrowOver.u j₁) (DerivedArrowOver.ofD₀ jc) (DerivedArrowOver.ofD₀ v) (by simp)
      (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0), ofD₀c, hvj, ofD₀z, DerivedArrowOver.comp_zero,
      DerivedArrowOver.comp_zero, DerivedArrowOver.comp_zero]
  have h0 := hm_eq_of_unit_comp_eq j₁ (𝟙 X) j₁ (by simp) hC hz
  rw [hd] at h0
  have hφ0 : v ≫ φ = 0 := (DerivedArrowOver.ofD_bijective _ _ _).1 (h0.trans Tri.ofD_zero'.symm)
  obtain ⟨g, hg⟩ : ∃ g : ShiftedHom (done Λ X) (done Λ X) i, φ = jc ≫ g := Triangle.yoneda_exact₂ _ hTr φ hφ0
  have hc : (DerivedArrowOver.ofD g : EtaleHypercohomology (done Λ X) i).comp (DerivedArrowOver.ofD₀ jc) (𝟙 X) i = DerivedArrowOver.ofD φ := by
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.ofD_comp _ _ (add_zero i)]
    refine congrArg _ ((ShiftedHom.mk₀_comp 0 rfl jc g).trans hg.symm)
  refine ⟨DerivedArrowOver.ofD g, ?_⟩
  have hE : (puL Λ j₂ i (DerivedArrowOver.ofD g)).comp ((DerivedArrowOver.u j₂).comp (DerivedArrowOver.ofD₀ jc) j₂ 0) j₂ i =
      b₂.comp ((DerivedArrowOver.u j₂).comp (DerivedArrowOver.ofD₀ jc) j₂ 0) j₂ i := by
    rw [← hΦ, ← hc, ← DerivedArrowOver.comp_assoc (ef := j₂) (fg := j₂) (efg := j₂) _ (DerivedArrowOver.u j₂) (DerivedArrowOver.ofD₀ jc) (by simp) (by simp)
      (by simp) (add_zero i) (add_zero 0) (add_zero i)]
    erw [DerivedArrowOver.act_comp_u (DerivedArrowOver.u j₂) (DerivedArrowOver.ofD g) (zero_add i)]
    rw [DerivedArrowOver.comp_assoc (ef := j₂) (fg := 𝟙 X) (efg := j₂) (DerivedArrowOver.u j₂) (DerivedArrowOver.ofD g) (DerivedArrowOver.ofD₀ jc) (by simp) (by simp)
      (by simp) (zero_add i) (add_zero i) (add_zero i)]
  have hb := (hP.bij (𝟙 U₂) j₂ (by simp) i i (add_zero i) (done Λ U₂)).1 hE
  rw [← e₂, puL_comp, hb, h₂]

end DworkFamily.DworkPicardLefschetz.MayerVietorisVanishing

namespace DworkFamily.DworkPicardLefschetz

theorem mayerVietorisExtension_holds : MayerVietorisExtension := by
  intro Λ _ l k _ X _ V₁ V₂ hV i a ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
  refine MayerVietorisVanishing.mv_core V₁.ι V₂.ι (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) _ (Scheme.homOfLE_ι _ _)
    (Scheme.homOfLE_ι _ _) ?_ ?_ i a b₁ b₂ h₁ h₂
  · intro x hx
    have hx' : x ∈ (V₁ ⊔ V₂ : X.Opens) := by rw [hV]; trivial
    rw [Scheme.Opens.range_ι] at hx ⊢
    exact hx'.resolve_left hx
  · intro y hy
    rw [Scheme.Opens.range_ι] at hy
    have hm : (V₁.ι y) ∈ (V₁ ⊓ V₂ : X.Opens) := ⟨y.2, hy⟩
    have hr : V₁.ι y ∈ Set.range (V₁ ⊓ V₂ : X.Opens).ι := by rw [Scheme.Opens.range_ι]; exact hm
    obtain ⟨z, hz⟩ := hr
    refine ⟨z, V₁.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact hz

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

abbrev jR (R : Type) [CommRing R] : Sp (Localization.Away (Polynomial.X : Polynomial R)) ⟶ Sp (Polynomial R) :=
  specMapOfRingHom₂ (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R)))

abbrev g0 (O : Type) [CommRing O] [IsLocalRing O] :
    Sp (Polynomial (IsLocalRing.ResidueField O)) ⟶ Sp (Polynomial O) :=
  specMapOfRingHom₂ (Polynomial.mapRingHom (IsLocalRing.residue O))

def TraitGmPushforwardBaseChange : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit (l : O) →
  ∀ (Gs : SmallScheme₂) (js : Gs ⟶ Sp (Polynomial (IsLocalRing.ResidueField O)))
    (h : Gs ⟶ Sp (Localization.Away (Polynomial.X : Polynomial O))), IsPullback h js (jR O) (g0 O) →
  ∀ (L : D Λ (Sp (Polynomial O))) (φ : DerivedArrowOver (jR O) 0 (done Λ _) L) (φ' : DerivedArrowOver js 0 (done Λ Gs) ((derivedEtalePullback Λ (g0 O)).obj L)),
    φ.IsPush → IsBC φ' φ (DerivedArrowOver.u h) (DerivedArrowOver.cartesianArrow (g0 O) L) → φ'.IsPush

def SmoothBoundaryPushforwardBaseChange : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit (l : O) →
  ∀ (Z Q Zs Qs : SmallScheme₂) [IsQuasiCompactSeparated Z] (f : Z ⟶ Sp O) (j : Q ⟶ Z) [IsOpenImmersion j] (g : Zs ⟶ Z)
    (fs : Zs ⟶ Sp (IsLocalRing.ResidueField O)) (js : Qs ⟶ Zs) (g' : Qs ⟶ Q),
    IsPullback g fs f (specMapOfRingHom₂ (IsLocalRing.residue O)) → IsPullback g' js j g →
    (∀ z : Z, z ∈ Set.range j.base ∨ ∃ (V : Z.Opens) (w : V.toScheme ⟶ Sp (Polynomial O)), z ∈ V ∧ Smooth w ∧
      w ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) = V.ι ≫ f ∧
      V.ι.base ⁻¹' Set.range j.base = w.base ⁻¹' Set.range (jR O).base) →
    ∀ (L : D Λ Z) (φ : DerivedArrowOver j 0 (done Λ Q) L) (φ' : DerivedArrowOver js 0 (done Λ Qs) ((derivedEtalePullback Λ g).obj L)),
      φ.IsPush → IsBC φ' φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g L) → φ'.IsPush

def QuadricProjectiveClosureGeometry : Prop := ∀ (O : Type) [CommRing O] (π : O) (m : ℕ), IsUnit (2 : O) → 1 ≤ m →
  ∃ (Z : SmallScheme₂) (f : Z ⟶ Sp O) (j : Sp (affineQuadricFamilyRing O m π) ⟶ Z), IsOpenImmersion j ∧ IsProj f ∧
    j ≫ f = DworkFamily.DworkPicardLefschetz.Q.qStructMap O m π ∧
    ∀ z : Z, z ∈ Set.range j.base ∨ ∃ (V : Z.Opens) (w : V.toScheme ⟶ Sp (Polynomial O)), z ∈ V ∧ Smooth w ∧
      w ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) = V.ι ≫ f ∧
      V.ι.base ⁻¹' Set.range j.base = w.base ⁻¹' Set.range (jR O).base

def QuadricSpecialFibreAcyclic : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ π : O, ¬ IsUnit π → ∀ (m : ℕ) (Qs : SmallScheme₂)
    (g' : Qs ⟶ Sp (affineQuadricFamilyRing O m π)) (q : Qs ⟶ Sp (IsLocalRing.ResidueField O)),
    IsPullback g' q (DworkFamily.DworkPicardLefschetz.Q.qStructMap O m π) (specMapOfRingHom₂ (IsLocalRing.residue O)) →
    ∀ n : ℤ, 1 ≤ n → Subsingleton (EtaleHypercohomology (done Λ Qs) n)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

theorem properBaseChange_acyclic_specialFibre {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] {O K : Type} [CommRing O] [Field K] [Algebra O K]
    [hO : Trait O K] (hl : IsUnit (l : O)) {Z Zs : SmallScheme₂} (f : Z ⟶ Sp O) (hf : IsProj f)
    (fs : Zs ⟶ Sp (IsLocalRing.ResidueField O)) (g : Zs ⟶ Z)
    (sq : IsPullback g fs f (specMapOfRingHom₂ (IsLocalRing.residue O))) : AcycMap Λ g := by
  have hs : SH O := hO.toSH
  have hn : IsUnit (((l ^ k : ℕ)) : O) := by
    rw [Nat.cast_pow]; exact hl.pow k
  have hb : UniversalPushforwardBaseChange Λ f := properBaseChange_of_isProj hn hf
  intro M ⟨a, ha⟩
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push f M a
  obtain ⟨φ', hb'⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g M) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := hb.baseChangeAlong_of_properBaseChange _ φ' φ _ _ hb' ⟨a, ha⟩ hφ
  refine DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ f) rfl (add_zero 0) ?_ hφ.acyc
  rw [← hb'.w]
  exact h1.acyc.comp (acycMap_spm_residue O L ⟨a, hL⟩) _ _

theorem quadric_total_acyclic_of_closure (hz : QuadricProjectiveClosureGeometry) (hb : SmoothBoundaryPushforwardBaseChange) (hq : QuadricSpecialFibreAcyclic) (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type)
    [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] (h2 : IsUnit ((2 * l : ℕ) : O)) (π : O)
    (h1 : ¬ IsUnit π) (m : ℕ) (hm : 1 ≤ m) (n : ℤ) (hn : 1 ≤ n) :
    Subsingleton (EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing O m π))) n) := by
  have h2' := h2
  rw [Nat.cast_mul, Nat.cast_ofNat] at h2'
  have h2O : IsUnit (2 : O) := isUnit_of_mul_isUnit_left h2'
  have hlO : IsUnit (l : O) := isUnit_of_mul_isUnit_right h2'
  obtain ⟨Z, f, j, hj, hf, hjf, hcov⟩ := hz O π m h2O hm
  have := hj
  have : IsProper f := hf.isProper
  have : IsQuasiCompactSeparated Z := IsQuasiCompactSeparated.of_hom f
  have sq1 : IsPullback (pullback.fst f (specMapOfRingHom₂ (IsLocalRing.residue O))) (pullback.snd f (specMapOfRingHom₂ (IsLocalRing.residue O)))
      f (specMapOfRingHom₂ (IsLocalRing.residue O)) := IsPullback.of_hasPullback _ _
  set g := pullback.fst f (specMapOfRingHom₂ (IsLocalRing.residue O))
  set fs := pullback.snd f (specMapOfRingHom₂ (IsLocalRing.residue O))
  have sq2 : IsPullback (pullback.fst j g) (pullback.snd j g) j g := IsPullback.of_hasPullback _ _
  set g' := pullback.fst j g
  set js := pullback.snd j g
  obtain ⟨a, ha⟩ := (bounded_single₂ _ : Bdd (done Λ (Sp (affineQuadricFamilyRing O m π))))
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push j (done Λ (Sp (affineQuadricFamilyRing O m π))) a
  obtain ⟨φ', hbc⟩ := exists_isBC sq2 φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g L) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := hb Λ l k O K hlO Z _ _ _ f j g fs js g' sq1 sq2 hcov L φ φ' hφ hbc
  have sq3 : IsPullback g' (js ≫ fs) (DworkFamily.DworkPicardLefschetz.Q.qStructMap O m π) (specMapOfRingHom₂ (IsLocalRing.residue O)) := by
    rw [← hjf]; exact sq2.paste_vert sq1
  have hvan := hq Λ l k O K h2 π h1 m _ g' (js ≫ fs) sq3 n hn
  have A3 := hφ'.acyc n n (zero_add _)
  have A2 := properBaseChange_acyclic_specialFibre (Λ := Λ) (K := K) hlO f hf fs g sq1 L ⟨a, hL⟩ n n (zero_add _)
  have A1 := hφ.acyc n n (zero_add _)
  haveI : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ g).obj L) n) := A3.injective.subsingleton
  haveI : Subsingleton (EtaleHypercohomology L n) := A2.injective.subsingleton
  exact A1.surjective.subsingleton

theorem quadricTotalVanishing_of_closure (hz : QuadricProjectiveClosureGeometry) (hb : SmoothBoundaryPushforwardBaseChange) (hq : QuadricSpecialFibreAcyclic) : DworkFamily.DworkPicardLefschetz.Q.QuadricTotalSpaceVanishing := by
  intro Λ _ l k _ O K _ _ _ hO h2 π h0 h1 m hm
  exact quadric_total_acyclic_of_closure hz hb hq Λ l k O K h2 π h1 m hm (2 * m) (by omega)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.OpenPushforwardBaseChange

variable {Λ : Type} [CommRing Λ]

theorem isBaseChange_swap_cartesian {X X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' L2 : D Λ S'} {φ1 : DerivedArrowOver p' 0 K' L'} {φ : DerivedArrowOver p 0 K L}
    {ψ : DerivedArrowOver g' 0 K' K} {χ : DerivedArrowOver g 0 L' L} (H : IsBC φ1 φ ψ χ) {φ2 : DerivedArrowOver p' 0 K' L2}
    (e : DerivedArrowOver (𝟙 S') 0 L2 L') (he : e.IsCartesianOfDegree) (h : φ2.comp e p' 0 = φ1) :
    IsBC φ2 φ ψ (e.comp χ g 0) where
  sq := H.sq
  c₁ := H.c₁
  c₂ := he.comp H.c₂ _ _
  w := by
    rw [← DerivedArrowOver.comp_assoc φ2 e χ (ef := p') (a := 0) (b := 0) (c := 0) (by simp) (by simp) H.sq.w.symm
      (by omega) (by omega) (by omega), h]
    exact H.w

theorem core {Z Q Zs Qs V W Vs Ws B G Bs Gs : SmallScheme₂}
    {j : Q ⟶ Z} {g : Zs ⟶ Z} {g' : Qs ⟶ Q} {js : Qs ⟶ Zs}
    {a : V ⟶ Z} [Etale a] {jW : W ⟶ V} {t : W ⟶ Q}
    {w : V ⟶ B} {wG : W ⟶ G} {j0 : G ⟶ B}
    {g0 : Bs ⟶ B} {h : Gs ⟶ G} {j0s : Gs ⟶ Bs}
    {gV : Vs ⟶ V} {gW : Ws ⟶ W} {jSpecial : Ws ⟶ Vs}
    {ws : Vs ⟶ Bs} {k : Ws ⟶ Gs} {iS : Vs ⟶ Zs} {ts : Ws ⟶ Qs}
    {L : D Λ Z} {φ : DerivedArrowOver j 0 (done Λ Q) L} {φ' : DerivedArrowOver js 0 (done Λ Qs) ((derivedEtalePullback Λ g).obj L)}
    {L0 : D Λ B} {φ0 : DerivedArrowOver j0 0 (done Λ G) L0} {φ0' : DerivedArrowOver j0s 0 (done Λ Gs) ((derivedEtalePullback Λ g0).obj L0)}
    (hφ : φ.IsPush) (H1 : IsBC φ' φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g L))
    (h0 : φ0.IsPush) (h0' : φ0'.IsPush) (H0 : IsBC φ0' φ0 (DerivedArrowOver.u h) (DerivedArrowOver.cartesianArrow g0 L0))
    (bw : BCAlong Λ j0 w) (bws : BCAlong Λ j0s ws)
    (sqA : IsPullback t jW j a) (sqW : IsPullback wG jW j0 w)
    (sqV : IsPullback gW jSpecial jW gV) (sqK : IsPullback k jSpecial j0s ws) (sqT : IsPullback ts jSpecial js iS)
    (e1 : k ≫ h = gW ≫ wG) (e2 : ws ≫ g0 = gV ≫ w) (e3 : ts ≫ g' = gW ≫ t) (e4 : iS ≫ g = gV ≫ a) :
    ∃ (φ'' : DerivedArrowOver jSpecial 0 (done Λ Ws) ((derivedEtalePullback Λ ws).obj ((derivedEtalePullback Λ g0).obj L0)))
      (ψ : DerivedArrowOver ts 0 (done Λ Ws) (done Λ Qs)) (χ : DerivedArrowOver iS 0 ((derivedEtalePullback Λ ws).obj ((derivedEtalePullback Λ g0).obj L0)) ((derivedEtalePullback Λ g).obj L)),
      IsBC φ'' φ' ψ χ ∧ φ''.IsPush := by
  obtain ⟨φV, bV⟩ := exists_isBC sqA φ (DerivedArrowOver.u t) (DerivedArrowOver.cartesianArrow a L) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pV := baseChangeAlong_etale j a φV φ _ _ bV (bounded_single₂ _) hφ
  obtain ⟨φW, bW⟩ := exists_isBC sqW φ0 (DerivedArrowOver.u wG) (DerivedArrowOver.cartesianArrow w L0) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pW := bw φW φ0 _ _ bW (bounded_single₂ _) h0
  obtain ⟨e, he, hee⟩ := push_unique pW pV
  have bA := isBaseChange_swap_cartesian bV e he hee
  obtain ⟨φs, bs⟩ := exists_isBC sqK φ0' (DerivedArrowOver.u k) (DerivedArrowOver.cartesianArrow ws _) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have ps := bws φs φ0' _ _ bs (bounded_single₂ _) h0'
  have b2 := bs.trans4i H0
  obtain ⟨χ1, b3⟩ := b2.isBC_congr_base₂ e2
  obtain ⟨ψ1, b4⟩ := b3.exists_isBC_congr e1
  obtain ⟨ψ2, χ2, b5⟩ := IsBC.descend4i bW sqV b4
  have b6 := b5.trans4i bA
  obtain ⟨χ3, b7⟩ := b6.isBC_congr_base₂ e4.symm
  obtain ⟨ψ3, b8⟩ := b7.exists_isBC_congr e3.symm
  obtain ⟨ψ4, χ4, b9⟩ := IsBC.descend4i H1 sqT b8
  exact ⟨φs, ψ4, χ4, b9, ps⟩

theorem isCartesianOfDegree_of_isPush_openImmersion {Q Z : SmallScheme₂} {j : Q ⟶ Z} [IsOpenImmersion j] {K : D Λ Q} {L : D Λ Z} {φ : DerivedArrowOver j 0 K L}
    (hK : Bdd K) (hφ : φ.IsPush) : φ.IsCartesianOfDegree := by
  have sq : IsPullback (𝟙 Q) (𝟙 Q) j j := IsKernelPair.id_of_mono j
  obtain ⟨φ1, b⟩ := exists_isBC sq φ (DerivedArrowOver.id K) (DerivedArrowOver.cartesianArrow j L) (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p1 := baseChangeAlong_etale j j φ1 φ _ _ b hK hφ
  have c1 : φ1.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ1).1 p1
  have h2 : (φ1.comp (DerivedArrowOver.cartesianArrow j L) (𝟙 Q ≫ j) 0 b.sq.w.symm).IsCartesianOfDegree := c1.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  rw [b.w] at h2
  have key : ∀ (E : Q ⟶ Z) (hE : E = j) (h1 : 𝟙 Q ≫ j = E), ((DerivedArrowOver.id K).comp φ E 0 h1).IsCartesianOfDegree → φ.IsCartesianOfDegree := by
    rintro _ rfl h1 hh
    simpa using hh
  exact key _ (by simp) _ h2

section poly
variable (O : Type) [CommRing O] [IsLocalRing O]

theorem isPushout_polynomial_residueField : IsPushout (CommRingCat.ofHom (algebraMap O (Polynomial O))) (CommRingCat.ofHom (IsLocalRing.residue O))
    (CommRingCat.ofHom (Polynomial.mapRingHom (IsLocalRing.residue O)))
    (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField O) (Polynomial (IsLocalRing.ResidueField O)))) := by
  have w : CommRingCat.ofHom (algebraMap O (Polynomial O)) ≫ CommRingCat.ofHom (Polynomial.mapRingHom (IsLocalRing.residue O)) =
      CommRingCat.ofHom (IsLocalRing.residue O) ≫
        CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField O) (Polynomial (IsLocalRing.ResidueField O))) := by
    ext c
    simp
  have hc : ∀ (s : PushoutCocone (CommRingCat.ofHom (algebraMap O (Polynomial O))) (CommRingCat.ofHom (IsLocalRing.residue O)))
      (c : O), s.inl.hom (Polynomial.C c) = s.inr.hom (IsLocalRing.residue O c) := fun s c =>
    congrArg (fun m => m.hom c) s.condition
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom Polynomial.X)))
    (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · ext1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simpa using (hc s c).symm
    · simp
  · ext c
    simp
  · ext1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have := congrArg (fun m => m.hom c) h2
      simpa [Polynomial.algebraMap_apply] using this
    · have := congrArg (fun m => m.hom Polynomial.X) h1
      simpa using this

theorem sq_poly : IsPullback (g0 O) (specMapOfRingHom₂ (algebraMap (IsLocalRing.ResidueField O) (Polynomial (IsLocalRing.ResidueField O))))
    (specMapOfRingHom₂ (algebraMap O (Polynomial O))) (specMapOfRingHom₂ (IsLocalRing.residue O)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_polynomial_residueField O)
end poly

theorem sq_open {Q Z W V : SmallScheme₂} (j : Q ⟶ Z) [IsOpenImmersion j] (a : V ⟶ Z) (jW : W ⟶ V) [IsOpenImmersion jW]
    (h : Set.range jW.base = a.base ⁻¹' Set.range j.base) :
    ∃ t : W ⟶ Q, IsPullback t jW j a := by
  have hr : Set.range jW.base = Set.range (pullback.snd j a).base := by
    rw [h]
    exact (IsOpenImmersion.range_pullbackSnd j a).symm
  let i := IsOpenImmersion.isoOfRangeEq jW (pullback.snd j a) hr
  have hs : i.hom ≫ pullback.snd j a = jW := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨i.hom ≫ pullback.fst j a, IsPullback.of_iso_pullback ⟨?_⟩ i rfl hs⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs]

theorem range_of_sq {Q Z Qs Zs : SmallScheme₂} {j : Q ⟶ Z} [IsOpenImmersion j] {g : Zs ⟶ Z} {g' : Qs ⟶ Q} {js : Qs ⟶ Zs}
    (sq : IsPullback g' js j g) : Set.range js.base = g.base ⁻¹' Set.range j.base := by
  have h2 : Set.range (pullback.snd j g).base = g.base ⁻¹' Set.range j.base := IsOpenImmersion.range_pullbackSnd j g
  have e' : ∀ y, js y = pullback.snd j g (sq.isoPullback.hom y) := fun y => by
    have := congrArg (fun m : Qs ⟶ Zs => m y) sq.isoPullback_hom_snd
    first | exact this.symm | simpa using this.symm
  rw [← h2]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨sq.isoPullback.hom y, (e' y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y', rfl⟩ := sq.isoPullback.hom.surjective y
    exact ⟨y', e' y'⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.OpenPushforwardBaseChange
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

open OpenPushforwardBaseChange in
theorem OpenPushforwardBaseChange.local_b (H : TraitGmPushforwardBaseChange) (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O))
    {Z Q Zs Qs V : SmallScheme₂} (f : Z ⟶ Sp O) (j : Q ⟶ Z) [IsOpenImmersion j] (g : Zs ⟶ Z)
    (fs : Zs ⟶ Sp (IsLocalRing.ResidueField O)) (js : Qs ⟶ Zs) (g' : Qs ⟶ Q)
    (sqZ : IsPullback g fs f (specMapOfRingHom₂ (IsLocalRing.residue O))) (sqQ : IsPullback g' js j g)
    (a : V ⟶ Z) [IsOpenImmersion a] [IsAffine V] (w : V ⟶ Sp (Polynomial O)) [Smooth w]
    (hw : w ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) = a ≫ f)
    (hr : a.base ⁻¹' Set.range j.base = w.base ⁻¹' Set.range (jR O).base)
    (L : D Λ Z) (φ : DerivedArrowOver j 0 (done Λ Q) L) (φ' : DerivedArrowOver js 0 (done Λ Qs) ((derivedEtalePullback Λ g).obj L))
    (hφ : φ.IsPush) (H1 : IsBC φ' φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g L)) :
    ∃ (Vs Ws : SmallScheme₂) (iS : Vs ⟶ Zs) (_ : Etale iS) (p' : Ws ⟶ Vs) (ts : Ws ⟶ Qs) (K' : D Λ Ws) (L' : D Λ Vs)
      (φ'' : DerivedArrowOver p' 0 K' L') (ψ : DerivedArrowOver ts 0 K' (done Λ Qs)) (χ : DerivedArrowOver iS 0 L' ((derivedEtalePullback Λ g).obj L)),
      Set.range iS.base = g.base ⁻¹' Set.range a.base ∧ IsBC φ'' φ' ψ χ ∧ φ''.IsPush := by
  have hs : SH O := inferInstance
  have hcl : IsAlgClosed (IsLocalRing.ResidueField O) := Trait.cl' (O := O) (K := K)
  have hiB : Inv l (Sp (Polynomial O)) := by
    have h1 : IsUnit ((l : Polynomial O)) := by
      have := hl.map (Polynomial.C : O →+* Polynomial O)
      rwa [map_natCast] at this
    have := h1.map (Scheme.ΓSpecIso (.of (Polynomial O))).inv.hom
    rwa [map_natCast] at this
  have hiS : Inv l (Sp (Polynomial (IsLocalRing.ResidueField O))) := by
    have h1 : IsUnit ((l : Polynomial (IsLocalRing.ResidueField O))) := by
      have := (hl.map (IsLocalRing.residue O)).map (Polynomial.C : IsLocalRing.ResidueField O →+* Polynomial _)
      rwa [map_natCast, map_natCast] at this
    have := h1.map (Scheme.ΓSpecIso (.of (Polynomial (IsLocalRing.ResidueField O)))).inv.hom
    rwa [map_natCast] at this
  have sqVs := IsPullback.of_hasPullback a g
  have sqW := IsPullback.of_hasPullback (jR O) w
  have sqG := IsPullback.of_hasPullback (jR O) (g0 O)
  have sqP := sq_poly O
  haveI : IsOpenImmersion (jR O) := IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial O)
  haveI : IsOpenImmersion (pullback.snd (jR O) w) := inferInstance
  obtain ⟨t, sqA⟩ := sq_open j a (pullback.snd (jR O) w) (by
    rw [hr]
    exact IsOpenImmersion.range_pullbackSnd (jR O) w)
  have sqV := IsPullback.of_hasPullback (pullback.snd (jR O) w) (pullback.fst a g)
  have c1 : (pullback.fst a g ≫ w) ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) =
      (pullback.snd a g ≫ fs) ≫ specMapOfRingHom₂ (IsLocalRing.residue O) := by
    rw [Category.assoc, hw, ← Category.assoc, sqVs.w, Category.assoc, Category.assoc, sqZ.w]
  let ws : pullback a g ⟶ Sp (Polynomial (IsLocalRing.ResidueField O)) := sqP.lift _ _ c1
  have obj610 : ws ≫ g0 O = pullback.fst a g ≫ w := sqP.lift_fst _ _ c1
  have hsndSquare : ws ≫ specMapOfRingHom₂ (algebraMap _ (Polynomial (IsLocalRing.ResidueField O))) = pullback.snd a g ≫ fs :=
    sqP.lift_snd _ _ c1
  have hspecialPullback : IsPullback (pullback.fst a g) ws w (g0 O) := by
    have big := sqVs.paste_vert sqZ
    rw [← hsndSquare, ← hw] at big
    exact IsPullback.of_bot big obj610.symm sqP
  haveI : Smooth ws := MorphismProperty.of_isPullback hspecialPullback ‹Smooth w›
  haveI : IsAffineHom (pullback.fst a g) := MorphismProperty.of_isPullback hspecialPullback.flip (inferInstance : IsAffineHom (g0 O))
  haveI : IsAffine (pullback a g) := isAffine_of_isAffineHom (pullback.fst a g)
  have c2 : (pullback.fst (pullback.snd (jR O) w) (pullback.fst a g) ≫ pullback.fst (jR O) w) ≫ jR O =
      (pullback.snd (pullback.snd (jR O) w) (pullback.fst a g) ≫ ws) ≫ g0 O := by
    rw [Category.assoc, Category.assoc, obj610, ← (sqV.paste_horiz sqW).w, Category.assoc]
  let kk := sqG.lift _ _ c2
  have k1 : kk ≫ pullback.fst (jR O) (g0 O) = _ := sqG.lift_fst _ _ c2
  have k2 : kk ≫ pullback.snd (jR O) (g0 O) = _ := sqG.lift_snd _ _ c2
  have sqK : IsPullback kk (pullback.snd (pullback.snd (jR O) w) (pullback.fst a g)) (pullback.snd (jR O) (g0 O)) ws := by
    have big := sqV.paste_horiz sqW
    rw [← k1, ← obj610] at big
    exact IsPullback.of_right big k2 sqG
  have c3 : (pullback.fst (pullback.snd (jR O) w) (pullback.fst a g) ≫ t) ≫ j =
      (pullback.snd (pullback.snd (jR O) w) (pullback.fst a g) ≫ pullback.snd a g) ≫ g := by
    rw [Category.assoc, Category.assoc, ← sqVs.w, ← (sqV.paste_horiz sqA).w, Category.assoc]
  let ts := sqQ.lift _ _ c3
  have t1 : ts ≫ g' = _ := sqQ.lift_fst _ _ c3
  have t2 : ts ≫ js = _ := sqQ.lift_snd _ _ c3
  have sqT : IsPullback ts (pullback.snd (pullback.snd (jR O) w) (pullback.fst a g)) js (pullback.snd a g) := by
    have big := sqV.paste_horiz sqA
    rw [← t1, sqVs.w] at big
    exact IsPullback.of_right big t2 sqQ
  haveI : IsQuasiCompactSeparated (Sp (Polynomial O)) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Sp (Polynomial (IsLocalRing.ResidueField O))) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (Sp (Localization.Away (Polynomial.X : Polynomial O))) := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated V := ⟨inferInstance, inferInstance⟩
  haveI : IsQuasiCompactSeparated (pullback a g) := ⟨inferInstance, inferInstance⟩
  haveI : IsAffine (pullback (jR O) (g0 O)) := inferInstance
  haveI : IsQuasiCompactSeparated (pullback (jR O) (g0 O)) := ⟨inferInstance, inferInstance⟩
  obtain ⟨L0, φ0, h0, -⟩ := exists_isPush_bdd (jR O) (done Λ _) (bounded_single₂ _) 0
  obtain ⟨φ0', H0⟩ := exists_isBC sqG φ0 (DerivedArrowOver.u (pullback.fst (jR O) (g0 O))) (DerivedArrowOver.cartesianArrow (g0 O) L0)
    (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h0' : φ0'.IsPush := H Λ l k O K hl _ _ _ sqG L0 φ0 φ0' h0 H0
  obtain ⟨φ'', ψ, χ, hb, hp⟩ := core hφ H1 h0 h0' H0 (smooth_baseChange_along hiB (jR O) w) (smooth_baseChange_along hiS _ ws) sqA sqW sqV sqK sqT k1 obj610 t1 sqVs.w.symm
  exact ⟨_, _, pullback.snd a g, inferInstance, _, ts, _, _, φ'', ψ, χ,
    IsOpenImmersion.range_pullbackSnd a g, hb, hp⟩

open OpenPushforwardBaseChange in
theorem smoothBoundaryBaseChange_of_traitGm : TraitGmPushforwardBaseChange → SmoothBoundaryPushforwardBaseChange := by
  intro H Λ _ l k _ O K _ _ _ _ hl Z Q Zs Qs _ f j _ g fs js g' sqZ sqQ hc L φ φ' hφ hb
  refine DerivedArrowOver.isPush_of_cover φ' (bounded_single₂ _) fun s => ?_
  rcases hc (g s) with ⟨q, hq⟩ | ⟨V, w, hz, hsm, hw, hr⟩
  · haveI : IsOpenImmersion js := MorphismProperty.of_isPullback sqQ ‹IsOpenImmersion j›
    have hc' : φ'.IsCartesianOfDegree := hb.isCartesian_of_isBaseChange (isCartesianOfDegree_of_isPush_openImmersion (bounded_single₂ _) hφ)
    have hs : s ∈ Set.range js.base := by
      rw [range_of_sq sqQ]
      exact ⟨q, hq⟩
    exact ⟨Qs, Qs, js, inferInstance, 𝟙 Qs, 𝟙 Qs, _, _, DerivedArrowOver.id _, DerivedArrowOver.id _, φ', hs,
      ⟨IsKernelPair.id_of_mono js, DerivedArrowOver.id_isCartesianOfDegree _, hc', rfl⟩, (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree _)⟩
  · haveI := hsm
    obtain ⟨U, hU, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (X := Z) (x := g s) (U := V) hz
    have hle' : U ≤ V := hle
    haveI : IsAffine U.toScheme := hU
    have ei : Z.homOfLE hle' ≫ V.ι = U.ι := Scheme.homOfLE_ι _ _
    have hw' : (Z.homOfLE hle' ≫ w) ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) = U.ι ≫ f := by
      rw [Category.assoc, hw, ← Category.assoc, ei]
    have hr' : U.ι.base ⁻¹' Set.range j.base = (Z.homOfLE hle' ≫ w).base ⁻¹' Set.range (jR O).base := by
      ext x
      have e1 := Set.ext_iff.1 hr (Z.homOfLE hle' x)
      have e2 : U.ι x = V.ι (Z.homOfLE hle' x) := (congrArg (fun m : U.toScheme ⟶ Z => m x) ei).symm
      show U.ι x ∈ Set.range j.base ↔ w (Z.homOfLE hle' x) ∈ Set.range (jR O).base
      rw [e2]
      exact e1
    obtain ⟨Vs, Ws, iS, he, p', ts, K', L', φ'', ψ, χ, hrg, hbc, hp⟩ :=
      OpenPushforwardBaseChange.local_b H Λ l k O K hl f j g fs js g' sqZ sqQ U.ι (Z.homOfLE hle' ≫ w) hw' hr' L φ φ' hφ hb
    have hs : s ∈ Set.range iS.base := by
      rw [hrg]
      show g s ∈ Set.range U.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    exact ⟨Vs, Ws, iS, he, p', ts, K', L', φ'', ψ, χ, hs, hbc, hp⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.TraitAffineLineGysin

section geo
variable (R : Type) [CommRing R]

abbrev tR : Γ(Sp (Polynomial R), ⊤) := (Scheme.ΓSpecIso (.of (Polynomial R))).inv Polynomial.X

abbrev pR : Sp (Polynomial R) ⟶ Sp R := specMapOfRingHom₂ (algebraMap R (Polynomial R))

abbrev affineLineZeroSection : Sp R ⟶ Sp (Polynomial R) := specMapOfRingHom₂ (Polynomial.evalRingHom (0 : R) : Polynomial R →+* R)

instance isOpenImmersion_affineLineOpenPart : IsOpenImmersion (jR R) := IsOpenImmersion.of_isLocalization Polynomial.X

theorem ev_surj : Function.Surjective (Polynomial.evalRingHom (0 : R) : Polynomial R →+* R) :=
  fun c => ⟨Polynomial.C c, by simp⟩

instance isClosedImmersion_affineLineZeroSection : IsClosedImmersion (affineLineZeroSection R) := IsClosedImmersion.spec_of_surjective _ (ev_surj R)

theorem range_j : Set.range (jR R) = (Sp (Polynomial R)).basicOpen (tR R) := by
  have e1 := PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : Polynomial R))
    (Polynomial.X : Polynomial R)
  rw [basicOpen_eq_of_affine]
  exact e1

theorem compl_range_z : (Set.range (affineLineZeroSection R))ᶜ = Set.range (jR R) := by
  have e1 := PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : Polynomial R))
    (Polynomial.X : Polynomial R)
  have e2 := range_comap_of_surjective _ _ (ev_surj R)
  have hk : RingHom.ker (Polynomial.evalRingHom (0 : R) : Polynomial R →+* R) = Ideal.span {Polynomial.X} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    rfl
  rw [hk, PrimeSpectrum.zeroLocus_span] at e2
  refine (congrArg compl e2).trans (.trans ?_ e1.symm)
  exact (PrimeSpectrum.basicOpen_eq_zeroLocus_compl _).symm

theorem unit_t : IsUnit (fn (jR R) (tR R)) := by
  have e : fn (jR R) (tR R) = (Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial R)))).inv
      (algebraMap _ _ (Polynomial.X : Polynomial R)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R))))) _).symm
  rw [e]
  exact (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial R)).map
    (Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial R)))).inv.hom

variable {R} in
theorem fn_map {S : Type} [CommRing S] (a : R →+* S) : fn (specMapOfRingHom₂ (Polynomial.mapRingHom a)) (tR R) = tR S := by
  have e : fn (specMapOfRingHom₂ (Polynomial.mapRingHom a)) (tR R) = (Scheme.ΓSpecIso (.of (Polynomial S))).inv
      (Polynomial.mapRingHom a (Polynomial.X : Polynomial R)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Polynomial.mapRingHom a))) _).symm
  rw [e]
  simp

variable {R} in
theorem z_map {S : Type} [CommRing S] (a : R →+* S) :
    affineLineZeroSection S ≫ specMapOfRingHom₂ (Polynomial.mapRingHom a) = specMapOfRingHom₂ a ≫ affineLineZeroSection R := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext p <;> simp

theorem smooth_G : Smooth (jR R ≫ pR R) := by
  have : SmoothOfRelativeDimension 1 (pR R) := (isA1_spec R).fin.smooth
  have : Smooth (pR R) := SmoothOfRelativeDimension.smooth 1 _
  infer_instance

end geo

section pull
variable {X Y X' Y' : SmallScheme₂} {a : X' ⟶ X} {b : X' ⟶ Y'} {c : X ⟶ Y} {d : Y' ⟶ Y}

theorem range_pull (sq : IsPullback a b c d) : Set.range b = d ⁻¹' Set.range c := by
  have e := Scheme.Pullback.range_snd c d
  have hb : ∀ x, pullback.snd c d (sq.isoPullback.hom x) = b x := fun x => by
    rw [← Scheme.Hom.comp_apply, sq.isoPullback_hom_snd]
  rw [← e]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨sq.isoPullback.hom x, hb x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x', rfl⟩ := sq.isoPullback.hom.surjective x
    exact ⟨x', (hb x').symm⟩

end pull

theorem exists_prim_sh (O : Type) [CommRing O] [HenselianLocalRing O] [IsAlgClosed (IsLocalRing.ResidueField O)]
    (n : ℕ) (hn0 : n ≠ 0) (hn : IsUnit (n : O)) : ∃ ζ : O, Prim n ζ := by
  have hnk : (n : IsLocalRing.ResidueField O) ≠ 0 := by
    have := hn.map (IsLocalRing.residue O)
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨z, hz⟩ := AffineLineGysinTriangle.exists_prim (IsLocalRing.ResidueField O) n hnk
  obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective z
  have ha₀ : IsUnit a₀ := by
    have hz0 : IsUnit (IsLocalRing.residue O a₀) := by
      refine IsUnit.of_pow_eq_one hz.1 hn0
    exact isUnit_of_map_unit (IsLocalRing.residue O) _ hz0
  have hm : (Polynomial.X ^ n - Polynomial.C (1 : O)).Monic := Polynomial.monic_X_pow_sub_C _ hn0
  obtain ⟨a, ha, hd⟩ := HenselianLocalRing.is_henselian _ hm a₀
    (by
      rw [← IsLocalRing.residue_eq_zero_iff]
      simp [hz.1])
    (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, map_natCast, Polynomial.eval_natCast]
      exact hn.mul (ha₀.pow _))
  have hr : IsLocalRing.residue O a = IsLocalRing.residue O a₀ := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hd
  refine ⟨a, ?_, fun i hi hin => ?_⟩
  · have : Polynomial.eval a (Polynomial.X ^ n - Polynomial.C (1 : O)) = 0 := ha
    simpa [sub_eq_zero] using this
  · refine isUnit_of_map_unit (IsLocalRing.residue O) _ ?_
    rw [map_sub, map_pow, map_one, hr]
    exact hz.2 i hi hin

variable {Λ : Type} [CommRing Λ]

theorem bij_of_gen {A B : Type*} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (e : A →ₗ[Λ] B)
    {a : A} (ha : AffineLineGysinTriangle.Gen Λ a) (hb : AffineLineGysinTriangle.Gen Λ (e a)) : Function.Bijective e := by
  have : (fun r : Λ => r • e a) = e ∘ fun r => r • a := by ext r; simp
  unfold AffineLineGysinTriangle.Gen at hb
  rw [this] at hb
  exact (Function.Bijective.of_comp_iff _ ha).1 hb

theorem gen_of_map {A B : Type*} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] (e : A →ₗ[Λ] B)
    (he : Function.Bijective e) {a : A} (hb : AffineLineGysinTriangle.Gen Λ (e a)) : AffineLineGysinTriangle.Gen Λ a := by
  have : (fun r : Λ => r • e a) = e ∘ fun r => r • a := by ext r; simp
  unfold AffineLineGysinTriangle.Gen at hb
  rw [this] at hb
  exact (Function.Bijective.of_comp_iff' he _).1 hb

theorem u_act_kap {X Y : SmallScheme₂} (f : X ⟶ Y) {n : ℕ} [Tor Λ n] {ζ u : Γ(Y, ⊤)} (hζ : Prim n ζ) (hu : IsUnit u)
    {ζ' u' : Γ(X, ⊤)} (hζ' : Prim n ζ') (hu' : IsUnit u') (e₁ : ζ' = fn f ζ) (e₂ : u' = fn f u) :
    (DerivedArrowOver.u f).act ((kap n hζ hu (done Λ Y)).act (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ Y) 0) 1) 1 =
      (kap n hζ' hu' (done Λ X)).act (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ X) 0) 1 := by
  have h := kap_nat hζ hu (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) (done Λ Y)) hζ' hu' e₁ e₂
  rw [Int.negOnePow_zero, one_smul] at h
  have h1 := DerivedArrowOver.act_act (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) (done Λ Y)) (kap n hζ hu (done Λ Y))
    (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ Y) 0) (Category.comp_id f) (a := 1) (b := 1) (d := 1) (by omega) (by omega) (by omega)
  have h2 := DerivedArrowOver.act_act (kap n hζ' hu' (done Λ X)) (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) (done Λ Y))
    (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ Y) 0) (Category.id_comp f) (a := 0) (b := 1) (d := 1) (by omega) (by omega) (by omega)
  rw [AffineLineGysinTriangle.u_act_id] at h2
  rw [h1, h2]
  exact congrArg (fun x => DerivedArrowOver.act x (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ Y) 0) 1) h.symm

variable {l k : ℕ} [hΛ : Coef Λ l k]

theorem gen_kap {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hl : (l : Ω) ≠ 0) {A' G' : SmallScheme₂} {f' : A' ⟶ Sp Ω}
    {t' : Γ(A', ⊤)} (h : IsAffineLineOver f' t') (j' : G' ⟶ A') [IsOpenImmersion j'] (hj : Set.range j' = A'.basicOpen t')
    {ζ : Γ(G', ⊤)} (hζ : Prim (l ^ k) ζ) (hu : IsUnit (fn j' t')) :
    AffineLineGysinTriangle.Gen Λ ((kap (l ^ k) hζ hu (done Λ G')).act (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ G') 0) 1) := by
  have hb := bijective_kap_act_const_Gm hl h (ModuleCat.of Λ Λ) j' hj hζ hu
  have := h1b_conn h j' hj
  exact AffineLineGysinTriangle.Gen.map ((kap (l ^ k) hζ hu _).actLinearMap 0 1) hb (AffineLineGysinTriangle.gen_id _)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.TraitAffineLineGysin
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.TraitAffineLineGysin

section loc
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem isOpenImmersion_specialFibre_punctured {Gs : SmallScheme₂} {js : Gs ⟶ Sp (Polynomial (IsLocalRing.ResidueField O))}
    {h : Gs ⟶ Sp (Localization.Away (Polynomial.X : Polynomial O))} (sq : IsPullback h js (jR O) (g0 O)) :
    IsOpenImmersion js :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance

theorem range_specialFibre_punctured_eq_basicOpen {Gs : SmallScheme₂} {js : Gs ⟶ Sp (Polynomial (IsLocalRing.ResidueField O))}
    {h : Gs ⟶ Sp (Localization.Away (Polynomial.X : Polynomial O))} (sq : IsPullback h js (jR O) (g0 O)) :
    Set.range js = (Sp (Polynomial (IsLocalRing.ResidueField O))).basicOpen (tR _) := by
  rw [range_pull sq, range_j, ← fn_map (IsLocalRing.residue O), ← Scheme.preimage_basicOpen_top]
  rfl

theorem pre_range : (g0 O) ⁻¹' Set.range (jR O) = Set.range (jR (IsLocalRing.ResidueField O)) := by
  rw [range_j, range_j, ← fn_map (IsLocalRing.residue O), ← Scheme.preimage_basicOpen_top]
  rfl

end loc

variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {O K : Type} [CommRing O] [Field K] [Algebra O K]
  [hO : Trait O K]

include hΛ hO in
theorem acyclic_puncturedLine_specialFibre (hl : IsUnit (l : O)) {Gs : SmallScheme₂} {js : Gs ⟶ Sp (Polynomial (IsLocalRing.ResidueField O))}
    {h : Gs ⟶ Sp (Localization.Away (Polynomial.X : Polynomial O))} (sq : IsPullback h js (jR O) (g0 O)) :
    (DerivedArrowOver.u h : DerivedArrowOver h 0 (done Λ Gs) (done Λ _)).Acyc := by
  have := hO.cl
  have := hO.cl'
  have : Smooth (jR O ≫ pR O) := smooth_G O
  have := isOpenImmersion_specialFibre_punctured sq
  have hs := range_specialFibre_punctured_eq_basicOpen sq
  have hlK : (l : K) ≠ 0 := by
    have := hl.map (algebraMap O K)
    rw [map_natCast] at this
    exact this.ne_zero
  have hlk : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    have := hl.map (IsLocalRing.residue O)
    rw [map_natCast] at this
    exact this.ne_zero
  have sqA := IsPullback.of_hasPullback (pR O) (specMapOfRingHom₂ (algebraMap O K))
  set a := pullback.fst (pR O) (specMapOfRingHom₂ (algebraMap O K))
  set f' := pullback.snd (pR O) (specMapOfRingHom₂ (algebraMap O K))
  have hA : IsAffineLineOver f' (fn a (tR O)) := IsAff.bc (isA1_spec O) sqA
  have sqG := IsPullback.of_hasPullback (jR O) a
  set g' := pullback.fst (jR O) a
  set j' := pullback.snd (jR O) a
  have hj' : Set.range j' = (pullback (pR O) (specMapOfRingHom₂ (algebraMap O K))).basicOpen (fn a (tR O)) := by
    rw [range_pull sqG, range_j, ← Scheme.preimage_basicOpen_top]
    rfl
  have sq' : IsPullback g' (j' ≫ f') (jR O ≫ pR O) (specMapOfRingHom₂ (algebraMap O K)) := sqG.paste_vert sqA
  have : IsQuasiCompactSeparated (Sp (Localization.Away (Polynomial.X : Polynomial O))) := IsQuasiCompactSeparated.of_isAffine
  have hK : ∀ i, Function.Bijective (puL Λ g' i) := fun i => smoothTraitGenericRestriction_holds Λ l k O K hl _ _ (jR O ≫ pR O) (j' ≫ f') g' sq' i
  have hn0 : l ^ k ≠ 0 := Tor.ne Λ
  have hnu : IsUnit ((l ^ k : ℕ) : O) := by
    rw [Nat.cast_pow]; exact hl.pow k
  obtain ⟨ζ₀, hζ₀⟩ := exists_prim_sh O (l ^ k) hn0 hnu
  have hζ := hζ₀.map ((Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : Polynomial O)))).inv.hom.comp
    (algebraMap O (Localization.Away (Polynomial.X : Polynomial O))))
  have hu := unit_t O
  set e := (kap (l ^ k) hζ hu (done Λ _)).act (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ _) 0) 1 with he
  have e1 : fn g' (fn (jR O) (tR O)) = fn j' (fn a (tR O)) := by
    rw [← kap_fn_comp, ← kap_fn_comp, sqG.w]
  have e2 : fn h (fn (jR O) (tR O)) = fn js (tR _) := by
    rw [← kap_fn_comp, sq.w, kap_fn_comp, fn_map]
  have uK : IsUnit (fn j' (fn a (tR O))) := e1 ▸ hu.map g'.appTop.hom
  have uS : IsUnit (fn js (tR (IsLocalRing.ResidueField O))) := e2 ▸ hu.map h.appTop.hom
  have gK := gen_kap (Λ := Λ) hlK hA j' hj' (hζ.fn g') uK
  have gS := gen_kap (Λ := Λ) hlk (isA1_spec (IsLocalRing.ResidueField O)) js hs (hζ.fn h) uS
  rw [← u_act_kap g' hζ hu (hζ.fn g') uK rfl e1.symm] at gK
  rw [← u_act_kap h hζ hu (hζ.fn h) uS rfl e2.symm] at gS
  have g1 : AffineLineGysinTriangle.Gen Λ e := gen_of_map (puL Λ g' 1) (hK 1) gK
  have b1 : Function.Bijective (puL Λ h 1) := bij_of_gen _ g1 gS
  have c1 := h1b_conn (isA1_spec (IsLocalRing.ResidueField O)) js hs
  have c2 := h1b_conn hA j' hj'
  have g0' : AffineLineGysinTriangle.Gen Λ (DerivedArrowOver.id _ : EtaleHypercohomology (done Λ (Sp (Localization.Away (Polynomial.X : Polynomial O)))) 0) := by
    refine gen_of_map (puL Λ g' 0) (hK 0) ?_
    show AffineLineGysinTriangle.Gen Λ ((DerivedArrowOver.u g').act _ 0)
    rw [AffineLineGysinTriangle.u_act_id]
    exact AffineLineGysinTriangle.gen_id _
  have b0 : Function.Bijective (puL Λ h 0) := by
    refine bij_of_gen _ g0' ?_
    show AffineLineGysinTriangle.Gen Λ ((DerivedArrowOver.u h).act _ 0)
    rw [AffineLineGysinTriangle.u_act_id]
    exact AffineLineGysinTriangle.gen_id _
  intro n m hm
  obtain rfl : n = m := by omega
  have triv : ∀ {A B : Type 1} [AddCommGroup A] [AddCommGroup B] [Subsingleton A] [Subsingleton B] (f : A → B),
      Function.Bijective f := fun f => ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  rcases lt_or_ge n 0 with hn | hn
  · have := AffineLineGysinTriangle.subsingleton_cohomology_of_neg (Λ := Λ) (Sp (Localization.Away (Polynomial.X : Polynomial O))) n hn
    have := AffineLineGysinTriangle.subsingleton_cohomology_of_neg (Λ := Λ) Gs n hn
    exact triv _
  rcases eq_or_ne n 0 with rfl | hn0'
  · exact b0
  rcases eq_or_ne n 1 with rfl | hn1
  · exact b1
  have hn2 : 1 < n := by omega
  have s1 : Subsingleton (EtaleHypercohomology (done Λ (pullback (jR O) a)) n) := subsingleton_cohomology_const_Gm hlK hA (ModuleCat.of Λ Λ) j' hj' n hn2
  have s2 := (hK n).1.subsingleton
  have s3 : Subsingleton (EtaleHypercohomology (done Λ Gs) n) :=
    subsingleton_cohomology_const_Gm hlk (isA1_spec (IsLocalRing.ResidueField O)) (ModuleCat.of Λ Λ) js hs n hn2
  exact triv _

include hΛ in
theorem acyclic_affineLine_specialFibre [SH O] [IsAlgClosed (IsLocalRing.ResidueField O)] (hl : IsUnit (l : O)) :
    (DerivedArrowOver.u (g0 O) : DerivedArrowOver (g0 O) 0 (done Λ _) (done Λ _)).Acyc := by
  have hlk : IsUnit (l : IsLocalRing.ResidueField O) := by
    have := hl.map (IsLocalRing.residue O)
    rwa [map_natCast] at this
  have a1 : (DerivedArrowOver.u (pR O) : DerivedArrowOver (pR O) 0 (done Λ _) (done Λ _)).Acyc :=
    ((isA1_spec O).isPush (inv_of_isUnit hl) (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)).acyc
  have a2 : (DerivedArrowOver.u (pR (IsLocalRing.ResidueField O)) : DerivedArrowOver _ 0 (done Λ _) (done Λ _)).Acyc :=
    ((isA1_spec (IsLocalRing.ResidueField O)).isPush (inv_of_isUnit hlk) (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)).acyc
  have a3 : (DerivedArrowOver.u (specMapOfRingHom₂ (IsLocalRing.residue O)) : DerivedArrowOver _ 0 (done Λ _) (done Λ _)).Acyc :=
    (acycMap_spm_residue O).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _)
  have w : g0 O ≫ pR O = pR (IsLocalRing.ResidueField O) ≫ specMapOfRingHom₂ (IsLocalRing.residue O) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp
  have c := a2.comp a3 (ef := g0 O ≫ pR O) (d := 0) w.symm (by omega)
  rw [DerivedArrowOver.cst_comp _ w.symm, ← DerivedArrowOver.cst_comp _ rfl] at c
  exact DerivedArrowOver.Acyc.of_comp_right rfl (by omega) c a1

theorem vanOn_g0 [IsLocalRing O] {C : D Λ (Sp (Polynomial O))} (hv : VanOn C (Set.range (jR O))) :
    VanOn ((derivedEtalePullback Λ (g0 O)).obj C) (Set.range (affineLineZeroSection (IsLocalRing.ResidueField O)))ᶜ := by
  intro x hx
  rw [compl_range_z, ← pre_range] at hx
  have h2 : (x.map (g0 O)).pt ∈ Set.range (jR O) := by
    have e : (x.map (g0 O)).pt = g0 O x.pt := Scheme.Hom.comp_apply _ _ _
    rw [e]
    exact hx
  exact (hv _ h2).of_iso ((derivedPullbackCompIso Λ x.x (g0 O) _ rfl).app C)

theorem cart_g0_acyc_of_vanOn_range [SH O] {C : D Λ (Sp (Polynomial O))} (hC : Bdd C) (hv : VanOn C (Set.range (jR O))) :
    (DerivedArrowOver.cartesianArrow (g0 O) C).Acyc := by
  have hz : VanOn C (Set.range (affineLineZeroSection O))ᶜ := by rwa [compl_range_z]
  have hv' := vanOn_g0 hv
  have p₀ : (DerivedArrowOver.cartesianArrow (affineLineZeroSection O) C).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree _ _).isPush_closed hz
  have p₁ := (DerivedArrowOver.cart_isCartesianOfDegree (affineLineZeroSection (IsLocalRing.ResidueField O)) ((derivedEtalePullback Λ (g0 O)).obj C)).isPush_closed hv'
  have w := z_map (IsLocalRing.residue O)
  have ce := (DerivedArrowOver.cart_isCartesianOfDegree (affineLineZeroSection (IsLocalRing.ResidueField O)) ((derivedEtalePullback Λ (g0 O)).obj C)).comp
    (DerivedArrowOver.cart_isCartesianOfDegree (g0 O) C) (fg := affineLineZeroSection (IsLocalRing.ResidueField O) ≫ g0 O) (k := 0) rfl (by omega)
  obtain ⟨v, hv₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (affineLineZeroSection O) C).bij (specMapOfRingHom₂ (IsLocalRing.residue O)) _ w.symm 0 0 (by omega) _).2
    ((DerivedArrowOver.cartesianArrow (affineLineZeroSection (IsLocalRing.ResidueField O)) ((derivedEtalePullback Λ (g0 O)).obj C)).comp (DerivedArrowOver.cartesianArrow (g0 O) C) _ 0 rfl (by omega))
  dsimp only at hv₁
  have cv : v.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp w.symm (by omega) (hv₁ ▸ ce) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have av : v.Acyc := (acycMap_spm_residue O).acyc cv ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hC)
  have ac := av.comp p₀.acyc (ef := affineLineZeroSection (IsLocalRing.ResidueField O) ≫ g0 O) (d := 0) w.symm (by omega)
  rw [hv₁] at ac
  exact DerivedArrowOver.Acyc.of_comp_left rfl (by omega) ac p₁.acyc

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.TraitAffineLineGysin
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

namespace TraitAffineLineGysin
variable {Λ : Type} [CommRing Λ] {X Z : SmallScheme₂}

theorem isZero_of_push {i : Z ⟶ X} {M : D Λ Z} {N : D Λ X} {ψ : DerivedArrowOver i 0 M N} (hp : ψ.IsPush) (hM : IsZero M) :
    IsZero N := by
  have h0 : ∀ a b : DerivedArrowOver i 0 M N, a = b := fun a b =>
    ((shiftFunctor (D Λ Z) (0 : ℤ)).map_isZero hM).eq_of_tgt (show (derivedEtalePullback Λ i).obj N ⟶ _ from a) b
  have h : DerivedArrowOver.id N = (0 : DerivedArrowOver (𝟙 X) 0 N N) := (hp 0 0 (by omega) N).1 (h0 _ _)
  have h1 : DerivedArrowOver.ofD₀ (𝟙 N) = DerivedArrowOver.ofD₀ (0 : N ⟶ N) := by
    rw [ofD₀_zero4h]; exact h
  exact (IsZero.iff_id_eq_zero N).2 ((DerivedArrowOver.ofD₀_bij N N).1 h1)

theorem van_cone {G S : SmallScheme₂} (j : G ⟶ S) {L₁ L₂ C : D Λ S} {K₀ : D Λ G}
    (φ₁ : DerivedArrowOver j 0 K₀ L₁) (φ₂ : DerivedArrowOver j 0 K₀ L₂) (T : Tri L₁ L₂ C) (c₁ : φ₁.IsCartesianOfDegree) (c₂ : φ₂.IsCartesianOfDegree)
    (ha : φ₂.comp T.a j 0 = φ₁) : IsZero ((derivedEtalePullback Λ j).obj C) := by
  obtain ⟨T₀, hA⟩ := T.exists_pull j φ₁ φ₂ (DerivedArrowOver.cartesianArrow j C) c₁ c₂ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 : T₀.a.comp φ₁ j 0 = φ₁ := hA.a.trans ha
  have h3 : (T₀.a.comp φ₁ j 0).IsCartesianOfDegree := by rw [h1]; exact c₁
  exact T₀.isCartesianOfDegree_a_iff.1 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h3 c₁)

theorem sub_cone {L₁ L₂ C : D Λ X} (T : Tri L₁ L₂ C)
    (h : ∀ m, Function.Bijective fun c : EtaleHypercohomology L₁ m => T.a.comp c (𝟙 X) m) (m : ℤ) : Subsingleton (EtaleHypercohomology C m) := by
  have exact_aL_bL := fun m => Tri.exact_aL_bL T (𝟙 X) (done Λ X) m
  have exBC := fun m k hk => Tri.exact_bL_cL T (𝟙 X) (done Λ X) m k hk
  have exact_connecting_first := fun m k hk => Tri.exact_connecting_first T (𝟙 X) (done Λ X) m k hk
  have key : ∀ x : EtaleHypercohomology C m, x = 0 := by
    intro x
    have hc : Tri.cL T (𝟙 X) (done Λ X) m (1 + m) rfl x = 0 := by
      have e1 := (exact_connecting_first m _ rfl).apply_apply_eq_zero x
      exact (h _).1 (e1.trans (map_zero (Tri.aL T (𝟙 X) (done Λ X) (1 + m))).symm)
    obtain ⟨y, rfl⟩ := (exBC m _ rfl x).1 hc
    obtain ⟨w, rfl⟩ := (h m).2 y
    exact (exact_aL_bL m).apply_apply_eq_zero w
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end TraitAffineLineGysin

open AffineLineGysinTriangle TraitAffineLineGysin in
theorem gysin_traitGmPushforwardBaseChange_holds : TraitGmPushforwardBaseChange := by
  intro Λ _ l k _ O K _ _ _ hO hl Gs js h sq L φ φ' hφ hB
  have := hO.cl'
  have := isOpenImmersion_specialFibre_punctured sq
  have hLb : Bdd L := hφ.bdd (bounded_single₂ _)
  obtain ⟨a, ha⟩ := (hφ 0 0 (by omega) (done Λ _)).2 (DerivedArrowOver.u (jR O))
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone a
  replace ha : φ.comp T.a (jR O) 0 = DerivedArrowOver.u (jR O) := ha
  have hφc := isCartesianOfDegree_of_push_open (jR O) (bounded_single₂ _) hφ
  have hz := isZero_pull_cone (jR O) φ T hφc ha
  have hv := vanOn_of_pull (jR O) C hz
  have hCb : Bdd C := T.bdd₃ (bounded_single₂ _) hLb
  obtain ⟨T₀, hA⟩ := T.exists_pull (g0 O) (DerivedArrowOver.u (g0 O)) (DerivedArrowOver.cartesianArrow (g0 O) L) (DerivedArrowOver.cartesianArrow (g0 O) C)
    (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hLa : (DerivedArrowOver.cartesianArrow (g0 O) L).Acyc := hA.acyc₂ (acyclic_affineLine_specialFibre hl) (cart_g0_acyc_of_vanOn_range hCb hv)
  obtain ⟨Ls, φs, -, hφs⟩ := DerivedArrowOver.exists_push js (done Λ Gs) 0
  obtain ⟨b, hb⟩ := (hφs 0 0 (by omega) _).2 φ'
  replace hb : φs.comp b js 0 = φ' := hb
  obtain ⟨N, T₂, rfl⟩ := Tri.exists_cone b
  have hφsc := isCartesianOfDegree_of_push_open js (bounded_single₂ _) hφs
  have hφ'c : φ'.IsCartesianOfDegree := by
    have c := (DerivedArrowOver.cst_isCartesianOfDegree (f := h) (ModuleCat.of Λ Λ)).comp hφc (fg := h ≫ jR O) (k := 0) rfl (by omega)
    have c' : ((DerivedArrowOver.u h : DerivedArrowOver h 0 (done Λ Gs) (done Λ _)).comp φ (h ≫ jR O) 0).IsCartesianOfDegree := c
    rw [← hB.w] at c'
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ c' (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hzN := van_cone js φ' φs T₂ hφ'c hφsc hb
  have hvN := vanOn_of_pull js N hzN
  have hvN' : VanOn N (Set.range (affineLineZeroSection (IsLocalRing.ResidueField O)))ᶜ := by
    rw [TraitAffineLineGysin.compl_range_z, TraitAffineLineGysin.range_j, ← range_specialFibre_punctured_eq_basicOpen sq]
    exact hvN
  have hp := (DerivedArrowOver.cart_isCartesianOfDegree (affineLineZeroSection (IsLocalRing.ResidueField O)) N).isPush_closed hvN'
  have hU := acyclic_puncturedLine_specialFibre (Λ := Λ) (K := K) hl sq
  have hbij : ∀ m, Function.Bijective fun c : EtaleHypercohomology ((derivedEtalePullback Λ (g0 O)).obj L) m => T₂.a.comp c (𝟙 _) m := by
    intro m
    have e : (fun c : EtaleHypercohomology L m => (DerivedArrowOver.u h).act (φ.act c m) m) = (fun y : EtaleHypercohomology Ls m => φs.act y m) ∘
        (fun c : EtaleHypercohomology ((derivedEtalePullback Λ (g0 O)).obj L) m => T₂.a.comp c (𝟙 _) m) ∘
        (fun c : EtaleHypercohomology L m => (DerivedArrowOver.cartesianArrow (g0 O) L).act c m) := by
      ext1 c
      simp only [Function.comp]
      rw [← DerivedArrowOver.act_id_map T₂.a _ (by omega),
        DerivedArrowOver.act_act φs T₂.a _ (Category.comp_id js) (a := m) (b := m) (d := 0) (by omega) (by omega) (by omega), hb,
        DerivedArrowOver.act_act φ' (DerivedArrowOver.cartesianArrow (g0 O) L) c hB.sq.w.symm (a := m) (b := m) (d := 0) (by omega) (by omega) (by omega),
        hB.w, DerivedArrowOver.act_act _ φ c rfl (a := m) (b := m) (d := 0) (by omega) (by omega) (by omega)]
    have b1 : Function.Bijective fun c : EtaleHypercohomology L m => (DerivedArrowOver.u h).act (φ.act c m) m :=
      (hU m m (by omega)).comp (hφ.acyc m m (by omega))
    rw [e] at b1
    have b2 := (Function.Bijective.of_comp_iff' (hφs.acyc m m (by omega)) _).1 b1
    exact (Function.Bijective.of_comp_iff _ (hLa m m (by omega))).1 b2
  have hN := sub_cone T₂ hbij
  have hM : IsZero ((derivedEtalePullback Λ (affineLineZeroSection (IsLocalRing.ResidueField O))).obj N) := (isZero_iff_hypercohomology _).2 fun m => by
    have := hN m
    exact (hp.acyc m m (by omega)).2.subsingleton
  have cb : T₂.a.IsCartesianOfDegree := T₂.isCartesianOfDegree_a_iff.2 (isZero_of_push hp hM)
  rw [← hb]
  exact hφs.comp cb.isPush _ _

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricConeVanishing

open DworkFamily.DworkPicardLefschetz.Q.QuadricGenericFibrePushout
open Polynomial (C X)

section
variable {κ : Type} [Field κ] {m : ℕ} {c : κ} {T : Type} [CommRing T]

def lft (b : κ →+* T) (y : Fin (2 * m) → T) (h : ∑ i, y i ^ 2 = b c) : affineQuadricFamilyRing κ m c →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom b y) (kills_span _ _ (by simp [h]))

theorem lft_apply_coord (b : κ →+* T) (y : Fin (2 * m) → T) (h : ∑ i, y i ^ 2 = b c) (i : Fin (2 * m)) :
    lft b y h (coord κ m c i) = y i := by
  simp [lft, coord]

theorem quadricLift_algebraMap (b : κ →+* T) (y : Fin (2 * m) → T) (h : ∑ i, y i ^ 2 = b c) (x : κ) :
    lft b y h (algebraMap κ _ x) = b x := by
  have e : algebraMap κ (affineQuadricFamilyRing κ m c) x = Ideal.Quotient.mk _ (MvPolynomial.C x) := rfl
  rw [e]
  simp [lft]

theorem q_ext {f g : affineQuadricFamilyRing κ m c →+* T} (h1 : ∀ x, f (algebraMap κ _ x) = g (algebraMap κ _ x))
    (h2 : ∀ i, f (coord κ m c i) = g (coord κ m c i)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h1 h2)
end

theorem sum_sc {A : Type} [CommRing A] {d : ℕ} (y : Fin d → A) {z : A} (h : ∑ i, y i ^ 2 = z) :
    ∑ i, (C (y i) * X : Polynomial A) ^ 2 = C z * X ^ 2 := by
  rw [← h, map_sum, Finset.sum_mul]
  simp [mul_pow]

variable (κ : Type) [Field κ] (m : ℕ)

theorem sum_coord_sq_eq_zero : ∑ i, coord κ m 0 i ^ 2 = 0 := by
  rw [coord_rel, map_zero]

def sc : affineQuadricFamilyRing κ m 0 →+* Polynomial (affineQuadricFamilyRing κ m 0) :=
  lft (T := Polynomial (affineQuadricFamilyRing κ m 0)) (C.comp (algebraMap κ _)) (fun i => C (coord κ m 0 i) * X)
    ((sum_sc _ (sum_coord_sq_eq_zero κ m)).trans (by simp))

def vx : affineQuadricFamilyRing κ m 0 →+* κ := lft (RingHom.id κ) (fun _ => 0) (by simp)

theorem sc_one : (Polynomial.evalRingHom (1 : affineQuadricFamilyRing κ m 0)).comp (sc κ m) = RingHom.id _ := by
  refine q_ext (fun x => ?_) (fun i => ?_)
  · simp [sc, quadricLift_algebraMap]
  · simp [sc, lft_apply_coord]

theorem sc_zero : (Polynomial.evalRingHom (0 : affineQuadricFamilyRing κ m 0)).comp (sc κ m) =
    (algebraMap κ (affineQuadricFamilyRing κ m 0)).comp (vx κ m) := by
  refine q_ext (fun x => ?_) (fun i => ?_)
  · simp [sc, vx, quadricLift_algebraMap]
  · simp [sc, vx, lft_apply_coord]

theorem vx_comp_algebraMap : (vx κ m).comp (algebraMap κ (affineQuadricFamilyRing κ m 0)) = RingHom.id κ := by
  ext x
  simp [vx, quadricLift_algebraMap]

theorem specMap_comp₂₃ {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := by
  simp only [specMapOfRingHom₂, ← Spec.map_comp]
  rfl

theorem specMap_ringHom_id₂ {A : Type} [CommRing A] : specMapOfRingHom₂ (RingHom.id A) = 𝟙 _ := by
  simp only [specMapOfRingHom₂]
  exact Spec.map_id _

theorem ev_alg {A : Type} [CommRing A] (a : A) :
    (Polynomial.evalRingHom a).comp (algebraMap A (Polynomial A)) = RingHom.id A := by
  ext x
  simp

variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
variable [IsAlgClosed κ]

theorem pt_van (n : ℤ) (hn : 1 ≤ n) : Subsingleton (EtaleHypercohomology (done Λ (Sp κ)) n) :=
  ⟨fun a b => (sheaf_cohomology_pos_eq_zero_strictlyHenselian (B := κ) _ n (by omega) a).trans (sheaf_cohomology_pos_eq_zero_strictlyHenselian (B := κ) _ n (by omega) b).symm⟩

include hΛ in
theorem cone_van (hl : (l : κ) ≠ 0) (n : ℤ) (hn : 1 ≤ n) : Subsingleton (EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing κ m 0))) n) := by
  have hu : IsUnit (l : affineQuadricFamilyRing κ m 0) := by
    have := (IsUnit.mk0 _ hl).map (algebraMap κ (affineQuadricFamilyRing κ m 0))
    rwa [map_natCast] at this
  have hb := DworkFamily.DworkPicardLefschetz.AffineLineHomotopy.contr Λ l k (Sp (Polynomial (affineQuadricFamilyRing κ m 0))) (Sp (affineQuadricFamilyRing κ m 0)) (Sp κ) (inv_of_isUnit hu)
    (specMapOfRingHom₂ (algebraMap _ _)) _ (isA1_spec (affineQuadricFamilyRing κ m 0)) (specMapOfRingHom₂ (Polynomial.evalRingHom 0)) (specMapOfRingHom₂ (Polynomial.evalRingHom 1))
    (by rw [specMap_comp₂₃, ev_alg, specMap_ringHom_id₂]) (by rw [specMap_comp₂₃, ev_alg, specMap_ringHom_id₂]) (specMapOfRingHom₂ (sc κ m)) (specMapOfRingHom₂ (algebraMap κ _)) (specMapOfRingHom₂ (vx κ m))
    (by rw [specMap_comp₂₃, vx_comp_algebraMap, specMap_ringHom_id₂]) (by rw [specMap_comp₂₃, sc_one, specMap_ringHom_id₂]) (by rw [specMap_comp₂₃, specMap_comp₂₃, sc_zero]) n
  exact QuadricFibrationCoordinates.sub_of_bij hb (pt_van κ n hn)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricConeVanishing
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

open DworkFamily.DworkPicardLefschetz.Q.QuadricGenericFibrePushout in
theorem auxiliary_property_holds₂ : QuadricSpecialFibreAcyclic := by
  intro Λ _ l k _ O K _ _ _ _ h2l π hπ m Qs g' q hP n hn
  have : IsAlgClosed (IsLocalRing.ResidueField O) := Trait.cl' (O := O) (K := K)
  have hl : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    have h := h2l.map (IsLocalRing.residue O)
    rw [map_natCast, Nat.cast_mul] at h
    exact right_ne_zero_of_mul h.ne_zero
  have e : algebraMap O (IsLocalRing.ResidueField O) π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).2 ((IsLocalRing.mem_maximalIdeal π).2 hπ)
  have P := isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_square O (IsLocalRing.ResidueField O) π m)
  have hv : Subsingleton (EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing (IsLocalRing.ResidueField O) m
      (algebraMap O (IsLocalRing.ResidueField O) π)))) n) := by
    rw [e]
    exact QuadricConeVanishing.cone_van (k := k) _ m hl n hn
  have hP' : IsPullback g' q (DworkFamily.DworkPicardLefschetz.Q.qStructMap O m π) (specMapOfRingHom₂ (algebraMap O (IsLocalRing.ResidueField O))) := hP
  exact QuadricFibrationCoordinates.sub_of_bij (QuadricFibrationCoordinates.bij_iso Λ (hP'.isoIsPullback _ _ P).hom n) hv

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
