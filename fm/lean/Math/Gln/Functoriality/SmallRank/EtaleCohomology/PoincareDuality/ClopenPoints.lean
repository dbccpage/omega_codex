import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ShriekUnit
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem DerivedArrowOver.IsExt0.bij_c3 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {V : SmallScheme₂} {e : W ⟶ Y} {j' : V ⟶ W} {e' : V ⟶ X} (sq : IsPullback j' e' e j) {M : D Λ W} {M' : D Λ V}
    (χ : DerivedArrowOver j' 0 M' M) (hχ : χ.IsCartesianOfDegree) (n : ℤ) (b : DerivedArrowOver e' n M' K) {je : V ⟶ Y} (hje : j' ≫ e = je) :
    ∃! a : DerivedArrowOver e n M L, χ.comp a je n hje (by omega) = b.comp φ je n (sq.w.symm.trans hje) (by omega) := by
  subst hje; exact h.bij sq χ hχ n b

theorem isIso_of_isZero_c3 {C : Type*} [Category* C] [HasZeroMorphisms C] {A B : C} (f : A ⟶ B) (hA : IsZero A)
    (hB : IsZero B) : IsIso f := ⟨⟨0, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

theorem DerivedArrowOver.isCartesianOfDegree_of_isZero_c3 {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) (h₁ : IsZero ((derivedEtalePullback Λ f).obj L))
    (h₂ : IsZero K) : φ.IsCartesianOfDegree :=
  isIso_of_isZero_c3 _ h₁ ((shiftFunctor (D Λ X) (0 : ℤ)).map_isZero h₂)

section DL
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Y ⟶ Sp Ω) [LocallyOfFiniteType p] [IsSeparated p]
  {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → (Sp Ω ⟶ Y)) (hinj : Function.Injective s)
  (hs : ∀ i, s i ≫ p = 𝟙 _) [ho : ∀ i, IsOpenImmersion (s i)] (K : D Λ Y)
  (hK : ∀ x : Sp Ω ⟶ Y, x ≫ p = 𝟙 _ → (∀ i, x ≠ s i) → IsZero ((derivedEtalePullback Λ x).obj K))
include hinj hs hK

theorem pieces_c3 : ∃ (E : ι → D Λ Y) (π : ∀ i, DerivedArrowOver (s i) 0 ((derivedEtalePullback Λ (s i)).obj K) (E i))
    (κ : ∀ i, DerivedArrowOver (𝟙 Y) 0 K (E i)) (ρ : ∀ i, DerivedArrowOver (𝟙 Y) 0 (E i) K), (∀ i, (π i).IsExt0) ∧ (∀ i, (π i).IsPush) ∧
    (∀ i, (DerivedArrowOver.cartesianArrow (s i) K).comp (κ i) (s i) 0 = π i) ∧ (∀ i, (π i).comp (ρ i) (s i) 0 = DerivedArrowOver.cartesianArrow (s i) K) ∧
    ∀ i i', i ≠ i' → ∀ {M : D Λ (Sp Ω)} (ψ : DerivedArrowOver (s i) 0 M (E i')), ψ = 0 := by
  choose E π hπ using fun i => exists_isExt0 (Λ := Λ) (s i) ((derivedEtalePullback Λ (s i)).obj K)
  have hc : ∀ i, IsClosedImmersion (s i) := fun i => isClosedImmersion_of_section_c3 p (s i) (hs i)
  have hpush : ∀ i, (π i).IsPush := fun i => (hπ i).1.1.isPush_closed (hπ i).1.2
  have hκ : ∀ i, ∃ κ : DerivedArrowOver (𝟙 Y) 0 K (E i), (DerivedArrowOver.cartesianArrow (s i) K).comp κ (s i) 0 = π i := fun i => by
    obtain ⟨a, ha, -⟩ := (hπ i).1.bij_c3 (IsPullback.of_id_snd (f := s i)) (DerivedArrowOver.cartesianArrow (s i) K) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0
      (DerivedArrowOver.id _) (Category.comp_id _)
    exact ⟨a, ha.trans (DerivedArrowOver.id_comp _)⟩
  have hρ : ∀ i, ∃ ρ : DerivedArrowOver (𝟙 Y) 0 (E i) K, (π i).comp ρ (s i) 0 = DerivedArrowOver.cartesianArrow (s i) K := fun i =>
    (hpush i).ex_c3 (Category.comp_id _) (by omega) _
  choose κ hκ using hκ
  choose ρ hρ using hρ
  refine ⟨E, π, κ, ρ, fun i => (hπ i).1, hpush, hκ, hρ, fun i i' hii' M ψ => ψ.eq_zero_of_isZero_c3 ?_⟩
  refine (hπ i').1.2 ({ Ω := Ω, x := s i } : GPt Y) fun hm => hii' (hinj ?_)
  exact section_eq_c3 p (s i) (s i') (hs i) (hs i') hm

end DL

theorem DerivedArrowOver.comp_isCartesianOfDegree_congr_c3 {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg fg' : X ⟶ Z} (e : fg = fg') (h h' hk hk') :
    (φ.comp ψ fg k h hk).IsCartesianOfDegree ↔ (φ.comp ψ fg' k h' hk').IsCartesianOfDegree := by subst e; rfl

theorem DerivedArrowOver.IsCartesianOfDegree.acyc_id_c3 {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) 0 K L} (h : φ.IsCartesianOfDegree) : φ.Acyc :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 h).acyc

theorem DerivedArrowOver.act_zero_c3 {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k = 0 := map_zero (φ.actLinearMap n k h)

theorem DerivedArrowOver.act_sub_c3 {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (c c' : EtaleHypercohomology L n)
    (h : m + n = k) : φ.act (c - c') k = φ.act c k - φ.act c' k := map_sub (φ.actLinearMap n k h) c c'

section DL2
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Y ⟶ Sp Ω) [LocallyOfFiniteType p] [IsSeparated p]
  {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → (Sp Ω ⟶ Y)) (hinj : Function.Injective s)
  (hs : ∀ i, s i ≫ p = 𝟙 _) [ho : ∀ i, IsOpenImmersion (s i)] (K : D Λ Y)
  (hK : ∀ x : Sp Ω ⟶ Y, x ≫ p = 𝟙 _ → (∀ i, x ≠ s i) → IsZero ((derivedEtalePullback Λ x).obj K))
include hinj hs hK

omit [Fintype ι] in
theorem isCartesianOfDegree_sum_comp [Fintype ι] {E : ι → D Λ Y} (π : ∀ i, DerivedArrowOver (s i) 0 ((derivedEtalePullback Λ (s i)).obj K) (E i))
    (κ : ∀ i, DerivedArrowOver (𝟙 Y) 0 K (E i)) (ρ : ∀ i, DerivedArrowOver (𝟙 Y) 0 (E i) K)
    (hκ : ∀ i, (DerivedArrowOver.cartesianArrow (s i) K).comp (κ i) (s i) 0 = π i) (hρ : ∀ i, (π i).comp (ρ i) (s i) 0 = DerivedArrowOver.cartesianArrow (s i) K)
    (hz : ∀ i i', i ≠ i' → ∀ {M : D Λ (Sp Ω)} (ψ : DerivedArrowOver (s i) 0 M (E i')), ψ = 0) :
    (∑ i, (κ i).comp (ρ i) (𝟙 Y) 0).IsCartesianOfDegree := by
  set f := ∑ i, (κ i).comp (ρ i) (𝟙 Y) 0
  have key : ∀ x, x ≫ p = 𝟙 _ → ((DerivedArrowOver.cartesianArrow x K).comp f x 0).IsCartesianOfDegree := by
    intro x hx
    rw [DerivedArrowOver.comp_sum_c3]
    by_cases hxs : ∃ i, x = s i
    · obtain ⟨i, rfl⟩ := hxs
      have e1 : ∀ j, (DerivedArrowOver.cartesianArrow (s i) K).comp ((κ j).comp (ρ j) (𝟙 Y) 0) (s i) 0 =
          ((DerivedArrowOver.cartesianArrow (s i) K).comp (κ j) (s i) 0).comp (ρ j) (s i) 0 := fun j =>
        (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (by omega)
          (by omega) (by omega)).symm
      rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [e1, hz i j (Ne.symm hj) ((DerivedArrowOver.cartesianArrow (s i) K).comp (κ j) (s i) 0), DerivedArrowOver.zero_comp])
        (fun h => absurd (Finset.mem_univ i) h), e1, hκ, hρ]
      exact DerivedArrowOver.cart_isCartesianOfDegree _ _
    · push Not at hxs
      exact DerivedArrowOver.isCartesianOfDegree_of_isZero_c3 _ (hK x hx hxs) (hK x hx hxs)
  exact DerivedArrowOver.isCartesianOfDegree_of_closed p f fun x hx =>
    (DerivedArrowOver.comp_isCartesianOfDegree_congr_c3 _ _ (Category.comp_id x).symm _ _ _ _).1 (key x hx)

theorem map_c3 {M : D Λ Y} (G : DerivedArrowOver (𝟙 Y) 0 M K) (hG : ∀ i, (DerivedArrowOver.cartesianArrow (s i) M).comp G (s i) 0 = 0) : G = 0 := by
  obtain ⟨E, π, κ, ρ, hE, hP, hκ, hρ, hz⟩ := pieces_c3 p s hinj hs K hK
  have hf := isCartesianOfDegree_sum_comp p s hinj hs K hK π κ ρ hκ hρ hz
  set f := ∑ i, (κ i).comp (ρ i) (𝟙 Y) 0
  have hGκ : ∀ j, G.comp (κ j) (𝟙 Y) 0 = 0 := by
    intro j
    obtain ⟨a, -, hu⟩ := (hE j).bij_c3 (IsPullback.of_id_snd (f := s j)) (DerivedArrowOver.cartesianArrow (s j) M) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0
      (0 : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((derivedEtalePullback Λ (s j)).obj M) ((derivedEtalePullback Λ (s j)).obj K)) (Category.comp_id _)
    have h1 := hu (G.comp (κ j) (𝟙 Y) 0) (by
      beta_reduce
      rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (by omega)
        (by omega) (by omega), hG j, DerivedArrowOver.zero_comp, DerivedArrowOver.zero_comp])
    have h2 := hu 0 (by beta_reduce; rw [DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp])
    exact h1.trans h2.symm
  have : G.comp f (𝟙 Y) 0 = (0 : DerivedArrowOver (𝟙 Y) 0 M K).comp f (𝟙 Y) 0 := by
    rw [DerivedArrowOver.zero_comp, DerivedArrowOver.comp_sum_c3]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (by omega)
      (by omega) (by omega), hGκ, DerivedArrowOver.zero_comp]
  exact hf.inj_c3 (m := 0) (k := 0) (Category.comp_id _) (by omega) this


theorem coh_c3 (n : ℤ) : Function.Bijective fun (c : EtaleHypercohomology K n) (i : ι) => (DerivedArrowOver.cartesianArrow (s i) K).act c n := by
  obtain ⟨E, π, κ, ρ, hE, hP, hκ, hρ, hz⟩ := pieces_c3 p s hinj hs K hK
  have hf := (isCartesianOfDegree_sum_comp p s hinj hs K hK π κ ρ hκ hρ hz).acyc_id_c3 n n (by omega)
  set F : DerivedArrowOver (𝟙 Y) 0 K K := ∑ i, (κ i).comp (ρ i) (𝟙 Y) 0 with hF
  have hπa : ∀ i, Function.Bijective fun c : EtaleHypercohomology (E i) n => (π i).act c n := fun i => (hP i).acyc n n (by omega)
  constructor
  · intro c c' hcc
    have h0 : ∀ i, (DerivedArrowOver.cartesianArrow (s i) K).act (c - c') n = 0 := fun i => by
      rw [DerivedArrowOver.act_sub_c3 _ c c' (by omega)]
      exact sub_eq_zero.mpr (congrFun hcc i)
    have hρ0 : ∀ i, (ρ i).act (c - c') n = 0 := fun i => by
      apply (hπa i).1
      beta_reduce
      rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) (π i) (ρ i) _ (Category.comp_id _) (by omega) (by omega) (by omega),
        hρ, h0, DerivedArrowOver.act_zero_c3 _ (by omega)]
    have : F.act (c - c') n = F.act (0 : EtaleHypercohomology K n) n := by
      rw [hF, DerivedArrowOver.sum_act_c3 _ _ _ (by omega), DerivedArrowOver.act_zero_c3 _ (by omega)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← DerivedArrowOver.act_act (a := n) (b := n) (d := 0) (κ i) (ρ i) _ (Category.comp_id _) (by omega) (by omega)
        (by omega), hρ0, DerivedArrowOver.act_zero_c3 _ (by omega)]
    exact sub_eq_zero.mp (hf.1 this)
  · intro dd
    choose e he using fun i => (hπa i).2 (dd i)
    refine ⟨∑ j, (κ j).act (e j) n, funext fun i => ?_⟩
    beta_reduce
    rw [DerivedArrowOver.act_sum_c3 _ _ _ (by omega), Finset.sum_eq_single i (fun j _ hj => by
        rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ (κ j) _ (Category.comp_id _) (by omega) (by omega) (by omega),
          hz i j (Ne.symm hj) ((DerivedArrowOver.cartesianArrow (s i) K).comp (κ j) (s i) 0), DerivedArrowOver.zero_act_c3])
      (fun h => absurd (Finset.mem_univ i) h),
      DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ (κ i) _ (Category.comp_id _) (by omega) (by omega) (by omega), hκ]
    exact he i

end DL2
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

section pt
variable {U T : SmallScheme₂} (j : U ⟶ X) (q : X ⟶ T) {Ω : Type} [Field Ω] (tt : Sp Ω ⟶ T)
abbrev geometricFibreFst : pullback q tt ⟶ X := pullback.fst q tt
abbrev geometricFibreSnd : pullback q tt ⟶ Sp Ω := pullback.snd q tt
abbrev RestrictedGeometricFibre := pullback j (geometricFibreFst q tt)
abbrev restrictedFibreFst : RestrictedGeometricFibre j q tt ⟶ U := pullback.fst j (geometricFibreFst q tt)
abbrev restrictedFibreSnd : RestrictedGeometricFibre j q tt ⟶ pullback q tt := pullback.snd j (geometricFibreFst q tt)
abbrev ht_c3 : RestrictedGeometricFibre j q tt ⟶ Sp Ω := restrictedFibreSnd j q tt ≫ geometricFibreSnd q tt
abbrev Sec_c3 := {s : Sp Ω ⟶ RestrictedGeometricFibre j q tt // s ≫ ht_c3 j q tt = 𝟙 _}
variable {j q tt}
abbrev sectionPoint (s : Sec_c3 j q tt) : Sp Ω ⟶ U := s.1 ≫ restrictedFibreFst j q tt
abbrev sectionFibrePoint₂ (s : Sec_c3 j q tt) : Sp Ω ⟶ pullback q tt := s.1 ≫ restrictedFibreSnd j q tt

theorem isPullback_geometricFibre : IsPullback (geometricFibreFst q tt) (geometricFibreSnd q tt) q tt := IsPullback.of_hasPullback _ _
theorem isPullback_restrictedFibre : IsPullback (restrictedFibreFst j q tt) (ht_c3 j q tt) (j ≫ q) tt :=
  (IsPullback.of_hasPullback j (geometricFibreFst q tt)).paste_vert isPullback_geometricFibre

theorem q_c3 (s : Sec_c3 j q tt) : sectionFibrePoint₂ s ≫ geometricFibreSnd q tt = 𝟙 _ := by rw [Category.assoc]; exact s.2
theorem t_c3 (s : Sec_c3 j q tt) : sectionFibrePoint₂ s ≫ geometricFibreFst q tt = sectionPoint s ≫ j := by
  simp only [Category.assoc]; rw [← pullback.condition]
theorem h_c3 (s : Sec_c3 j q tt) : sectionPoint s ≫ j ≫ q = tt := by
  rw [Category.assoc, isPullback_restrictedFibre.w, ← Category.assoc, s.2, Category.id_comp]

variable [IsOpenImmersion j] [QuasiCompact j] [IsProper q] [Etale (j ≫ q)]
include j q tt

instance : Etale (ht_c3 j q tt) := MorphismProperty.of_isPullback (P := @Etale) (isPullback_restrictedFibre (j := j) (q := q) (tt := tt)) inferInstance
instance : QuasiCompact (ht_c3 j q tt) := MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_restrictedFibre (j := j) (q := q) (tt := tt)) inferInstance
instance : IsSeparated (ht_c3 j q tt) := MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_restrictedFibre (j := j) (q := q) (tt := tt)) inferInstance
instance (s : Sec_c3 j q tt) : IsOpenImmersion s.1 := isOpenImmersion_of_section_c3 _ s.1 s.2
instance (s : Sec_c3 j q tt) : IsOpenImmersion (sectionFibrePoint₂ s) := by unfold sectionFibrePoint₂; infer_instance

theorem finite_sec_c3 : Finite (Sec_c3 j q tt) := finite_sections_c3 (ht_c3 j q tt)

theorem sectionFibrePoint_injective₂ : Function.Injective (sectionFibrePoint₂ (j := j) (q := q) (tt := tt)) := fun _ _ h =>
  Subtype.ext ((cancel_mono (restrictedFibreSnd j q tt)).1 h)

end pt
section qside
variable {U T : SmallScheme₂} {j : U ⟶ X} {q : X ⟶ T} [IsOpenImmersion j] [QuasiCompact j] [IsProper q] [Etale (j ≫ q)]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] {tt : Sp Ω ⟶ T}

theorem q_side_c3 {B : D Λ U} {B' : D Λ X} {e : DerivedArrowOver j 0 B B'} (he : e.IsExt0) {Q : D Λ (Sp Ω)}
    (φt : DerivedArrowOver (geometricFibreSnd q tt) 0 ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B') Q) (hφt : φt.IsPush) [Fintype (Sec_c3 j q tt)] (n : ℤ) :
    Function.Bijective fun (c : EtaleHypercohomology Q n) (s : Sec_c3 j q tt) =>
      ((DerivedArrowOver.cartesianArrow (sectionFibrePoint₂ s) ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B')).comp φt (𝟙 _) 0 (q_c3 s)).act c n := by
  classical
  have hK : ∀ x : Sp Ω ⟶ pullback q tt, x ≫ geometricFibreSnd q tt = 𝟙 _ → (∀ s : Sec_c3 j q tt, x ≠ sectionFibrePoint₂ s) →
      IsZero ((derivedEtalePullback Λ x).obj ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B')) := by
    intro x hx hne
    by_cases hr : (x ≫ geometricFibreFst q tt) (IsLocalRing.closedPoint Ω) ∈ Set.range j
    · obtain ⟨m, hm⟩ := factor_of_pt_c3 (x ≫ geometricFibreFst q tt) j hr
      exfalso
      refine hne ⟨pullback.lift m x hm, ?_⟩ ?_
      · show pullback.lift m x hm ≫ pullback.snd j (geometricFibreFst q tt) ≫ geometricFibreSnd q tt = _
        rw [pullback.lift_snd_assoc, hx]
      · exact (pullback.lift_snd _ _ _).symm
    · exact (he.2 { Ω := Ω, x := x ≫ geometricFibreFst q tt } hr).of_iso ((derivedPullbackCompIso Λ x (geometricFibreFst q tt) _ rfl).app B')
  have hdl := coh_c3 (geometricFibreSnd q tt) (fun s : Sec_c3 j q tt => sectionFibrePoint₂ s) sectionFibrePoint_injective₂ q_c3 _ hK n
  have : (fun (c : EtaleHypercohomology Q n) (s : Sec_c3 j q tt) =>
      ((DerivedArrowOver.cartesianArrow (sectionFibrePoint₂ s) ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B')).comp φt (𝟙 _) 0 (q_c3 s)).act c n) =
      (fun (c : EtaleHypercohomology ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B') n) (s : Sec_c3 j q tt) => (DerivedArrowOver.cartesianArrow (sectionFibrePoint₂ s) _).act c n) ∘
        fun c : EtaleHypercohomology Q n => φt.act c n := by
    funext c s
    exact (DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ c (q_c3 s) (by omega) (by omega) (by omega)).symm
  rw [this]
  exact hdl.comp (hφt.acyc n n (by omega))

end qside
section sep
variable {U T : SmallScheme₂} {j : U ⟶ X} {q : X ⟶ T} [IsOpenImmersion j] [QuasiCompact j] [IsProper q] [Etale (j ≫ q)]
  {Ω : Type} [Field Ω] {tt : Sp Ω ⟶ T}

theorem sep_c3 (s s' : Sec_c3 j q tt) (hss : s ≠ s') (y : GPt (Sp Ω)) : y.x ≫ sectionPoint s ≫ j ≠ y.x ≫ sectionPoint s' ≫ j := by
  intro hy
  have h1 : y.x ≫ sectionPoint s = y.x ≫ sectionPoint s' := (cancel_mono j).1 (by simpa only [Category.assoc] using hy)
  have h2 : y.x ≫ s.1 = y.x ≫ s'.1 := by
    apply pullback.hom_ext
    · simpa only [Category.assoc] using h1
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [← pullback.condition, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ j) h1
      · have e1 : y.x ≫ s.1 ≫ ht_c3 j q tt = y.x ≫ s'.1 ≫ ht_c3 j q tt := by rw [s.2, s'.2]
        simpa only [Category.assoc] using e1
  have h3 : s.1 (IsLocalRing.closedPoint Ω) = s'.1 (IsLocalRing.closedPoint Ω) := by
    have := congrArg (fun g : Sp y.Ω ⟶ RestrictedGeometricFibre j q tt => g (IsLocalRing.closedPoint y.Ω)) h2
    rw [← spec_field_point_eq_closedPoint (y.x (IsLocalRing.closedPoint y.Ω))]
    exact this
  exact hss (Subtype.ext (section_eq_c3 (ht_c3 j q tt) s.1 s'.1 s.2 s'.2 ⟨_, h3.symm⟩))

end sep
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

section constr
variable {U T : SmallScheme₂} {j : U ⟶ X} [IsOpenImmersion j] {q : X ⟶ T} [IsProper q] [Etale (j ≫ q)]

abbrev graphSection (j : U ⟶ X) (q : X ⟶ T) : U ⟶ pullback q (j ≫ q) := pullback.lift j (𝟙 U) (by simp)

omit [IsOpenImmersion j] [IsProper q] [Etale (j ≫ q)] in
theorem snd_c3 : graphSection j q ≫ pullback.snd q (j ≫ q) = 𝟙 U := pullback.lift_snd _ _ _
omit [IsOpenImmersion j] [IsProper q] [Etale (j ≫ q)] in
theorem fst_c3 : graphSection j q ≫ pullback.fst q (j ≫ q) = j := pullback.lift_fst _ _ _

instance : IsOpenImmersion (graphSection j q) := by
  have : Etale (graphSection j q ≫ pullback.fst q (j ≫ q)) := by rw [fst_c3]; infer_instance
  have : Etale (graphSection j q) := Etale.of_comp _ (pullback.fst q (j ≫ q))
  have : IsSplitMono (graphSection j q) := ⟨⟨⟨pullback.snd q (j ≫ q), snd_c3⟩⟩⟩
  exact IsOpenImmersion.of_flat_of_mono _

instance : IsClosedImmersion (graphSection j q) := isClosedImmersion_of_section_c3 _ _ snd_c3

theorem exists_unit_c3 {B : D Λ U} {B' : D Λ X} {L : D Λ T} (hB : Bdd B) {e : DerivedArrowOver j 0 B B'} (he : e.IsExt0)
    {φ : DerivedArrowOver q 0 B' L} (hφ : φ.IsPush) : ∃ η : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L,
    (∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) {aj : T' ⟶ X} (haj : a ≫ j = aj) {Kb : D Λ T'} (cb : DerivedArrowOver aj 0 Kb B')
      (Γ : DerivedArrowOver a 0 Kb ((derivedEtalePullback Λ (j ≫ q)).obj L)),
      Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (aj ≫ q) 0 (by rw [← haj, Category.assoc]) = cb.comp φ (aj ≫ q) 0 →
      (Γ.comp (DerivedArrowOver.ofD₀ η) a 0).comp e aj 0 = cb) ∧
    (∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ j ≫ q = b ≫ q), (∀ x : GPt T', x.x ≫ a ≫ j ≠ x.x ≫ b) →
      ∀ {Kb : D Λ T'} (cb : DerivedArrowOver b 0 Kb B') (Γ : DerivedArrowOver a 0 Kb ((derivedEtalePullback Λ (j ≫ q)).obj L)),
      Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (b ≫ q) 0 w = cb.comp φ (b ≫ q) 0 → Γ.comp (DerivedArrowOver.ofD₀ η) a 0 = 0) := by
  obtain ⟨a0, ha0⟩ := hB
  have sq : IsPullback (pullback.fst q (j ≫ q)) (pullback.snd q (j ≫ q)) q (j ≫ q) := IsPullback.of_hasPullback _ _
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst q (j ≫ q)) B') (DerivedArrowOver.cartesianArrow (j ≫ q) L)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := baseChangeAlong_etale q (j ≫ q) φ' φ _ _ hbc (he.bdd_c3 ⟨a0, ha0⟩) hφ
  obtain ⟨E, πδ, -, hpδ⟩ := DerivedArrowOver.exists_push (graphSection j q) B a0
  have hxδ : πδ.IsExt0 := ⟨hpδ.isCartesianOfDegree_closed, hpδ.vanOn_closed⟩
  obtain ⟨α₁, hα₁⟩ := (DerivedArrowOver.cart_isCartesianOfDegree (pullback.snd q (j ≫ q)) B).ex_c3 (m := 0) (k := 0) snd_c3 (by omega)
    (DerivedArrowOver.id B)
  obtain ⟨u1, hu1⟩ := hpδ.ex_c3 (m := 0) (k := 0) (Category.comp_id _) (by omega) α₁
  obtain ⟨bb, hbb⟩ := he.1.ex_c3 (m := 0) (k := 0) (Category.id_comp j) (by omega)
    ((DerivedArrowOver.cartesianArrow (graphSection j q) ((derivedEtalePullback Λ (pullback.fst q (j ≫ q))).obj B')).comp (DerivedArrowOver.cartesianArrow _ B') j 0 fst_c3)
  obtain ⟨u2, hu2, -⟩ := DerivedArrowOver.IsExt0.bij_c3 hxδ (IsPullback.of_id_snd (f := graphSection j q))
    (DerivedArrowOver.cartesianArrow (graphSection j q) ((derivedEtalePullback Λ (pullback.fst q (j ≫ q))).obj B')) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 bb (Category.comp_id _)
  obtain ⟨ψη, hψη⟩ := hφ'.ex_c3 (m := 0) (k := 0) (Category.comp_id _) (by omega)
    ((u2.comp u1 (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow (pullback.snd q (j ≫ q)) B) (pullback.snd q (j ≫ q)) 0)
  obtain ⟨x, hx⟩ := (DerivedArrowOver.ofDEquiv _ _ 0).surjective ψη
  have hη : DerivedArrowOver.ofD₀ ((ShiftedHom.homEquiv 0 rfl).symm x) = ψη := by
    rw [← hx]
    show DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl _) = DerivedArrowOver.ofD x
    rw [← ShiftedHom.homEquiv_apply, Equiv.apply_symm_apply]
  have key : ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ j ≫ q = b ≫ q) (w' : T' ⟶ pullback q (j ≫ q))
      (hw1 : w' ≫ pullback.snd q (j ≫ q) = a) (hw2 : w' ≫ pullback.fst q (j ≫ q) = b) {Kb : D Λ T'}
      (cb : DerivedArrowOver b 0 Kb B') (Γ : DerivedArrowOver a 0 Kb ((derivedEtalePullback Λ (j ≫ q)).obj L))
      (_ : Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (b ≫ q) 0 w = cb.comp φ (b ≫ q) 0)
      (κ : DerivedArrowOver w' 0 Kb ((derivedEtalePullback Λ (pullback.fst q (j ≫ q))).obj B'))
      (_ : κ.comp (DerivedArrowOver.cartesianArrow _ B') b 0 hw2 = cb),
      Γ.comp ψη a 0 = ((κ.comp u2 w' 0).comp u1 w' 0).comp (DerivedArrowOver.cartesianArrow (pullback.snd q (j ≫ q)) B) a 0 hw1 := by
    intro T' a b w w' hw1 hw2 Kb cb Γ hΓ κ hκ
    have h1 : κ.comp φ' a 0 hw1 = Γ := by
      apply (DerivedArrowOver.cart_isCartesianOfDegree (j ≫ q) L).inj_c3 (m := 0) (k := 0) w (by omega)
      rw [hΓ, DerivedArrowOver.assoc0_c3 κ φ' _ hw1 sq.w.symm w, hbc.w, ← DerivedArrowOver.assoc0_c3 κ (DerivedArrowOver.cartesianArrow _ B') φ hw2 rfl rfl, hκ]
    rw [← h1, DerivedArrowOver.assoc0_c3 κ φ' ψη hw1 (Category.comp_id _) (Category.comp_id _), hψη,
      DerivedArrowOver.assoc0_c3 κ u2 u1 (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      DerivedArrowOver.assoc0_c3 κ (u2.comp u1 (𝟙 _) 0) _ (Category.comp_id _) (Category.id_comp _) hw1]
  refine ⟨(ShiftedHom.homEquiv 0 rfl).symm x, ?_, ?_⟩
  · intro T' a aj haj Kb cb Γ hΓ
    rw [hη]
    have hw1 : (a ≫ graphSection j q) ≫ pullback.snd q (j ≫ q) = a := by rw [Category.assoc, snd_c3, Category.comp_id]
    have hw2 : (a ≫ graphSection j q) ≫ pullback.fst q (j ≫ q) = aj := by rw [Category.assoc, fst_c3, haj]
    have w : a ≫ j ≫ q = aj ≫ q := by rw [← haj, Category.assoc]
    have hCC : ((DerivedArrowOver.cartesianArrow (graphSection j q) ((derivedEtalePullback Λ (pullback.fst q (j ≫ q))).obj B')).comp (DerivedArrowOver.cartesianArrow _ B') j 0
        fst_c3).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) fst_c3 (by omega)
    obtain ⟨κ', hκ'⟩ := hCC.ex_c3 (m := 0) (k := 0) haj (by omega) cb
    have hκ : (κ'.comp (DerivedArrowOver.cartesianArrow (graphSection j q) _) (a ≫ graphSection j q) 0).comp (DerivedArrowOver.cartesianArrow (pullback.fst q (j ≫ q)) B') aj 0
        hw2 = cb := by
      rw [DerivedArrowOver.assoc0_c3 κ' _ _ rfl fst_c3 hw2]; exact hκ'
    rw [key a aj w _ hw1 hw2 cb Γ hΓ _ hκ]
    rw [DerivedArrowOver.assoc0_c3 κ' (DerivedArrowOver.cartesianArrow (graphSection j q) _) u2 rfl (Category.comp_id _) (Category.comp_id _), hu2,
      DerivedArrowOver.assoc0_c3 κ' (bb.comp πδ (graphSection j q) 0) u1 rfl (Category.comp_id _) (Category.comp_id _),
      DerivedArrowOver.assoc0_c3 bb πδ u1 (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hu1,
      DerivedArrowOver.assoc0_c3 κ' (bb.comp α₁ (graphSection j q) 0) _ rfl snd_c3 hw1,
      DerivedArrowOver.assoc0_c3 bb α₁ _ (Category.id_comp _) snd_c3 snd_c3, hα₁, DerivedArrowOver.comp_id,
      DerivedArrowOver.assoc0_c3 κ' bb e (Category.comp_id _) (Category.id_comp _) haj, hbb, hκ']
  · intro T' a b w hx Kb cb Γ hΓ
    rw [hη]
    obtain ⟨w', hw1, hw2⟩ : ∃ w' : T' ⟶ pullback q (j ≫ q), w' ≫ pullback.snd q (j ≫ q) = a ∧
        w' ≫ pullback.fst q (j ≫ q) = b :=
      ⟨pullback.lift (f := q) (g := j ≫ q) b a w.symm, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
    obtain ⟨κ, hκ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst q (j ≫ q)) B').ex_c3 (m := 0) (k := 0) hw2 (by omega) cb
    rw [key a b w _ hw1 hw2 cb Γ hΓ κ hκ]
    have : κ.comp u2 w' 0 = 0 := by
      refine DerivedArrowOver.eq_zero_of_isZero_c3 _ (isZero_derivedEtalePullback_of_geometricPoint fun y _ => hxδ.2 { Ω := y.Ω, x := y.x ≫ w' } fun hm => hx y ?_)
      obtain ⟨m, hm'⟩ := factor_of_pt_c3 _ _ hm
      have e1 := congrArg (· ≫ pullback.snd q (j ≫ q)) hm'
      have e2 := congrArg (· ≫ pullback.fst q (j ≫ q)) hm'
      simp only [Category.assoc, snd_c3, fst_c3, hw1, hw2, Category.comp_id] at e1 e2
      rw [← Category.assoc, ← e1, e2]
    rw [this, DerivedArrowOver.zero_comp, DerivedArrowOver.zero_comp]

end constr
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

section point
variable {U T : SmallScheme₂} [IsQuasiCompactSeparated T] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {q : X ⟶ T} [IsProper q]
  [Etale (j ≫ q)]

theorem point_isCartesianOfDegree_c3 (hq : UniversalPushforwardBaseChange Λ q) {B : D Λ U} {B' : D Λ X} {L : D Λ T} (hB' : Bdd B') {e : DerivedArrowOver j 0 B B'}
    (he : e.IsExt0) {φ : DerivedArrowOver q 0 B' L} (hφ : φ.IsPush) (η : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L)
    (hD : ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) {aj : T' ⟶ X} (haj : a ≫ j = aj) {Kb : D Λ T'} (cb : DerivedArrowOver aj 0 Kb B')
      (Γ : DerivedArrowOver a 0 Kb ((derivedEtalePullback Λ (j ≫ q)).obj L)),
      Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (aj ≫ q) 0 (by rw [← haj, Category.assoc]) = cb.comp φ (aj ≫ q) 0 →
      (Γ.comp (DerivedArrowOver.ofD₀ η) a 0).comp e aj 0 = cb)
    (hO : ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ j ≫ q = b ≫ q), (∀ x : GPt T', x.x ≫ a ≫ j ≠ x.x ≫ b) →
      ∀ {Kb : D Λ T'} (cb : DerivedArrowOver b 0 Kb B') (Γ : DerivedArrowOver a 0 Kb ((derivedEtalePullback Λ (j ≫ q)).obj L)),
      Γ.comp (DerivedArrowOver.cartesianArrow (j ≫ q) L) (b ≫ q) 0 w = cb.comp φ (b ≫ q) 0 → Γ.comp (DerivedArrowOver.ofD₀ η) a 0 = 0)
    {L₀ : D Λ T} (a₀ : ℤ) [L₀.IsGE a₀] {η₀ : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L₀} (hη₀ : IsEtaleShriek η₀)
    (a : ShiftedHom L₀ L 0)
    (ha : (ShiftedHom.mk₀ 0 rfl η₀).comp (a.map (derivedEtalePullback Λ (j ≫ q))) (add_zero 0) = ShiftedHom.mk₀ 0 rfl η)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (tt : Sp Ω ⟶ T) :
    ((DerivedArrowOver.cartesianArrow tt L).comp (DerivedArrowOver.ofD a) (tt ≫ 𝟙 T) 0).IsCartesianOfDegree := by
  classical
  have := finite_sec_c3 (j := j) (q := q) (tt := tt)
  let _ : Fintype (Sec_c3 j q tt) := Fintype.ofFinite _
  obtain ⟨φt, hbcX⟩ := exists_isBC isPullback_geometricFibre φ (DerivedArrowOver.cartesianArrow (geometricFibreFst q tt) B') (DerivedArrowOver.cartesianArrow tt L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφt : φt.IsPush := hq.baseChangeAlong_of_properBaseChange tt φt φ _ _ hbcX hB' hφ
  obtain ⟨ta, hta⟩ := (DerivedArrowOver.cart_isCartesianOfDegree tt L₀).ex_c3 (m := 0) (k := 0) (Category.id_comp tt) (by omega)
    ((DerivedArrowOver.cartesianArrow tt L).comp (DerivedArrowOver.ofD a) tt 0)
  have hP : ((derivedEtalePullback Λ tt).obj L₀).IsGE a₀ := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree tt L₀) a₀ a₀ (by omega)
  obtain ⟨Γs, hΓs⟩ : ∃ Γs : ∀ s : Sec_c3 j q tt, DerivedArrowOver (𝟙 (Sp Ω)) 0
      ((derivedEtalePullback Λ (sectionFibrePoint₂ s)).obj ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B')) ((derivedEtalePullback Λ tt).obj L),
      ∀ s, Γs s = (DerivedArrowOver.cartesianArrow (sectionFibrePoint₂ s) _).comp φt (𝟙 _) 0 (q_c3 s) := ⟨_, fun _ => rfl⟩
  obtain ⟨cbs, hcbs⟩ : ∃ cbs : ∀ s : Sec_c3 j q tt, DerivedArrowOver (sectionPoint s ≫ j) 0
      ((derivedEtalePullback Λ (sectionFibrePoint₂ s)).obj ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B')) B',
      ∀ s, cbs s = (DerivedArrowOver.cartesianArrow (sectionFibrePoint₂ s) _).comp (DerivedArrowOver.cartesianArrow (geometricFibreFst q tt) B') (sectionPoint s ≫ j) 0 (t_c3 s) :=
    ⟨_, fun _ => rfl⟩
  have hcc : ∀ s, (cbs s).IsCartesianOfDegree := fun s => by
    rw [hcbs]; exact DerivedArrowOver.IsCartesianOfDegree.comp (k := 0) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ (by omega)
  choose βs hβs using fun s => he.1.ex_c3 (m := 0) (k := 0) (rfl : sectionPoint s ≫ j = sectionPoint s ≫ j) (by omega) (cbs s)
  have hβc : ∀ s, (βs s).IsCartesianOfDegree := fun s => DerivedArrowOver.IsCartesianOfDegree.of_comp (k := 0) rfl (by omega) (by rw [hβs]; exact hcc s) he.1
  obtain ⟨ρs, hρs⟩ : ∃ ρs : ∀ s : Sec_c3 j q tt, DerivedArrowOver (sectionPoint s) 0 ((derivedEtalePullback Λ tt).obj L₀) B,
      ∀ s, ρs s = (DerivedArrowOver.tr L₀ (sectionPoint s) (j ≫ q) tt (h_c3 s)).comp (DerivedArrowOver.ofD₀ η₀) (sectionPoint s) 0 := ⟨_, fun _ => rfl⟩
  choose ιs hιs using fun s => (hβc s).ex_c3 (m := 0) (k := 0) (Category.id_comp (sectionPoint s)) (by omega) (ρs s)
  obtain ⟨γs, hγs⟩ : ∃ γs : ∀ s : Sec_c3 j q tt, DerivedArrowOver (𝟙 (Sp Ω)) 0
      ((derivedEtalePullback Λ (sectionFibrePoint₂ s)).obj ((derivedEtalePullback Λ (geometricFibreFst q tt)).obj B')) ((derivedEtalePullback Λ tt).obj L₀),
      ∀ s, γs s = (Γs s).comp ta (𝟙 _) 0 := ⟨_, fun _ => rfl⟩
  have F1 : ∀ s s' (w : sectionPoint s ≫ j ≫ q = (sectionPoint s' ≫ j) ≫ q),
      ((Γs s').comp (DerivedArrowOver.tr L (sectionPoint s) (j ≫ q) tt (h_c3 s)) (sectionPoint s) 0).comp (DerivedArrowOver.cartesianArrow (j ≫ q) L)
        ((sectionPoint s' ≫ j) ≫ q) 0 w = (cbs s').comp φ ((sectionPoint s' ≫ j) ≫ q) 0 := by
    intro s s' w
    have w2 : 𝟙 (Sp Ω) ≫ tt = (sectionPoint s' ≫ j) ≫ q := by rw [Category.id_comp, Category.assoc, h_c3]
    rw [DerivedArrowOver.assoc0_c3 _ _ _ (Category.id_comp _) (h_c3 s) w, DerivedArrowOver.tr_comp_cart_eq_cart, hΓs,
      DerivedArrowOver.assoc0_c3 _ φt _ (q_c3 s') isPullback_geometricFibre.w.symm w2, hbcX.w,
      ← DerivedArrowOver.assoc0_c3 _ (DerivedArrowOver.cartesianArrow (geometricFibreFst q tt) B') φ (t_c3 s') rfl rfl, hcbs]
  have F2 : ∀ s, ta.comp (DerivedArrowOver.tr L₀ (sectionPoint s) (j ≫ q) tt (h_c3 s)) (sectionPoint s) 0 =
      (DerivedArrowOver.tr L (sectionPoint s) (j ≫ q) tt (h_c3 s)).comp (DerivedArrowOver.ofD (a.map (derivedEtalePullback Λ (j ≫ q)))) (sectionPoint s) 0 := by
    intro s
    apply (DerivedArrowOver.cart_isCartesianOfDegree (j ≫ q) L₀).inj_c3 (m := 0) (k := 0) (h_c3 s) (by omega)
    rw [DerivedArrowOver.assoc0_c3 ta _ _ (Category.id_comp _) (h_c3 s) (h_c3 s), DerivedArrowOver.tr_comp_cart_eq_cart, hta,
      DerivedArrowOver.assoc0_c3 _ _ _ (Category.comp_id _) (Category.id_comp _) (h_c3 s), cart_naturality,
      ← DerivedArrowOver.assoc0_c3 _ _ _ (h_c3 s) (Category.comp_id _) (Category.comp_id _), DerivedArrowOver.tr_comp_cart_eq_cart]
  have F3 : DerivedArrowOver.ofD₀ η = (DerivedArrowOver.ofD (a.map (derivedEtalePullback Λ (j ≫ q)))).comp (DerivedArrowOver.ofD₀ η₀) (𝟙 U) 0 := by
    show DerivedArrowOver.ofD _ = (DerivedArrowOver.ofD _).comp (DerivedArrowOver.ofD _) (𝟙 U) 0
    rw [DerivedArrowOver.ofD_comp, ha]
  have F4 : ∀ s s', ((γs s').comp (ιs s) (𝟙 _) 0).comp (βs s) (sectionPoint s) 0 =
      ((Γs s').comp (DerivedArrowOver.tr L (sectionPoint s) (j ≫ q) tt (h_c3 s)) (sectionPoint s) 0).comp (DerivedArrowOver.ofD₀ η) (sectionPoint s) 0 := by
    intro s s'
    rw [DerivedArrowOver.assoc0_c3 _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _), hιs, hγs, hρs,
      DerivedArrowOver.assoc0_c3 (Γs s') ta _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
      ← DerivedArrowOver.assoc0_c3 ta _ (DerivedArrowOver.ofD₀ η₀) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), F2,
      DerivedArrowOver.assoc0_c3 _ (DerivedArrowOver.ofD _) (DerivedArrowOver.ofD₀ η₀) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), ← F3,
      ← DerivedArrowOver.assoc0_c3 (Γs s') _ (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  have diag : ∀ s, (γs s).comp (ιs s) (𝟙 _) 0 = DerivedArrowOver.id _ := by
    intro s
    apply (hβc s).inj_c3 (m := 0) (k := 0) (Category.id_comp _) (by omega)
    rw [F4, DerivedArrowOver.id_comp]
    apply he.1.inj_c3 (m := 0) (k := 0) (rfl : sectionPoint s ≫ j = sectionPoint s ≫ j) (by omega)
    rw [hβs]
    exact hD (sectionPoint s) rfl (cbs s) _ (F1 s s (Category.assoc _ _ _).symm)
  have off : ∀ s s', s ≠ s' → (γs s').comp (ιs s) (𝟙 _) 0 = 0 := by
    intro s s' hss
    apply (hβc s).inj_c3 (m := 0) (k := 0) (Category.id_comp _) (by omega)
    rw [F4, DerivedArrowOver.zero_comp]
    have w : sectionPoint s ≫ j ≫ q = (sectionPoint s' ≫ j) ≫ q := by rw [h_c3, Category.assoc, h_c3]
    exact hO (sectionPoint s) (sectionPoint s' ≫ j) w (sep_c3 s s' hss) (cbs s') _ (F1 s s' w)
  have JI : ∀ x : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((derivedEtalePullback Λ tt).obj L₀) ((derivedEtalePullback Λ tt).obj L₀),
      (∀ s, x.comp (ιs s) (𝟙 _) 0 = 0) → x = 0 := by
    intro x hx
    obtain ⟨R, πN, -, hπN⟩ := DerivedArrowOver.exists_push tt ((derivedEtalePullback Λ tt).obj L₀) a₀
    obtain ⟨y, hy⟩ := hπN.ex_c3 (m := 0) (k := 0) (Category.comp_id tt) (by omega) (x.comp (DerivedArrowOver.cartesianArrow tt L₀) tt 0)
    suffices hy0 : y = 0 by
      apply (DerivedArrowOver.cart_isCartesianOfDegree tt L₀).inj_c3 (m := 0) (k := 0) (Category.id_comp tt) (by omega)
      rw [← hy, hy0, DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]
    obtain ⟨yU, hyU⟩ := (DerivedArrowOver.cart_isCartesianOfDegree (j ≫ q) L₀).ex_c3 (m := 0) (k := 0) (Category.id_comp _) (by omega)
      ((DerivedArrowOver.cartesianArrow (j ≫ q) R).comp y (j ≫ q) 0)
    refine eq_zero_of_shriek_adjunct_eq_zero hη₀ y yU hyU ?_
    obtain ⟨πN', hbcU⟩ := exists_isBC (isPullback_restrictedFibre (j := j) (q := q) (tt := tt)).flip πN
      (DerivedArrowOver.cartesianArrow (ht_c3 j q tt) ((derivedEtalePullback Λ tt).obj L₀)) (DerivedArrowOver.cartesianArrow (j ≫ q) R) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hπN' : πN'.IsPush := baseChangeAlong_etale tt (j ≫ q) πN' πN _ _ hbcU ⟨a₀, hP⟩ hπN
    obtain ⟨G, hG⟩ := (DerivedArrowOver.cart_isCartesianOfDegree (restrictedFibreFst j q tt) B).ex_c3 (m := 0) (k := 0) (Category.id_comp _) (by omega)
      (πN'.comp (yU.comp (DerivedArrowOver.ofD₀ η₀) (𝟙 U) 0) (restrictedFibreFst j q tt) 0)
    suffices hG0 : G = 0 by
      apply hπN'.inj_c3 (m := 0) (k := 0) (Category.comp_id _) (by omega)
      rw [← hG, hG0, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
    have hC : ∀ s : Sec_c3 j q tt, ((DerivedArrowOver.cartesianArrow s.1 ((derivedEtalePullback Λ (ht_c3 j q tt)).obj ((derivedEtalePullback Λ tt).obj L₀))).comp πN'
        (sectionPoint s) 0).comp yU (sectionPoint s) 0 =
        ((DerivedArrowOver.cartesianArrow s.1 _).comp (DerivedArrowOver.cartesianArrow (ht_c3 j q tt) ((derivedEtalePullback Λ tt).obj L₀)) (𝟙 _) 0 s.2).comp
          (x.comp (DerivedArrowOver.tr L₀ (sectionPoint s) (j ≫ q) tt (h_c3 s)) (sectionPoint s) 0) (sectionPoint s) 0 := by
      intro s
      apply (DerivedArrowOver.cart_isCartesianOfDegree (j ≫ q) L₀).inj_c3 (m := 0) (k := 0) (h_c3 s) (by omega)
      rw [DerivedArrowOver.assoc0_c3 _ yU _ (Category.comp_id _) (Category.id_comp _) (h_c3 s), hyU,
        ← DerivedArrowOver.assoc0_c3 _ (DerivedArrowOver.cartesianArrow (j ≫ q) R) y (h_c3 s) (Category.comp_id _) (Category.comp_id _),
        DerivedArrowOver.assoc0_c3 (DerivedArrowOver.cartesianArrow s.1 _) πN' (DerivedArrowOver.cartesianArrow (j ≫ q) R) rfl isPullback_restrictedFibre.w (h_c3 s), hbcU.w,
        ← DerivedArrowOver.assoc0_c3 (DerivedArrowOver.cartesianArrow s.1 _) (DerivedArrowOver.cartesianArrow (ht_c3 j q tt) _) πN s.2 rfl (Category.id_comp tt),
        DerivedArrowOver.assoc0_c3 _ πN y (Category.id_comp tt) (Category.comp_id tt) (Category.comp_id tt), hy,
        DerivedArrowOver.assoc0_c3 _ (x.comp (DerivedArrowOver.tr L₀ (sectionPoint s) (j ≫ q) tt (h_c3 s)) (sectionPoint s) 0) _ (Category.id_comp _)
          (h_c3 s) (h_c3 s),
        DerivedArrowOver.assoc0_c3 x _ _ (Category.id_comp _) (h_c3 s) (h_c3 s), DerivedArrowOver.tr_comp_cart_eq_cart]
    refine map_c3 (ht_c3 j q tt) (fun s : Sec_c3 j q tt => s.1) Subtype.val_injective (fun s => s.2)
      (ho := fun s => inferInstance) _ (fun x hx hne => (hne ⟨x, hx⟩ rfl).elim) G fun s => ?_
    show (DerivedArrowOver.cartesianArrow s.1 _).comp G s.1 0 = 0
    apply (DerivedArrowOver.cart_isCartesianOfDegree (restrictedFibreFst j q tt) B).inj_c3 (m := 0) (k := 0) (rfl : s.1 ≫ restrictedFibreFst j q tt = sectionPoint s)
      (by omega)
    rw [DerivedArrowOver.zero_comp, DerivedArrowOver.assoc0_c3 _ G _ (Category.comp_id _) (Category.id_comp _) rfl, hG,
      ← DerivedArrowOver.assoc0_c3 _ πN' _ rfl (Category.comp_id _) (Category.comp_id _),
      ← DerivedArrowOver.assoc0_c3 _ yU _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), hC s,
      DerivedArrowOver.assoc0_c3 _ _ (DerivedArrowOver.ofD₀ η₀) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      DerivedArrowOver.assoc0_c3 x _ (DerivedArrowOver.ofD₀ η₀) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), ← hρs, ← hιs,
      ← DerivedArrowOver.assoc0_c3 x (ιs s) (βs s) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _), hx,
      DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
  have Pbij := coh_of_splitting_c3 ιs γs diag off JI
  have hacyc : ta.Acyc := by
    intro n k hk
    have hkn : n = k := by omega
    subst hkn
    have Qb := q_side_c3 he φt hφt n
    have e1 : (fun (d : EtaleHypercohomology ((derivedEtalePullback Λ tt).obj L₀) n) (s : Sec_c3 j q tt) => (γs s).act d n) =
        (fun (c : EtaleHypercohomology ((derivedEtalePullback Λ tt).obj L) n) (s : Sec_c3 j q tt) =>
          ((DerivedArrowOver.cartesianArrow (sectionFibrePoint₂ s) _).comp φt (𝟙 _) 0 (q_c3 s)).act c n) ∘ fun d => ta.act d n := by
      funext d s
      simp only [Function.comp_apply]
      rw [hγs, ← hΓs]
      exact (DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.comp_id _) (by omega) (by omega) (by omega)).symm
    have P' := Pbij n
    rw [e1] at P'
    exact (Function.Bijective.of_comp_iff' Qb _).mp P'
  have htaC : ta.IsCartesianOfDegree := (DerivedArrowOver.isCartesianOfDegree_iff_acyc ta).2 hacyc
  refine (DerivedArrowOver.comp_isCartesianOfDegree_congr_c3 (DerivedArrowOver.cartesianArrow tt L) (DerivedArrowOver.ofD a) (Category.comp_id tt) rfl (Category.comp_id tt)
    (by omega) (by omega)).2 ?_
  rw [← hta]
  exact DerivedArrowOver.IsCartesianOfDegree.comp (k := 0) htaC (DerivedArrowOver.cart_isCartesianOfDegree _ _) (Category.id_comp tt) (by omega)

end point
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem isEtaleShriek_of_compactification_c3 {U T : SmallScheme₂} [IsQuasiCompactSeparated T] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    {q : X ⟶ T} [IsProper q] (hq : UniversalPushforwardBaseChange Λ q) [Etale (j ≫ q)] {B : D Λ U} {B' : D Λ X} {L : D Λ T} (hB : Bdd B)
    {e : DerivedArrowOver j 0 B B'} (he : e.IsExt0) {φ : DerivedArrowOver q 0 B' L} (hφ : φ.IsPush) : ∃ η : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L,
      IsEtaleShriek η ∧ η ≫ (e.comp φ (j ≫ q) 0).hom = (shiftFunctorZero _ ℤ).inv.app B ∧
      ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ j ≫ q = b ≫ q), (∀ x : GPt T', x.x ≫ a ≫ j ≠ x.x ≫ b) →
        (derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a (j ≫ q) (b ≫ q) w).hom.app L ≫ ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom = 0 := by
  obtain ⟨η, hD, hO⟩ := exists_unit_c3 hB he hφ
  refine ⟨η, ?_, norm_of_diag_c3 he.1 η fun Γ hΓ => hD (𝟙 U) (Category.id_comp j) e Γ hΓ,
    fun T' a b w hx => clause_of_off_c3 η a b w fun Γ hΓ => hO a b w hx _ Γ hΓ⟩
  obtain ⟨L₀, η₀, hη₀, hGE, -⟩ := exists_isEtaleShriek_of_etale (j ≫ q) B
  obtain ⟨a₀, ha₀⟩ := hB
  have : L₀.IsGE a₀ := hGE a₀ ha₀
  obtain ⟨a, ha⟩ := (hη₀ 0 L).2 (ShiftedHom.mk₀ 0 rfl η)
  refine isEtaleShriek_of_c3 hη₀ η a ha (DerivedArrowOver.isCartesianOfDegree_of_small _ fun t _ => ?_)
  exact point_isCartesianOfDegree_c3 hq (he.bdd_c3 ⟨a₀, ha₀⟩) he hφ η hD hO a₀ hη₀ a ha t.x

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem isEtaleShriek_of_compactification {U T : SmallScheme₂} [IsQuasiCompactSeparated T] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {q : X ⟶ T}
    [IsProper q] (hq : UniversalPushforwardBaseChange Λ q) [Etale (j ≫ q)] {B : D Λ U} {B' : D Λ X} {L : D Λ T} (hB : Bdd B) {e : DerivedArrowOver j 0 B B'}
    (he : e.IsExt0) {φ : DerivedArrowOver q 0 B' L} (hφ : φ.IsPush) : ∃ η : B ⟶ (derivedEtalePullback Λ (j ≫ q)).obj L, IsEtaleShriek η ∧
      η ≫ (e.comp φ (j ≫ q) 0).hom = (shiftFunctorZero _ ℤ).inv.app B ∧
      ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ j ≫ q = b ≫ q), (∀ x : GPt T', x.x ≫ a ≫ j ≠ x.x ≫ b) →
        (derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a (j ≫ q) (b ≫ q) w).hom.app L ≫ ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom = 0 :=
  isEtaleShriek_of_compactification_c3 hq hB he hφ
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K K' : D Λ X} {L : D Λ Y} {M : D Λ Z}
theorem pd1_isCartesianOfDegree_of_isZero (φ : DerivedArrowOver f n K L) (hL : IsZero ((derivedEtalePullback Λ f).obj L)) (hK : IsZero K) : φ.IsCartesianOfDegree := by
  have hK' : IsZero (K⟦n⟧) := (shiftFunctor (D Λ X) n).map_isZero hK
  exact ⟨⟨0, hL.eq_of_src _ _, hK'.eq_of_src _ _⟩⟩
theorem subsingleton_derivedArrowOver_of_isZero₂ (hK : IsZero K) (L : D Λ Y) : Subsingleton (DerivedArrowOver f n K L) := by
  have hK' : IsZero (K⟦n⟧) := (shiftFunctor (D Λ X) n).map_isZero hK
  exact ⟨fun a b => hK'.eq_of_tgt (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) b⟩
theorem isZero_of_subsingleton_end (h : Subsingleton (DerivedArrowOver (𝟙 Y) 0 L L)) : IsZero L := by
  have h2 : Subsingleton (ShiftedHom L L (0 : ℤ)) := (ofDEquiv L L 0).injective.subsingleton
  have h3 : (shiftFunctorZero (D Λ Y) ℤ).inv.app L = 0 := h2.elim _ _
  have h4 := Iso.inv_hom_id_app (shiftFunctorZero (D Λ Y) ℤ) L
  rw [h3, Limits.zero_comp] at h4
  rw [IsZero.iff_id_eq_zero]; exact h4.symm
theorem isZero_of_isPush {φ : DerivedArrowOver f n K L} (h : φ.IsPush) (hK : IsZero K) : IsZero L := by
  apply isZero_of_subsingleton_end
  have := subsingleton_derivedArrowOver_of_isZero₂ (f := f) (n := n) hK L
  exact (h 0 n (by simp) L).1.subsingleton
theorem pd1_isCartesianOfDegree_of_comp_left {g : X ⟶ Z} {φ : DerivedArrowOver (𝟙 X) n K K'} {ψ : DerivedArrowOver g m K' M} (h₁ : φ.IsCartesianOfDegree) {fg : X ⟶ Z} {k : ℤ}
    (h : 𝟙 X ≫ g = fg) (hk : n + m = k) (h₂ : (φ.comp ψ fg k h hk).IsCartesianOfDegree) : ψ.IsCartesianOfDegree := by
  have hb := h₁.bij (𝟙 X) (𝟙 X) (Category.comp_id _) (-n) 0 (by omega) K'
  obtain ⟨α, hα⟩ := hb.2 (id K')
  have hα' : α.comp φ (𝟙 X) 0 (Category.comp_id _) (by omega) = id K' := hα
  have hαc : α.IsCartesianOfDegree := IsCartesianOfDegree.of_comp _ _ (by rw [hα']; exact id_isCartesianOfDegree _) h₁
  have e : ψ = α.comp (φ.comp ψ fg k h hk) g m (by rw [← h]; simp) (by omega) := by
    conv_lhs => rw [← id_comp ψ, ← hα']
    rw [comp_assoc α φ ψ (Category.comp_id _) h (by simp) (by omega) hk (by omega)]
  rw [e]; exact hαc.comp h₂ _ _
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem geomPoint_apply_eq_pt (x : GPt X) (s : Sp x.Ω) : x.x s = x.pt := by
  unfold GPt.pt; congr 1; exact Subsingleton.elim _ _
theorem range_geomPoint_eq_singleton (x : GPt X) : Set.range x.x = {x.pt} := by
  ext y; constructor
  · rintro ⟨s, rfl⟩; exact geomPoint_apply_eq_pt x s
  · rintro rfl; exact ⟨_, rfl⟩
theorem isZero_of_vanOn_univ {K : D Λ X} (h : VanOn K Set.univ) : IsZero K :=
  isZero_of_small K fun x _ => h x trivial
theorem exists_isPush_comp_eq_of_isExt0 {U : SmallScheme₂} [IsQuasiCompactSeparated X] {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j']
    {p : Z ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {B' : D Λ U} {B : D Λ X} {Bt : D Λ Z}
    (a : ℤ) [Bt.IsGE a] {ε : DerivedArrowOver j 0 B' B} (hε : ε.IsExt0) {e : DerivedArrowOver j' 0 B' Bt} (he : e.IsExt0) :
    ∃ π : DerivedArrowOver p 0 Bt B, π.IsPush ∧ e.comp π j 0 (by simpa using sq.w) = ε := by
  obtain rfl : j = j' ≫ p := by simpa using sq.w.symm
  obtain ⟨π, hπ, -⟩ := hε.bij sq e he.1 0 (DerivedArrowOver.id B')
  rw [DerivedArrowOver.id_comp] at hπ
  refine ⟨π, ?_, hπ⟩
  obtain ⟨L₀, φ₀, -, hφ₀⟩ := DerivedArrowOver.exists_push p Bt a
  obtain ⟨ψ, hψ⟩ := (hφ₀.bij (𝟙 X) p (Category.comp_id _) 0 0 (by simp) B).2 π
  have hψ' : φ₀.comp ψ p 0 (Category.comp_id _) = π := hψ
  have hBt : Bdd Bt := ⟨a, inferInstance⟩
  suffices hc : ψ.IsCartesianOfDegree by
    rw [← hψ']; exact hφ₀.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ).2 hc) _ _
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro x _
  by_cases hx : x.pt ∈ Set.range (j' ≫ p)
  · have hr : Set.range x.x ⊆ Set.range (j' ≫ p) := by rw [range_geomPoint_eq_singleton]; simpa using hx
    set y := IsOpenImmersion.lift (j' ≫ p) x.x hr
    have hy : y ≫ (j' ≫ p) = x.x := IsOpenImmersion.lift_fac _ _ _
    obtain ⟨φ', hbc⟩ := exists_isBC sq φ₀ e (DerivedArrowOver.cartesianArrow (j' ≫ p) L₀) he.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hφ' : φ'.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1
      (baseChangeAlong_etale p (j' ≫ p) φ' φ₀ e _ hbc hBt hφ₀)
    have h1 : ((DerivedArrowOver.cartesianArrow (j' ≫ p) L₀).comp ψ (j' ≫ p) 0).IsCartesianOfDegree := by
      refine DerivedArrowOver.pd1_isCartesianOfDegree_of_comp_left (fg := j' ≫ p) (k := 0) hφ' (by simp) (by simp) ?_
      have E : φ'.comp ((DerivedArrowOver.cartesianArrow (j' ≫ p) L₀).comp ψ (j' ≫ p) 0) (j' ≫ p) 0 = ε := by
        rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) φ' (DerivedArrowOver.cartesianArrow (j' ≫ p) L₀) ψ (Category.id_comp _) (Category.comp_id _)
          (Category.comp_id _) (by simp) (by simp) (by simp), hbc.w,
          DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) e φ₀ ψ rfl (Category.comp_id _) (Category.comp_id _) (by simp) (by simp) (by simp), hψ', hπ]
      rw [E]; exact hε.1
    rw [← DerivedArrowOver.tr_comp_cart_eq_cart L₀ y (j' ≫ p) x.x hy, DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ ψ hy (Category.comp_id _) rfl
      (by simp) (by simp) (by simp)]
    exact (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _).comp h1 _ _
  · have hB : IsZero ((derivedEtalePullback Λ x.x).obj B) := hε.2 x hx
    have hq : BCAlong Λ p x.x := hp p (𝟙 Z) (𝟙 X) IsPullback.of_id_fst x.x
    obtain ⟨φ', hbc⟩ := exists_isBC (IsPullback.of_hasPullback p x.x) φ₀ (DerivedArrowOver.cartesianArrow (pullback.fst p x.x) Bt)
      (DerivedArrowOver.cartesianArrow x.x L₀) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hpush := hq φ' φ₀ _ _ hbc hBt hφ₀
    have hv := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst p x.x) Bt) he.2
    have hz : IsZero ((derivedEtalePullback Λ (pullback.fst p x.x)).obj Bt) := by
      refine isZero_of_vanOn_univ fun z _ => hv z ?_
      rintro ⟨u, hu⟩
      apply hx
      refine ⟨u, ?_⟩
      have h2 := congrArg (fun g => g z.pt) (pullback.condition (f := p) (g := x.x))
      simp only [Scheme.Hom.comp_apply] at h2
      rw [Scheme.Hom.comp_apply, hu, h2, geomPoint_apply_eq_pt]
    exact DerivedArrowOver.pd1_isCartesianOfDegree_of_isZero _ hB (DerivedArrowOver.isZero_of_isPush hpush hz)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem viaEta_cart' {U T : SmallScheme₂} {h : U ⟶ T} {B : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) :
    DerivedArrowOver.viaEta η (DerivedArrowOver.cartesianArrow h L) = DerivedArrowOver.ofD₀ η := by
  unfold DerivedArrowOver.viaEta DerivedArrowOver.ofD₀
  congr 1
  simp only [DerivedArrowOver.cartesianArrow, DerivedArrowOver.hom, DerivedArrowOver.mk, ShiftedHom.comp_mk₀_id]
theorem tr_ofD₀_inj {U : SmallScheme₂} {K L : D Λ U} {a b : L ⟶ K} (h : DerivedArrowOver.ofD₀ a = DerivedArrowOver.ofD₀ b) : a = b :=
  (ShiftedHom.homEquiv (0 : ℤ) rfl).injective (ofD_injective₂ h)
theorem tr_eta_unique {c : X ⟶ Y} [IsSeparated c] [Etale c] {B : D Λ X} {P : D Λ Y} (hB : Bdd B)
    {φ : DerivedArrowOver c 0 B P} (hφ : φ.IsPush) {η₁ η₂ : B ⟶ (derivedEtalePullback Λ c).obj P} (d₁ : DerivedArrowOver.viaEta η₁ φ = DerivedArrowOver.id B)
    (d₂ : DerivedArrowOver.viaEta η₂ φ = DerivedArrowOver.id B) (o₁ : OffDiag (𝟙 X) η₁ φ) (o₂ : OffDiag (𝟙 X) η₂ φ) : η₁ = η₂ := by
  have := tr_eta_nat (j := 𝟙 X) (Category.id_comp c) hB (DerivedArrowOver.id_isCartesianOfDegree B) hφ (e₁ := DerivedArrowOver.id B)
    (by rw [DerivedArrowOver.id_comp]; exact d₁) (by rw [DerivedArrowOver.id_comp]; exact d₂) o₁ o₂ (DerivedArrowOver.id B) (DerivedArrowOver.id B) (DerivedArrowOver.id P) rfl
    (by rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]) (DerivedArrowOver.cartesianArrow c P) (n := 0) (m := 0)
  change DerivedArrowOver.viaEta η₁ ((DerivedArrowOver.cartesianArrow c P).comp (DerivedArrowOver.id P) c 0) = (DerivedArrowOver.viaEta η₂ (DerivedArrowOver.cartesianArrow c P)).comp (DerivedArrowOver.id B) (𝟙 X) 0 at this
  rw [DerivedArrowOver.comp_id, DerivedArrowOver.comp_id, viaEta_cart', viaEta_cart'] at this
  exact tr_ofD₀_inj this
theorem tr_compact_aux {U T : SmallScheme₂} [IsQuasiCompactSeparated T] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {q : X ⟶ T}
    [IsProper q] (hq : UniversalPushforwardBaseChange Λ q) (h : U ⟶ T) (hh : j ≫ q = h) [Etale h] {B : D Λ U} {B' : D Λ X} {L : D Λ T}
    (hB : Bdd B) {e : DerivedArrowOver j 0 B B'} (he : e.IsExt0) {φ : DerivedArrowOver q 0 B' L} (hφ : φ.IsPush) :
    ∃ η : B ⟶ (derivedEtalePullback Λ h).obj L, IsEtaleShriek η ∧ η ≫ (e.comp φ h 0 hh).hom = (shiftFunctorZero _ ℤ).inv.app B ∧
      ∀ ⦃T' : SmallScheme₂⦄ (a : T' ⟶ U) (b : T' ⟶ X) (w : a ≫ h = b ≫ q), (∀ x : GPt T', x.x ≫ a ≫ j ≠ x.x ≫ b) →
        (derivedEtalePullback Λ a).map η ≫ (derivedPullbackCompIso Λ a h (b ≫ q) w).hom.app L ≫ ((DerivedArrowOver.cartesianArrow b B').comp φ (b ≫ q) 0).hom = 0 := by
  subst hh
  exact isEtaleShriek_of_compactification hq hB he hφ
theorem tr_compact {c : X ⟶ Y} [IsFinite c] [Etale c] [IsQuasiCompactSeparated Y] {B : D Λ X} {P : D Λ Y} (hB : Bdd B)
    {φ : DerivedArrowOver c 0 B P} (hφ : φ.IsPush) :
    ∃ η : B ⟶ (derivedEtalePullback Λ c).obj P, IsEtaleShriek η ∧ DerivedArrowOver.viaEta η φ = DerivedArrowOver.id B ∧ OffDiag (𝟙 X) η φ := by
  obtain ⟨η, h1, h2, h3⟩ := tr_compact_aux (j := 𝟙 X) (universalPushforwardBaseChange_integral c) c (Category.id_comp c) hB
    ⟨DerivedArrowOver.id_isCartesianOfDegree B, fun x hx => (hx ⟨x.pt, rfl⟩).elim⟩ hφ
  rw [DerivedArrowOver.id_comp] at h2
  exact ⟨η, h1, (tr_viaEta_id_iff η φ).2 h2, h3⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem exists_isEtaleShriek_of_finite_etale {c : X ⟶ Y} [IsFinite c] [Etale c] {B : D Λ X} {P : D Λ Y} {φ : DerivedArrowOver c 0 B P}
    (hφ : φ.IsPush) (hB : Bdd B) :
    ∃ η : B ⟶ (derivedEtalePullback Λ c).obj P, IsEtaleShriek η ∧ DerivedArrowOver.viaEta η φ = DerivedArrowOver.id B ∧ OffDiag (𝟙 X) η φ := by
  obtain ⟨η, d, o⟩ := tr_exists_eta (j := 𝟙 X) (q := c) (h := c) (Category.id_comp c) hB (DerivedArrowOver.id_isCartesianOfDegree B) hφ
  rw [DerivedArrowOver.id_comp] at d
  refine ⟨η, ?_, d, o⟩
  obtain ⟨L, η₀, hη₀, hge, -⟩ := exists_isEtaleShriek_of_etale c B
  obtain ⟨θ'', hθ⟩ := (bijective_viaEta_comp hη₀ (DerivedArrowOver.cart_isCartesianOfDegree c P) 0).2 (DerivedArrowOver.ofD₀ η)
  simp only at hθ
  apply isEtaleShriek_of_isCartesianOfDegree hθ hη₀
  have hBL : Bdd L := by obtain ⟨a, ha⟩ := hB; exact ⟨a, hge a ha⟩
  have hBP : Bdd P := hφ.bdd hB
  apply DerivedArrowOver.isCartesianOfDegree_of_small
  intro x _
  obtain ⟨i, z0, hz0⟩ := Y.affineCover.exists_eq x.pt
  have sq := IsPullback.of_hasPullback c (Y.affineCover.f i)
  have : IsQuasiCompactSeparated (Y.affineCover.X i) := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨φV, hBC⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst c (Y.affineCover.f i)) B)
    (DerivedArrowOver.cartesianArrow (Y.affineCover.f i) P) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφV : φV.IsPush := baseChangeAlong_etale c (Y.affineCover.f i) φV φ _ _ hBC hB hφ
  have hw := hBC.w
  obtain ⟨κ, hκ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree c P).bij (pullback.fst c (Y.affineCover.f i))
    (pullback.fst c (Y.affineCover.f i) ≫ c) rfl 0 0 (add_zero 0) _).2
      ((DerivedArrowOver.cartesianArrow (pullback.snd c (Y.affineCover.f i)) ((derivedEtalePullback Λ (Y.affineCover.f i)).obj P)).comp
        (DerivedArrowOver.cartesianArrow (Y.affineCover.f i) P) (pullback.fst c (Y.affineCover.f i) ≫ c) 0 sq.w.symm)
  simp only at hκ
  obtain ⟨θr, hθr⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst c (Y.affineCover.f i)) B).bij (𝟙 _)
    (pullback.fst c (Y.affineCover.f i)) (Category.id_comp _) 0 0 (add_zero 0) _).2
      (κ.comp (DerivedArrowOver.ofD₀ η) (pullback.fst c (Y.affineCover.f i)) 0)
  obtain ⟨ηr, rfl⟩ := tr_ofD₀_surj θr
  simp only at hθr
  have hBV : Bdd ((derivedEtalePullback Λ (pullback.fst c (Y.affineCover.f i))).obj B) := (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hB
  obtain ⟨ηc, hc1, hc2, hc3⟩ := tr_compact hBV hφV
  have dr := tr_restr_via sq (DerivedArrowOver.cart_isCartesianOfDegree _ B) hw hκ hθr d
  have orr := tr_restr_off sq (DerivedArrowOver.cart_isCartesianOfDegree _ B) hw hκ hθr o
  have heq : ηr = ηc := tr_eta_unique hBV hφV dr hc2 orr hc3
  have hηr : IsEtaleShriek ηr := heq ▸ hc1
  obtain ⟨θV, hθV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (Y.affineCover.f i) L).bij (𝟙 _) (Y.affineCover.f i) (Category.id_comp _) 0 0
    (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow (Y.affineCover.f i) P).comp θ'' (Y.affineCover.f i) 0)
  simp only at hθV
  have hbij : ∀ N : D Λ (Y.affineCover.X i), Bdd N →
      Function.Bijective fun y : DerivedArrowOver (𝟙 _) 0 N ((derivedEtalePullback Λ (Y.affineCover.f i)).obj P) => y.comp θV (𝟙 _) 0 := by
    intro N hN
    obtain ⟨a, ha⟩ := hN
    obtain ⟨Nv, πN, -, hπN⟩ := DerivedArrowOver.exists_push (Y.affineCover.f i) N a
    obtain ⟨πN', hBC'⟩ := exists_isBC sq.flip πN (DerivedArrowOver.cartesianArrow (pullback.snd c (Y.affineCover.f i)) N) (DerivedArrowOver.cartesianArrow c Nv)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hπN' : πN'.IsPush := baseChangeAlong_etale (Y.affineCover.f i) c πN' πN _ _ hBC' ⟨a, ha⟩ hπN
    have hF := tr_F_bij sq (DerivedArrowOver.cart_isCartesianOfDegree _ B) (DerivedArrowOver.cart_isCartesianOfDegree _ P) hκ hθr hBC'.w hηr hπN hπN'
    have hg := tr_c2 hθ hη₀ (DerivedArrowOver.cart_isCartesianOfDegree c Nv) hF
    exact tr_c3 (DerivedArrowOver.cart_isCartesianOfDegree _ P) (DerivedArrowOver.cart_isCartesianOfDegree _ L) hθV hπN hg
  have hθVc : θV.IsCartesianOfDegree := tr_c4 (hbij _ ((DerivedArrowOver.cart_isCartesianOfDegree _ L).bdd hBL)) (hbij _ ((DerivedArrowOver.cart_isCartesianOfDegree _ P).bdd hBP))
  have H : Set.range x.x ⊆ Set.range (Y.affineCover.f i) := by
    rintro _ ⟨z, rfl⟩
    rw [tr_pt_sub z]
    exact ⟨z0, hz0⟩
  have hy := IsOpenImmersion.lift_fac (Y.affineCover.f i) x.x H
  obtain ⟨t, ht⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (Y.affineCover.f i) P).bij _ x.x hy 0 0 (add_zero 0) _).2 (DerivedArrowOver.cartesianArrow x.x P)
  simp only at ht
  have htc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ht ▸ DerivedArrowOver.cart_isCartesianOfDegree x.x P) (DerivedArrowOver.cart_isCartesianOfDegree _ P)
  rw [← ht, DerivedArrowOver.comp_assoc t (DerivedArrowOver.cartesianArrow _ P) θ'' hy (Category.comp_id _) rfl (add_zero 0) (add_zero 0) (add_zero 0),
    ← hθV]
  exact DerivedArrowOver.IsCartesianOfDegree.comp htc (DerivedArrowOver.IsCartesianOfDegree.comp hθVc (DerivedArrowOver.cart_isCartesianOfDegree _ L) _ _) _ _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂} {c : X ⟶ Y} [IsFinite c] [Etale c]
theorem isEtaleShriek_finite_etale0 {B : D Λ X} {P : D Λ Y} {φ : DerivedArrowOver c 0 B P} (hφ : φ.IsPush) (hB : Bdd B) :
    ∃ η : B ⟶ (derivedEtalePullback Λ c).obj P, IsEtaleShriek η ∧ DerivedArrowOver.viaEta η φ = DerivedArrowOver.id B ∧ OffDiag (𝟙 X) η φ :=
  exists_isEtaleShriek_of_finite_etale hφ hB
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem point_sheaf_end_eq_smul_id_of_act {Ω : Type} [Field Ω] [IsAlgClosed Ω] (F : Sh Λ (Sp Ω)) (b : F ⟶ F) (m : ℕ)
    (h : ∀ w : EtaleHypercohomology ((singleTerm₂ Λ (Sp Ω)).obj F) 0, (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map b)).act w 0 = m • w) : b = m • 𝟙 F := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  have := (cstAdj Λ (Sp Ω)).isEquivalence_right_of_isEquivalence_left
  have := (cstAdj Λ (Sp Ω)).rightAdjoint_preservesLimits.{0, 0}
  have : (Γ' Λ (Sp Ω)).Additive := Functor.additive_of_preserves_binary_products _
  apply (Γ' Λ (Sp Ω)).map_injective
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  ext z
  obtain ⟨w, rfl⟩ := (h0Equiv F).surjective z
  rw [← h0Equiv_map, h w, map_nsmul]
  rfl
theorem ofSh_id_comp_naturality {T : SmallScheme₂} (f : T ⟶ Y) {F G : Sh Λ Y} (b : F ⟶ G) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ T).map ((pb Λ f).map b))).comp (DerivedArrowOver.ofSh (𝟙 _) : DerivedArrowOver f 0 _ ((singleTerm₂ Λ Y).obj F)) f 0
        (Category.id_comp _) =
      (DerivedArrowOver.ofSh (𝟙 _) : DerivedArrowOver f 0 _ ((singleTerm₂ Λ Y).obj G)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map b)) f 0 (Category.comp_id _) := by
  have h1 : (pbComp Λ (𝟙 T) f f (Category.id_comp f)).hom.app F = (etalePullbackIdIso Λ T).hom.app ((pb Λ f).obj F) := by
    rw [pbComp_id_left]; simp
  have h2 : (pbComp Λ f (𝟙 Y) f (Category.comp_id f)).hom.app F = (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app F) := by
    rw [pbComp_id_right]; simp
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.id_comp f), DerivedArrowOver.ofSh_comp _ _ (Category.comp_id f)]
  congr 1
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.comp_id]
  rw [CategoryTheory.Functor.map_comp, ← h1, ← h2]
  erw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
theorem injective_cart_act_of_fiber_card {c : X ⟶ Y} [IsFinite c] [Etale c] (m : ℕ) (hm : IsUnit (m : Λ))
    (hc : ∀ y : GPt Y, Nat.card {x : Sp y.Ω ⟶ X // x ≫ c = y.x} = m) (F : Sh Λ Y) (n : ℤ) :
    Function.Injective fun w : EtaleHypercohomology ((singleTerm₂ Λ Y).obj F) n => (DerivedArrowOver.cartesianArrow c _).act w n := by
  have hB : Bdd ((derivedEtalePullback Λ c).obj ((singleTerm₂ Λ Y).obj F)) := (DerivedArrowOver.cart_isCartesianOfDegree c _).bdd (bounded_single₂ F)
  obtain ⟨P, φ, hφ, -, -⟩ := exists_push_integral (Λ := Λ) c ((derivedEtalePullback Λ c).obj ((singleTerm₂ Λ Y).obj F))
  obtain ⟨η, hs, d, o⟩ := isEtaleShriek_finite_etale0 hφ hB
  obtain ⟨a, ha⟩ := (hφ.bij (𝟙 Y) c (Category.comp_id c) 0 0 (add_zero 0) ((singleTerm₂ Λ Y).obj F)).2 (DerivedArrowOver.cartesianArrow c _)
  obtain ⟨τ, ht⟩ := (bijective_viaEta_comp hs (DerivedArrowOver.cart_isCartesianOfDegree c ((singleTerm₂ Λ Y).obj F)) 0).2 (DerivedArrowOver.id _)
  simp only at ha ht
  have key : τ.comp a (𝟙 Y) 0 (Category.id_comp _) = (m : Λ) • DerivedArrowOver.id ((singleTerm₂ Λ Y).obj F) := by
    obtain ⟨b₀, hb₀⟩ := DerivedArrowOver.ofSh_bij.2 (τ.comp a (𝟙 Y) 0 (Category.id_comp _))
    have hb : DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map ((etalePullbackIdIso Λ Y).inv.app F ≫ b₀)) = τ.comp a (𝟙 Y) 0 (Category.id_comp _) := by
      rw [DerivedArrowOver.ofD_degreeZero_single_map, ← hb₀]
      exact congrArg DerivedArrowOver.ofSh (Iso.hom_inv_id_app_assoc (etalePullbackIdIso Λ Y) F b₀)
    have hbm : (etalePullbackIdIso Λ Y).inv.app F ≫ b₀ = m • 𝟙 F := by
      have hy : ∀ y : GPt Y, (pb Λ y.x).map ((etalePullbackIdIso Λ Y).inv.app F ≫ b₀) = m • 𝟙 _ := fun y => by
        refine point_sheaf_end_eq_smul_id_of_act _ _ m fun w => ?_
        have := act_eq_card_lifts_smul hB hφ d o ha ht y (M := (singleTerm₂ Λ _).obj ((pb Λ y.x).obj F)) (ψ₀ := DerivedArrowOver.ofSh (𝟙 _))
          ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) 0 w (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ y.x).map ((etalePullbackIdIso Λ Y).inv.app F ≫ b₀))))
          (by rw [← hb]; exact ofSh_id_comp_naturality y.x _)
        rwa [hc y] at this
      apply sh_ext_small
      intro y _
      rw [hy y, Functor.map_nsmul]
      exact congrArg (m • ·) ((pb Λ y.x).map_id F).symm
    have hid : DerivedArrowOver.id ((singleTerm₂ Λ Y).obj F) = DerivedArrowOver.ofSh ((etalePullbackIdIso Λ Y).hom.app F) := by
      have h1 : DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map (𝟙 F)) = DerivedArrowOver.ofSh ((etalePullbackIdIso Λ Y).hom.app F ≫ 𝟙 F) := DerivedArrowOver.ofD_degreeZero_single_map (𝟙 F)
      rw [CategoryTheory.Functor.map_id] at h1
      exact h1.trans (congrArg DerivedArrowOver.ofSh (Category.comp_id _))
    have hsm : (etalePullbackIdIso Λ Y).hom.app F ≫ ((m : Λ) • 𝟙 F) = (m : Λ) • (etalePullbackIdIso Λ Y).hom.app F :=
      (Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (Category.comp_id _))
    rw [← hb, hbm, ← Nat.cast_smul_eq_nsmul Λ, DerivedArrowOver.ofD_degreeZero_single_map]
    refine (congrArg DerivedArrowOver.ofSh hsm).trans ?_
    rw [DerivedArrowOver.ofSh_smul, hid]
  intro w w' h
  simp only at h
  have e : ∀ v : EtaleHypercohomology ((singleTerm₂ Λ Y).obj F) n, (m : Λ) • v = τ.act (a.act v n) n := fun v => by
    rw [DerivedArrowOver.act_act τ a v (Category.id_comp _) (zero_add n) (zero_add n) (add_zero 0), key, DerivedArrowOver.smul_act _ _ _ (zero_add n),
      DerivedArrowOver.act_id_map (DerivedArrowOver.id _) _ (zero_add n), DerivedArrowOver.id_comp]
  have haw : a.act w n = a.act w' n := by
    apply (hφ.acyc n n (zero_add n)).1
    simp only
    rw [DerivedArrowOver.act_act φ a w (Category.comp_id c) (zero_add n) (zero_add n) (add_zero 0), ha,
      DerivedArrowOver.act_act φ a w' (Category.comp_id c) (zero_add n) (zero_add n) (add_zero 0), ha]
    exact h
  exact hm.smul_left_cancel.1 (by rw [e, e, haw])
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂} {c : X ⟶ Y} [IsFinite c] [Etale c]
theorem isTr_of_viaEta_eq_id {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} (hφ : φ.IsPush) {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}
    (w : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P)
    (hτ : DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0) = DerivedArrowOver.id _) : IsTr φ τ := by
  intro T X' g g' c' P' φ' χ hBC ι _ a ha cov τ' hτ' n v
  have : Etale c' := MorphismProperty.of_isPullback (P := @Etale) hBC.sq inferInstance
  have hp : φ'.IsPush := baseChangeAlong_integral c g φ' φ _ _ hBC (bounded_single₂ _) hφ
  have hac := hp.acyc
  choose ιs d1 d2 d3 using fun j => exists_sheet_inclusion w o hBC (a j) (ha j)
  have t1 : ∀ j, τ'.comp (ιs j) (𝟙 T) 0 = DerivedArrowOver.id _ := fun j => by
    apply tr_cancel (Category.id_comp (a j ≫ g')) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a j ≫ g') _)
    rw [d3 j τ τ' hτ', hτ, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  have hA : ∀ i (y : EtaleHypercohomology P' n), (DerivedArrowOver.u (a i)).act (φ'.act y n) n =
      ((DerivedArrowOver.u (a i)).comp φ' (𝟙 T) 0 (ha i)).act y n :=
    fun i y => DerivedArrowOver.act_act _ _ _ (ha i) (zero_add n) (zero_add n) (add_zero 0)
  obtain ⟨ws, hws⟩ : ∃ ws : ι → EtaleHypercohomology (done Λ T) n,
      ∀ j, ws j = ((DerivedArrowOver.u (a j)).comp φ' (𝟙 T) 0 (ha j)).act v n :=
    ⟨fun j => ((DerivedArrowOver.u (a j)).comp φ' (𝟙 T) 0 (ha j)).act v n, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : EtaleHypercohomology P' n, S = ∑ j, (ιs j).act (ws j) n := ⟨_, rfl⟩
  have sum_act : ∀ α : DerivedArrowOver (𝟙 T) 0 (done Λ T) P', α.act S n = ∑ j, (α.comp (ιs j) (𝟙 T) 0).act (ws j) n := by
    intro α
    have e : α.act S n = (α.actLinearMap n n (zero_add n)) S := rfl
    rw [e, hS, map_sum]
    exact Finset.sum_congr rfl fun j _ => act_act_eq_comp_act α (ιs j) (ws j)
  have hSv : S = v := by
    apply eq_of_act_eq_on_sheets hac a ha cov n
    intro i
    rw [hA, hA, sum_act, Finset.sum_eq_single i
      (fun j _ hj => by rw [d2 j (a i) (ha i) (geomPoint_comp_ne_of_disjoint_sections a cov hj.symm), zero_act_eq_zero])
      (fun h => (h (Finset.mem_univ i)).elim), d1, id_act_eq_self, hws]
  calc τ'.act v n = τ'.act S n := by rw [hSv]
    _ = ∑ j, ws j := by
      rw [sum_act]
      exact Finset.sum_congr rfl fun j _ => by rw [t1, id_act_eq_self]
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [hws, hA]
theorem viaEta_eq_id_of_isTr {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}
    (w : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) (h : IsTr φ τ) :
    DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0) = DerivedArrowOver.id _ := by
  apply (lcEquiv X (ModuleCat.of Λ Λ)).injective
  ext x
  rw [lcEquiv_id]
  obtain ⟨y, rfl, -⟩ := exists_small x
  obtain ⟨X', g', c', sq⟩ : ∃ (X' : SmallScheme₂) (g' : X' ⟶ X) (c' : X' ⟶ Sp y.Ω), IsPullback g' c' c (y.x ≫ c) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨φ', hBC⟩ := exists_isBC sq φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow (y.x ≫ c) P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨a₀, hb, ha₀⟩ : ∃ a₀ : Sp y.Ω ⟶ X', a₀ ≫ g' = y.x ∧ a₀ ≫ c' = 𝟙 _ :=
    ⟨sq.lift y.x (𝟙 _) (by simp), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have : IsFinite c' := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  obtain ⟨-, -, hpts⟩ := finite_discrete_existsUnique_section c'
  have hfin := (HH_finite_scheme_bijective_points (Λ := Λ) c' (done Λ X') 0).1
  let S := {x : Sp y.Ω ⟶ X' // x ≫ c' = 𝟙 _}
  let _ : Fintype S := Fintype.ofFinite S
  have cov : ∀ q : X', ∃! j : S, q ∈ Set.range j.1 := by
    intro q
    obtain ⟨j, hj, hu⟩ := hpts q
    refine ⟨j, ⟨_, hj⟩, fun j' hq => hu j' ?_⟩
    obtain ⟨z, hz⟩ := hq
    rw [tr_pt_sub z] at hz
    exact hz
  obtain ⟨τ', hτ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ c) P).bij (𝟙 _) (y.x ≫ c) (Category.id_comp _) 0 0 (add_zero 0)
    (done Λ (Sp y.Ω))).2 ((DerivedArrowOver.u (y.x ≫ c)).comp τ (y.x ≫ c) 0)
  simp only at hτ'
  obtain ⟨ι₀, d1, d2, d3⟩ := exists_sheet_inclusion w o hBC a₀ ha₀
  have H := h φ' (DerivedArrowOver.cartesianArrow _ P) hBC S (fun j => j.1) (fun j => j.2) cov τ' hτ' 0 ι₀
  have t1 : τ'.comp ι₀ (𝟙 _) 0 = DerivedArrowOver.id _ := by
    have e1 : τ'.act ι₀ 0 = τ'.comp ι₀ (𝟙 _) 0 := DerivedArrowOver.act_id_map _ _ (zero_add 0)
    have hT : ∀ j : S, (DerivedArrowOver.u j.1).act (φ'.act ι₀ 0) 0 = ((DerivedArrowOver.u j.1).comp φ' (𝟙 _) 0 j.2).comp ι₀ (𝟙 _) 0 :=
      fun j => by rw [DerivedArrowOver.act_act _ _ _ j.2 (zero_add 0) (zero_add 0) (add_zero 0), DerivedArrowOver.act_id_map _ _ (zero_add 0)]
    rw [← e1, H, Finset.sum_congr rfl fun j _ => hT j, Finset.sum_eq_single (⟨a₀, ha₀⟩ : S)
      (fun j _ hj => d2 j.1 j.2 fun x => geomPoint_comp_ne_of_disjoint_sections (fun j : S => j.1) cov hj x)
      (fun h => (h (Finset.mem_univ _)).elim)]
    exact d1
  have e1 : (DerivedArrowOver.u (a₀ ≫ g')).act (DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0)) 0 = DerivedArrowOver.id _ := by
    apply tr_cancel (Category.id_comp (a₀ ≫ g')) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a₀ ≫ g') _)
    rw [DerivedArrowOver.act_comp_u _ _ (add_zero 0), ← d3 τ τ' hτ', t1]
  have e2 := lcEquiv_act (a₀ ≫ g') (ModuleCat.of Λ Λ) (DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0))
    (IsLocalRing.closedPoint y.Ω)
  have e3 : (a₀ ≫ g') (IsLocalRing.closedPoint y.Ω) = y.pt :=
    congrArg (fun f : Sp y.Ω ⟶ X => f (IsLocalRing.closedPoint y.Ω)) hb
  exact (congrArg (lcEquiv X (ModuleCat.of Λ Λ) (DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0))) e3).symm.trans
    (e2.symm.trans ((congrArg (fun t => lcEquiv (Sp y.Ω) (ModuleCat.of Λ Λ) t (IsLocalRing.closedPoint y.Ω)) e1).trans
      (lcEquiv_id _)))
theorem isTr_iff_viaEta_eq_id {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} (hφ : φ.IsPush) {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}
    (hη : IsEtaleShriek η) (w : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) :
    IsTr φ τ ↔ DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0) = DerivedArrowOver.id _ :=
  ⟨viaEta_eq_id_of_isTr w o τ, isTr_of_viaEta_eq_id hφ w o τ⟩
theorem existsUnique_isTr_of_isPush {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} (h : φ.IsPush) : ∃! τ, IsTr φ τ := by
  obtain ⟨η, hη, w, o⟩ := isEtaleShriek_finite_etale0 h (bounded_single₂ _)
  have hb := bijective_viaEta_comp hη (DerivedArrowOver.cst_isCartesianOfDegree (f := c) (ModuleCat.of Λ Λ)) 0
  obtain ⟨τ, hτ⟩ := hb.2 (DerivedArrowOver.id _)
  simp only at hτ
  refine ⟨τ, (isTr_iff_viaEta_eq_id h hη w o τ).2 hτ, fun τ₂ h₂ => hb.1 ?_⟩
  simp only
  exact ((isTr_iff_viaEta_eq_id h hη w o τ₂).1 h₂).trans hτ.symm
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias eta_nat := tr_eta_nat
alias viaEta_id_iff := tr_viaEta_id_iff
alias viaEta_comp := tr_viaEta_comp
alias IsEtaleShriek.bij := bijective_viaEta_comp
alias isEtaleShriek_finite_etale := isEtaleShriek_finite_etale0
alias isTr_iff := isTr_iff_viaEta_eq_id
alias act_inj_of_degree := injective_cart_act_of_fiber_card
alias exists_isTr' := existsUnique_isTr_of_isPush
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Y' Z V : SmallScheme₂}

theorem gal_comp_iff {e : W ⟶ Y} {m : ℤ} {A : D Λ W} {P K : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (c : ((DerivedArrowOver.cartesianArrow e P).comp ρ e 0).IsCartesianOfDegree) (α : DerivedArrowOver e m A P) : α.IsCartesianOfDegree ↔ (α.comp ρ e m).IsCartesianOfDegree := by
  obtain ⟨β, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree e P).bij (𝟙 W) e (by simp) m m (by simp) A).2 α
  have hb : (β.comp ((DerivedArrowOver.cartesianArrow e P).comp ρ e 0) e m).IsCartesianOfDegree ↔ β.IsCartesianOfDegree :=
    ⟨fun h => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h c, fun h => DerivedArrowOver.IsCartesianOfDegree.comp h c (by simp) (by simp)⟩
  rw [DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow e P) ρ (Category.id_comp e) (Category.comp_id e) (Category.comp_id e)
    (add_zero m) (add_zero 0) (add_zero m), hb]
  exact ⟨fun h => DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree e P),
    fun h => DerivedArrowOver.IsCartesianOfDegree.comp h (DerivedArrowOver.cart_isCartesianOfDegree e P) (by simp) (by simp)⟩

theorem gal_factor_open (v : V ⟶ X) [IsOpenImmersion v] (x : GPt X) (h : x.pt ∈ Set.range v) :
    ∃ x' : Sp x.Ω ⟶ V, x' ≫ v = x.x :=
  ⟨IsOpenImmersion.lift v x.x (by rintro _ ⟨a, rfl⟩; rw [gal_pt_eq a (IsLocalRing.closedPoint x.Ω)]; exact h),
    IsOpenImmersion.lift_fac _ _ _⟩

theorem exists_isCartesianOfDegree_comp_eq_cart (v : V ⟶ X) {P : D Λ V} {P' : D Λ X} {e' : DerivedArrowOver v 0 P P'} (he' : e'.IsCartesianOfDegree)
    {Ω : Type} [Field Ω] (p : Sp Ω ⟶ X) (p' : Sp Ω ⟶ V) (hp : p' ≫ v = p) :
    ∃ α : DerivedArrowOver p' 0 ((derivedEtalePullback Λ p).obj P') P, α.IsCartesianOfDegree ∧ α.comp e' p 0 = DerivedArrowOver.cartesianArrow p P' := by
  obtain ⟨α, hα⟩ := (he'.bij p' p hp 0 0 (by simp) ((derivedEtalePullback Λ p).obj P')).2 (DerivedArrowOver.cartesianArrow p P')
  simp only at hα
  exact ⟨α, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hα]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _) he', hα⟩

theorem gal_isGE (v : V ⟶ X) [IsOpenImmersion v] {P : D Λ V} {P' : D Λ X} {e' : DerivedArrowOver v 0 P P'}
    (he' : e'.IsCartesianOfDegree) (hvan : VanOn P' (Set.range v)ᶜ) (a : ℤ) [P.IsGE a] : P'.IsGE a := by
  refine isGE_of_small _ _ fun x _ => ?_
  by_cases hx : x.pt ∈ Set.range v
  · obtain ⟨x', hx'⟩ := gal_factor_open v x hx
    obtain ⟨α, hα, -⟩ := exists_isCartesianOfDegree_comp_eq_cart v he' x.x x' hx'
    exact IsCartesianOfDegree.isGE hα a a (by simp)
  · exact DerivedCategory.TStructure.t.isGE_of_isZero (hvan x hx) a

theorem gal_isRes (v : V ⟶ X) [IsOpenImmersion v] {T : Set V} {P : D Λ V} {P' : D Λ X}
    {e' : DerivedArrowOver v 0 P P'} (he' : e'.IsCartesianOfDegree) (hvan : VanOn P' (v '' T)ᶜ) {ρ : DerivedArrowOver (𝟙 V) 0 P (done Λ V)}
    (hρ : IsRes T ρ) (c : EtaleHypercohomology P' 0) (hc : e'.act c 0 = ρ) : IsRes (v '' T) c := by
  refine ⟨hvan, fun p hp => ?_⟩
  obtain ⟨t, ht, htp⟩ := hp
  obtain ⟨p', hp'⟩ := gal_factor_open v p ⟨t, htp⟩
  obtain ⟨α, hα, hαe⟩ := exists_isCartesianOfDegree_comp_eq_cart v he' p.x p' hp'
  have h1 : ((DerivedArrowOver.cartesianArrow p' P).comp ρ p' 0).IsCartesianOfDegree := by
    have := hρ.2 ⟨p.Ω, p'⟩ (by
      show p' (IsLocalRing.closedPoint p.Ω) ∈ T
      have : v (p' (IsLocalRing.closedPoint p.Ω)) = v t := by
        rw [htp]; exact congrArg (fun m => m (IsLocalRing.closedPoint p.Ω)) hp'
      rwa [v.isOpenEmbedding.injective this])
    exact this
  have h2 : (α.comp ρ p' 0).IsCartesianOfDegree := (gal_comp_iff h1 α).1 hα
  have e1 : (DerivedArrowOver.cartesianArrow p.x P').comp c p.x 0 = (α.comp ρ p' 0).comp (DerivedArrowOver.u v) p.x 0 := by
    rw [← hαe, DerivedArrowOver.comp_assoc α e' c hp' (Category.comp_id v) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), ← DerivedArrowOver.act_comp_u e' c (add_zero 0), hc,
      DerivedArrowOver.comp_assoc α ρ (DerivedArrowOver.u v) (Category.comp_id p') (Category.id_comp v) hp' (add_zero 0) (add_zero 0)
        (add_zero 0)]
  rw [e1]
  exact DerivedArrowOver.IsCartesianOfDegree.comp h2 (DerivedArrowOver.cst_isCartesianOfDegree _) _ _

theorem gal_ofD₀_surj {K L : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K L) : ∃ b : L ⟶ K, DerivedArrowOver.ofD₀ b = a := by
  obtain ⟨s, rfl⟩ := (DerivedArrowOver.ofDEquiv K L 0).surjective a
  obtain ⟨b, rfl⟩ := (ShiftedHom.homEquiv (C := D Λ X) (0 : ℤ) rfl).surjective s
  exact ⟨b, rfl⟩

theorem gal_viaEta {U T : SmallScheme₂} {h : U ⟶ T} {B K : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) {n : ℤ}
    (ψ₀ : DerivedArrowOver (𝟙 U) n K ((derivedEtalePullback Λ h).obj L)) :
    DerivedArrowOver.viaEta η (ψ₀.comp (DerivedArrowOver.cartesianArrow h L) h n) = ψ₀.comp (DerivedArrowOver.ofD₀ η) (𝟙 U) n := by
  rw [viaEta_comp η ψ₀ (DerivedArrowOver.cartesianArrow h L) (add_zero n)]
  exact congrArg (fun z => ψ₀.comp z (𝟙 U) n) (congrArg DerivedArrowOver.ofD (ShiftedHom.comp_mk₀_id _ (0 : ℤ) rfl))

section assoc
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
theorem derivedArrow_comp_assoc_right {α : DerivedArrowOver e k J K} (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {ef efg} {a c : ℤ} {h₁ h₃ k₁ k₃} (fg) (b : ℤ)
    (h₂ : f ≫ g = fg := by first | assumption | (simp; done) | (simp [*]; done)) (k₂ : n + m = b := by omega) :
    (α.comp φ ef a h₁ k₁).comp ψ efg c h₃ k₃ =
      α.comp (φ.comp ψ fg b h₂ k₂) efg c (by rw [← h₂, ← h₃, ← h₁]; simp) (by omega) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ k₁ k₂ k₃
theorem derivedArrow_comp_assoc_left (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) {ψ : DerivedArrowOver g m L M} {fg efg} {b c : ℤ} {h₂ h₄ k₂ k₄} (ef) (a : ℤ)
    (h₁ : e ≫ f = ef := by first | assumption | (simp; done) | (simp [*]; done)) (k₁ : k + n = a := by omega) :
    α.comp (φ.comp ψ fg b h₂ k₂) efg c h₄ k₄ =
      (α.comp φ ef a h₁ k₁).comp ψ efg c (by rw [← h₄, ← h₂, ← h₁]; simp) (by omega) :=
  (DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ (by rw [← h₄, ← h₂, ← h₁]; simp) k₁ k₂ (by omega)).symm
end assoc

theorem gal_u_comp (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z} {h : f ≫ g = fg} {hk} :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 h hk = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h

theorem gal_u_id (f : X ⟶ Y) : (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.id (done Λ Y)) (f ≫ 𝟙 Y) 0 = DerivedArrowOver.u (f ≫ 𝟙 Y) := by
  rw [← DerivedArrowOver.cst_id, DerivedArrowOver.cst_comp]

theorem gal_lift_open (v : V ⟶ X) [IsOpenImmersion v] (x : GPt X) (h : x.pt ∈ Set.range v) :
    ∃! x' : Sp x.Ω ⟶ V, x' ≫ v = x.x := by
  obtain ⟨x', hx'⟩ := gal_factor_open v x h
  exact ⟨x', hx', fun y hy => by rw [← cancel_mono v, hy, hx']⟩

theorem gal_offDiag {κ : Type} [Field κ] (f : Y ⟶ Sp κ) (c : X ⟶ Y) [IsSeparated (c ≫ f)] (x : Sp κ ⟶ X)
    (hx : x ≫ c ≫ f = 𝟙 _) {Q : D Λ X} (hQ : VanOn Q (Set.range x)ᶜ) {L : D Λ Y} (η : Q ⟶ (derivedEtalePullback Λ c).obj L)
    (φ : DerivedArrowOver c 0 Q L) : OffDiag (𝟙 X) η φ := by
  intro T a b w hab
  refine DerivedArrowOver.eq_zero_of_van (g := a) (m := 0) (P' := (derivedEtalePullback Λ b).obj Q) (J := Q) _ (T' := b ⁻¹' Set.range x)
    (T := (Set.range x)ᶜ) ((gal_isClosed_range _ x hx).preimage b.continuous)
    (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree b Q) hQ) hQ ?_
  intro t hb ha
  obtain ⟨p, rfl, -⟩ := exists_small t
  apply hab p
  have e₁ := gal_factor (c ≫ f) x hx (p.x ≫ a) ha
  have e₂ := gal_factor (c ≫ f) x hx (p.x ≫ b) hb
  rw [Category.comp_id, ← e₁, ← e₂, Category.assoc p.x a, Category.assoc p.x b, ← Category.assoc a, w,
    Category.assoc b]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y V : SmallScheme₂}

theorem gal_core {κ : Type} [Field κ] (f : Y ⟶ Sp κ) [IsSeparated f] (c : X ⟶ Y) [IsFinite c] [Etale c]
    {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P} (hφ : φ.IsPush) (hτ : IsTr φ τ)
    (x : Sp κ ⟶ X) (hx : x ≫ c ≫ f = 𝟙 _) (v : V ⟶ X) [IsOpenImmersion v] (hxv : Set.range x ⊆ Set.range v)
    (hl : ∀ p : GPt Y, p.pt ∈ Set.range (x ≫ c) → ∃! q : Sp p.Ω ⟶ V, q ≫ v ≫ c = p.x)
    {QX : D Λ X} {QY : D Λ Y} {cX : EtaleHypercohomology QX 0} {cY : EtaleHypercohomology QY 0} (hcX : IsRes (Set.range x) cX)
    (hcY : IsRes (Set.range (x ≫ c)) cY) {PX : D Λ V} {eX : DerivedArrowOver v 0 PX QX} (heX : eX.IsCartesianOfDegree)
    (hρ : IsRes ((v ≫ c) ⁻¹' Set.range (x ≫ c)) (eX.act cX 0)) {n : ℤ}
    (bX : DerivedArrowOver (𝟙 X) n (done Λ X) QX) (bY : DerivedArrowOver (𝟙 Y) n (done Λ Y) QY) (θ : DerivedArrowOver (𝟙 V) n (done Λ V) PX)
    (hX : (DerivedArrowOver.u v).comp bX v n = θ.comp eX v n)
    (hY : ∀ χ : DerivedArrowOver (v ≫ c) 0 PX QY, χ.comp cY (v ≫ c) 0 = (eX.act cX 0).comp (DerivedArrowOver.u (v ≫ c)) (v ≫ c) 0 →
      (DerivedArrowOver.u (v ≫ c)).comp bY (v ≫ c) n = θ.comp χ (v ≫ c) n) :
    ∃ z : EtaleHypercohomology P n, φ.act z n = bX.act cX n ∧ τ.act z n = bY.act cY n := by
  have hcl := gal_isClosed_range (c ≫ f) x hx
  have hcl' := gal_isClosed_range f (x ≫ c) (by rw [Category.assoc]; exact hx)
  obtain ⟨ι, hι, -⟩ := IsRes.lift (DerivedArrowOver.u c) hcX hcY hcl (by rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩)
  have huc : (DerivedArrowOver.u (Λ := Λ) c).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  have hug : (DerivedArrowOver.u (Λ := Λ) (v ≫ c)).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  have hA : ι.act cY 0 = cX := (huc.bij (𝟙 X) c (by simp) 0 0 (by simp) QX).1 (by
    beta_reduce; rw [DerivedArrowOver.act_comp_u, hι])
  obtain ⟨β, hβ⟩ := (hφ n n (by simp) QY).2 (bX.comp ι c n)
  beta_reduce at hβ
  obtain ⟨η, hη, d₂, o₂⟩ := isEtaleShriek_finite_etale hφ (bounded_single₂ _)
  have hτ' := (isTr_iff hφ hη d₂ o₂ τ).1 hτ
  have hκ := DerivedArrowOver.cart_isCartesianOfDegree c QY
  obtain ⟨ι₀, hι₀⟩ := (hκ.bij (𝟙 X) c (by simp) 0 0 (by simp) QX).2 ι
  beta_reduce at hι₀
  have hχw : (eX.comp ι (v ≫ c) 0).comp cY (v ≫ c) 0 = (eX.act cX 0).comp (DerivedArrowOver.u (v ≫ c)) (v ≫ c) 0 := by
    rw [derivedArrow_comp_assoc_right ι cY c 0, hι, derivedArrow_comp_assoc_left eX cX v 0, ← DerivedArrowOver.act_comp_u eX cX (add_zero 0),
      derivedArrow_comp_assoc_right (DerivedArrowOver.u v) (DerivedArrowOver.u c) (v ≫ c) 0, gal_u_comp]
  have hχ : (eX.comp ι (v ≫ c) 0).IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.u (v ≫ c)) hρ hcY hug hχw
  have hk : (eX.comp ι₀ v 0).comp (DerivedArrowOver.cartesianArrow c QY) (v ≫ c) 0 = eX.comp ι (v ≫ c) 0 := by
    rw [derivedArrow_comp_assoc_right ι₀ (DerivedArrowOver.cartesianArrow c QY) c 0, hι₀]
  have hkc : (eX.comp ι₀ v 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hk]; exact hχ) hκ
  have hlo : ∀ p : GPt X, p.pt ∈ Set.range x → ∃! q : Sp p.Ω ⟶ V, q ≫ v = p.x :=
    fun p hp => gal_lift_open v p (hxv hp)
  have bQX : Bdd QX := ⟨0, hcX.isGE 0⟩
  have bQY : Bdd QY := ⟨0, hcY.isGE 0⟩
  obtain ⟨E, hE, -⟩ := excision hcl hlo hcX.1 (hκ.bdd bQY) heX hkc 0 (DerivedArrowOver.id PX)
  have hEι : ι₀.comp E (𝟙 X) 0 = DerivedArrowOver.id QX :=
    (excision hcl hlo hcX.1 bQX heX heX 0 (DerivedArrowOver.id PX)).unique (by rw [derivedArrow_comp_assoc_left eX ι₀ v 0, hE])
      (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id])
  obtain ⟨η₁, rfl⟩ := gal_ofD₀_surj E
  have d₁ : DerivedArrowOver.viaEta η₁ ((DerivedArrowOver.id QX).comp ι c 0) = DerivedArrowOver.id QX := by rw [DerivedArrowOver.id_comp, ← hι₀, gal_viaEta, hEι]
  have N₀ : ∀ (p : ℤ) (hp : 0 + n = p), DerivedArrowOver.viaEta η₁ (((DerivedArrowOver.u c).comp τ c 0).comp β c p) =
      (DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0)).comp bX (𝟙 X) p := by
    intro p hp
    subst hp
    exact eta_nat (j := 𝟙 X) (q := c) (h := c) (Category.id_comp c) (bounded_single₂ _) (e₁ := DerivedArrowOver.id QX)
      (e₂ := DerivedArrowOver.id (done Λ X)) (DerivedArrowOver.id_isCartesianOfDegree _) hφ d₁ (by rw [DerivedArrowOver.id_comp]; exact d₂)
      (gal_offDiag f c x hx hcX.1 η₁ ι) o₂ bX bX β (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) hβ ((DerivedArrowOver.u c).comp τ c 0)
  have N := N₀ n (zero_add n)
  rw [hτ', DerivedArrowOver.id_comp, derivedArrow_comp_assoc_right τ β (𝟙 Y) n] at N
  obtain ⟨Ψ₀, hΨ₀⟩ := (hκ.bij (𝟙 X) c (by simp) n n (by simp) (done Λ X)).2
    ((DerivedArrowOver.u c).comp (τ.comp β (𝟙 Y) n) c n)
  beta_reduce at hΨ₀
  rw [← hΨ₀, gal_viaEta] at N
  obtain ⟨Ψ₁, hΨ₁⟩ := (hkc.bij (𝟙 V) v (by simp) n n (by simp) (done Λ V)).2 ((DerivedArrowOver.u v).comp Ψ₀ v n)
  beta_reduce at hΨ₁
  have h1 : Ψ₁ = θ := (heX.bij (𝟙 V) v (by simp) n n (by simp) (done Λ V)).1 (by
    beta_reduce
    rw [← hX, ← N, derivedArrow_comp_assoc_left (DerivedArrowOver.u v) Ψ₀ v n, ← hΨ₁, derivedArrow_comp_assoc_right (eX.comp ι₀ v 0) (DerivedArrowOver.ofD₀ η₁) v 0, hE, DerivedArrowOver.id_comp])
  have h2 : (DerivedArrowOver.u (v ≫ c)).comp (τ.comp β (𝟙 Y) n) (v ≫ c) n = θ.comp (eX.comp ι (v ≫ c) 0) (v ≫ c) n := by
    rw [← hk, ← h1, derivedArrow_comp_assoc_left Ψ₁ (eX.comp ι₀ v 0) v n, hΨ₁, derivedArrow_comp_assoc_right Ψ₀ (DerivedArrowOver.cartesianArrow c QY) c n, hΨ₀,
      derivedArrow_comp_assoc_left (DerivedArrowOver.u v) (DerivedArrowOver.u c) (v ≫ c) 0, gal_u_comp]
  have hM : τ.comp β (𝟙 Y) n = bY :=
    (excision hcl' hl hcY.1 (bounded_single₂ _) hχ hug n θ).unique h2 (hY _ hχw)
  refine ⟨β.act cY n, ?_, ?_⟩
  · rw [DerivedArrowOver.act_act φ β cY (ef := c) (a := n) (b := n) (d := n) (by simp) (by simp) (by simp) (by simp), hβ,
      ← DerivedArrowOver.act_act bX ι cY (ef := c) (a := 0) (b := n) (d := n) (by simp) (by simp) (by simp) (by simp), hA]
  · rw [DerivedArrowOver.act_act τ β cY (ef := 𝟙 Y) (a := n) (b := n) (d := n) (by simp) (by simp) (by simp) (by simp), hM]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem DerivedArrowOver.pd1_isCartesianOfDegree_of_inv {K K' : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K K') (β : DerivedArrowOver (𝟙 X) 0 K' K)
    (h1 : α.comp β (𝟙 X) 0 = DerivedArrowOver.id K) (h2 : β.comp α (𝟙 X) 0 = DerivedArrowOver.id K') : α.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij α fun m k hk J => ?_
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun γ => γ.comp β (𝟙 X) m (by simp) (by omega), fun γ => ?_, fun γ => ?_⟩
  · dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := 0) (c := m) γ α β (by simp) (by simp) (by simp) hk (by simp) (by omega), h1,
      DerivedArrowOver.comp_id]
  · dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := m) (b := 0) (c := k) γ β α (by simp) (by simp) (by simp) (by omega) (by simp) (by omega), h2,
      DerivedArrowOver.comp_id]
theorem viaEta_cart_eq_ofD0 {U T : SmallScheme₂} {h : U ⟶ T} {B : D Λ U} {L : D Λ T} (η : B ⟶ (derivedEtalePullback Λ h).obj L) :
    DerivedArrowOver.viaEta η (DerivedArrowOver.cartesianArrow h L) = DerivedArrowOver.ofD₀ η := by
  simp [DerivedArrowOver.viaEta, DerivedArrowOver.cartesianArrow, DerivedArrowOver.ofD₀, DerivedArrowOver.hom, DerivedArrowOver.mk]
theorem exists_isCartesianOfDegree_of_isEtaleShriek {U T : SmallScheme₂} {h : U ⟶ T} {B : D Λ U} {L₁ L₂ : D Λ T} {η₁ : B ⟶ (derivedEtalePullback Λ h).obj L₁}
    {η₂ : B ⟶ (derivedEtalePullback Λ h).obj L₂} (h₁ : IsEtaleShriek η₁) (h₂ : IsEtaleShriek η₂) : ∃ α : DerivedArrowOver (𝟙 T) 0 L₂ L₁, α.IsCartesianOfDegree := by
  have key : ∀ {L₁ L₂ : D Λ T} {η₁ : B ⟶ (derivedEtalePullback Λ h).obj L₁} {η₂ : B ⟶ (derivedEtalePullback Λ h).obj L₂} (h₁ : IsEtaleShriek η₁)
      (α : DerivedArrowOver (𝟙 T) 0 L₂ L₁) (β : DerivedArrowOver (𝟙 T) 0 L₁ L₂)
      (hα : DerivedArrowOver.viaEta η₁ ((DerivedArrowOver.cartesianArrow h L₂).comp α h 0) = DerivedArrowOver.ofD₀ η₂)
      (hβ : DerivedArrowOver.viaEta η₂ ((DerivedArrowOver.cartesianArrow h L₁).comp β h 0) = DerivedArrowOver.ofD₀ η₁), β.comp α (𝟙 T) 0 = DerivedArrowOver.id L₁ := by
    intro L₁ L₂ η₁ η₂ h₁ α β hα hβ
    apply (IsEtaleShriek.bij h₁ (DerivedArrowOver.cart_isCartesianOfDegree h L₁) 0).1
    dsimp only
    obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree h L₂).bij (𝟙 U) h (by simp) 0 0 (by simp) _).2 ((DerivedArrowOver.cartesianArrow h L₁).comp β h 0)
    have hγ' : γ.comp (DerivedArrowOver.cartesianArrow h L₂) h 0 = (DerivedArrowOver.cartesianArrow h L₁).comp β h 0 := hγ
    rw [DerivedArrowOver.comp_id, viaEta_cart_eq_ofD0,
      ← DerivedArrowOver.comp_assoc (ef := h) (fg := 𝟙 T) (efg := h) (a := 0) (b := 0) (c := 0) _ β α (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp), ← hγ',
      DerivedArrowOver.comp_assoc (ef := h) (fg := h) (efg := h) (a := 0) (b := 0) (c := 0) γ _ α (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp), viaEta_comp, hα, ← viaEta_cart_eq_ofD0 η₂, ← viaEta_comp, hγ', hβ]
  obtain ⟨α, hα⟩ := (IsEtaleShriek.bij h₁ (DerivedArrowOver.cart_isCartesianOfDegree h L₂) 0).2 (DerivedArrowOver.ofD₀ η₂)
  obtain ⟨β, hβ⟩ := (IsEtaleShriek.bij h₂ (DerivedArrowOver.cart_isCartesianOfDegree h L₁) 0).2 (DerivedArrowOver.ofD₀ η₁)
  exact ⟨α, DerivedArrowOver.pd1_isCartesianOfDegree_of_inv α β (key h₂ β α hβ hα) (key h₁ α β hα hβ)⟩
theorem vanOn_of_isPush_of_vanOn_preimage [IsQuasiCompactSeparated Y] {q : Z ⟶ Y} (hq : UniversalPushforwardBaseChange Λ q) {Bt : D Λ Z} {L : D Λ Y} {φ : DerivedArrowOver q 0 Bt L}
    (hφ : φ.IsPush) (hB : Bdd Bt) {S : Set Y} (hv : VanOn Bt (q ⁻¹' S)) : VanOn L S := by
  intro y hy
  have hb : BCAlong Λ q y.x := hq q (𝟙 Z) (𝟙 Y) IsPullback.of_id_fst y.x
  obtain ⟨φ', hbc⟩ := exists_isBC (IsPullback.of_hasPullback q y.x) φ (DerivedArrowOver.cartesianArrow (pullback.fst q y.x) Bt)
    (DerivedArrowOver.cartesianArrow y.x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hpush := hb φ' φ _ _ hbc hB hφ
  have hv' := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst q y.x) Bt) hv
  refine DerivedArrowOver.isZero_of_isPush hpush (isZero_of_vanOn_univ fun z _ => hv' z ?_)
  show q (pullback.fst q y.x z.pt) ∈ S
  have h2 := congrArg (fun g => g z.pt) (pullback.condition (f := q) (g := y.x))
  simp only [Scheme.Hom.comp_apply] at h2
  rw [h2, geomPoint_apply_eq_pt]; exact hy
theorem exists_extensionByZero_push_offDiag_bounds {U : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j']
    [QuasiCompact j'] {p : Z ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {q : Z ⟶ Y} [IsProper q]
    (hq : UniversalPushforwardBaseChange Λ q) [Etale (j' ≫ q)] {B' : D Λ U} {B : D Λ X} (a b : ℤ) [B'.IsGE a] [B'.IsLE b] {ε : DerivedArrowOver j 0 B' B}
    (hε : ε.IsExt0) :
    ∃ (Bt : D Λ Z) (e : DerivedArrowOver j' 0 B' Bt) (π : DerivedArrowOver p 0 Bt B) (L : D Λ Y) (φ : DerivedArrowOver q 0 Bt L)
      (η : B' ⟶ (derivedEtalePullback Λ (j' ≫ q)).obj L), e.IsExt0 ∧ Bdd Bt ∧ π.IsPush ∧ e.comp π j 0 (by simpa using sq.w) = ε ∧
      φ.IsPush ∧ IsEtaleShriek η ∧ DerivedArrowOver.viaEta η (e.comp φ (j' ≫ q) 0) = DerivedArrowOver.id B' ∧ OffDiag j' η φ ∧ L.IsGE a ∧ L.IsLE b := by
  obtain ⟨Bt, e, he, hga, -⟩ := exists_isExt0 j' B'
  have : Bt.IsGE a := hga a inferInstance
  obtain ⟨π, hπ, hπe⟩ := exists_isPush_comp_eq_of_isExt0 hp sq a hε he
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push q Bt a
  have hB' : Bdd B' := ⟨a, inferInstance⟩
  obtain ⟨η, hη, hd, ho⟩ := isEtaleShriek_of_compactification hq hB' he hφ
  obtain ⟨L₀, η₀, hη₀, -, hle⟩ := exists_isEtaleShriek_of_etale (j' ≫ q) B'
  obtain ⟨α, hα⟩ := exists_isCartesianOfDegree_of_isEtaleShriek hη₀ hη
  have : L₀.IsLE b := hle b inferInstance
  have hLb : L.IsLE b := IsCartesianOfDegree.isLE hα b b (by simp)
  exact ⟨Bt, e, π, L, φ, η, he, ⟨a, inferInstance⟩, hπ, hπe, hφ, hη, (viaEta_id_iff η _).2 hd, ho, hL, hLb⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y Z : SmallScheme₂}
structure extensionByZeroPushData (j : U ⟶ X) (j' : U ⟶ Z) (p : Z ⟶ X) (q : Z ⟶ Y) (hjp : j' ≫ p = j) {B' : D Λ U} {B : D Λ X}
    (ε : DerivedArrowOver j 0 B' B) where
  Bt : D Λ Z
  e : DerivedArrowOver j' 0 B' Bt
  π : DerivedArrowOver p 0 Bt B
  L : D Λ Y
  φ : DerivedArrowOver q 0 Bt L
  η : B' ⟶ (derivedEtalePullback Λ (j' ≫ q)).obj L
  he : e.IsExt0
  hB : Bdd Bt
  hπ : π.IsPush
  hπe : e.comp π j 0 hjp = ε
  hφ : φ.IsPush
  hη : IsEtaleShriek η
  hd : DerivedArrowOver.viaEta η (e.comp φ (j' ≫ q) 0) = DerivedArrowOver.id B'
  ho : OffDiag j' η φ
theorem exists_extensionByZeroPushData_isGE_isLE [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j']
    [QuasiCompact j'] {p : Z ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {q : Z ⟶ Y} [IsProper q]
    (hq : UniversalPushforwardBaseChange Λ q) [Etale (j' ≫ q)] (hjp : j' ≫ p = j) {B' : D Λ U} {B : D Λ X} (a b : ℤ) [B'.IsGE a] [B'.IsLE b]
    {ε : DerivedArrowOver j 0 B' B} (hε : ε.IsExt0) : ∃ d : extensionByZeroPushData j j' p q hjp ε, d.L.IsGE a ∧ d.L.IsLE b := by
  obtain ⟨Bt, e, π, L, φ, η, he, hB, hπ, hπe, hφ, hη, hd, ho, h1, h2⟩ := exists_extensionByZero_push_offDiag_bounds hp sq hq a b hε
  exact ⟨⟨Bt, e, π, L, φ, η, he, hB, hπ, hπe, hφ, hη, hd, ho⟩, h1, h2⟩
theorem exists_arrow_between_pushforwards {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j'] {p : Z ⟶ X}
    (sq : IsPullback j' (𝟙 U) p j) {q : Z ⟶ Y} [IsProper q] [Etale (j' ≫ q)] (hjp : j' ≫ p = j)
    {B₁' B₂' : D Λ U} {B₁ B₂ : D Λ X} {ε₁ : DerivedArrowOver j 0 B₁' B₁} {ε₂ : DerivedArrowOver j 0 B₂' B₂} (hε₁ : ε₁.IsExt0) (hε₂ : ε₂.IsExt0)
    (d₁ : extensionByZeroPushData j j' p q hjp ε₁) (d₂ : extensionByZeroPushData j j' p q hjp ε₂) {m : ℤ} (v : DerivedArrowOver (𝟙 X) m B₁ B₂) :
    ∃ (r : DerivedArrowOver (𝟙 U) m B₁' B₂') (w : DerivedArrowOver (𝟙 Y) m d₁.L d₂.L), ε₁.comp v j m = r.comp ε₂ j m ∧
      (∀ (n k : ℤ) (hk : m + n = k) (c : EtaleHypercohomology B₂ n) (cd : EtaleHypercohomology d₂.L n), d₂.π.act c n = d₂.φ.act cd n →
        d₁.π.act (v.act c k) k = d₁.φ.act (w.act cd k) k) ∧
      (∀ (K : D Λ U) (n k : ℤ) (hk : n + m = k) (χ : DerivedArrowOver (j' ≫ q) n K d₁.L),
        DerivedArrowOver.viaEta d₂.η (χ.comp w (j' ≫ q) k) = (DerivedArrowOver.viaEta d₁.η χ).comp r (𝟙 U) k) := by
  subst hjp
  obtain ⟨r, hr⟩ := (hε₂.1.bij (𝟙 U) (j' ≫ p) (by simp) m m (by simp) B₁').2 (ε₁.comp v (j' ≫ p) m)
  have hr' : r.comp ε₂ (j' ≫ p) m = ε₁.comp v (j' ≫ p) m := hr
  obtain ⟨vt, hvt, -⟩ := d₂.he.bij IsPullback.of_id_snd d₁.e d₁.he.1 m r
  have key : ∀ (fg : U ⟶ Z) (h₁ : j' ≫ 𝟙 Z = fg) (h₂ : 𝟙 U ≫ j' = fg),
      d₁.e.comp vt fg m h₁ = r.comp d₂.e fg m h₂ := by
    intro fg h₁ h₂; subst h₁; exact hvt
  have hvp : d₁.π.comp v p m = vt.comp d₂.π p m := by
    obtain ⟨a, -, huniq⟩ := hε₂.bij sq d₁.e d₁.he.1 m r
    refine (huniq _ ?_).trans (huniq _ ?_).symm
    · show d₁.e.comp (d₁.π.comp v p m) (j' ≫ p) m = r.comp ε₂ (j' ≫ p) m
      rw [← DerivedArrowOver.comp_assoc (ef := j' ≫ p) (fg := p) (efg := j' ≫ p) (a := 0) (b := m) (c := m) d₁.e d₁.π v rfl
        (by simp) (by simp) (by simp) (by simp) (by simp), d₁.hπe, hr']
    · show d₁.e.comp (vt.comp d₂.π p m) (j' ≫ p) m = r.comp ε₂ (j' ≫ p) m
      rw [← DerivedArrowOver.comp_assoc (ef := j') (fg := p) (efg := j' ≫ p) (a := m) (b := m) (c := m) d₁.e vt d₂.π (by simp)
        (by simp) rfl (by simp) (by simp) (by simp), key j' (by simp) (by simp),
        DerivedArrowOver.comp_assoc (ef := j') (fg := j' ≫ p) (efg := j' ≫ p) (a := m) (b := 0) (c := m) r d₂.e d₂.π (by simp) rfl
        (by simp) (by simp) (by simp) (by simp), d₂.hπe]
  obtain ⟨w, hw⟩ := (d₁.hφ.bij (𝟙 Y) q (by simp) m m (by simp) d₂.L).2 (vt.comp d₂.φ q m)
  have hw' : d₁.φ.comp w q m = vt.comp d₂.φ q m := hw
  refine ⟨r, w, hr'.symm, ?_, ?_⟩
  · intro n k hk c cd hc
    rw [DerivedArrowOver.act_act (ef := p) (a := k) (b := k) (d := m) d₁.π v c (by simp) hk (by simp) (by simp), hvp,
      ← DerivedArrowOver.act_act (ef := p) (a := n) (b := k) (d := m) vt d₂.π c (by simp) (show 0 + n = n by simp) (by omega) (by simp), hc,
      DerivedArrowOver.act_act (ef := q) (a := n) (b := k) (d := m) vt d₂.φ cd (by simp) (show 0 + n = n by simp) (by omega) (by simp), ← hw',
      ← DerivedArrowOver.act_act (ef := q) (a := k) (b := k) (d := m) d₁.φ w cd (by simp) hk (by simp) (by simp)]
  · intro K n k hk χ
    subst hk
    exact eta_nat rfl d₁.hB d₁.he.1 d₁.hφ d₂.hd d₁.hd d₂.ho d₁.ho r vt w (key j' (by simp) (by simp)) hw' χ
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U W X Y Z : SmallScheme₂}
section
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
theorem derivedArrow_comp_comp_assoc (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (fg : X ⟶ Z) (b : ℤ) {ef efg} {a c : ℤ}
    {h₁ : e ≫ f = ef} {h₃ : ef ≫ g = efg} {k₁ : k + n = a} {k₃ : a + m = c}
    (h₂ : f ≫ g = fg := by first | assumption | (simp; done) | (simp [*]; done)) (k₂ : n + m = b := by omega) :
    (α.comp φ ef a h₁ k₁).comp ψ efg c h₃ k₃ =
      α.comp (φ.comp ψ fg b h₂ k₂) efg c (by rw [← h₂, ← h₃, ← h₁]; simp) (by omega) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ k₁ k₂ k₃
theorem derivedArrow_comp_comp_assoc_symm (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (ef : W ⟶ Y) (a : ℤ) {fg efg} {b c : ℤ}
    {h₂ : f ≫ g = fg} {h₃ : e ≫ fg = efg} {k₂ : n + m = b} {k₃ : k + b = c}
    (h₁ : e ≫ f = ef := by first | assumption | (simp; done) | (simp [*]; done)) (k₁ : k + n = a := by omega) :
    α.comp (φ.comp ψ fg b h₂ k₂) efg c h₃ k₃ =
      (α.comp φ ef a h₁ k₁).comp ψ efg c (by rw [← h₃, ← h₂, ← h₁]; simp) (by omega) :=
  (DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ (by rw [← h₃, ← h₂, ← h₁]; simp) k₁ k₂ (by omega)).symm
theorem derivedArrow_act_act_eq_comp_act (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (ef : W ⟶ Y) (d : ℤ) {a b : ℤ}
    {k₁ : m + n = a} {k₂ : k + a = b}
    (h : e ≫ f = ef := by first | assumption | (simp; done) | (simp [*]; done)) (k₃ : k + m = d := by omega) :
    α.act (φ.act c a k₁) b k₂ = (α.comp φ ef d h k₃).act c b (by omega) := DerivedArrowOver.act_act α φ c h k₁ k₂ k₃
theorem derivedArrow_comp_act_eq_act_act (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (a : ℤ) {ef : W ⟶ Y} {d b : ℤ}
    {h : e ≫ f = ef} {k₃ : k + m = d} {k₄ : d + n = b} (k₁ : m + n = a := by omega) :
    (α.comp φ ef d h k₃).act c b k₄ = α.act (φ.act c a k₁) b (by omega) :=
  (DerivedArrowOver.act_act α φ c h k₁ (by omega) k₃).symm
theorem exists_comp_eq_of_isCartesianOfDegree {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) (e : W ⟶ X) {ef : W ⟶ Y} (h : e ≫ f = ef) (x : DerivedArrowOver ef m J L) :
    ∃ α : DerivedArrowOver e m J K, α.comp φ ef m h = x := (hφ.bij e ef h m m (by simp) J).2 x
theorem comp_cancel_of_isCartesianOfDegree {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) (ef : W ⟶ Y) (h : e ≫ f = ef) {α β : DerivedArrowOver e m J K}
    (w : α.comp φ ef m h = β.comp φ ef m h) : α = β := (hφ.bij e ef h m m (by simp) J).1 w
end
theorem comp_eq_comp_viaEta_comp {T S : SmallScheme₂} {h : U ⟶ T} {B K' : D Λ U} {L : D Λ T} {η : B ⟶ (derivedEtalePullback Λ h).obj L} {E : DerivedArrowOver h 0 B L}
    (hd : DerivedArrowOver.viaEta η E = DerivedArrowOver.id B) {y : S ⟶ U} (hE : ((DerivedArrowOver.cartesianArrow y B).comp E (y ≫ h) 0).IsCartesianOfDegree) (ψ : DerivedArrowOver h 0 K' L)
    {K : D Λ S} (τ : DerivedArrowOver y 0 K K') : τ.comp ψ (y ≫ h) 0 = (τ.comp (DerivedArrowOver.viaEta η ψ) y 0).comp E (y ≫ h) 0 := by
  obtain ⟨E₀, rfl⟩ := exists_comp_eq_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree h L) (𝟙 U) (Category.id_comp _) E
  obtain ⟨a, rfl⟩ := exists_comp_eq_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree h L) (𝟙 U) (Category.id_comp _) ψ
  obtain ⟨z, hz⟩ := exists_comp_eq_of_isCartesianOfDegree hE (𝟙 S) (Category.id_comp _) (τ.comp (a.comp (DerivedArrowOver.cartesianArrow h L) h 0) (y ≫ h) 0)
  rw [viaEta_comp] at hd
  have e1 : τ.comp a y 0 = (z.comp (DerivedArrowOver.cartesianArrow y B) y 0).comp E₀ y 0 := by
    apply comp_cancel_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree h L) (y ≫ h) rfl
    rw [derivedArrow_comp_comp_assoc τ a _ h 0, ← hz, derivedArrow_comp_comp_assoc _ E₀ _ h 0, derivedArrow_comp_comp_assoc z _ _ (y ≫ h) 0]
  rw [viaEta_comp, derivedArrow_comp_comp_assoc_symm τ a (DerivedArrowOver.viaEta η (DerivedArrowOver.cartesianArrow h L)) y 0, e1, derivedArrow_comp_comp_assoc _ E₀ _ (𝟙 U) 0, hd, DerivedArrowOver.comp_id, ← hz, derivedArrow_comp_comp_assoc z _ _ (y ≫ h) 0]
theorem nonempty_extensionByZeroPushData [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j']
    [QuasiCompact j'] {p : Z ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {q : Z ⟶ Y} [IsProper q]
    (hq : UniversalPushforwardBaseChange Λ q) [Etale (j' ≫ q)] (hjp : j' ≫ p = j) {B' : D Λ U} {B : D Λ X} (hB : Bdd B')
    {ε : DerivedArrowOver j 0 B' B} (hε : ε.IsExt0) : Nonempty (extensionByZeroPushData j j' p q hjp ε) := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨Bt, e, he, hga, -⟩ := exists_isExt0 j' B'
  have : Bt.IsGE a := hga a inferInstance
  obtain ⟨π, hπ, hπe⟩ := exists_isPush_comp_eq_of_isExt0 hp sq a hε he
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push q Bt a
  obtain ⟨η, hη, hd, ho⟩ := isEtaleShriek_of_compactification hq ⟨a, ha⟩ he hφ
  exact ⟨⟨Bt, e, π, L, φ, η, he, ⟨a, inferInstance⟩, hπ, hπe, hφ, hη, (viaEta_id_iff η _).2 hd, ho⟩⟩
theorem vanOn_extensionByZero_compl_range {j : U ⟶ X} [IsOpenImmersion j] {B' : D Λ U} {B : D Λ X} {e : DerivedArrowOver j 0 B' B} (he : e.IsExt0)
    {S : SmallScheme₂} (y : S ⟶ U) (hv : VanOn B' (Set.range y)ᶜ) : VanOn B (Set.range (y ≫ j))ᶜ := by
  intro x hx
  by_cases h : x.pt ∈ Set.range j
  · have hr : Set.range x.x ⊆ Set.range j := by rw [range_geomPoint_eq_singleton]; simpa using h
    let z : GPt U := ⟨x.Ω, IsOpenImmersion.lift j x.x hr⟩
    have hz : z.x ≫ j = x.x := IsOpenImmersion.lift_fac _ _ _
    have h0 : IsZero ((derivedEtalePullback Λ z.x).obj B') := by
      refine hv z ?_
      rintro ⟨s, hs⟩
      refine hx ⟨s, ?_⟩
      rw [Scheme.Hom.comp_apply, hs]
      show (z.x ≫ j) _ = x.x _
      rw [hz]
    have hc : ((DerivedArrowOver.cartesianArrow z.x B').comp e x.x 0 hz).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he.1 _ _
    exact ((shiftFunctor _ (0 : ℤ)).map_isZero h0).of_iso (@asIso _ _ _ _ _ hc)
  · exact he.2 x h
end EtaleCohomologyTheory
end
end
