import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
set_option autoImplicit false

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.InducedTowerSupport.BoundedKoszulCones
open CategoryTheory Limits ArtinAllFields.EF.Sh CochainComplex

section
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]

theorem cone_isZero {F : CochainComplex 𝒞 ℤ} (f : F ⟶ F) (a : ℤ) (h1 : IsZero (F.X (a + 1))) (h0 : IsZero (F.X a)) :
    IsZero ((mappingCone f).X a) := by
  rw [IsZero.iff_id_eq_zero, ← mappingCone.id_X f a (a + 1) rfl]
  have e1 : (mappingCone.fst f).1.v a (a + 1) rfl = 0 := h1.eq_of_tgt _ _
  have e2 : ∀ h, (mappingCone.snd f).v a a h = 0 := fun _ => h0.eq_of_tgt _ _
  rw [e1, e2]; simp

theorem within_cone {b : ℕ} {F : CochainComplex 𝒞 ℤ} (h : Within b F) (f : F ⟶ F) : Within (b + 1) (mappingCone f) :=
  fun a l => cone_isZero f a (h _ (by omega)) (h _ (by omega))

theorem within_cones {ι : Type} {b : ℕ} : ∀ (l : List ι) (A : Kos ι 𝒞), Within b A.C →
    Within (b + l.length) ((Kos.cones l).obj A).C
  | [], _, h => h
  | k :: l, A, h => by
    show Within (b + (l.length + 1)) (mappingCone (((Kos.cones l).obj A).U k))
    rw [← add_assoc]
    exact within_cone (within_cones l A h) _

variable {R : Type} [CommRing R] [Linear R 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] (c : R) (B : ℤ)

def Good (Z : 𝒞) : Prop := ∀ n < B, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id R) (Φ.map (c • 𝟙 Z)) n 0

theorem good_cone {F : CochainComplex 𝒞 ℤ} (f : F ⟶ F) (h : ∀ a, Good Φ c B (F.X a)) (a : ℤ) :
    Good Φ c B ((mappingCone f).X a) := by
  intro n hn
  have e : c • 𝟙 ((mappingCone f).X a) = (mappingCone.fst f).1.v a (a + 1) rfl ≫ (c • 𝟙 (F.X (a + 1))) ≫
      (mappingCone.inl f).v (a + 1) a (by omega) + (mappingCone.snd f).v a a (add_zero a) ≫ (c • 𝟙 (F.X a)) ≫
      (mappingCone.inr f).f a := by
    rw [← mappingCone.id_X f a (a + 1) rfl]
    simp only [smul_add, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  rw [e, Φ.map_add, Φ.map_comp, Φ.map_comp, Φ.map_comp, Φ.map_comp]
  exact (((h (a + 1) n hn).postcomp _).precomp _).add (((h a n hn).postcomp _).precomp _)

theorem good_cones {ι : Type} : ∀ (l : List ι) (A : Kos ι 𝒞), (∀ a, Good Φ c B (A.C.X a)) →
    ∀ a, Good Φ c B (((Kos.cones l).obj A).C.X a)
  | [], _, h => h
  | k :: l, A, h => good_cone Φ c B (((Kos.cones l).obj A).U k) (good_cones l A h)

end

section
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
open _root_.ArtinAllFields.Cx

abbrev StageChains (S : F.Lev) (A0 : Set (Pos D.K)) (i : StageIndex₂) : Rep.{0} (R i.1) (GA D.K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1) :=
  chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) A0

theorem main {y : Datum N (StageRingProduct R) S} {u : ℕ} {V : Tower N D.K R} (h : D.IsFin y u V) (ok : y.Ok) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x)
    {𝒜 : ℕ → Set (Pos D.K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    (∃ b : ℤ, ∀ i > b, Subsingleton (((D.cx S x 𝒜).obj ((D.sharp y).obj V)).X i)) ∧
      ∃ b k : ℕ, ∀ i < -(b : ℤ), ArtinAllFields.OperatorCalculus.RankAt (RingHom.id A) ((p : A) ^ k • 𝟙 ((D.cx S x 𝒜).obj ((D.sharp y).obj V))) i 0 := by
  obtain ⟨A0, hA0, rfl⟩ : ∃ A0 : Set (Pos D.K), (A0 = ∅ ∨ A0 = Set.univ) ∧ 𝒜 = fun _ => A0 := by
    rcases h𝒜 with rfl | rfl
    exacts [⟨∅, .inl rfl, rfl⟩, ⟨Set.univ, .inr rfl, rfl⟩]
  have tw := h.isTower ok
  obtain ⟨b₀, hb₀⟩ := tw.within
  let l := (Finset.univ : Finset (Tame S × Fin N)).toList
  obtain ⟨B', hW⟩ : ∃ B' : ℕ, ∀ i : StageIndex₂, Within B' ((D.sharp y).obj V i) := ⟨_, fun i =>
    within_cones l ((Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (V i))
      (fun a k => (MonoidalCategory.tensorRight (D.chartMod y i)).map_isZero (hb₀ i a k))⟩
  let Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1) := fun i => (tot (StageChains D S A0 i)).obj ((D.sharp y).obj V i)
  have eY : (D.cx S x fun _ => A0).obj ((D.sharp y).obj V) = (patchingFunctor x).obj Y := rfl
  refine ⟨⟨(B' : ℤ), fun n hn => ?_⟩, ?_⟩
  · rw [eY]
    refine Tot.subsingleton_patF_obj_X_of_isZero x Y n fun i => isZero_tot fun a c e => ?_
    by_cases hc : 0 < c
    · exact Tot.isZero_cx_X_of_pos _ hc
    · exact Tot.isZero_obj (hW i a (by omega))
  · obtain ⟨bh, hbh⟩ := high_null D.X hA0 N S.primes.card
    refine ⟨bh + B', bh * (2 * B' + 1), fun n hn => ?_⟩
    have stage : ∀ i : StageIndex₂, IsChart p (fun v : Tame S => D.gen (↑↑v) i.2) (y.at_ i).poly (nilradical (R i.1)) →
        ArtinAllFields.OperatorCalculus.RankAt (RingHom.id (R i.1)) ((p : R i.1) ^ (bh * (2 * B' + 1)) • 𝟙 (Y i)) n 0 := by
      intro i hc
      have := ok.ring i.1
      have lev := D.isLev S i.2
      have card : (D.lev S i.2).ncard ≤ S.primes.card :=
        (Set.ncard_image_le (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le
      have base : ∀ a, Good (StageChains D S A0 i) ((p : R i.1) ^ bh) (-(bh : ℤ)) (MonoidalCategory.tensorObj ((V i).X a) (D.chartMod y i)) := by
        intro a m hm
        have hmod : IsMod (D.lev S i.2) (MonoidalCategory.tensorObj ((V i).X a) (D.chartMod y i)) :=
          IsMod.tensor (tw.mod i a) (IsChart.isMod hc F.odd) (Set.union_subset lev.wild (by
            rintro _ ⟨v, rfl⟩; exact ⟨v.1.1, v.1.2, rfl⟩))
        rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
        exact hbh (R i.1) (D.lev S i.2) lev card _ hmod m hm
      have good := good_cones (StageChains D S A0 i) ((p : R i.1) ^ bh) (-(bh : ℤ)) l
        ((Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (V i)) base
      let w₀ : CategoryTheory.End ((D.sharp y).obj V i) := (p : R i.1) ^ bh • 𝟙 _
      have w := rankAt_tot (StageChains D S A0 i) (x := RingHom.id (R i.1)) (n := n) (r := 0) (hW i) w₀ fun a ha => by
          rw [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
          exact good a (n - a) (by omega)
      have pw : ∀ m : ℕ, w₀ ^ m = ((p : R i.1) ^ bh) ^ m • 𝟙 ((D.sharp y).obj V i) := by
        intro m
        induction m with
        | zero => simp [CategoryTheory.End.one_def]
        | succ m ih => simp [pow_succ, CategoryTheory.End.mul_def, ih, w₀, smul_smul, mul_comm]
      rw [pw, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id, Nat.mul_zero, ← pow_mul] at w
      exact w
    have hG := D.isChart (S := S) ok
    let v : StageRingProduct R := fun i => if IsChart p (fun v : Tame S => D.gen (↑↑v) i.2) (y.at_ i).poly (nilradical (R i.1)) then 1 else 0
    have xv : x v = 1 := by
      have := ae (v - 1) (hG.mono fun i hi => by simp [v, hi])
      rwa [map_sub, map_one, sub_eq_zero] at this
    have pi := ArtinAllFields.OperatorCalculus.rankAt_piMap (x := (RingHom.id A).comp x)
      (f := fun i => (p : R i.1) ^ (bh * (2 * B' + 1)) • 𝟙 (Y i)) (u := v)
      (by rw [RingHom.comp_apply, xv]; exact isUnit_one) Submodule.fg_bot bot_le (n := n) (r := 0) fun i ne =>
        (stage i (by by_contra hc; exact ne (by simp [v, hc]))).of_ker (by simp) fun _ hu => hu.map (Ideal.Quotient.mk _)
    have e := patF_map_smul x ((p : StageRingProduct R) ^ (bh * (2 * B' + 1))) (𝟙 Y)
    rw [CategoryTheory.Functor.map_id, map_pow, map_natCast] at e
    rw [eY, ← e]
    exact (ArtinAllFields.OperatorCalculus.tens x).rankAt pi

end

end ArtinAllFieldsProofs.InducedTowerSupport.BoundedKoszulCones
