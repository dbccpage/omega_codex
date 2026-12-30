import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.StalkwiseZeroNilpotence
variable {Λ : Type} [CommRing Λ]

theorem comp_inj {X : SmallScheme₂} {K L : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K L) (n : ℤ)
    (H : ∀ c : EtaleHypercohomology L n, φ.comp c (𝟙 X) n = 0 → c = 0) :
    Function.Injective fun c : EtaleHypercohomology L n => φ.comp c (𝟙 X) n := by
  let F : EtaleHypercohomology L n →+ EtaleHypercohomology K n :=
    AddMonoidHom.mk' (fun c => φ.comp c (𝟙 X) n) fun a b => DerivedArrowOver.comp_add _ _ _ _ _
  exact (injective_iff_map_eq_zero F).2 H

section pt
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] {A B E E₁ E₃ : D Λ (Sp Ω)}

theorem pt_acyc (T : Tri A B E) (T' : Tri E₁ E E₃) (d : ℤ) [hA : A.IsLE d] [hB : B.IsGE d]
    [h1 : E₁.IsLE (d - 1)] [h3 : E₃.IsGE d] (hz : ∀ c : EtaleHypercohomology A d, T.a.comp c (𝟙 _) d = 0) :
    (T'.b.comp T.b (𝟙 _) 0).Acyc := by
  intro n k h
  obtain rfl : k = n := by omega
  have e : (fun c : EtaleHypercohomology B k => (T'.b.comp T.b (𝟙 _) 0).act c k) =
      (fun c : EtaleHypercohomology E k => T'.b.comp c (𝟙 _) k) ∘ fun c : EtaleHypercohomology B k => T.b.comp c (𝟙 _) k := by
    funext c
    rw [DerivedArrowOver.act_id_map _ _ h]
    exact DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  rw [e]
  have sA : ∀ m, d < m → Subsingleton (EtaleHypercohomology A m) := (isLE_iff_hypercohomology A d).1 hA
  have s1 : ∀ m, d - 1 < m → Subsingleton (EtaleHypercohomology E₁ m) := (isLE_iff_hypercohomology E₁ _).1 h1
  by_cases hn : k < d
  · have s2 : Subsingleton (EtaleHypercohomology B k) := (isGE_iff_hypercohomology B d).1 hB k hn
    have s3 : Subsingleton (EtaleHypercohomology E₃ k) := (isGE_iff_hypercohomology E₃ d).1 h3 k hn
    rw [← e]
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  have hn' : d ≤ k := not_lt.1 hn
  refine Function.Bijective.comp ⟨comp_inj _ _ fun c hc => ?_, fun y => ?_⟩
    ⟨comp_inj _ _ fun c hc => ?_, fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := T'.ex₂ k _ c hc
    have := s1 k (by omega)
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
  · have := s1 (1 + k) (by omega)
    obtain ⟨x, hx⟩ := T'.ex₃ k (1 + k) rfl _ y (Subsingleton.elim _ _)
    exact ⟨x, hx⟩
  · obtain ⟨y, rfl⟩ := T.ex₂ k _ c hc
    rcases hn'.eq_or_lt with rfl | hlt
    · exact hz y
    · have := sA k hlt
      rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
  · have := sA (1 + k) (by omega)
    obtain ⟨x, hx⟩ := T.ex₃ k (1 + k) rfl _ y (Subsingleton.elim _ _)
    exact ⟨x, hx⟩
end pt

theorem zero_of_pts {Z : SmallScheme₂} {X Y : D Λ Z} (w : DerivedArrowOver (𝟙 Z) 0 Y X) (d : ℤ) [X.IsLE d] [Y.IsGE d]
    (H : ∀ (y : GPt Z) (wy : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ y.x).obj Y) ((derivedEtalePullback Λ y.x).obj X)),
      wy.comp (DerivedArrowOver.cartesianArrow y.x X) y.x 0 = (DerivedArrowOver.cartesianArrow y.x Y).comp w y.x 0 →
      ∀ c : EtaleHypercohomology ((derivedEtalePullback Λ y.x).obj X) d, wy.comp c (𝟙 _) d = 0) : w = 0 := by
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone w
  obtain ⟨C₁, C₃, T', h1, h3, -, -⟩ := exists_trunc C (d - 1)
  have h3' : C₃.IsGE d := by simpa using h3
  have hφ : (T'.b.comp T.b (𝟙 Z) 0).IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
    obtain ⟨Tx, ax⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x X) (DerivedArrowOver.cartesianArrow x.x Y) (DerivedArrowOver.cartesianArrow x.x C)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨Ty, ay⟩ := Tri.exists_pull (T' := T') x.x (DerivedArrowOver.cartesianArrow x.x C₁) (DerivedArrowOver.cartesianArrow x.x C) (DerivedArrowOver.cartesianArrow x.x C₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hc : (Ty.b.comp Tx.b (𝟙 _) 0).IsCartesianOfDegree :=
      (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).2 (pt_acyc Tx Ty d (H x Tx.a ax.a))
    have e : (DerivedArrowOver.cartesianArrow x.x C₃).comp (T'.b.comp T.b (𝟙 Z) 0) (x.x ≫ 𝟙 Z) 0 =
        (Ty.b.comp Tx.b (𝟙 _) 0).comp (DerivedArrowOver.cartesianArrow x.x Y) (x.x ≫ 𝟙 Z) 0 := by
      calc _ = ((DerivedArrowOver.cartesianArrow x.x C₃).comp T'.b x.x 0).comp T.b (x.x ≫ 𝟙 Z) 0 :=
            (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = (Ty.b.comp (DerivedArrowOver.cartesianArrow x.x C) x.x 0).comp T.b (x.x ≫ 𝟙 Z) 0 := by rw [ay.b]
        _ = Ty.b.comp ((DerivedArrowOver.cartesianArrow x.x C).comp T.b x.x 0) (x.x ≫ 𝟙 Z) 0 :=
            DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = Ty.b.comp (Tx.b.comp (DerivedArrowOver.cartesianArrow x.x Y) x.x 0) (x.x ≫ 𝟙 Z) 0 := by rw [ax.b]
        _ = _ := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    rw [e]
    exact hc.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  obtain ⟨r, hr⟩ := (hφ.bij (𝟙 Z) (𝟙 Z) (by simp) 0 0 (by simp) Y).2 (DerivedArrowOver.id Y)
  calc T.a = (DerivedArrowOver.id Y).comp T.a (𝟙 Z) 0 := (DerivedArrowOver.id_comp _).symm
    _ = (r.comp (T'.b.comp T.b (𝟙 Z) 0) (𝟙 Z) 0).comp T.a (𝟙 Z) 0 := by rw [← hr]
    _ = r.comp ((T'.b.comp T.b (𝟙 Z) 0).comp T.a (𝟙 Z) 0) (𝟙 Z) 0 :=
        DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = r.comp (T'.b.comp (T.b.comp T.a (𝟙 Z) 0) (𝟙 Z) 0) (𝟙 Z) 0 := 
        congrArg (fun q => r.comp q (𝟙 Z) 0) (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _)
    _ = 0 := by rw [T.b_a, DerivedArrowOver.comp_zero, DerivedArrowOver.comp_zero]

theorem step {Z S : SmallScheme₂} {t : Z ⟶ S} {K K₁ K₃ : D Λ Z} {M P : D Λ S} (α : DerivedArrowOver t 0 K M) (hα : IsZeroOnStalkCohomology α)
    (x : DerivedArrowOver (𝟙 S) 0 M P) (Tr : Tri K₁ K K₃) (d : ℤ) [P.IsLE d] [K₃.IsGE d] :
    Tr.b.comp (α.comp x t 0) t 0 = 0 := by
  obtain ⟨w, hw⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree t P).bij (𝟙 Z) t (by simp) 0 0 (by simp) K₃).2
    (Tr.b.comp (α.comp x t 0) t 0)
  dsimp only at hw
  have hw0 : w = 0 := by
    refine zero_of_pts w d fun y wy hy c => ?_
    obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ t) M).bij (𝟙 _) (y.x ≫ t) (by simp) 0 0 (by simp)
      ((derivedEtalePullback Λ y.x).obj K)).2 ((DerivedArrowOver.cartesianArrow y.x K).comp α (y.x ≫ t) 0)
    obtain ⟨b, hb⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree y.x K).bij (𝟙 _) y.x (by simp) 0 0 (by simp)
      ((derivedEtalePullback Λ y.x).obj K₃)).2 ((DerivedArrowOver.cartesianArrow y.x K₃).comp Tr.b y.x 0)
    have hC : ((DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ t).obj P)).comp (DerivedArrowOver.cartesianArrow t P) (y.x ≫ t) 0).IsCartesianOfDegree :=
      (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
    obtain ⟨g, hg⟩ := (hC.bij (𝟙 _) (y.x ≫ t) (by simp) 0 0 (by simp)
      ((derivedEtalePullback Λ (y.x ≫ t)).obj M)).2 ((DerivedArrowOver.cartesianArrow (y.x ≫ t) M).comp x (y.x ≫ t) 0)
    dsimp only at hβ hb hg
    have e : wy = (b.comp β (𝟙 _) 0).comp g (𝟙 _) 0 := by
      refine (hC.bij (𝟙 _) (y.x ≫ t) (by simp) 0 0 (by simp) _).1 ?_
      dsimp only
      calc wy.comp ((DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ t).obj P)).comp (DerivedArrowOver.cartesianArrow t P) (y.x ≫ t) 0) (y.x ≫ t) 0
          = (wy.comp (DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ t).obj P)) y.x 0).comp (DerivedArrowOver.cartesianArrow t P) (y.x ≫ t) 0 :=
            (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = ((DerivedArrowOver.cartesianArrow y.x K₃).comp w y.x 0).comp (DerivedArrowOver.cartesianArrow t P) (y.x ≫ t) 0 := by rw [hy]
        _ = (DerivedArrowOver.cartesianArrow y.x K₃).comp (w.comp (DerivedArrowOver.cartesianArrow t P) t 0) (y.x ≫ t) 0 :=
            DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = (DerivedArrowOver.cartesianArrow y.x K₃).comp (Tr.b.comp (α.comp x t 0) t 0) (y.x ≫ t) 0 := by rw [hw]
        _ = ((DerivedArrowOver.cartesianArrow y.x K₃).comp Tr.b y.x 0).comp (α.comp x t 0) (y.x ≫ t) 0 :=
            (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = (b.comp (DerivedArrowOver.cartesianArrow y.x K) y.x 0).comp (α.comp x t 0) (y.x ≫ t) 0 := by rw [hb]
        _ = b.comp ((DerivedArrowOver.cartesianArrow y.x K).comp (α.comp x t 0) (y.x ≫ t) 0) (y.x ≫ t) 0 :=
            DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = b.comp (((DerivedArrowOver.cartesianArrow y.x K).comp α (y.x ≫ t) 0).comp x (y.x ≫ t) 0) (y.x ≫ t) 0 :=
            congrArg (fun q => b.comp q (y.x ≫ t) 0) (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = b.comp ((β.comp (DerivedArrowOver.cartesianArrow (y.x ≫ t) M) (y.x ≫ t) 0).comp x (y.x ≫ t) 0) (y.x ≫ t) 0 := by
            rw [hβ]
        _ = b.comp (β.comp ((DerivedArrowOver.cartesianArrow (y.x ≫ t) M).comp x (y.x ≫ t) 0) (y.x ≫ t) 0) (y.x ≫ t) 0 :=
            congrArg (fun q => b.comp q (y.x ≫ t) 0) (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _)
        _ = (b.comp β (𝟙 _) 0).comp ((DerivedArrowOver.cartesianArrow (y.x ≫ t) M).comp x (y.x ≫ t) 0) (y.x ≫ t) 0 :=
            (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = (b.comp β (𝟙 _) 0).comp (g.comp ((DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ t).obj P)).comp (DerivedArrowOver.cartesianArrow t P)
              (y.x ≫ t) 0) (y.x ≫ t) 0) (y.x ≫ t) 0 := by rw [hg]
        _ = _ := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    have hz : β.comp (g.comp c (𝟙 _) d) (𝟙 _) d = 0 := by
      rw [← DerivedArrowOver.act_id_map _ _ (by simp)]
      exact hα y β hβ d _
    calc wy.comp c (𝟙 _) d = ((b.comp β (𝟙 _) 0).comp g (𝟙 _) 0).comp c (𝟙 _) d := by rw [← e]
      _ = (b.comp β (𝟙 _) 0).comp (g.comp c (𝟙 _) d) (𝟙 _) d := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = b.comp (β.comp (g.comp c (𝟙 _) d) (𝟙 _) d) (𝟙 _) d := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = 0 := by rw [hz, DerivedArrowOver.comp_zero]
  rw [← hw, hw0, DerivedArrowOver.zero_comp]

theorem factor (c : ℕ) (S : ℕ → SmallScheme₂) (t : ∀ i, S (i + 1) ⟶ S i) (K : ∀ i, D Λ (S i))
    (α : ∀ i, DerivedArrowOver (t i) 0 (K (i + 1)) (K i)) (u : ∀ i, S i ⟶ S 0) (β : ∀ i, DerivedArrowOver (u i) 0 (K i) (K 0))
    (hu : ∀ i, t i ≫ u i = u (i + 1)) (hc : (K 0).IsLE c)
    (h : ∀ i, IsZeroOnStalkCohomology (α i) ∧ β (i + 1) = (α i).comp (β i) (u (i + 1)) 0 (hu i)) (j : ℕ) :
    ∃ (P : D Λ (S j)) (x : DerivedArrowOver (𝟙 _) 0 (K j) P) (y : DerivedArrowOver (u j) 0 P (K 0)),
      P.IsLE ((c : ℤ) - j) ∧ x.comp y (u j) 0 = β j := by
  induction j with
  | zero =>
    obtain ⟨x, hx⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (u 0) (K 0)).bij (𝟙 _) (u 0) (by simp) 0 0 (by simp) (K 0)).2 (β 0)
    exact ⟨_, x, DerivedArrowOver.cartesianArrow _ _, by simpa using inferInstanceAs (((derivedEtalePullback Λ (u 0)).obj (K 0)).IsLE c), hx⟩
  | succ j ih =>
    obtain ⟨P, x, y, hP, e⟩ := ih
    obtain ⟨K₁, K₃, Tr, h1, h3, -, -⟩ := exists_trunc (K (j + 1)) ((c : ℤ) - j - 1)
    have h3' : K₃.IsGE ((c : ℤ) - j) := by simpa using h3
    obtain ⟨y₁, hy⟩ := Tr.ex₂ 0 P ((α j).comp x (t j) 0) (step (α j) (h j).1 x Tr ((c : ℤ) - j))
    refine ⟨K₁, Tr.a, y₁.comp y (u (j + 1)) 0 (hu j), ?_, ?_⟩
    · convert h1 using 1
      push_cast
      ring
    · rw [(h j).2, ← e]
      calc Tr.a.comp (y₁.comp y (u (j + 1)) 0 (hu j)) (u (j + 1)) 0
          = (Tr.a.comp y₁ (t j) 0).comp y (u (j + 1)) 0 (hu j) :=
            (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = ((α j).comp x (t j) 0).comp y (u (j + 1)) 0 (hu j) := by rw [hy]
        _ = _ := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _

end EtaleDuality.StalkwiseZeroNilpotence
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality

theorem stInt : StInt where
  map := fun ψ I I' M a => IntegralClosureOfIdeal.map_int ψ I I' M a
  anti := IntegralClosureOfIdeal.anti
  span := IntegralClosureOfIdeal.span
  rad := IntegralDependenceIteration.rad_int
  iter := IntegralDependenceIteration.iter
  div := IntegralDependenceIteration.div_int

theorem stNil (Λ : Type) [Field Λ] : StNil Λ := by
  intro c S t K α u β hu hc h
  obtain ⟨P, x, y, hP, e⟩ := StalkwiseZeroNilpotence.factor c S t K α u β hu hc
    (fun i => ⟨(h i).2.1, (h i).2.2⟩) (c + 1)
  have hP' : P.IsLE (-1) := by
    convert hP using 1
    push_cast
    ring
  have hK := (h (c + 1)).1
  rw [← e, DerivedArrowOver.eq_zero_of_le x 0 (-1) (by simp), DerivedArrowOver.zero_comp]

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.StrictLocalClassVanishing
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit EtaleDuality.ActionVanishingLimit
variable {Λ : Type} [CommRing Λ] {B : SmallScheme₂} {P N : Set B}

theorem qc_k [IsQuasiCompactSeparated B] {V : SmallScheme₂} [IsQuasiCompactSeparated V] (k : V ⟶ B) : QuasiCompact k := by
  have : QuasiCompact (k ≫ terminal.from B) := by
    rw [terminal.comp_from]; exact (compactSpace_iff_quasiCompact V).1 inferInstance
  exact QuasiCompact.of_comp k (terminal.from B)

theorem qs_pullback_of_isOpenImmersion {W V : SmallScheme₂} [IsAffine W] [IsQuasiCompactSeparated V] [IsQuasiCompactSeparated B] (a : W ⟶ B) (k : V ⟶ B) [IsOpenImmersion k] : IsQuasiCompactSeparated (pullback a k) := by
  have := qc_k k
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (pullback.fst a k), sepOf4d (pullback.fst a k)⟩

theorem isZero_pullback_of_isCartesianOfDegree {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) (h : φ.IsCartesianOfDegree) (hK : IsZero K) :
    IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso φ.hom := h
  exact (asIso φ.hom).isZero_iff.2 ((shiftFunctor _ (0 : ℤ)).map_isZero hK)

theorem zero_M {C : SmallScheme₂} {PC NC : Set C} (y : MixedExtension Λ C PC NC) (hy : IsZero y.A) (z : GPt C) (hz : z.pt ∈ PC ∩ NC) :
    IsZero ((derivedEtalePullback Λ z.x).obj y.M) := by
  exact isZero_pullback_of_isCartesianOfDegree _ (y.hρ.2 z hz) ((derivedEtalePullback Λ z.x).map_isZero hy)

variable {I : Type} [SmallCategory I] [IsCofiltered I]

theorem core1 [IsQuasiCompactSeparated B] (x : MixedExtension Λ B P N) [IsQuasiCompactSeparated x.V] (hN : IsClosed N) (F : I ⥤ Over B) (c : Cone F) (hc : IsLimit c)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N)) (hy : IsZero y.A) {n : ℤ} (τ : EtaleHypercohomology x.M n) (w : c.pt.left)
    (hw : c.pt.hom w ∈ P ∩ N) :
    ∃ (l : I) (W : SmallScheme₂) (v : W ⟶ (F.obj l).left) (_ : Etale v) (_ : IsAffine W), (c.π.app l).left w ∈ Set.range v ∧
      ∀ ⦃S : SmallScheme₂⦄ (f : S ⟶ W) (g : S ⟶ B), f ≫ v ≫ (F.obj l).hom = g → ∀ ⦃P' N' : Set S⦄ (x'' : MixedExtension Λ S P' N') (α),
        x''.IsCanonicalArrow₂ x g α → α.act (x.ρ.act τ n) n = 0 := by
  obtain ⟨αy, ⟨g₀, wy, ay, by', h1, h2, -⟩, -⟩ := existsUnique_mixedExtension_arrow y x c.pt.hom hN rfl rfl
  have ca : ay.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.u g₀) (base_sets y x c.pt.hom rfl wy ▸ y.hι) x.hι (DerivedArrowOver.cst_isCartesianOfDegree _) h1
  let G := F ⋙ Over.forget B
  let c' := (Over.forget B).mapCone c
  have hc' : IsLimit c' := isLimit_forget F c hc
  have : ∀ i, IsQuasiCompactSeparated (G.obj i) := fun i => inferInstanceAs (IsQuasiCompactSeparated (F.obj i).left)
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (G.map a) := fun a => inferInstanceAs (IsAffineHom (F.map a).left)
  have hqc : IsQuasiCompactSeparated c'.pt := isQuasiCompactSeparated_limit_pt G c' hc'
  have hqc' : IsQuasiCompactSeparated c.pt.left := hqc
  obtain ⟨W₀, ω, h3, -, ⟨x₀, hx₀⟩, hω⟩ := exists_etale_nhds_act_eq_zero_of_stalk_zero y.M ⟨0, (mixedExtension_degree_bounds y).2.2.1⟩ n (by'.act τ n) w
    (fun z hz => zero_M y hy z (hz ▸ hw))
  let ω' : W₀ ⟶ c'.pt := ω
  have : Etale ω' := h3
  obtain ⟨l, W', w', h5, _, b, -, hbw, ⟨q, hq⟩⟩ := desc_nbhd G c' hc' ω' x₀
  let w₁ : W' ⟶ (F.obj l).left := w'
  have : Etale w₁ := h5
  let hl : (F.obj l).left ⟶ B := (F.obj l).hom
  have : IsQuasiCompactSeparated (pullback (w₁ ≫ hl) x.k) := qs_pullback_of_isOpenImmersion _ _
  let fY := pullback.fst (w₁ ≫ hl) x.k
  let qY := pullback.snd (w₁ ≫ hl) x.k
  have hY : fY ≫ w₁ ≫ hl = qY ≫ x.k := pullback.condition
  let v : pullback (w₁ ≫ hl) x.k ⟶ G.obj l := fY ≫ w₁
  let K := (derivedEtalePullback Λ qY).obj x.J
  have hK : Bdd K := (DerivedArrowOver.cart_isCartesianOfDegree qY x.J).bdd ⟨0, (mixedExtension_degree_bounds x).1⟩
  let d := (DerivedArrowOver.cartesianArrow qY x.J).act (x.φ.act τ n) n
  have hlim : (DerivedArrowOver.cartesianArrow (pullback.snd (c'.π.app l) v) K).act d n = 0 := by
    let fi : pullback (c'.π.app l) v ⟶ c.pt.left := pullback.fst (c'.π.app l) v
    let si := pullback.snd (c'.π.app l) v
    have hsq : fi ≫ c'.π.app l = si ≫ v := pullback.condition
    have ha : (c.π.app l).left ≫ hl = c.pt.hom := Over.w (c.π.app l)
    have e1 : fi ≫ c.pt.hom = si ≫ qY ≫ x.k := by
      rw [← ha, ← hY]
      have e0 : (fi ≫ c'.π.app l) ≫ hl = (si ≫ v) ≫ hl := congrArg (· ≫ hl) hsq
      have e0' : (si ≫ fY ≫ w₁) ≫ hl = si ≫ fY ≫ w₁ ≫ hl := by simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans (e0.trans e0')
    have hr : Set.range (show _ ⟶ c.pt.left from fi) ⊆ Set.range y.k := by
      rintro _ ⟨t, rfl⟩
      rw [y.hk]
      have e2 : c.pt.hom (fi t) = x.k (qY (si t)) := by
        have h := congrArg (fun m : pullback (c'.π.app l) v ⟶ B => m t) e1
        simpa only [Scheme.Hom.comp_apply] using h
      have e3 : x.k (qY (si t)) ∈ Set.range x.k := ⟨_, rfl⟩
      rw [x.hk] at e3
      show c.pt.hom (fi t) ∉ P
      rw [e2]
      exact e3
    let e := IsOpenImmersion.lift y.k fi hr
    have he : e ≫ y.k = fi := IsOpenImmersion.lift_fac _ _ _
    have heg : si ≫ qY = e ≫ g₀ := by
      apply (cancel_mono x.k).1
      rw [Category.assoc, Category.assoc, wy, ← Category.assoc e, he, e1]
    let L : pullback (c'.π.app l) v ⟶ pullback (c'.π.app l) w' :=
      pullback.lift fi (si ≫ fY) (hsq.trans (Category.assoc _ _ _).symm)
    let ψ := L ≫ b
    have hψ : ψ ≫ ω = fi :=
      (Category.assoc L b ω').trans ((congrArg (L ≫ ·) hbw).trans (pullback.lift_fst _ _ _))
    let ξ := (DerivedArrowOver.cartesianArrow si K).comp (DerivedArrowOver.cartesianArrow qY x.J) (e ≫ g₀) 0 heg
    have hξ : ξ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
    have := lim_step y x c.pt.hom g₀ wy ay by' h2 ca τ ω hω e ψ (he.trans hψ.symm) ξ hξ
    rw [act_comp_degree_zero] at this
    exact this
  obtain ⟨j, a, hj⟩ := exists_level_act_eq_zero_of_limit G c' hc' v K hK n d hlim
  let a₁ : (F.obj j).left ⟶ (F.obj l).left := (F.map a).left
  have haf : IsAffineHom a₁ := inferInstance
  have haw : a₁ ≫ hl = (F.obj j).hom := Over.w (F.map a)
  have hWa : IsAffine (pullback a₁ w₁) := isAffine_of_isAffineHom (pullback.snd a₁ w₁)
  refine ⟨j, pullback a₁ w₁, pullback.fst a₁ w₁, inferInstance, hWa, ?_, ?_⟩
  · have hfq : pullback.fst (c'.π.app l) w' q = w := by
      have := congrArg (fun m : _ ⟶ c'.pt => m q) hbw
      simp only [Scheme.Hom.comp_apply] at this
      rw [← this, hq]
      exact hx₀
    have e0 : w₁ (pullback.snd (c'.π.app l) w' q) = a₁ ((c.π.app j).left w) := by
      have e1 := congrArg (fun m : _ ⟶ G.obj l => m q) (pullback.condition (f := c'.π.app l) (g := w'))
      simp only [Scheme.Hom.comp_apply] at e1
      have e2 : (c.π.app j).left ≫ a₁ = (c.π.app l).left := congrArg (·.left) (c.w a)
      have e3 := congrArg (fun m : _ ⟶ (F.obj l).left => m w) e2
      simp only [Scheme.Hom.comp_apply] at e3
      rw [e3]
      exact e1.symm.trans (congrArg _ hfq)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ e0.symm
    exact ⟨z, hz⟩
  · intro S f g hg P' N' x'' α hα
    subst hg
    let sj := pullback.snd (G.map a) v
    let ξ := (DerivedArrowOver.cartesianArrow sj K).comp (DerivedArrowOver.cartesianArrow qY x.J) (sj ≫ qY) 0 rfl
    have hξ : ξ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
    refine act_zero_of_fac x'' x _ α hα τ (sj ≫ qY) ξ hξ (by rw [act_comp_degree_zero]; exact hj) ?_
    intro g₀' wg
    let u := x''.k ≫ f
    have hc1 : pullback.fst a₁ w₁ ≫ a₁ = pullback.snd a₁ w₁ ≫ w₁ := pullback.condition
    have e1 : (u ≫ pullback.snd a₁ w₁) ≫ w₁ ≫ hl = g₀' ≫ x.k := by
      calc (u ≫ pullback.snd a₁ w₁) ≫ w₁ ≫ hl = u ≫ (pullback.snd a₁ w₁ ≫ w₁) ≫ hl := by simp only [Category.assoc]
        _ = u ≫ (pullback.fst a₁ w₁ ≫ a₁) ≫ hl := by rw [← hc1]
        _ = x''.k ≫ f ≫ pullback.fst a₁ w₁ ≫ (F.obj j).hom := by
            rw [show (pullback.fst a₁ w₁ ≫ a₁) ≫ hl = pullback.fst a₁ w₁ ≫ (F.obj j).hom by rw [Category.assoc, haw]]
            simp only [u, Category.assoc]
        _ = g₀' ≫ x.k := wg.symm
    let rY := pullback.lift (u ≫ pullback.snd a₁ w₁) g₀' e1
    have e2 : (u ≫ pullback.fst a₁ w₁) ≫ G.map a = rY ≫ v := by
      show (u ≫ pullback.fst a₁ w₁) ≫ a₁ = rY ≫ fY ≫ w₁
      have : rY ≫ fY = u ≫ pullback.snd a₁ w₁ := pullback.lift_fst _ _ _
      rw [← Category.assoc rY, this, Category.assoc, Category.assoc, hc1]
      simp only [u, Category.assoc]
    let R : x''.V ⟶ pullback (G.map a) v := pullback.lift (u ≫ pullback.fst a₁ w₁) rY e2
    have e3 : R ≫ sj = rY := pullback.lift_snd _ _ _
    refine ⟨R, (Category.assoc R sj qY).symm.trans ((congrArg (· ≫ qY) e3).trans (pullback.lift_snd _ _ _))⟩
end EtaleDuality.StrictLocalClassVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.LocalClassKilling
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit EtaleDuality.ActionVanishingLimit EtaleDuality.StrictLocalClassVanishing
variable {Λ : Type} [CommRing Λ] {B : SmallScheme₂} {P N : Set B}
variable {I : Type} [SmallCategory I] [IsCofiltered I]

def ClassVanishesThrough (x : MixedExtension Λ B P N) {n : ℤ} (τ : EtaleHypercohomology x.A n) {W : SmallScheme₂} (q : W ⟶ B) : Prop :=
  ∀ ⦃S : SmallScheme₂⦄ (f : S ⟶ W) (g : S ⟶ B), f ≫ q = g → ∀ ⦃P' N' : Set S⦄, P' = g ⁻¹' P → N' = g ⁻¹' N →
    ∀ (x'' : MixedExtension Λ S P' N') (α), x''.IsCanonicalArrow₂ x g α → α.act τ n = 0

theorem zero_of_cart' {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) (h : φ.IsCartesianOfDegree) (hL : IsZero L) :
    IsZero K := by
  have : IsIso φ.hom := h
  have h1 : IsZero (K⟦(0 : ℤ)⟧) := (asIso φ.hom).isZero_iff.1 ((derivedEtalePullback Λ f).map_isZero hL)
  exact ((shiftFunctorZero _ ℤ).app K).isZero_iff.1 h1

theorem core2b (x : MixedExtension Λ B P N) [IsQuasiCompactSeparated B] (F : I ⥤ Over B) (c : Cone F) {n : ℤ} (τ : EtaleHypercohomology x.A n) (w : c.pt.left)
    (hw : c.pt.hom w ∉ P ∩ N) :
    ∃ (l : I) (W : SmallScheme₂) (v : W ⟶ (F.obj l).left) (_ : Etale v) (_ : IsAffine W), (c.π.app l).left w ∈ Set.range v ∧
      ClassVanishesThrough x τ (v ≫ (F.obj l).hom) := by
  obtain ⟨B', b', h1, h2, ⟨p', hp'⟩, h3⟩ := exists_etale_nhds_act_eq_zero_of_stalk_zero x.A ⟨0, (mixedExtension_degree_bounds x).2.2.2⟩ n τ (c.pt.hom w)
    (fun z hz => x.hρ.1 z (hz ▸ hw))
  obtain ⟨l⟩ := IsCofiltered.nonempty (C := I)
  let hl := (F.obj l).hom
  have e0 : hl ((c.π.app l).left w) = b' p' := by
    rw [hp', ← Scheme.Hom.comp_apply]
    exact congrArg (fun m : c.pt.left ⟶ B => m w) (Over.w (c.π.app l))
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ e0
  obtain ⟨O, hO, hzO, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  refine ⟨l, O, O.ι ≫ pullback.fst hl b', inferInstance, hO, ?_, ?_⟩
  · have : z ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact hzO
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by rw [Scheme.Hom.comp_apply, ho, hz1]⟩
  · intro S f g hg P' N' _ _ x'' α _
    let g' := f ≫ O.ι ≫ pullback.snd hl b'
    have e : g' ≫ b' = g := by
      rw [← hg]
      simp only [g', Category.assoc]
      rw [show pullback.snd hl b' ≫ b' = pullback.fst hl b' ≫ hl from pullback.condition.symm]
    obtain ⟨ζ, hζ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b' x.A).bij g' g e 0 0 (by simp) x''.A).2 α
    have hζ' : ζ.comp (DerivedArrowOver.cartesianArrow b' x.A) g 0 e = α := hζ
    rw [← hζ', act_comp_degree_zero, h3]
    exact DerivedArrowOver.act_zero _ _

theorem zero_cone (x : MixedExtension Λ B P N) {C : D Λ B} (T : Tri x.M x.A C) (hT : T.a = x.ρ) (z : GPt B) (hz : z.pt ∈ P ∩ N) :
    IsZero ((derivedEtalePullback Λ z.x).obj C) := by
  obtain ⟨Tz, hA⟩ := Tri.exists_pull T z.x (DerivedArrowOver.cartesianArrow z.x x.M) (DerivedArrowOver.cartesianArrow z.x x.A) (DerivedArrowOver.cartesianArrow z.x C)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← Tri.isCartesianOfDegree_a_iff Tz]
  have h1 := x.hρ.2 z hz
  rw [← hT] at h1
  have h2 : (Tz.a.comp (DerivedArrowOver.cartesianArrow z.x x.M) z.x 0).IsCartesianOfDegree := by
    have e := hA.a
    rw [e]
    exact h1
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)

theorem core2a [IsQuasiCompactSeparated B] (x : MixedExtension Λ B P N) [IsQuasiCompactSeparated x.V] (hN : IsClosed N) (F : I ⥤ Over B) (c : Cone F) (hc : IsLimit c)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N)) (hy : IsZero y.A) {n : ℤ} (τ : EtaleHypercohomology x.A n) (w : c.pt.left)
    (hw : c.pt.hom w ∈ P ∩ N) :
    ∃ (l : I) (W : SmallScheme₂) (v : W ⟶ (F.obj l).left) (_ : Etale v) (_ : IsAffine W), (c.π.app l).left w ∈ Set.range v ∧
      ClassVanishesThrough x τ (v ≫ (F.obj l).hom) := by
  have hPc := mixedExtension_isClosed x
  obtain ⟨C, T, hT⟩ := Tri.exists_cone x.ρ
  have hBC : Bdd C := T.bdd₃ ⟨0, (mixedExtension_degree_bounds x).2.2.1⟩ ⟨0, (mixedExtension_degree_bounds x).2.2.2⟩
  obtain ⟨B', b', h1, h2, ⟨p', hp'⟩, h3⟩ := exists_etale_nhds_act_eq_zero_of_stalk_zero C hBC n (T.b.act τ n) (c.pt.hom w)
    (fun z hz => zero_cone x T hT z (hz ▸ hw))
  have hcP : IsClosed (b' ⁻¹' P) := hPc.preimage b'.continuous
  have hcN : IsClosed (b' ⁻¹' N) := hN.preimage b'.continuous
  obtain ⟨x'⟩ := nonempty_mixedExtension (Λ := Λ) (b' ⁻¹' P) (b' ⁻¹' N) hcP hcN
  obtain ⟨α₁, hα₁, -⟩ := existsUnique_mixedExtension_arrow x' x b' hN rfl rfl
  have hα₁' := hα₁
  obtain ⟨g₀, wg, a₁, b₁, -, -, h3'⟩ := hα₁'
  have hb'a : IsAffineHom b' := affHom_of_affine4b b'
  have : IsQuasiCompactSeparated B' := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated x'.V := by
    have sq := base_isPullback x' x b' rfl wg
    have : IsAffineHom g₀ := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip hb'a
    exact isQuasiCompactSeparated_of_isAffineHom g₀
  obtain ⟨C', T₂, hT₂⟩ := Tri.exists_cone x'.ρ
  obtain ⟨γ, hγ⟩ := Tri.complete₃ T₂ T b₁ α₁ (by rw [hT, hT₂]; exact h3'.symm)
  obtain ⟨ζ, hζ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b' C).bij (𝟙 _) b' (Category.id_comp _) 0 0 (by simp) C').2 γ
  have hζ' : ζ.comp (DerivedArrowOver.cartesianArrow b' C) b' 0 (Category.id_comp _) = γ := hζ
  have e : T₂.b.comp (α₁.act τ n) (𝟙 _) n = 0 := by
    rw [← DerivedArrowOver.act_id_map _ _ (by simp), ← act_comp_degree_zero T₂.b α₁ b' (Category.id_comp _), hγ.b,
      act_comp_degree_zero γ T.b b' (Category.comp_id _), ← hζ', act_comp_degree_zero ζ _ b' (Category.id_comp _), h3]
    exact DerivedArrowOver.act_zero _ _
  obtain ⟨τ', hτ'⟩ := T₂.ex₂ n (done Λ B') _ e
  have hτ'' : x'.ρ.act τ' n = α₁.act τ n := by
    rw [DerivedArrowOver.act_id_map _ _ (by simp), ← hT₂]
    exact hτ'
  let F' := F ⋙ Over.pullback b'
  let c' := (Over.pullback b').mapCone c
  have hc' : IsLimit c' := isLimitOfPreserves (Over.pullback b') hc
  have hfa : ∀ i, IsAffineHom (pullback.fst (F.obj i).hom b') := fun i => by
    rw [← pullbackSymmetry_hom_comp_snd]
    have := isAffineHom_pullback_snd b' (F.obj i).hom hb'a
    infer_instance
  have : ∀ i, IsQuasiCompactSeparated (F'.obj i).left := fun i => by
    have := hfa i
    exact isQuasiCompactSeparated_of_isAffineHom (pullback.fst (F.obj i).hom b')
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (F'.map a).left := fun {i j} a => by
    have := hfa i
    have := hfa j
    have e : (F'.map a).left ≫ pullback.fst (F.obj j).hom b' = pullback.fst (F.obj i).hom b' ≫ (F.map a).left :=
      pullback.lift_fst _ _ _
    have : IsAffineHom ((F'.map a).left ≫ pullback.fst (F.obj j).hom b') := by rw [e]; infer_instance
    have : IsSeparated (pullback.fst (F.obj j).hom b') := IsSeparated.of_isAffineHom _
    exact IsAffineHom.of_comp _ (pullback.fst (F.obj j).hom b')
  let fC : c'.pt.left ⟶ c.pt.left := pullback.fst c.pt.hom b'
  let sC : c'.pt.left ⟶ B' := pullback.snd c.pt.hom b'
  have hfs : fC ≫ c.pt.hom = sC ≫ b' := pullback.condition
  have hset : ∀ Q : Set B, sC ⁻¹' (b' ⁻¹' Q) = fC ⁻¹' (c.pt.hom ⁻¹' Q) := fun Q => by
    ext t
    have := congrArg (fun m : c'.pt.left ⟶ B => m t) hfs
    simp only [Scheme.Hom.comp_apply] at this
    simp only [Set.mem_preimage, this]
  obtain ⟨y'⟩ := nonempty_mixedExtension (Λ := Λ) (c'.pt.hom ⁻¹' (b' ⁻¹' P)) (c'.pt.hom ⁻¹' (b' ⁻¹' N))
    (hcP.preimage c'.pt.hom.continuous) (hcN.preimage c'.pt.hom.continuous)
  obtain ⟨αy, hαy, -⟩ := existsUnique_mixedExtension_arrow y' y fC (hN.preimage c.pt.hom.continuous) (hset P) (hset N)
  have hfe : Etale fC := inferInstanceAs (Etale (pullback.fst c.pt.hom b'))
  have cy : αy.IsCartesianOfDegree := mixedExtension_arrow_isCartesianOfDegree y' y fC αy (hset P) (hset N) hαy (baseChangeAlong_etale y.k fC)
  have hy' : IsZero y'.A := zero_of_cart' αy cy hy
  obtain ⟨w', hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := c.pt.hom) (g := b') w p' hp'.symm
  have hw' : c'.pt.hom w' ∈ b' ⁻¹' P ∩ b' ⁻¹' N := by
    have : c'.pt.hom w' = p' := hw2
    rw [this]
    show b' p' ∈ P ∧ b' p' ∈ N
    rw [hp']
    exact hw
  obtain ⟨l, W, v, h5, h6, ⟨u, hu⟩, hk⟩ := core1 x' hcN F' c' hc' y' hy' τ' w' hw'
  let fl : (F'.obj l).left ⟶ (F.obj l).left := pullback.fst (F.obj l).hom b'
  have hfl : Etale fl := inferInstanceAs (Etale (pullback.fst (F.obj l).hom b'))
  have hsl : (F'.obj l).hom ≫ b' = fl ≫ (F.obj l).hom := pullback.condition.symm
  refine ⟨l, W, v ≫ fl, inferInstance, h6, ⟨u, ?_⟩, ?_⟩
  · have e1 : (c'.π.app l).left ≫ fl = fC ≫ (c.π.app l).left := pullback.lift_fst _ _ _
    have e2 := congrArg (fun m : c'.pt.left ⟶ (F.obj l).left => m w') e1
    simp only [Scheme.Hom.comp_apply] at e2
    rw [Scheme.Hom.comp_apply, hu, e2]
    exact congrArg _ hw1
  · intro S f g hg P' N' hP hN' x'' α hα
    let g' := f ≫ v ≫ (F'.obj l).hom
    have e : g' ≫ b' = g := by
      rw [← hg]
      simp only [g', Category.assoc, hsl]
    have hpre : ∀ Q : Set B, g ⁻¹' Q = g' ⁻¹' (b' ⁻¹' Q) := fun Q => by
      ext t
      rw [← e]
      simp only [Set.mem_preimage, Scheme.Hom.comp_apply]
    obtain ⟨α₂, hα₂, -⟩ := existsUnique_mixedExtension_arrow x'' x' g' hcN (hP.trans (hpre P)) (hN'.trans (hpre N))
    have hc₂ := mixedExtension_arrow_comp x'' x' x e α₂ α₁ hα₂ hα₁
    have : α = α₂.comp α₁ g 0 e := (existsUnique_mixedExtension_arrow x'' x g hN hP hN').unique hα hc₂
    rw [this, act_comp_degree_zero, ← hτ'']
    exact hk f g' rfl x'' α₂ hα₂

theorem core2 [IsQuasiCompactSeparated B] (x : MixedExtension Λ B P N) [IsQuasiCompactSeparated x.V] (hN : IsClosed N) (F : I ⥤ Over B) (c : Cone F) (hc : IsLimit c)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N)) (hy : IsZero y.A) {n : ℤ} (τ : EtaleHypercohomology x.A n) (w : c.pt.left) :
    ∃ (l : I) (W : SmallScheme₂) (v : W ⟶ (F.obj l).left) (_ : Etale v) (_ : IsAffine W), (c.π.app l).left w ∈ Set.range v ∧
      ClassVanishesThrough x τ (v ≫ (F.obj l).hom) := by
  by_cases hw : c.pt.hom w ∈ P ∩ N
  · exact core2a x hN F c hc y hy τ w hw
  · exact core2b x F c τ w hw
end EtaleDuality.LocalClassKilling
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace EtaleDuality
namespace TriangleRotationOpenSub
variable {Λ : Type} [CommRing Λ]

theorem tri_rot {X : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (S : Tri K₁ K₂ K₃) :
    ∃ (K₀ : D Λ X) (S' : Tri K₀ K₁ K₂) (t : DerivedArrowOver (𝟙 X) (-1) K₃ K₀), S'.b = S.a ∧ t.IsCartesianOfDegree := by
  obtain ⟨a', b', c', mem, ha, -, -⟩ := S.dist
  have mem' := inv_rot_of_distTriang _ mem
  refine ⟨K₃⟦(-1 : ℤ)⟧, ⟨DerivedArrowOver.ofD₀ (Triangle.mk a' b' c').invRotate.mor₁, DerivedArrowOver.ofD₀ a',
    DerivedArrowOver.ofD (Triangle.mk a' b' c').invRotate.mor₃, ⟨_, _, _, mem', rfl, rfl, rfl⟩⟩,
    DerivedArrowOver.ofD (𝟙 (K₃⟦(-1 : ℤ)⟧)), ha.symm, ofD_isCartesianOfDegree _ (inferInstanceAs (IsIso (𝟙 _)))⟩

theorem lift_pt {W X : SmallScheme₂} (e : W ⟶ X) [IsOpenImmersion e] (x : GPt X) (hx : x.pt ∈ Set.range e) :
    ∃ y : Sp x.Ω ⟶ W, y ≫ e = x.x := by
  have hr : Set.range x.x ⊆ Set.range e := by
    rintro p ⟨q, rfl⟩
    have : q = IsLocalRing.closedPoint x.Ω := Subsingleton.elim _ _
    subst this
    exact hx
  exact ⟨IsOpenImmersion.lift e x.x hr, IsOpenImmersion.lift_fac e x.x hr⟩

theorem van_open {W X : SmallScheme₂} (e : W ⟶ X) [IsOpenImmersion e] {K : D Λ W} {L : D Λ X} (φ : DerivedArrowOver e 0 K L)
    (hφ : φ.IsCartesianOfDegree) {S : Set W} (h : VanOn K S) : VanOn L (e '' S) := by
  rintro x ⟨s, hs, hsx⟩
  obtain ⟨y, hy⟩ := lift_pt e x ⟨s, hsx⟩
  have hys : y (IsLocalRing.closedPoint x.Ω) = s := by
    apply e.isOpenEmbedding.injective
    rw [hsx]
    show (y ≫ e) (IsLocalRing.closedPoint x.Ω) = x.x (IsLocalRing.closedPoint x.Ω)
    rw [hy]
  have h0 : IsZero ((derivedEtalePullback Λ y).obj K) := h ⟨x.Ω, y⟩ (by rw [GPt.pt]; simpa [hys] using hs)
  have hc : ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0 hy (add_zero 0)).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree y K).comp hφ hy (add_zero 0)
  have : IsIso (((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0 hy (add_zero 0)).hom) := hc
  have h1 : IsZero (((derivedEtalePullback Λ y).obj K)⟦(0 : ℤ)⟧) := h0.of_iso ((shiftFunctorZero (D Λ (Sp x.Ω)) ℤ).app _)
  exact h1.of_iso (asIso (((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0 hy (add_zero 0)).hom))

theorem isSub_of_open {W X : SmallScheme₂} (e : W ⟶ X) [IsOpenImmersion e] {S : Set X} (hS : Set.range e = Sᶜ)
    {K J : D Λ X} (ι : DerivedArrowOver (𝟙 X) 0 K J) (hv : VanOn J S) (hc : ((DerivedArrowOver.cartesianArrow e K).comp ι e 0).IsCartesianOfDegree) : IsSub S ι := by
  refine ⟨hv, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := lift_pt e x (by rw [hS]; exact hx)
  have h1 : (DerivedArrowOver.tr K y e x.x hy).comp (DerivedArrowOver.cartesianArrow e K) x.x 0 = DerivedArrowOver.cartesianArrow x.x K := DerivedArrowOver.tr_comp_cart_eq_cart K y e x.x hy
  rw [← h1, DerivedArrowOver.comp_assoc _ _ _ hy (Category.comp_id e) (Category.comp_id x.x) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact (DerivedArrowOver.tr_isCartesianOfDegree K y e x.x hy).comp hc _ _

theorem isPullback_id_of_isOpenImmersion {V W X : SmallScheme₂} (e : W ⟶ X) [IsOpenImmersion e] (k₁ : V ⟶ W) (k : V ⟶ X) (h : k₁ ≫ e = k) :
    IsPullback k₁ (𝟙 V) e k := by
  refine IsOpenImmersion.isPullback k₁ (𝟙 V) e k (by simp [h]) ?_
  apply TopologicalSpace.Opens.ext
  change k ⁻¹' Set.range e = Set.range (𝟙 V : V ⟶ V)
  rw [← h]
  ext v
  simp
end TriangleRotationOpenSub
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DualSubobject
variable {Λ : Type} [Field Λ]

theorem claim_sub (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {X W : SmallScheme₂} (e : W ⟶ X) [IsOpenImmersion e] {S : Set X}
    (hS : Set.range e = Sᶜ) {ω N M M₀ Q : D Λ X} (πM : DerivedArrowOver (𝟙 X) 0 ω (T.ten N M)) (hN : Bdd N)
    (a : DerivedArrowOver (𝟙 X) 0 M M₀) (hb : ((DerivedArrowOver.cartesianArrow e M).comp a e 0).IsCartesianOfDegree)
    (πe : DerivedArrowOver (𝟙 W) 0 ((derivedEtalePullback Λ e).obj ω) (T.ten ((derivedEtalePullback Λ e).obj N) ((derivedEtalePullback Λ e).obj M)))
    (hov : T.PairingLiesOver πe πM (DerivedArrowOver.cartesianArrow e ω) (DerivedArrowOver.cartesianArrow e N) (DerivedArrowOver.cartesianArrow e M)) (hπe : T.IsDual πe)
    (eQ : DerivedArrowOver e 0 ((derivedEtalePullback Λ e).obj N) Q) (hQ : eQ.IsPush) (π₀ : DerivedArrowOver (𝟙 X) 0 ω (T.ten Q M₀))
    (hov₀ : T.PairingLiesOver πe π₀ (DerivedArrowOver.cartesianArrow e ω) eQ ((DerivedArrowOver.cartesianArrow e M).comp a e 0)) (a' : DerivedArrowOver (𝟙 X) 0 Q N)
    (hadj : T.Adj π₀ πM a a') (hvN : VanOn N S) : IsSub S a' := by
  have hcN := DerivedArrowOver.cart_isCartesianOfDegree e N
  obtain ⟨c', hc'⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcN (𝟙 W) e (by simp) 0 0 (by omega) ((derivedEtalePullback Λ e).obj N)).2 (eQ.comp a' e 0)
  have hc'' : c'.comp (DerivedArrowOver.cartesianArrow e N) e 0 = eQ.comp a' e 0 := hc'
  have hA := h1.over_adj πe πe π₀ πM (DerivedArrowOver.cartesianArrow e ω) eQ ((DerivedArrowOver.cartesianArrow e M).comp a e 0) (DerivedArrowOver.cartesianArrow e N) (DerivedArrowOver.cartesianArrow e M) a a'
    (DerivedArrowOver.id _) c' hov₀ hov hcN hb hadj (DerivedArrowOver.id_comp _) hc''
  have hid : c' = DerivedArrowOver.id _ := (h1.adj_ex πe πe (DerivedArrowOver.id _) hπe).unique hA (h1.adj_id πe)
  rw [hid, DerivedArrowOver.id_comp] at hc''
  have hQc := hQ.isCartesianOfDegree_open (hcN.bdd hN)
  have hcQ := DerivedArrowOver.cart_isCartesianOfDegree e Q
  obtain ⟨γ, hγ⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij hcQ (𝟙 W) e (by simp) 0 0 (by omega) ((derivedEtalePullback Λ e).obj N)).2 eQ
  have hγ' : γ.comp (DerivedArrowOver.cartesianArrow e Q) e 0 = eQ := hγ
  have hγc : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hγ']; exact hQc) hcQ
  have h2 : (γ.comp ((DerivedArrowOver.cartesianArrow e Q).comp a' e 0) e 0).IsCartesianOfDegree := by
    rw [← DerivedArrowOver.comp_assoc γ (DerivedArrowOver.cartesianArrow e Q) a' (by simp) (Category.comp_id e) (Category.comp_id e) (add_zero 0)
      (add_zero 0) (add_zero 0), hγ', ← hc'']
    exact hcN
  exact TriangleRotationOpenSub.isSub_of_open e hS a' hvN (DerivedArrowOver.IsCartesianOfDegree.of_comp_left hγc h2)
end DualSubobject
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.TruncationCohomologyData
open EtaleDuality.ActionVanishingLimit
variable {Λ : Type} [Field Λ] {S X V U : SmallScheme₂}

theorem zero_act {f : X ⟶ Y'} {m n k : ℤ} {K : D Λ X} {L : D Λ Y'} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k h = 0 := by
  have := DerivedArrowOver.add_act (0 : DerivedArrowOver f m K L) 0 c h
  simpa using this

theorem lift_sq {g : S ⟶ X} {a : V ⟶ S} {b : U ⟶ X} {d : V ⟶ U} {e : V ⟶ X} (hd : d ≫ b = e) (he : a ≫ g = e) {m : ℤ}
    {K K' : D Λ S} {L L' : D Λ X} {KV K'V : D Λ V} {LU L'U : D Λ U}
    {cK : DerivedArrowOver a 0 KV K} {cK' : DerivedArrowOver a 0 K'V K'} {cL : DerivedArrowOver b 0 LU L} {cL' : DerivedArrowOver b 0 L'U L'} (hcL : cL.IsCartesianOfDegree)
    {u : DerivedArrowOver (𝟙 S) m K' K} {uV : DerivedArrowOver (𝟙 V) m K'V KV} {v : DerivedArrowOver (𝟙 X) m L' L} {vU : DerivedArrowOver (𝟙 U) m L'U LU}
    {p : DerivedArrowOver g 0 K L} {q : DerivedArrowOver g 0 K' L'} {pd : DerivedArrowOver d 0 KV LU} {qd : DerivedArrowOver d 0 K'V L'U}
    (h₀ : u.comp p g m (Category.id_comp _) (add_zero m) = q.comp v g m (Category.comp_id _) (zero_add m))
    (h₁ : uV.comp cK a m (Category.id_comp _) (add_zero m) = cK'.comp u a m (Category.comp_id _) (zero_add m))
    (h₂ : vU.comp cL b m (Category.id_comp _) (add_zero m) = cL'.comp v b m (Category.comp_id _) (zero_add m))
    (h₃ : pd.comp cL e 0 hd (add_zero 0) = cK.comp p e 0 he (add_zero 0))
    (h₄ : qd.comp cL' e 0 hd (add_zero 0) = cK'.comp q e 0 he (add_zero 0)) :
    uV.comp pd d m (Category.id_comp _) (add_zero m) = qd.comp vU d m (Category.comp_id _) (zero_add m) := by
  apply (hcL.bij d e hd m m (add_zero m) K'V).1
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc uV pd cL (fg := e) (efg := e) (b := 0) (Category.id_comp _) hd hd (add_zero m) (add_zero 0) (add_zero m), h₃,
    ← DerivedArrowOver.comp_assoc uV cK p (ef := a) (a := m) (Category.id_comp _) he he (add_zero m) (add_zero 0) (add_zero m), h₁,
    DerivedArrowOver.comp_assoc cK' u p (fg := g) (b := m) (Category.comp_id _) (Category.id_comp _) he (zero_add m) (add_zero m) (add_zero m), h₀,
    ← DerivedArrowOver.comp_assoc cK' q v (ef := e) (a := 0) he (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add m) (zero_add m), ← h₄,
    DerivedArrowOver.comp_assoc qd cL' v (fg := b) (b := m) hd (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add m) (zero_add m), ← h₂,
    ← DerivedArrowOver.comp_assoc qd vU cL (ef := d) (a := m) (Category.comp_id _) (Category.id_comp _) hd (zero_add m) (add_zero m) (add_zero m)]

def StalkCohomologyZeroAt {g : S ⟶ X} {K : D Λ S} {L : D Λ X} (α : DerivedArrowOver g 0 K L) (n : ℤ) : Prop :=
  ∀ (y : GPt S) (β : DerivedArrowOver (𝟙 (Sp y.Ω)) 0 ((derivedEtalePullback Λ y.x).obj K) ((derivedEtalePullback Λ (y.x ≫ g)).obj L)),
    β.comp (DerivedArrowOver.cartesianArrow (y.x ≫ g) L) (y.x ≫ g) 0 = (DerivedArrowOver.cartesianArrow y.x K).comp α (y.x ≫ g) 0 → ∀ c : EtaleHypercohomology _ n, β.act c n = 0

variable {g : S ⟶ X} {K K₁ K₃ K₄ K₅ : D Λ S} {L L₁ L₃ L₄ L₅ : D Λ X}

theorem stalkCohomologyZero_of_truncGE (TK : Tri K₁ K K₃) (TL : Tri L₁ L L₃) (α : DerivedArrowOver g 0 K L) (α₃ : DerivedArrowOver g 0 K₃ L₃)
    (h : TK.b.comp α g 0 (Category.id_comp _) (add_zero 0) = α₃.comp TL.b g 0 (Category.comp_id _) (zero_add 0)) (n : ℤ)
    (hle : K₁.IsLE (n - 1)) (H : StalkCohomologyZeroAt α₃ n) : StalkCohomologyZeroAt α n := by
  intro y β hβ c
  obtain ⟨Ty, Ay⟩ := Tri.exists_pull TK y.x (DerivedArrowOver.cartesianArrow y.x K₁) (DerivedArrowOver.cartesianArrow y.x K) (DerivedArrowOver.cartesianArrow y.x K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨Tz, Az⟩ := Tri.exists_pull TL (y.x ≫ g) (DerivedArrowOver.cartesianArrow (y.x ≫ g) L₁) (DerivedArrowOver.cartesianArrow (y.x ≫ g) L) (DerivedArrowOver.cartesianArrow (y.x ≫ g) L₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨β₃, hβ₃⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ g) L₃).bij (𝟙 _) (y.x ≫ g) (Category.id_comp _) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ y.x).obj K₃)).2 ((DerivedArrowOver.cartesianArrow y.x K₃).comp α₃ (y.x ≫ g) 0)
  have hsq := lift_sq (Category.id_comp _) rfl (DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ g) L) h Ay.b Az.b hβ hβ₃
  have hz : Ty.b.comp (β.act c n) (𝟙 _) n = 0 := by
    rw [← DerivedArrowOver.act_id_map _ _ (zero_add n), ← act_comp_degree_zero Ty.b β (𝟙 _) (Category.id_comp _), hsq,
      act_comp_degree_zero β₃ Tz.b _ (Category.comp_id _), H y β₃ hβ₃]
  obtain ⟨e, he⟩ := Ty.ex₂ n (done Λ _) _ hz
  have hle' : ((derivedEtalePullback Λ y.x).obj K₁).IsLE (n - 1) := EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree y.x K₁) (n - 1) (n - 1) (by simp)
  have := (isLE_iff_hypercohomology _ (n - 1)).1 hle' n (by omega)
  rw [← he, Subsingleton.elim e 0]
  simp

theorem stalkCohomologyZero_of_truncLE (TK : Tri K₄ K₃ K₅) (TL : Tri L₄ L₃ L₅) (α₃ : DerivedArrowOver g 0 K₃ L₃) (α₄ : DerivedArrowOver g 0 K₄ L₄)
    (h : TK.a.comp α₄ g 0 (Category.id_comp _) (add_zero 0) = α₃.comp TL.a g 0 (Category.comp_id _) (zero_add 0)) (n : ℤ)
    (hge : L₅.IsGE (n + 1)) (H : StalkCohomologyZeroAt α₄ n) : StalkCohomologyZeroAt α₃ n := by
  intro y β hβ c
  obtain ⟨Ty, Ay⟩ := Tri.exists_pull TK y.x (DerivedArrowOver.cartesianArrow y.x K₄) (DerivedArrowOver.cartesianArrow y.x K₃) (DerivedArrowOver.cartesianArrow y.x K₅)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨Tz, Az⟩ := Tri.exists_pull TL (y.x ≫ g) (DerivedArrowOver.cartesianArrow (y.x ≫ g) L₄) (DerivedArrowOver.cartesianArrow (y.x ≫ g) L₃) (DerivedArrowOver.cartesianArrow (y.x ≫ g) L₅)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨β₄, hβ₄⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ g) L₄).bij (𝟙 _) (y.x ≫ g) (Category.id_comp _) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ y.x).obj K₄)).2 ((DerivedArrowOver.cartesianArrow y.x K₄).comp α₄ (y.x ≫ g) 0)
  have hsq := lift_sq (Category.id_comp _) rfl (DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ g) L₄) h Ay.a Az.a hβ₄ hβ
  have hge' : ((derivedEtalePullback Λ (y.x ≫ g)).obj L₅).IsGE (n + 1) := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree _ L₅) (n + 1) (n + 1) (by simp)
  have := (isGE_iff_hypercohomology _ (n + 1)).1 hge' n (by omega)
  obtain ⟨c₄, hc₄⟩ := Tz.ex₂ n (done Λ _) c (Subsingleton.elim _ _)
  rw [← hc₄, ← DerivedArrowOver.act_id_map _ _ (zero_add n), ← act_comp_degree_zero β Tz.a _ (Category.comp_id _), ← hsq,
    act_comp_degree_zero Ty.a β₄ _ (Category.id_comp _), H y β₄ hβ₄ c₄]
  exact DerivedArrowOver.act_zero _ _

theorem stalkCohomologyZeroAt_zero (n : ℤ) : StalkCohomologyZeroAt (0 : DerivedArrowOver g 0 K L) n := by
  intro y β hβ c
  have : β = 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree (y.x ≫ g) L).bij (𝟙 _) (y.x ≫ g) (Category.id_comp _) 0 0 (add_zero 0) _).1
    show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
    rw [hβ]
    simp
  rw [this]
  exact zero_act _ _

structure TruncationsAroundDegree (E : D Λ X) (n : ℤ) where
  (E₁ E₃ E₄ E₅ : D Λ X)
  T₁ : Tri E₁ E E₃
  T₂ : Tri E₄ E₃ E₅
  Fs : Sh Λ X
  a : DerivedArrowOver (𝟙 X) n E₄ ((singleTerm₂ Λ X).obj Fs)
  le₁ : E₁.IsLE (n - 1)
  ge₃ : E₃.IsGE n
  ge₅ : E₅.IsGE (n + 1)
  le₄ : E₄.IsLE n
  ge₄ : E₄.IsGE n
  ca : a.IsCartesianOfDegree
  e : Nonempty (hs E n ≅ Fs)
  bd : Bdd E → Bdd E₁

theorem exists_tr (E : D Λ X) (n : ℤ) : Nonempty (TruncationsAroundDegree E n) := by
  obtain ⟨E₁, E₃, T₁, h1, h3, h1', -⟩ := exists_trunc E (n - 1)
  have h3' : E₃.IsGE n := by simpa using h3
  obtain ⟨E₄, E₅, T₂, h4, h5, h4', -⟩ := exists_trunc E₃ n
  have h4g : E₄.IsGE n := h4' n h3'
  obtain ⟨Fs, a, ha⟩ := exists_single_isCartesianOfDegree E₄ n
  have z₁ : ∀ m, n - 1 < m → IsZero (hs E₁ m) := fun m hm => DerivedCategory.isZero_of_isLE _ (n - 1) m hm
  have z₅ : ∀ m, m ≤ n → IsZero (hs E₅ m) := fun m hm => DerivedCategory.isZero_of_isGE _ (n + 1) m (by omega)
  obtain ⟨e₁⟩ := EtaleDuality.ConstructibleComplexes.iso₃ T₁ n (z₁ n (by omega)) (z₁ (n + 1) (by omega))
  obtain ⟨e₂⟩ := EtaleDuality.ConstructibleComplexes.iso₁ T₂ n (z₅ (n - 1) (by omega)) (z₅ n le_rfl)
  have e₃ : hs E₄ n ≅ Fs := EtaleDuality.ConstructibleTriangles.cohomologySheafCartesianIso a ha 0 n (by omega) ≪≫ (etalePullbackIdIso Λ X).app _ ≪≫ EtaleDuality.ConstructibleTriangles.cohomologySheafSingleIso Fs
  refine ⟨⟨E₁, E₃, E₄, E₅, T₁, T₂, Fs, a, h1, h3', h5, h4, h4g, ha, ⟨e₁ ≪≫ e₂.symm ≪≫ e₃⟩, fun ⟨b, hb⟩ => ⟨b, h1' b hb⟩⟩⟩
end EtaleDuality.TruncationCohomologyData
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.SheafClassLocalLift
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit EtaleDuality.ActionVanishingLimit EtaleDuality.LocalClassKilling EtaleDuality.TruncationCohomologyData
variable {Λ : Type} [Field Λ] {X S : SmallScheme₂} {P N : Set X}

theorem local_lift (x : MixedExtension Λ X P N) (hN : IsClosed N) {L₁ L₃ : D Λ X} (Tl : Tri L₁ x.A L₃) {n : ℤ} (hle : L₁.IsLE (n - 1))
    (hb : Bdd L₁) {U : SmallScheme₂} (u : U ⟶ X) [IsAffine U] (ε : EtaleHypercohomology ((derivedEtalePullback Λ u).obj L₃) n) (p : U) [Etale u] :
    ∃ (T : SmallScheme₂) (r : T ⟶ U) (_ : Etale r) (_ : IsAffine T) (xT : MixedExtension Λ T ((r ≫ u) ⁻¹' P) ((r ≫ u) ⁻¹' N)) (θ : DerivedArrowOver (r ≫ u) 0 xT.A x.A)
      (τ : EtaleHypercohomology xT.A n) (bT : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ (r ≫ u)).obj L₃) xT.A), p ∈ Set.range r ∧ xT.IsCanonicalArrow₂ x (r ≫ u) θ ∧ θ.IsCartesianOfDegree ∧
      bT.comp θ (r ≫ u) 0 (Category.id_comp _) (add_zero 0) =
        (DerivedArrowOver.cartesianArrow (r ≫ u) L₃).comp Tl.b (r ≫ u) 0 (Category.comp_id _) (zero_add 0) ∧
      (DerivedArrowOver.tr L₃ r u (r ≫ u) rfl).act ε n = bT.act τ n := by
  obtain ⟨Tu, Au⟩ := Tri.exists_pull Tl u (DerivedArrowOver.cartesianArrow u L₁) (DerivedArrowOver.cartesianArrow u x.A) (DerivedArrowOver.cartesianArrow u L₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have : IsQuasiCompactSeparated U := ⟨inferInstance, inferInstance⟩
  have hle' : ((derivedEtalePullback Λ u).obj L₁).IsLE (n - 1) := EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree u L₁) (n - 1) (n - 1) (by simp)
  obtain ⟨T, r, h1, h2, hp, h3⟩ := exists_etale_act_eq_zero_of_isLE ((derivedEtalePullback Λ u).obj L₁) ((DerivedArrowOver.cart_isCartesianOfDegree u L₁).bdd hb) (n - 1) (n + 1) (by omega)
    (Tu.c.act ε (n + 1) (by omega)) p
  have hPc := mixedExtension_isClosed x
  let t := r ≫ u
  obtain ⟨xT⟩ := nonempty_mixedExtension (Λ := Λ) (t ⁻¹' P) (t ⁻¹' N) (hPc.preimage t.continuous) (hN.preimage t.continuous)
  obtain ⟨θ, hθ, -⟩ := existsUnique_mixedExtension_arrow xT x t hN rfl rfl
  have cθ := mixedExtension_arrow_isCartesianOfDegree xT x t θ rfl rfl hθ (baseChangeAlong_etale x.k t)
  obtain ⟨TT, AT⟩ := Tri.exists_pull Tl t (DerivedArrowOver.cartesianArrow t L₁) θ (DerivedArrowOver.cartesianArrow t L₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _) cθ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  let tr₁ := DerivedArrowOver.tr L₁ r u t rfl
  let tr₃ := DerivedArrowOver.tr L₃ r u t rfl
  have hsq := lift_sq (g := 𝟙 X) (p := DerivedArrowOver.id L₃) (q := DerivedArrowOver.id L₁) (pd := tr₃) (qd := tr₁) (m := 1) (u := Tl.c) (v := Tl.c)
    (uV := TT.c) (vU := Tu.c) (cK := DerivedArrowOver.cartesianArrow t L₃) (cK' := DerivedArrowOver.cartesianArrow t L₁) (cL := DerivedArrowOver.cartesianArrow u L₃) (cL' := DerivedArrowOver.cartesianArrow u L₁)
    (rfl : r ≫ u = t) (Category.comp_id _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by simp) AT.c Au.c
    (by rw [DerivedArrowOver.comp_id]; exact DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _) (by rw [DerivedArrowOver.comp_id]; exact DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _)
  obtain ⟨ι, hι⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree r ((derivedEtalePullback Λ u).obj L₁)).bij (𝟙 _) r (Category.id_comp _) 0 0 (add_zero 0) _).2 tr₁
  have hι' : ι.comp (DerivedArrowOver.cartesianArrow r ((derivedEtalePullback Λ u).obj L₁)) r 0 (Category.id_comp _) (add_zero 0) = tr₁ := hι
  have e : TT.c.comp (tr₃.act ε n) (𝟙 _) (n + 1) (Category.id_comp _) (by omega) = 0 := by
    rw [← DerivedArrowOver.act_id_map _ _ (by omega), DerivedArrowOver.act_act TT.c tr₃ ε (Category.id_comp _) (zero_add n) (by omega) (add_zero 1), hsq,
      ← DerivedArrowOver.act_act tr₁ Tu.c ε (Category.comp_id _) (by omega : (1 : ℤ) + n = n + 1) (zero_add (n + 1)) (zero_add 1), ← hι',
      act_comp_degree_zero ι _ _ (Category.id_comp _), h3]
    exact DerivedArrowOver.act_zero _ _
  obtain ⟨τ, hτ⟩ := TT.ex₃ n (n + 1) (by omega) (done Λ T) _ e
  exact ⟨T, r, h1, h2, xT, θ, τ, TT.b, hp, hθ, cθ, AT.b, by rw [DerivedArrowOver.act_id_map _ _ (zero_add n)]; exact hτ.symm⟩

theorem sk_step (x : MixedExtension Λ X P N) (hN : IsClosed N) {P' N' : Set S} (x' : MixedExtension Λ S P' N') (g : S ⟶ X) (hP' : P' = g ⁻¹' P)
    (hN' : N' = g ⁻¹' N) (α) (hα : x'.IsCanonicalArrow₂ x g α) {K₁ K₃ L₁ L₃} (TK : Tri K₁ x'.A K₃) (TL : Tri L₁ x.A L₃)
    (α₃ : DerivedArrowOver g 0 K₃ L₃) (h : TK.b.comp α g 0 (Category.id_comp _) (add_zero 0) = α₃.comp TL.b g 0 (Category.comp_id _) (zero_add 0))
    {n : ℤ} {U : SmallScheme₂} (u : U ⟶ X) (ε : EtaleHypercohomology ((derivedEtalePullback Λ u).obj L₃) n) {T : SmallScheme₂} (r : T ⟶ U)
    (xT : MixedExtension Λ T ((r ≫ u) ⁻¹' P) ((r ≫ u) ⁻¹' N)) (θ : DerivedArrowOver (r ≫ u) 0 xT.A x.A) (τ : EtaleHypercohomology xT.A n)
    (bT : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ (r ≫ u)).obj L₃) xT.A) (hθ : xT.IsCanonicalArrow₂ x (r ≫ u) θ) (cθ : θ.IsCartesianOfDegree)
    (hbT : bT.comp θ (r ≫ u) 0 (Category.id_comp _) (add_zero 0) =
      (DerivedArrowOver.cartesianArrow (r ≫ u) L₃).comp TL.b (r ≫ u) 0 (Category.comp_id _) (zero_add 0))
    (hε : (DerivedArrowOver.tr L₃ r u (r ≫ u) rfl).act ε n = bT.act τ n) {W : SmallScheme₂} (d₀ : W ⟶ T) (hK : ClassVanishesThrough xT τ d₀)
    {V : SmallScheme₂} (a : V ⟶ S) [Etale a] (e : V ⟶ W) (d : V ⟶ U) (hd : (e ≫ d₀) ≫ r = d) (he : d ≫ u = a ≫ g)
    (α₃d : DerivedArrowOver d 0 ((derivedEtalePullback Λ a).obj K₃) ((derivedEtalePullback Λ u).obj L₃))
    (hα₃d : α₃d.comp (DerivedArrowOver.cartesianArrow u L₃) (a ≫ g) 0 he (add_zero 0) = (DerivedArrowOver.cartesianArrow a K₃).comp α₃ (a ≫ g) 0 rfl (add_zero 0)) :
    α₃d.act ε n = 0 := by
  let q := a ≫ g
  let d₁ := e ≫ d₀
  let t := r ≫ u
  have hq : d₁ ≫ t = q := by
    show d₁ ≫ t = a ≫ g
    rw [← he, ← hd]; simp only [d₁, t, Category.assoc]
  have hPc := mixedExtension_isClosed x
  have hpre : ∀ Q : Set X, q ⁻¹' Q = d₁ ⁻¹' (t ⁻¹' Q) := fun Q => by
    ext v; rw [← hq]; simp only [Set.mem_preimage, Scheme.Hom.comp_apply]
  have hpre' : ∀ Q : Set X, q ⁻¹' Q = a ⁻¹' (g ⁻¹' Q) := fun Q => by
    ext v; simp only [q, Set.mem_preimage, Scheme.Hom.comp_apply]
  obtain ⟨xV⟩ := nonempty_mixedExtension (Λ := Λ) (q ⁻¹' P) (q ⁻¹' N) (hPc.preimage q.continuous) (hN.preimage q.continuous)
  have hcN' : IsClosed N' := hN' ▸ hN.preimage g.continuous
  obtain ⟨θV, hθV, -⟩ := existsUnique_mixedExtension_arrow xV x' a hcN' (by rw [hP']; exact hpre' P) (by rw [hN']; exact hpre' N)
  have cθV := mixedExtension_arrow_isCartesianOfDegree xV x' a θV (by rw [hP']; exact hpre' P) (by rw [hN']; exact hpre' N) hθV (baseChangeAlong_etale x'.k a)
  obtain ⟨α₅, hα₅, -⟩ := existsUnique_mixedExtension_arrow xV xT d₁ (hN.preimage t.continuous) (hpre P) (hpre N)
  have h0 : α₅.act τ n = 0 := hK e d₁ rfl (hpre P) (hpre N) xV α₅ hα₅
  have hcomp1 := mixedExtension_arrow_comp xV xT x hq α₅ θ hα₅ hθ
  have hcomp2 := mixedExtension_arrow_comp xV x' x (rfl : a ≫ g = q) θV α hθV hα
  have heq : α₅.comp θ q 0 hq (add_zero 0) = θV.comp α q 0 rfl (add_zero 0) :=
    (existsUnique_mixedExtension_arrow xV x q hN rfl rfl).unique hcomp1 hcomp2
  obtain ⟨bV, hbV⟩ := (cθV.bij (𝟙 _) a (Category.id_comp _) 0 0 (add_zero 0) ((derivedEtalePullback Λ a).obj K₃)).2
    ((DerivedArrowOver.cartesianArrow a K₃).comp TK.b a 0 (Category.comp_id _) (zero_add 0))
  obtain ⟨α₃₁, h31⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree t L₃).bij d₁ q hq 0 0 (add_zero 0) ((derivedEtalePullback Λ a).obj K₃)).2
    ((DerivedArrowOver.cartesianArrow a K₃).comp α₃ q 0 rfl (add_zero 0))
  have hsq := lift_sq (cL' := DerivedArrowOver.cartesianArrow t L₃) hq rfl cθ h hbV hbT heq h31
  have hdd : α₃d = α₃₁.comp (DerivedArrowOver.tr L₃ r u t rfl) d 0 hd (add_zero 0) := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree u L₃).bij d (a ≫ g) he 0 0 (add_zero 0) _).1
    show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
    rw [hα₃d, assoc_zero α₃₁ (DerivedArrowOver.tr L₃ r u t rfl) (DerivedArrowOver.cartesianArrow u L₃) (fg := t) hd rfl he hq, DerivedArrowOver.tr_comp_cart_eq_cart]
    exact h31.symm
  rw [hdd, act_comp_degree_zero α₃₁ _ _ hd, hε, ← act_comp_degree_zero α₃₁ bT d₁ (Category.comp_id _), ← hsq,
    act_comp_degree_zero bV α₅ d₁ (Category.id_comp _), h0]
  exact DerivedArrowOver.act_zero _ _
end EtaleDuality.SheafClassLocalLift
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.TruncatedClassVanishing
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit EtaleDuality.ActionVanishingLimit EtaleDuality.LocalClassKilling EtaleDuality.TruncationCohomologyData EtaleDuality.SheafClassLocalLift
variable {Λ : Type} [Field Λ] {X S : SmallScheme₂}

section cover
variable {I : Type} [SmallCategory I] [IsCofiltered I] (G : I ⥤ SmallScheme₂) (c : Cone G) (hc : IsLimit c)
  [∀ i, IsQuasiCompactSeparated (G.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (G.map a)]
include hc
theorem fin_cover (Pd : ∀ (l : I) (W : SmallScheme₂), (W ⟶ G.obj l) → Prop)
    (h : ∀ w : c.pt, ∃ (l : I) (W : SmallScheme₂) (v : W ⟶ G.obj l) (_ : Etale v) (_ : IsAffine W),
      c.π.app l w ∈ Set.range v ∧ Pd l W v) :
    ∃ j : I, ∀ y : G.obj j, ∃ (l : I) (a : j ⟶ l) (W : SmallScheme₂) (v : W ⟶ G.obj l) (_ : Etale v),
      G.map a y ∈ Set.range v ∧ Pd l W v := by
  classical
  choose l W v he ha hr hP using h
  have hq := isQuasiCompactSeparated_limit_pt G c hc
  have : CompactSpace c.pt := hq.qc
  have hopen : ∀ w, IsOpen (c.π.app (l w) ⁻¹' Set.range (v w)) := fun w =>
    ((v w).isOpenMap.isOpen_range).preimage (c.π.app (l w)).continuous
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _ hopen (fun w _ => Set.mem_iUnion.2 ⟨w, hr w⟩)
  obtain ⟨i₀, hi₀⟩ := IsCofiltered.inf_objs_exists (T.image l)
  have hm : ∀ r : T, Nonempty (i₀ ⟶ l r.1) := fun r => hi₀ (Finset.mem_image_of_mem l r.2)
  let m : ∀ r : T, i₀ ⟶ l r.1 := fun r => (hm r).some
  have : ∀ r : T, Etale (v r.1) := fun r => he r.1
  have hcp : ∀ r : T, CompactSpace ↥(pullback (G.map (m r)) (v r.1) : SmallScheme₂) := fun r => by
    have := ha r.1
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd (G.map (m r)) (v r.1))
  have hcov : ∀ x : c.pt, ∃ r : T, c.π.app i₀ x ∈ Set.range (pullback.fst (G.map (m r)) (v r.1)) := by
    intro x
    obtain ⟨w, hw, hx⟩ : ∃ w ∈ T, x ∈ c.π.app (l w) ⁻¹' Set.range (v w) := by
      simpa using hT (Set.mem_univ x)
    obtain ⟨z, hz⟩ := hx
    refine ⟨⟨w, hw⟩, ?_⟩
    have e : G.map (m ⟨w, hw⟩) (c.π.app i₀ x) = v w z := by
      rw [hz, ← Scheme.Hom.comp_apply]
      have := c.w (m ⟨w, hw⟩)
      exact congrArg (fun q : c.pt ⟶ G.obj (l w) => q x) this
    obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ e
    exact ⟨p, hp⟩
  obtain ⟨j, a, hj⟩ := desc_cover G c hc (i := i₀) (fun r : T => pullback.fst (G.map (m r)) (v r.1)) hcov
  refine ⟨j, fun y => ?_⟩
  obtain ⟨r, p, hp⟩ := hj y
  refine ⟨l r.1, a ≫ m r, W r.1, v r.1, he r.1, ⟨pullback.snd (G.map (m r)) (v r.1) p, ?_⟩, hP r.1⟩
  have e1 := congrArg (fun q : pullback (G.map (m r)) (v r.1) ⟶ G.obj (l r.1) => q p)
    (pullback.condition (f := G.map (m r)) (g := v r.1))
  simp only [Scheme.Hom.comp_apply] at e1
  rw [← e1, hp, G.map_comp, Scheme.Hom.comp_apply]
end cover

variable {g : S ⟶ X} {K : D Λ S} {L : D Λ X} {n : ℤ}

theorem tr_map (tK : TruncationsAroundDegree K n) (tL : TruncationsAroundDegree L n) (α : DerivedArrowOver g 0 K L) :
    ∃ (α₃ : DerivedArrowOver g 0 tK.E₃ tL.E₃) (α₄ : DerivedArrowOver g 0 tK.E₄ tL.E₄) (b : (pb Λ g).obj tL.Fs ⟶ tK.Fs),
      tK.T₁.b.comp α g 0 (Category.id_comp _) (add_zero 0) = α₃.comp tL.T₁.b g 0 (Category.comp_id _) (zero_add 0) ∧
      tK.T₂.a.comp α₄ g 0 (Category.id_comp _) (add_zero 0) = α₃.comp tL.T₂.a g 0 (Category.comp_id _) (zero_add 0) ∧
      tK.a.comp (DerivedArrowOver.ofSh b) g n (Category.id_comp _) (add_zero n) = α₄.comp tL.a g n (Category.comp_id _) (zero_add n) := by
  have := tK.ge₃
  have := tL.le₁
  have := tK.ge₅
  have := tL.le₄
  have z1 : (tK.T₁.b.comp α g 0 (Category.id_comp _) (add_zero 0)).comp tL.T₁.a g 0 (Category.comp_id _) (add_zero 0) = 0 :=
    DerivedArrowOver.eq_zero_of_le _ n (n - 1) (by omega)
  obtain ⟨α₃, h3⟩ := tL.T₁.hom_pullback_exact_two g 0 tK.E₃ _ z1
  have z2 : tK.T₂.b.comp (α₃.comp tL.T₂.a g 0 (Category.comp_id _) (zero_add 0)) g 0 (Category.id_comp _) (add_zero 0) = 0 :=
    DerivedArrowOver.eq_zero_of_le _ (n + 1) n (by omega)
  obtain ⟨α₄, h4⟩ := tK.T₂.ex₂ 0 tL.E₄ _ z2
  have p : tK.a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 tK.ca
  obtain ⟨γ, hγ⟩ := (p.bij g g (Category.id_comp _) 0 n (add_zero n) _).2 (α₄.comp tL.a g n (Category.comp_id _) (zero_add n))
  obtain ⟨b, rfl⟩ := DerivedArrowOver.ofSh_bij.2 γ
  exact ⟨α₃, α₄, b, h3.symm, h4, hγ⟩

theorem ofSh_zero {A : Sh Λ S} {B : Sh Λ X} : DerivedArrowOver.ofSh (0 : (pb Λ g).obj B ⟶ A) = 0 := by
  have := DerivedArrowOver.ofSh_add (0 : (pb Λ g).obj B ⟶ A) 0
  simpa using this

theorem tr_zero (tK : TruncationsAroundDegree K n) (tL : TruncationsAroundDegree L n) (α₄ : DerivedArrowOver g 0 tK.E₄ tL.E₄) (b : (pb Λ g).obj tL.Fs ⟶ tK.Fs)
    (h : tK.a.comp (DerivedArrowOver.ofSh b) g n (Category.id_comp _) (add_zero n) = α₄.comp tL.a g n (Category.comp_id _) (zero_add n))
    (hb : b = 0) : α₄ = 0 := by
  subst hb
  rw [ofSh_zero, DerivedArrowOver.comp_zero] at h
  apply (tL.ca.bij g g (Category.comp_id _) 0 n (zero_add n) _).1
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [← h]
  simp

theorem sec_zero (tK : TruncationsAroundDegree K n) (tL : TruncationsAroundDegree L n) (α₃ : DerivedArrowOver g 0 tK.E₃ tL.E₃) (α₄ : DerivedArrowOver g 0 tK.E₄ tL.E₄)
    (b : (pb Λ g).obj tL.Fs ⟶ tK.Fs)
    (h2 : tK.T₂.a.comp α₄ g 0 (Category.id_comp _) (add_zero 0) = α₃.comp tL.T₂.a g 0 (Category.comp_id _) (zero_add 0))
    (h3 : tK.a.comp (DerivedArrowOver.ofSh b) g n (Category.id_comp _) (add_zero n) = α₄.comp tL.a g n (Category.comp_id _) (zero_add n))
    {U : SmallScheme₂} (u : U ⟶ X) (aU : DerivedArrowOver (𝟙 U) n ((derivedEtalePullback Λ u).obj tL.E₄) ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj tL.Fs)))
    (haU : aU.comp (DerivedArrowOver.cartesianArrow u _) u n (Category.id_comp _) (add_zero n) =
      (DerivedArrowOver.cartesianArrow u tL.E₄).comp tL.a u n (Category.comp_id _) (zero_add n))
    (t₂U : DerivedArrowOver (𝟙 U) 0 ((derivedEtalePullback Λ u).obj tL.E₃) ((derivedEtalePullback Λ u).obj tL.E₄))
    (ht₂U : t₂U.comp (DerivedArrowOver.cartesianArrow u tL.E₄) u 0 (Category.id_comp _) (add_zero 0) =
      (DerivedArrowOver.cartesianArrow u tL.E₃).comp tL.T₂.a u 0 (Category.comp_id _) (zero_add 0))
    (c₀ : EtaleHypercohomology ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj tL.Fs)) 0) {V : SmallScheme₂} (a : V ⟶ S) (d : V ⟶ U) (he : d ≫ u = a ≫ g)
    (hk : ∀ α₃d : DerivedArrowOver d 0 ((derivedEtalePullback Λ a).obj tK.E₃) ((derivedEtalePullback Λ u).obj tL.E₃),
      α₃d.comp (DerivedArrowOver.cartesianArrow u tL.E₃) (a ≫ g) 0 he (add_zero 0) = (DerivedArrowOver.cartesianArrow a tK.E₃).comp α₃ (a ≫ g) 0 rfl (add_zero 0) →
      α₃d.act (t₂U.act (aU.act c₀ n (add_zero n)) n (zero_add n)) n (zero_add n) = 0)
    (φ : DerivedArrowOver d 0 ((derivedEtalePullback Λ a).obj ((singleTerm₂ Λ S).obj tK.Fs)) ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj tL.Fs)))
    (hφ : φ.comp (DerivedArrowOver.cartesianArrow u _) (a ≫ g) 0 he (add_zero 0) = (DerivedArrowOver.cartesianArrow a _).comp (DerivedArrowOver.ofSh b) (a ≫ g) 0 rfl (add_zero 0)) :
    φ.act c₀ 0 (add_zero 0) = 0 := by
  obtain ⟨Ta, Aa⟩ := Tri.exists_pull tK.T₂ a (DerivedArrowOver.cartesianArrow a tK.E₄) (DerivedArrowOver.cartesianArrow a tK.E₃) (DerivedArrowOver.cartesianArrow a tK.E₅)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨aV, haV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a ((singleTerm₂ Λ S).obj tK.Fs)).bij (𝟙 _) a (Category.id_comp _) n n (add_zero n)
    ((derivedEtalePullback Λ a).obj tK.E₄)).2 ((DerivedArrowOver.cartesianArrow a tK.E₄).comp tK.a a n (Category.comp_id _) (zero_add n))
  have haV' : aV.comp (DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ S).obj tK.Fs)) a n (Category.id_comp _) (add_zero n) =
      (DerivedArrowOver.cartesianArrow a tK.E₄).comp tK.a a n (Category.comp_id _) (zero_add n) := haV
  have cV : aV.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero n)
    (haV'.symm ▸ DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) tK.ca _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pV : aV.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 cV
  obtain ⟨α₄d, h4d⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree u tL.E₄).bij d (a ≫ g) he 0 0 (add_zero 0) ((derivedEtalePullback Λ a).obj tK.E₄)).2
    ((DerivedArrowOver.cartesianArrow a tK.E₄).comp α₄ (a ≫ g) 0 rfl (add_zero 0))
  obtain ⟨α₃d, h3d⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree u tL.E₃).bij d (a ≫ g) he 0 0 (add_zero 0) ((derivedEtalePullback Λ a).obj tK.E₃)).2
    ((DerivedArrowOver.cartesianArrow a tK.E₃).comp α₃ (a ≫ g) 0 rfl (add_zero 0))
  have sq1 := lift_sq he rfl (DerivedArrowOver.cart_isCartesianOfDegree u ((singleTerm₂ Λ X).obj tL.Fs)) h3 haV' haU hφ h4d
  have sq2 := lift_sq he rfl (DerivedArrowOver.cart_isCartesianOfDegree u tL.E₄) h2 Aa.a ht₂U h4d h3d
  have hZ : Ta.a.comp (aV.act (φ.act c₀ 0 (add_zero 0)) n (add_zero n)) (𝟙 _) n (Category.id_comp _) (zero_add n) = 0 := by
    rw [← DerivedArrowOver.act_id_map _ _ (zero_add n),
      DerivedArrowOver.act_act aV φ c₀ (Category.id_comp _) (add_zero 0) (add_zero n) (add_zero n), sq1,
      ← DerivedArrowOver.act_act α₄d aU c₀ (Category.comp_id _) (add_zero n) (zero_add n) (zero_add n),
      ← act_comp_degree_zero Ta.a α₄d d (Category.id_comp _), sq2, act_comp_degree_zero α₃d t₂U d (Category.comp_id _)]
    exact hk α₃d h3d
  obtain ⟨y, hy⟩ := Ta.ex₁ (n - 1) n (by omega) (done Λ V) _ hZ
  have := tK.ge₅
  have hge : ((derivedEtalePullback Λ a).obj tK.E₅).IsGE (n + 1) := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree a tK.E₅) (n + 1) (n + 1) (by simp)
  have hy0 : y = 0 := DerivedArrowOver.eq_zero_of_le y (n + 1) 0 (by omega)
  rw [hy0] at hy
  apply (pV.acyc 0 n (add_zero n)).1
  show aV.act _ n _ = aV.act _ n _
  rw [DerivedArrowOver.act_zero, ← hy]
  simp
end EtaleDuality.TruncatedClassVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.LocalTruncatedClass
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit EtaleDuality.ActionVanishingLimit EtaleDuality.LocalClassKilling EtaleDuality.TruncationCohomologyData EtaleDuality.SheafClassLocalLift EtaleDuality.TruncatedClassVanishing
variable {Λ : Type} [Field Λ] {X : SmallScheme₂} {P N : Set X}
variable {I : Type} [SmallCategory I] [IsCofiltered I]

theorem qs_isAffineHom_pullback_diagram {T : SmallScheme₂} [IsAffine T] [IsQuasiCompactSeparated X] (t : T ⟶ X) (F : I ⥤ Over X) [∀ i, IsQuasiCompactSeparated (F.obj i).left]
    [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left] :
    (∀ i, IsQuasiCompactSeparated ((F ⋙ Over.pullback t).obj i).left) ∧
      ∀ {i j} (a : i ⟶ j), IsAffineHom ((F ⋙ Over.pullback t).map a).left := by
  have hta : IsAffineHom t := affHom_of_affine4b t
  have hfa : ∀ i, IsAffineHom (pullback.fst (F.obj i).hom t) := fun i => by
    rw [← pullbackSymmetry_hom_comp_snd]
    have := isAffineHom_pullback_snd t (F.obj i).hom hta
    infer_instance
  refine ⟨fun i => ?_, fun {i j} a => ?_⟩
  · have := hfa i
    exact isQuasiCompactSeparated_of_isAffineHom (pullback.fst (F.obj i).hom t)
  · have := hfa i
    have := hfa j
    have e : ((F ⋙ Over.pullback t).map a).left ≫ pullback.fst (F.obj j).hom t =
        pullback.fst (F.obj i).hom t ≫ (F.map a).left := pullback.lift_fst _ _ _
    have : IsAffineHom (((F ⋙ Over.pullback t).map a).left ≫ pullback.fst (F.obj j).hom t) := by rw [e]; infer_instance
    have : IsSeparated (pullback.fst (F.obj j).hom t) := IsSeparated.of_isAffineHom _
    exact IsAffineHom.of_comp _ (pullback.fst (F.obj j).hom t)

theorem isZero_mixedExtension_pullback_limit (hPc : IsClosed P) (hN : IsClosed N) {T : SmallScheme₂} (t : T ⟶ X) [Etale t] {F : I ⥤ Over X} (c : Cone F)
    (y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N)) (hy : IsZero y.A) :
    ∃ y' : MixedExtension Λ ((Over.pullback t).mapCone c).pt.left (((Over.pullback t).mapCone c).pt.hom ⁻¹' (t ⁻¹' P))
      (((Over.pullback t).mapCone c).pt.hom ⁻¹' (t ⁻¹' N)), IsZero y'.A := by
  let c' := (Over.pullback t).mapCone c
  let fC : c'.pt.left ⟶ c.pt.left := pullback.fst c.pt.hom t
  let sC : c'.pt.left ⟶ T := pullback.snd c.pt.hom t
  have hfs : fC ≫ c.pt.hom = sC ≫ t := pullback.condition
  have hset : ∀ Q : Set X, sC ⁻¹' (t ⁻¹' Q) = fC ⁻¹' (c.pt.hom ⁻¹' Q) := fun Q => by
    ext v
    have := congrArg (fun m : c'.pt.left ⟶ X => m v) hfs
    simp only [Scheme.Hom.comp_apply] at this
    simp only [Set.mem_preimage, this]
  obtain ⟨y'⟩ := nonempty_mixedExtension (Λ := Λ) (c'.pt.hom ⁻¹' (t ⁻¹' P)) (c'.pt.hom ⁻¹' (t ⁻¹' N))
    ((hPc.preimage t.continuous).preimage c'.pt.hom.continuous) ((hN.preimage t.continuous).preimage c'.pt.hom.continuous)
  obtain ⟨αy, hαy, -⟩ := existsUnique_mixedExtension_arrow y' y fC (hN.preimage c.pt.hom.continuous) (hset P) (hset N)
  have hfe : Etale fC := inferInstanceAs (Etale (pullback.fst c.pt.hom t))
  have cy : αy.IsCartesianOfDegree := mixedExtension_arrow_isCartesianOfDegree y' y fC αy (hset P) (hset N) hαy (baseChangeAlong_etale y.k fC)
  exact ⟨y', zero_of_cart' αy cy hy⟩

theorem qs_mixedExtension_open_preimage [IsQuasiCompactSeparated X] (x : MixedExtension Λ X P N) [IsQuasiCompactSeparated x.V] {T : SmallScheme₂} [IsAffine T] (t : T ⟶ X) (xT : MixedExtension Λ T (t ⁻¹' P) (t ⁻¹' N)) :
    IsQuasiCompactSeparated xT.V := by
  obtain ⟨g₀, wg⟩ := exists_base xT x t rfl
  have sq := base_isPullback xT x t rfl wg
  have hta : IsAffineHom t := affHom_of_affine4b t
  have : IsAffineHom g₀ := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip hta
  exact isQuasiCompactSeparated_of_isAffineHom g₀

def TruncatedClassLiftsVanishing (x : MixedExtension Λ X P N) {L₁ L₃ : D Λ X} (Tl : Tri L₁ x.A L₃) {U : SmallScheme₂} (u : U ⟶ X) {n : ℤ} (ε : EtaleHypercohomology ((derivedEtalePullback Λ u).obj L₃) n)
    {W : SmallScheme₂} (q₀ : W ⟶ U) : Prop :=
  ∃ (T : SmallScheme₂) (r : T ⟶ U) (xT : MixedExtension Λ T ((r ≫ u) ⁻¹' P) ((r ≫ u) ⁻¹' N)) (θ : DerivedArrowOver (r ≫ u) 0 xT.A x.A) (τ : EtaleHypercohomology xT.A n)
    (bT : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ (r ≫ u)).obj L₃) xT.A) (d₀ : W ⟶ T), xT.IsCanonicalArrow₂ x (r ≫ u) θ ∧ θ.IsCartesianOfDegree ∧
    bT.comp θ (r ≫ u) 0 (Category.id_comp _) (add_zero 0) =
      (DerivedArrowOver.cartesianArrow (r ≫ u) L₃).comp Tl.b (r ≫ u) 0 (Category.comp_id _) (zero_add 0) ∧
    (DerivedArrowOver.tr L₃ r u (r ≫ u) rfl).act ε n = bT.act τ n ∧ ClassVanishesThrough xT τ d₀ ∧ d₀ ≫ r = q₀

theorem exists_etale_truncatedClassLiftsVanishing [IsQuasiCompactSeparated X] (x : MixedExtension Λ X P N) [IsQuasiCompactSeparated x.V] (hN : IsClosed N) (F : I ⥤ Over X) (c : Cone F) (hc : IsLimit c)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N)) (hy : IsZero y.A) {L₁ L₃ : D Λ X} (Tl : Tri L₁ x.A L₃) {n : ℤ}
    (hle : L₁.IsLE (n - 1)) (hb : Bdd L₁) {U : SmallScheme₂} (u : U ⟶ X) [IsAffine U] [Etale u] (ε : EtaleHypercohomology ((derivedEtalePullback Λ u).obj L₃) n)
    (w : ((Over.pullback u).mapCone c).pt.left) :
    ∃ (l : I) (W : SmallScheme₂) (v : W ⟶ ((F ⋙ Over.pullback u).obj l).left) (_ : Etale v) (_ : IsAffine W),
      (((Over.pullback u).mapCone c).π.app l).left w ∈ Set.range v ∧
      TruncatedClassLiftsVanishing x Tl u ε (v ≫ ((F ⋙ Over.pullback u).obj l).hom) := by
  obtain ⟨T, r, h1, h2, xT, θ, τ, bT, ⟨p', hp'⟩, hθ, cθ, hbT, hε⟩ := local_lift x hN Tl hle hb u ε (pullback.snd c.pt.hom u w)
  let t := r ≫ u
  have hPc := mixedExtension_isClosed x
  have : IsQuasiCompactSeparated T := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated xT.V := qs_mixedExtension_open_preimage x t xT
  obtain ⟨i1, i2⟩ := qs_isAffineHom_pullback_diagram t F
  let FT := F ⋙ Over.pullback t
  let cT := (Over.pullback t).mapCone c
  have hcT : IsLimit cT := isLimitOfPreserves (Over.pullback t) hc
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (FT.map a).left := i2
  obtain ⟨yT, hyT⟩ := isZero_mixedExtension_pullback_limit hPc hN t c y hy
  let fT : pullback c.pt.hom t ⟶ c.pt.left := pullback.fst c.pt.hom t
  let sT : pullback c.pt.hom t ⟶ T := pullback.snd c.pt.hom t
  have hT : fT ≫ c.pt.hom = sT ≫ r ≫ u := pullback.condition
  let M : pullback c.pt.hom t ⟶ pullback c.pt.hom u := pullback.lift fT (sT ≫ r) (by rw [hT, Category.assoc])
  have sq : IsPullback M sT (pullback.snd c.pt.hom u) r := by
    refine IsPullback.of_right (h₁₂ := pullback.fst c.pt.hom u) (h₂₂ := u) (v₁₃ := c.pt.hom) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback c.pt.hom u)
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback c.pt.hom t
  obtain ⟨wT, hw1, hw2⟩ := Scheme.exists_preimage_of_isPullback sq w p' hp'.symm
  obtain ⟨l, W, v₀, e0, a0, ⟨z, hz⟩, hk⟩ := core2 xT (hN.preimage t.continuous) FT cT hcT yT hyT τ wT
  let hl := (F.obj l).hom
  let fTl : pullback hl t ⟶ (F.obj l).left := pullback.fst hl t
  let sTl : pullback hl t ⟶ T := pullback.snd hl t
  have hTl : fTl ≫ hl = sTl ≫ r ≫ u := pullback.condition
  let ml : pullback hl t ⟶ pullback hl u := pullback.lift fTl (sTl ≫ r) (by rw [hTl, Category.assoc])
  have : Etale t := inferInstance
  have hm : Etale ml := by
    have : Etale (ml ≫ pullback.fst hl u) := by
      rw [pullback.lift_fst]
      exact inferInstanceAs (Etale (pullback.fst hl t))
    exact Etale.of_comp ml (pullback.fst hl u)
  have hm' : Etale (X := (FT.obj l).left) (Y := ((F ⋙ Over.pullback u).obj l).left) ml := hm
  have e0' : Etale (X := W) (Y := pullback hl t) v₀ := e0
  refine ⟨l, W, v₀ ≫ ml, inferInstance, a0, ⟨z, ?_⟩, T, r, xT, θ, τ, bT, v₀ ≫ (FT.obj l).hom, hθ, cθ, hbT, hε, hk, ?_⟩
  · have e : (cT.π.app l).left ≫ ml = M ≫ (((Over.pullback u).mapCone c).π.app l).left := by
      apply pullback.hom_ext
      · have a1 : ml ≫ pullback.fst hl u = fTl := pullback.lift_fst _ _ _
        have a2 : (cT.π.app l).left ≫ fTl = fT ≫ (c.π.app l).left := pullback.lift_fst _ _ _
        have a3 : (((Over.pullback u).mapCone c).π.app l).left ≫ pullback.fst hl u =
            pullback.fst c.pt.hom u ≫ (c.π.app l).left := pullback.lift_fst _ _ _
        have a4 : M ≫ pullback.fst c.pt.hom u = fT := pullback.lift_fst _ _ _
        rw [Category.assoc, a1, a2, Category.assoc, a3, ← Category.assoc, a4]
      · have a1 : ml ≫ pullback.snd hl u = sTl ≫ r := pullback.lift_snd _ _ _
        have a2 : (cT.π.app l).left ≫ sTl = sT := pullback.lift_snd _ _ _
        have a3 : (((Over.pullback u).mapCone c).π.app l).left ≫ pullback.snd hl u = pullback.snd c.pt.hom u :=
          pullback.lift_snd _ _ _
        have a4 : M ≫ pullback.snd c.pt.hom u = sT ≫ r := pullback.lift_snd _ _ _
        rw [Category.assoc, a1, ← Category.assoc, a2, Category.assoc, a3, a4]
    have e2 := congrArg (fun m : pullback c.pt.hom t ⟶ _ => m wT) e
    simp only [Scheme.Hom.comp_apply] at e2
    rw [Scheme.Hom.comp_apply, hz]
    exact e2.trans (congrArg _ hw1)
  · have a1 : ml ≫ pullback.snd hl u = sTl ≫ r := pullback.lift_snd _ _ _
    show (v₀ ≫ sTl) ≫ r = (v₀ ≫ ml) ≫ pullback.snd hl u
    rw [Category.assoc, Category.assoc, a1]
end EtaleDuality.LocalTruncatedClass
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace LevelwiseVanishing
open EtaleDuality.MixedExtensionArrowUniqueness EtaleDuality.MixedExtensionArrowComp EtaleDuality.ClassDiesInLimit EtaleDuality.ActionVanishingLimit EtaleDuality.LocalClassKilling EtaleDuality.TruncationCohomologyData EtaleDuality.SheafClassLocalLift EtaleDuality.TruncatedClassVanishing EtaleDuality.LocalTruncatedClass
variable {Λ : Type} [Field Λ] {X : SmallScheme₂} {P N : Set X}
variable {I : Type} [SmallCategory I] [IsCofiltered I]

theorem cons_of_iso {F G : Sh Λ X} (e : F ≅ G) (hF : Cons F) : Cons G := by
  obtain ⟨U, hU, s, hs⟩ := hF
  refine ⟨U, hU, e.hom.hom.app (op U) s, fun H a ha => ?_⟩
  have h1 : e.hom ≫ a = 0 := hs H _ ha
  have h2 := congrArg (e.inv ≫ ·) h1
  simpa using h2

theorem level [IsQuasiCompactSeparated X] (x : MixedExtension Λ X P N) [IsQuasiCompactSeparated x.V] (hN : IsClosed N) (F : I ⥤ Over X) (c : Cone F) (hc : IsLimit c)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (y : MixedExtension Λ c.pt.left (c.pt.hom ⁻¹' P) (c.pt.hom ⁻¹' N)) (hy : IsZero y.A) (n : ℤ) (hC : Cons (hs x.A n)) :
    ∃ j : I, ∀ ⦃S : SmallScheme₂⦄ (f : S ⟶ (F.obj j).left) (g : S ⟶ X), f ≫ (F.obj j).hom = g → ∀ ⦃P' N' : Set S⦄, P' = g ⁻¹' P →
      N' = g ⁻¹' N → ∀ (x' : MixedExtension Λ S P' N') (α), x'.IsCanonicalArrow₂ x g α → StalkCohomologyZeroAt α n := by
  obtain ⟨tL⟩ := exists_tr x.A n
  obtain ⟨eF⟩ := tL.e
  obtain ⟨U, hUa, s, hgen⟩ := EtaleDuality.FiniteEtaleCoverSections.affine_of_cons tL.Fs (cons_of_iso eF hC)
  obtain ⟨aU, haU⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh U) ((singleTerm₂ Λ X).obj tL.Fs)).bij (𝟙 _) (eh U) (Category.id_comp _) n n (add_zero n)
    ((derivedEtalePullback Λ (eh U)).obj tL.E₄)).2 ((DerivedArrowOver.cartesianArrow (eh U) tL.E₄).comp tL.a (eh U) n (Category.comp_id _) (zero_add n))
  obtain ⟨t₂U, ht₂U⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh U) tL.E₄).bij (𝟙 _) (eh U) (Category.id_comp _) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ (eh U)).obj tL.E₃)).2 ((DerivedArrowOver.cartesianArrow (eh U) tL.E₃).comp tL.T₂.a (eh U) 0 (Category.comp_id _) (zero_add 0))
  let c₀ := (etSec tL.Fs U).symm s
  let ε := t₂U.act (aU.act c₀ n (add_zero n)) n (zero_add n)
  have hb₁ := tL.bd ⟨0, (mixedExtension_degree_bounds x).2.2.2⟩
  obtain ⟨i1, i2⟩ := qs_isAffineHom_pullback_diagram (eh U) F
  let FU := F ⋙ Over.pullback (eh U)
  let cU := (Over.pullback (eh U)).mapCone c
  have hcU : IsLimit cU := isLimitOfPreserves (Over.pullback (eh U)) hc
  let GU := FU ⋙ Over.forget U.left
  let cG := (Over.forget U.left).mapCone cU
  have hcG : IsLimit cG := isLimit_forget FU cU hcU
  have : ∀ i, IsQuasiCompactSeparated (GU.obj i) := i1
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (GU.map a) := fun a => i2 a
  obtain ⟨j, hj⟩ := fin_cover GU cG hcG
    (fun l W v => TruncatedClassLiftsVanishing x tL.T₁ (eh U) ε (show W ⟶ U.left from v ≫ (FU.obj l).hom))
    (fun w => exists_etale_truncatedClassLiftsVanishing x hN F c hc y hy tL.T₁ tL.le₁ hb₁ (eh U) ε w)
  refine ⟨j, fun S f g hg P' N' hP hN' x' α hα => ?_⟩
  obtain ⟨tK⟩ := exists_tr x'.A n
  obtain ⟨α₃, α₄, b, h1, h2, h3⟩ := tr_map tK tL α
  have hb : b = 0 := by
    have hsec : (((etalePullbackPushAdj Λ g).homEquiv _ _ b).hom.app (op U)) s = 0 := by
      refine lb_zero_of_local tK.Fs (U := (bcE g).obj U) _ fun pS => ?_
      let fs : ((bcE g).obj U).left ⟶ U.left := etaleBaseChangeFst g U
      let es : ((bcE g).obj U).left ⟶ S := eh ((bcE g).obj U)
      have hsq : fs ≫ eh U = es ≫ g := (etaleBaseChange_isPullback g U).w
      have e1 : (es ≫ f) ≫ (F.obj j).hom = fs ≫ eh U := by rw [Category.assoc, hg, hsq]
      let yj : ((bcE g).obj U).left ⟶ GU.obj j := pullback.lift (es ≫ f) fs e1
      obtain ⟨l, a, W, v, hev, ⟨z, hz⟩, T, r, xT, θ, τ, bT, d₀, hθ, cθ, hbT, hε, hK, hd₀⟩ := hj (yj pS)
      let yl := yj ≫ GU.map a
      let fV := pullback.fst yl v
      let sV := pullback.snd yl v
      have hvc : fV ≫ yl = sV ≫ v := pullback.condition
      have : Etale (fV ≫ es) := inferInstance
      let Va := fV ≫ es
      let d := fV ≫ fs
      have he : d ≫ eh U = Va ≫ g := by simp only [d, Va, Category.assoc, hsq]
      have hdd : (sV ≫ d₀) ≫ r = d := by
        have a1 : yj ≫ pullback.snd (F.obj j).hom (eh U) = fs := pullback.lift_snd _ _ _
        have a2 : GU.map a ≫ pullback.snd (F.obj l).hom (eh U) = pullback.snd (F.obj j).hom (eh U) := Over.w (FU.map a)
        have a3 : yl ≫ pullback.snd (F.obj l).hom (eh U) = fs :=
          (Category.assoc yj _ _).trans ((congrArg (yj ≫ ·) a2).trans a1)
        have a4 : (fV ≫ yl) ≫ pullback.snd (F.obj l).hom (eh U) = fV ≫ fs :=
          (Category.assoc fV _ _).trans (congrArg (fV ≫ ·) a3)
        have a5 : (sV ≫ v) ≫ pullback.snd (F.obj l).hom (eh U) = fV ≫ fs :=
          (congrArg (· ≫ pullback.snd (F.obj l).hom (eh U)) hvc.symm).trans a4
        exact (Category.assoc sV d₀ r).trans ((congrArg (sV ≫ ·) hd₀).trans ((Category.assoc sV v _).symm.trans a5))
      let V' : S.Etale := Scheme.Etale.mk Va
      obtain ⟨φ, hφ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh U) ((singleTerm₂ Λ X).obj tL.Fs)).bij d (Va ≫ g) he 0 0 (add_zero 0)
        ((derivedEtalePullback Λ Va).obj ((singleTerm₂ Λ S).obj tK.Fs))).2 ((DerivedArrowOver.cartesianArrow Va _).comp (DerivedArrowOver.ofSh b) (Va ≫ g) 0 rfl (add_zero 0))
      have hφ' : φ.comp (DerivedArrowOver.cartesianArrow (eh U) _) (Va ≫ g) 0 he (add_zero 0) =
          (DerivedArrowOver.cartesianArrow Va _).comp (DerivedArrowOver.ofSh b) (Va ≫ g) 0 rfl (add_zero 0) := hφ
      have h0 : φ.act c₀ 0 (add_zero 0) = 0 := sec_zero tK tL α₃ α₄ b h2 h3 (eh U) aU haU t₂U ht₂U c₀ Va d he
        (fun α₃d hd => sk_step x hN x' g hP hN' α hα tK.T₁ tL.T₁ α₃ h1 (eh U) ε r xT θ τ bT hθ cθ hbT hε d₀ hK Va sV d hdd he α₃d hd)
        φ hφ'
      have key := etSec_arrow b V' U d he φ hφ' c₀
      have hs0 : etSec tL.Fs U c₀ = s := (etSec tL.Fs U).apply_symm_apply s
      have key' := key.symm.trans ((congrArg (etSec tK.Fs V') h0).trans (map_zero _))
      rw [hs0] at key'
      have hl : (etaleBaseChange_isPullback g U).lift d (eh V') he = fV := by
        apply (etaleBaseChange_isPullback g U).hom_ext
        · exact (etaleBaseChange_isPullback g U).lift_fst _ _ _
        · exact (etaleBaseChange_isPullback g U).lift_snd _ _ _
      obtain ⟨pV, hpV, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := yl) (g := v) pS z hz.symm
      refine ⟨V', etaleHomMk (V := (bcE g).obj U) ((etaleBaseChange_isPullback g U).lift d (eh V') he) ((etaleBaseChange_isPullback g U).lift_snd _ _ _),
        ⟨pV, ?_⟩, key'⟩
      show ((etaleBaseChange_isPullback g U).lift d (eh V') he) pV = pS
      rw [hl]
      exact hpV
    have h1' : (etalePullbackPushAdj Λ g).homEquiv _ _ b = 0 := hgen _ _ hsec
    apply ((etalePullbackPushAdj Λ g).homEquiv _ _).injective
    rw [h1', Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, Limits.comp_zero]
  have h4 := tr_zero tK tL α₄ b h3 hb
  exact stalkCohomologyZero_of_truncGE tK.T₁ tL.T₁ α α₃ h1 n tK.le₁ (stalkCohomologyZero_of_truncLE tK.T₂ tL.T₂ α₃ α₄ h2 n tL.ge₅ (h4 ▸ stalkCohomologyZeroAt_zero n))
end LevelwiseVanishing

theorem stTow (Λ : Type) [Field Λ] : StTow Λ := by
  intro X _ P N x _ hN hC I _ _ F c hc hq ha y hy
  have : ∀ i, IsQuasiCompactSeparated (F.obj i).left := hq
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left := fun a => ha a
  obtain ⟨⟨a, b, h1, h2⟩, hcons⟩ := hC
  classical
  choose j hj using fun n : ℤ => LevelwiseVanishing.level x hN F c hc y hy n (hcons n)
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists ((Finset.Icc a b).image j)
  refine ⟨i, fun x' α hα yy β hβ n cc => ?_⟩
  by_cases hn : n ∈ Finset.Icc a b
  · obtain ⟨m⟩ := hi (Finset.mem_image_of_mem j hn)
    exact hj n (F.map m).left (F.obj i).hom (Over.w (F.map m)) rfl rfl x' α hα yy β hβ cc
  · have hz : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (yy.x ≫ (F.obj i).hom)).obj x.A) n) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have hge : ((derivedEtalePullback Λ (yy.x ≫ (F.obj i).hom)).obj x.A).IsGE a :=
          EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree (yy.x ≫ (F.obj i).hom) x.A) a a (by simp)
        exact (isGE_iff_hypercohomology _ a).1 hge n hn
      · have hle : ((derivedEtalePullback Λ (yy.x ≫ (F.obj i).hom)).obj x.A).IsLE b :=
          EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree (yy.x ≫ (F.obj i).hom) x.A) b b (by simp)
        exact (isLE_iff_hypercohomology _ b).1 hle n hn
    rw [Subsingleton.elim cc 0]
    exact DerivedArrowOver.act_zero _ _
end EtaleDuality
end
end
