import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Defs
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

def SuppSt (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] : Prop :=
  ∀ {e : ℕ}, (∀ e' ≤ e, AV Λ e') → ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ (X : SmallScheme₂) [IsAffine X]
    (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (G : Sh Λ X),
    (∀ x : GPt X, ¬ TranscendenceDegreeLEOn f {x.pt} e → IsZero ((derivedEtalePullback Λ x.x).obj ((singleTerm₂ Λ X).obj G))) → ∀ (n : ℤ), (e : ℤ) < n →
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj G) n)

theorem DerivedArrowOver.IsCartesianOfDegree.isZero {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree)
    (hK : IsZero K) : IsZero ((derivedEtalePullback Λ f).obj L) := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := h
  exact IsZero.of_iso ((shiftFunctor (D Λ X) n).map_isZero hK) (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧))

theorem cohomology_eq_zero_of_isGE (K : D Λ X) (a n : ℤ) [K.IsGE a] (h : n < a) (c : EtaleHypercohomology K n) : c = 0 :=
  DerivedArrowOver.eq_zero_of_le c a 0 (by omega)

theorem subsingleton_cohomology_of_isGE (K : D Λ X) (a n : ℤ) [K.IsGE a] (h : n < a) : Subsingleton (EtaleHypercohomology K n) :=
  ⟨fun c c' => (cohomology_eq_zero_of_isGE K a n h c).trans (cohomology_eq_zero_of_isGE K a n h c').symm⟩

theorem sub_of_all_zero {M : Type*} [Zero M] (h : ∀ c : M, c = 0) : Subsingleton M :=
  ⟨fun c c' => (h c).trans (h c').symm⟩

theorem subsingleton_cohomology_triangle_middle {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (n : ℤ) (h₁ : Subsingleton (EtaleHypercohomology K₁ n))
    (h₃ : Subsingleton (EtaleHypercohomology K₃ n)) : Subsingleton (EtaleHypercohomology K₂ n) := by
  refine sub_of_all_zero fun x => ?_
  obtain ⟨y, hy⟩ := T.ex₂ n _ x (Subsingleton.elim _ _)
  rw [← hy, Subsingleton.elim y 0]
  simp

theorem subsingleton_cohomology_triangle_third {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (n : ℤ) (h₁ : Subsingleton (EtaleHypercohomology K₁ (n + 1)))
    (h₂ : Subsingleton (EtaleHypercohomology K₂ n)) : Subsingleton (EtaleHypercohomology K₃ n) := by
  refine sub_of_all_zero fun x => ?_
  obtain ⟨y, hy⟩ := T.ex₃ n (n + 1) (by omega) _ x (Subsingleton.elim _ _)
  rw [← hy, Subsingleton.elim y 0]
  simp

theorem subsingleton_cohomology_triangle_first {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (n : ℤ) (h₃ : Subsingleton (EtaleHypercohomology K₃ (n - 1)))
    (h₂ : Subsingleton (EtaleHypercohomology K₂ n)) : Subsingleton (EtaleHypercohomology K₁ n) := by
  refine sub_of_all_zero fun x => ?_
  obtain ⟨y, hy⟩ := T.ex₁ (n - 1) n (by omega) _ x (Subsingleton.elim _ _)
  rw [← hy, Subsingleton.elim y 0]
  simp


section asm
variable {l k : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem asm [Coef Λ l k] (hl : (l : κ) ≠ 0) [IsAffine Y] (f : Y ⟶ Sp κ) [LocallyOfFiniteType f] (d : ℕ) (hd : 2 ≤ d)
    (hAV : ∀ e < d, AV Λ e) (hsupp : SuppSt Λ) (hTD : TranscendenceDegreeLEOn f Set.univ (d - 1)) :
    ∀ (b : ℕ) (M : D Λ Y), b ≤ d → M.IsGE 0 → M.IsLE b →
      (∀ x : GPt Y, x.Small → ∀ e : ℕ, ¬ TranscendenceDegreeLEOn f {x.pt} e → ((derivedEtalePullback Λ x.x).obj M).IsLE (max 1 ((d : ℤ) - 1 - e))) →
      ∀ n : ℤ, (d : ℤ) < n → Subsingleton (EtaleHypercohomology M n) := by
  intro b
  induction b with
  | zero =>
    intro M _ hM0 hMb _ n hn
    have : M.IsLE 1 := DerivedCategory.TStructure.t.isLE_of_le M ((0 : ℕ) : ℤ) 1 (by simp)
    exact subsingleton_HH_of_sheaf_vanishing ((d - 1 : ℕ) : ℤ) (fun F m hm => hAV (d - 1) (by omega) κ hl Y f hTD F m hm) M ⟨0, hM0⟩ 1 n
      (by omega)
  | succ b ih =>
    intro M hbd hM0 hMb hst n hn
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact subsingleton_HH_of_sheaf_vanishing ((d - 1 : ℕ) : ℤ) (fun F m hm => hAV (d - 1) (by omega) κ hl Y f hTD F m hm) M ⟨0, hM0⟩
        ((0 + 1 : ℕ) : ℤ) n (by omega)
    obtain ⟨K₁, K₃, T, h1le, h3ge, h1ge, h3le⟩ := exists_trunc M (b : ℤ)
    have hK₁0 : K₁.IsGE 0 := h1ge 0 hM0
    have hK₃le : K₃.IsLE ((b + 1 : ℕ) : ℤ) := h3le _ hMb
    have h3ge' : K₃.IsGE ((b + 1 : ℕ) : ℤ) := by push_cast; exact h3ge
    have key : ∀ x : GPt Y, x.Small → ∀ e : ℕ, ¬ TranscendenceDegreeLEOn f {x.pt} e →
        ((derivedEtalePullback Λ x.x).obj K₁).IsLE (max 1 ((d : ℤ) - 1 - e)) ∧
          ((d : ℤ) - 1 - e ≤ b → IsZero ((derivedEtalePullback Λ x.x).obj K₃)) := by
      intro x hx e he
      obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x K₁) (DerivedArrowOver.cartesianArrow x.x M) (DerivedArrowOver.cartesianArrow x.x K₃)
        (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      have s1 : ((derivedEtalePullback Λ x.x).obj K₁).IsLE b := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.x K₁) b b (add_zero _)
      have s3 : ((derivedEtalePullback Λ x.x).obj K₃).IsGE ((b + 1 : ℕ) : ℤ) := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree x.x K₃) _ _ (add_zero _)
      have sM := hst x hx e he
      refine ⟨(isLE_iff_hypercohomology _ _).2 fun m hm => ?_, fun hle => ?_⟩
      · by_cases hbm : (b : ℤ) < m
        · exact (isLE_iff_hypercohomology _ _).1 s1 m hbm
        · exact subsingleton_cohomology_triangle_first T' m (subsingleton_cohomology_of_isGE _ ((b + 1 : ℕ) : ℤ) _ (by omega)) ((isLE_iff_hypercohomology _ _).1 sM m hm)
      · have sM' : ((derivedEtalePullback Λ x.x).obj M).IsLE b :=
          DerivedCategory.TStructure.t.isLE_of_le _ (max 1 ((d : ℤ) - 1 - e)) b (by omega)
        refine (isZero_iff_hypercohomology _).2 fun m => ?_
        by_cases hbm : (b : ℤ) < m
        · exact subsingleton_cohomology_triangle_third T' m ((isLE_iff_hypercohomology _ _).1 s1 (m + 1) (by omega)) ((isLE_iff_hypercohomology _ _).1 sM' m hbm)
        · exact subsingleton_cohomology_of_isGE _ ((b + 1 : ℕ) : ℤ) _ (by omega)
    obtain ⟨G, a, ha⟩ := exists_single_isCartesianOfDegree K₃ ((b + 1 : ℕ) : ℤ)
    have hG : ∀ x : GPt Y, ¬ TranscendenceDegreeLEOn f {x.pt} (d - (b + 1)) → IsZero ((derivedEtalePullback Λ x.x).obj ((singleTerm₂ Λ Y).obj G)) := by
      intro x hx
      obtain ⟨y, hy, hys⟩ := exists_small x.pt
      refine isZero_of_pt_eq _ y x hy ?_
      have h3 := (key y hys (d - (b + 1)) (by rw [hy]; exact hx)).2 (by omega)
      exact (((DerivedArrowOver.cart_isCartesianOfDegree y.x K₃).comp ha (fg := y.x) (k := ((b + 1 : ℕ) : ℤ)) (by simp) (by simp))).isZero h3
    have H3 : Subsingleton (EtaleHypercohomology K₃ n) := by
      have hp : a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha
      have hsub := hsupp (e := d - (b + 1)) (fun e' he' => hAV e' (by omega)) κ hl Y f G hG (n - (b + 1))
        (by omega)
      exact (hp.acyc (n - (b + 1)) n (by omega)).2.subsingleton
    have H1 : Subsingleton (EtaleHypercohomology K₁ n) := ih K₁ (by omega) hK₁0 h1le (fun x hx e he => (key x hx e he).1) n hn
    exact subsingleton_cohomology_triangle_middle T n H1 H3

end asm
end EtaleCohomologyTheory
