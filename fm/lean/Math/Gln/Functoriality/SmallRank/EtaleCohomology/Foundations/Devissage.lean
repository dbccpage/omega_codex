import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
theorem IsCartesianOfDegree.isPush {K L : D Λ X} {n : ℤ} {φ : DerivedArrowOver (𝟙 X) n K L} (h : φ.IsCartesianOfDegree) : φ.IsPush :=
  (isPush_iff_isCartesianOfDegree φ).2 h
theorem IsCartesianOfDegree.exists_inv {K L : D Λ X} {n : ℤ} {φ : DerivedArrowOver (𝟙 X) n K L} (h : φ.IsCartesianOfDegree) (m : ℤ)
    (hm : n + m = 0) : ∃ d : DerivedArrowOver (𝟙 X) m L K, d.IsCartesianOfDegree ∧ φ.comp d (𝟙 X) 0 = id K ∧
      d.comp φ (𝟙 X) 0 = id L := by
  obtain ⟨d, hd⟩ := (h.bij (𝟙 X) (𝟙 X) (by simp) m 0 (by omega) L).2 (id L)
  replace hd : d.comp φ (𝟙 X) 0 = id L := hd
  have h₁ : (d.comp φ (𝟙 X) 0).IsCartesianOfDegree := by rw [hd]; exact id_isCartesianOfDegree L
  refine ⟨d, IsCartesianOfDegree.of_comp _ _ h₁ h, ?_, hd⟩
  apply (h.bij (𝟙 X) (𝟙 X) (by simp) 0 n (by omega) K).1
  show (φ.comp d (𝟙 X) 0).comp φ (𝟙 X) n = (id K).comp φ (𝟙 X) n
  rw [comp_assoc φ d φ (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := n) (by simp)
    (by simp) (by simp) hm (by omega) (by omega), hd, comp_id, id_comp]
theorem exists_sq {f : X ⟶ Y} {n : ℤ} {K K' : D Λ Y} (a : DerivedArrowOver (𝟙 Y) n K K') {J : D Λ X} {J' : D Λ X}
    (ψ : DerivedArrowOver f 0 J K) (ψ' : DerivedArrowOver f 0 J' K') (h' : ψ'.IsCartesianOfDegree) :
    ∃ a' : DerivedArrowOver (𝟙 X) n J J', a'.comp ψ' f n = ψ.comp a f n :=
  (h'.bij (𝟙 X) f (by simp) n n (by omega) J).2 (ψ.comp a f n)
theorem HH_eq_zero_of_isGE (K : D Λ X) (n m : ℤ) (hm : m ≤ n) [K.IsGE (n + 1)] (c : EtaleHypercohomology K m) : c = 0 :=
  eq_zero_of_le c (n + 1) 0 (by omega)
end DerivedArrowOver
namespace Tri
variable {K₁ K₂ K₃ : D Λ X}
theorem bijective_HH_comp_of_isGE (T : Tri K₁ K₂ K₃) (n : ℤ) [K₃.IsGE (n + 1)] :
    Function.Bijective fun c : EtaleHypercohomology K₁ n => T.a.comp c (𝟙 X) n := by
  constructor
  · intro x y hxy
    replace hxy : T.a.comp x (𝟙 X) n = T.a.comp y (𝟙 X) n := hxy
    have h0 : T.a.comp (x - y) (𝟙 X) n = 0 := by
      have : T.a.comp ((x - y) + y) (𝟙 X) n = T.a.comp (x - y) (𝟙 X) n + T.a.comp y (𝟙 X) n :=
        DerivedArrowOver.comp_add _ _ _ _ _
      rw [sub_add_cancel, hxy] at this
      simpa using this.symm
    obtain ⟨z, hz⟩ := T.ex₁ (n - 1) n (by omega) _ _ h0
    rw [DerivedArrowOver.HH_eq_zero_of_isGE K₃ n (n - 1) (by omega) z, DerivedArrowOver.comp_zero] at hz
    exact sub_eq_zero.1 hz.symm
  · intro x
    exact T.ex₂ n _ x (DerivedArrowOver.HH_eq_zero_of_isGE K₃ n n le_rfl _)
end Tri
theorem devissage_of_length (P : D Λ X → Prop) (iso : ∀ {K L : D Λ X} (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L), a.IsCartesianOfDegree → (P K ↔ P L))
    (ext : ∀ {K₁ K₂ K₃ : D Λ X}, Tri K₁ K₂ K₃ → P K₁ → P K₃ → P K₂) (sh : ∀ F, P ((singleTerm₂ Λ X).obj F))
    (m : ℕ) : ∀ (K : D Λ X) (a b : ℤ), a + m = b → K.IsGE a → K.IsLE b → P K := by
  have base : ∀ (K : D Λ X) (a : ℤ), K.IsGE a → K.IsLE a → P K := by
    intro K a h1 h2
    obtain ⟨F, c, hc⟩ := exists_single_isCartesianOfDegree K a
    exact (iso a c hc).2 (sh F)
  induction m with
  | zero =>
    intro K a b h h1 h2
    obtain rfl : a = b := by simpa using h
    exact base K a h1 h2
  | succ m ih =>
    intro K a b h h1 h2
    obtain ⟨K₁, K₃, T, l1, g3, hg, hl⟩ := exists_trunc K (b - 1)
    rw [sub_add_cancel] at g3
    exact ext T (ih K₁ a (b - 1) (by push_cast at h; omega) (hg a h1) l1) (base K₃ b g3 (hl b h2))
theorem devissage_bounded (P : D Λ X → Prop) (iso : ∀ {K L : D Λ X} (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L), a.IsCartesianOfDegree → (P K ↔ P L))
    (ext : ∀ {K₁ K₂ K₃ : D Λ X}, Tri K₁ K₂ K₃ → P K₁ → P K₃ → P K₂) (sh : ∀ F, P ((singleTerm₂ Λ X).obj F))
    (K : D Λ X) (a b : ℤ) [K.IsGE a] [K.IsLE b] : P K := by
  have h : K.IsGE (min a b) := DerivedCategory.TStructure.t.isGE_of_ge K (min a b) a (min_le_left a b)
  refine devissage_of_length P iso ext sh (b - min a b).toNat K (min a b) b ?_ h inferInstance
  have : min a b ≤ b := min_le_right a b
  omega
theorem acycMap_of_sheaf (f : X ⟶ Y) (h : ∀ F : Sh Λ Y, (DerivedArrowOver.cartesianArrow f ((singleTerm₂ Λ Y).obj F)).Acyc) : AcycMap Λ f := by
  have hc := fun L : D Λ Y => DerivedArrowOver.cart_isCartesianOfDegree f L
  have hdev : ∀ (K : D Λ Y) (a b : ℤ) [K.IsGE a] [K.IsLE b], (DerivedArrowOver.cartesianArrow f K).Acyc := by
    intro K a b _ _
    refine devissage_bounded (fun K => (DerivedArrowOver.cartesianArrow f K).Acyc) ?_ ?_ h K a b
    · intro K L n c hcart
      obtain ⟨c', hb⟩ := DerivedArrowOver.exists_sq c (DerivedArrowOver.cartesianArrow f K) (DerivedArrowOver.cartesianArrow f L) (hc L)
      have h₁ : (c'.comp (DerivedArrowOver.cartesianArrow f L) f n).IsCartesianOfDegree := by rw [hb]; exact (hc K).comp hcart _ _
      have hc' : c'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h₁ (hc L)
      have a1 : c.Acyc := (DerivedArrowOver.IsCartesianOfDegree.isPush hcart).acyc
      have a2 : c'.Acyc := (DerivedArrowOver.IsCartesianOfDegree.isPush hc').acyc
      constructor
      · intro hK
        have := DerivedArrowOver.Acyc.comp hK a1 (ef := f) (d := n) (by simp) (by omega)
        rw [← hb] at this
        exact DerivedArrowOver.Acyc.of_comp_left _ _ this a2
      · intro hL
        have := DerivedArrowOver.Acyc.comp a2 hL (ef := f) (d := n) (by simp) (by omega)
        rw [hb] at this
        exact DerivedArrowOver.Acyc.of_comp_right _ _ this a1
    · intro K₁ K₂ K₃ T h₁ h₃
      obtain ⟨Tf, A⟩ := Tri.exists_pull T f _ _ _ (hc K₁) (hc K₂) (hc K₃)
      exact A.acyc₂ h₁ h₃
  rintro K ⟨a, ha⟩ n k hk
  obtain rfl : n = k := by omega
  obtain ⟨K₁, K₃, T, l1, g3, hg, -⟩ := exists_trunc K (max n a)
  have : K₁.IsGE a := hg a ha
  have : K₃.IsGE (n + 1) :=
    DerivedCategory.TStructure.t.isGE_of_ge K₃ (n + 1) (max n a + 1) (by have := le_max_left n a; omega)
  have P₁ := hdev K₁ a (max n a) n n (by omega)
  obtain ⟨Tf, A⟩ := Tri.exists_pull T f _ _ _ (hc K₁) (hc K) (hc K₃)
  have b1 := T.bijective_HH_comp_of_isGE n
  have b2 := Tf.bijective_HH_comp_of_isGE n
  refine (Function.Bijective.of_comp_iff _ b1).1 ?_
  have e : ((fun c : EtaleHypercohomology K n => (DerivedArrowOver.cartesianArrow f K).act c n) ∘ fun c : EtaleHypercohomology K₁ n => T.a.comp c (𝟙 Y) n) =
      (fun c => Tf.a.comp c (𝟙 X) n) ∘ (fun c : EtaleHypercohomology K₁ n => (DerivedArrowOver.cartesianArrow f K₁).act c n) := by
    funext c
    show (DerivedArrowOver.cartesianArrow f K).act (T.a.comp c (𝟙 Y) n) n = Tf.a.comp ((DerivedArrowOver.cartesianArrow f K₁).act c n) (𝟙 X) n
    rw [← DerivedArrowOver.act_id_map T.a c (by omega), ← DerivedArrowOver.act_id_map Tf.a _ (by omega),
      DerivedArrowOver.act_act _ _ c (ef := f) (d := 0) (by simp) (by omega) (by omega) (by omega),
      DerivedArrowOver.act_act _ _ c (ef := f) (d := 0) (by simp) (by omega) (by omega) (by omega), A.a]
  rw [e]
  exact b2.comp P₁
theorem cohomological_dimension_complex_induction (d : ℤ) (h : ∀ (F : Sh Λ X) n, d < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n)) (m : ℕ) :
    ∀ (K : D Λ X) (a b : ℤ), a + m = b → K.IsGE a → K.IsLE b → ∀ n, d + b < n → Subsingleton (EtaleHypercohomology K n) := by
  have base : ∀ (K : D Λ X) (a : ℤ), K.IsGE a → K.IsLE a → ∀ n, d + a < n → Subsingleton (EtaleHypercohomology K n) := by
    intro K a h1 h2 n hn
    obtain ⟨F, c, hc⟩ := exists_single_isCartesianOfDegree K a
    have := h F (n - a) (by omega)
    have hb := (DerivedArrowOver.IsCartesianOfDegree.isPush hc).bij (𝟙 X) (𝟙 X) (by simp) (n - a) n (by omega) (done Λ X)
    exact hb.surjective.subsingleton
  induction m with
  | zero =>
    intro K a b h h1 h2 n hn
    obtain rfl : a = b := by simpa using h
    exact base K a h1 h2 n hn
  | succ m ih =>
    intro K a b h h1 h2 n hn
    obtain ⟨K₁, K₃, T, l1, g3, hg, hl⟩ := exists_trunc K (b - 1)
    rw [sub_add_cancel] at g3
    have s1 := ih K₁ a (b - 1) (by push_cast at h; omega) (hg a h1) l1 n (by omega)
    have s3 := base K₃ b g3 (hl b h2) n hn
    have hz : ∀ x : EtaleHypercohomology K n, x = 0 := by
      intro x
      obtain ⟨y, hy⟩ := T.ex₂ n _ x (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero] at hy
      exact hy.symm
    exact ⟨fun x y => by rw [hz x, hz y]⟩
theorem subsingleton_HH_of_sheaf_vanishing (d : ℤ) (h : ∀ (F : Sh Λ X) n, d < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n)) (K : D Λ X)
    (hK : Bdd K) (b : ℤ) [K.IsLE b] (n : ℤ) (hn : d + b < n) : Subsingleton (EtaleHypercohomology K n) := by
  obtain ⟨a, ha⟩ := hK
  have h' : K.IsGE (min a b) := DerivedCategory.TStructure.t.isGE_of_ge K (min a b) a (min_le_left a b)
  refine cohomological_dimension_complex_induction d h (b - min a b).toNat K (min a b) b ?_ h' inferInstance n hn
  have : min a b ≤ b := min_le_right a b
  omega
end EtaleCohomologyTheory
