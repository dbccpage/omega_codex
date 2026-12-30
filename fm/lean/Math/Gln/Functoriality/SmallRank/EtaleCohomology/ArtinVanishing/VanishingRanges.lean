import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.StalkBounds
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S : SmallScheme₂}
def Van (K : D Λ X) (b : ℤ) : Prop := ∀ n, b < n → Subsingleton (EtaleHypercohomology K n)
theorem DerivedArrowOver.Acyc.van {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.Acyc) (b : ℤ) :
    Van K b ↔ Van L b :=
  ⟨fun H n hn => by have := H n hn; exact (h n n (by simp)).1.subsingleton,
    fun H n hn => by have := H n hn; exact (h n n (by simp)).2.subsingleton⟩
theorem exists_isCartesianOfDegree_id_of_cartesian {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} {β : DerivedArrowOver f 0 K' L} (ha : α.IsCartesianOfDegree)
    (hb : β.IsCartesianOfDegree) : ∃ γ : DerivedArrowOver (𝟙 X) 0 K K', γ.IsCartesianOfDegree := by
  obtain ⟨γ, hγ⟩ := (hb.bij (𝟙 X) f (by simp) 0 0 (by simp) K).2 α
  have h' : γ.comp β f 0 = α := hγ
  exact ⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := f) (k := 0) (by simp) (by simp) (by rw [h']; exact ha) hb⟩
theorem van_of_isCartesianOfDegree {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} {β : DerivedArrowOver f 0 K' L} (ha : α.IsCartesianOfDegree)
    (hb : β.IsCartesianOfDegree) {b : ℤ} (h : Van K' b) : Van K b := by
  obtain ⟨γ, hγ⟩ := exists_isCartesianOfDegree_id_of_cartesian ha hb
  exact (((DerivedArrowOver.isPush_iff_isCartesianOfDegree γ).2 hγ).acyc.van b).2 h
theorem isLE_of_isCartesianOfDegree {f : X ⟶ Y} {K K' : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} {β : DerivedArrowOver f 0 K' L} (ha : α.IsCartesianOfDegree)
    (hb : β.IsCartesianOfDegree) {b : ℤ} (h : K'.IsLE b) : K.IsLE b := by
  obtain ⟨γ, hγ⟩ := exists_isCartesianOfDegree_id_of_cartesian ha hb
  exact IsCartesianOfDegree.isLE hγ b b (add_zero _)
theorem isCart_cart_comp {W : SmallScheme₂} (a : W ⟶ X) {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} (ha : α.IsCartesianOfDegree)
    (af : W ⟶ Y) (h : a ≫ f = af) : ((DerivedArrowOver.cartesianArrow a K).comp α af 0 h (by simp)).IsCartesianOfDegree :=
  (DerivedArrowOver.cart_isCartesianOfDegree a K).comp ha h (by simp)
theorem isLE_pullback_iff_of_cartesian {W : SmallScheme₂} (a : W ⟶ X) {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} (ha : α.IsCartesianOfDegree)
    (af : W ⟶ Y) (h : a ≫ f = af) (b : ℤ) : ((derivedEtalePullback Λ af).obj L).IsLE b ↔ ((derivedEtalePullback Λ a).obj K).IsLE b :=
  ⟨isLE_of_isCartesianOfDegree (isCart_cart_comp a ha af h) (DerivedArrowOver.cart_isCartesianOfDegree af L), isLE_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree af L) (isCart_cart_comp a ha af h)⟩
theorem van_pullback_iff_of_cartesian {W : SmallScheme₂} (a : W ⟶ X) {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {α : DerivedArrowOver f 0 K L} (ha : α.IsCartesianOfDegree)
    (af : W ⟶ Y) (h : a ≫ f = af) (b : ℤ) : Van ((derivedEtalePullback Λ af).obj L) b ↔ Van ((derivedEtalePullback Λ a).obj K) b :=
  ⟨van_of_isCartesianOfDegree (isCart_cart_comp a ha af h) (DerivedArrowOver.cart_isCartesianOfDegree af L), van_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree af L) (isCart_cart_comp a ha af h)⟩
def sheafPullbackArrow (f : X ⟶ Y) (F : Sh Λ Y) : DerivedArrowOver f 0 ((singleTerm₂ Λ X).obj ((pb Λ f).obj F)) ((singleTerm₂ Λ Y).obj F) := DerivedArrowOver.ofSh (𝟙 _)
theorem shc_isCartesianOfDegree (f : X ⟶ Y) (F : Sh Λ Y) : (sheafPullbackArrow f F).IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
theorem BCAlong.push {S' X' : SmallScheme₂} {p : X ⟶ S} {g : S' ⟶ S} (h : BCAlong Λ p g) {p' : X' ⟶ S'} {g' : X' ⟶ X}
    (sq : IsPullback g' p' p g) {K : D Λ X} {L : D Λ S} {φ : DerivedArrowOver p 0 K L} (hφ : φ.IsPush) (hK : Bdd K)
    {K' : D Λ X'} {ψ : DerivedArrowOver g' 0 K' K} (hψ : ψ.IsCartesianOfDegree) : ∃ φ' : DerivedArrowOver p' 0 K' ((derivedEtalePullback Λ g).obj L), φ'.IsPush := by
  obtain ⟨φ', H⟩ := exists_isBC sq φ ψ (DerivedArrowOver.cartesianArrow g L) hψ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact ⟨φ', h φ' φ ψ _ H hK hφ⟩
theorem stalk_le [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] {p : X ⟶ S} {K : D Λ X} {L : D Λ S} {φ : DerivedArrowOver p 0 K L} (hφ : φ.IsPush) (hK : Bdd K)
    (x : GPt S) (b : ℤ) (H : ∀ (A : Type) [CommRing A] [SH A] (s : Sp A ⟶ S) (r : IsLocalRing.ResidueField A →+* x.Ω),
      IsProEt s → specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ s = x.x →
      Van ((derivedEtalePullback Λ (pullback.fst p s)).obj K) b) : ((derivedEtalePullback Λ x.x).obj L).IsLE b := by
  obtain ⟨A, _, _, s, r, hs, e, -⟩ := exists_strLoc x
  obtain ⟨φ', h'⟩ := (bcAlong_of_isProEt (Λ := Λ) p s hs).push (IsPullback.of_hasPullback p s) hφ hK
    (DerivedArrowOver.cart_isCartesianOfDegree _ K)
  have h1 := (h'.acyc.van b).1 (H A s r hs e)
  have h2 := ((acycMap_sh (Λ := Λ) A r _ ((DerivedArrowOver.cart_isCartesianOfDegree s L).bdd (hφ.bdd hK))).van b).2 h1
  exact (isLE_pullback_iff_of_cartesian _ (DerivedArrowOver.cart_isCartesianOfDegree s L) x.x e b).2 ((isLE_iff_hypercohomology _ _).2 h2)
theorem van_of_point {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : Sp Ω ⟶ X) [IsClosedImmersion i] (c b : ℤ) (hcb : c ≤ b)
    (hb : 0 ≤ b) (hcd : ∀ (F : Sh Λ X) n, c < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n)) (J : D Λ X) (hJ : Bdd J)
    (h0 : ∀ z : GPt X, z.pt ∉ Set.range i → ((derivedEtalePullback Λ z.x).obj J).IsLE 0) (h1 : ((derivedEtalePullback Λ i).obj J).IsLE b) :
    Van J b := by
  obtain ⟨a, ha⟩ := hJ
  obtain ⟨K₁, K₃, T, h1le, h3ge, h1ge, -⟩ := exists_trunc J 0
  have key : ∀ {Ω' : Type} [Field Ω'] [IsAlgClosed Ω'] (z : Sp Ω' ⟶ X) (e : ℤ), 0 ≤ e → ((derivedEtalePullback Λ z).obj J).IsLE e →
      Van ((derivedEtalePullback Λ z).obj K₃) e := by
    intro Ω' _ _ z e he hz n hn
    obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) z (DerivedArrowOver.cartesianArrow z K₁) (DerivedArrowOver.cartesianArrow z J) (DerivedArrowOver.cartesianArrow z K₃)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have s1 : ((derivedEtalePullback Λ z).obj K₁).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree z K₁) 0 0 (add_zero _)
    exact subsingleton_cohomology_triangle_third T' n ((isLE_iff_hypercohomology _ _).1 s1 _ (by omega)) ((isLE_iff_hypercohomology _ _).1 hz n hn)
  have hv : VanOn K₃ (Set.range i)ᶜ := fun z hz => (isZero_iff_hypercohomology _).2 fun m => by
    have s3 : ((derivedEtalePullback Λ z.x).obj K₃).IsGE (0 + 1) := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree z.x K₃) _ _ (add_zero _)
    by_cases hm : 0 < m
    · exact key z.x 0 le_rfl (h0 z hz) m hm
    · exact subsingleton_cohomology_of_isGE _ (0 + 1) _ (by omega)
  have H3 : Van K₃ b := (((DerivedArrowOver.cart_isCartesianOfDegree i K₃).isPush_closed hv).acyc.van b).1 (key i b hb h1)
  intro n hn
  exact subsingleton_cohomology_triangle_middle T n (subsingleton_HH_of_sheaf_vanishing c hcd K₁ ⟨a, h1ge a ha⟩ 0 n (by omega)) (H3 n hn)
theorem open_le {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (hφ : φ.IsPush)
    (hK : Bdd K) (b : ℤ) [K.IsLE b] : ((derivedEtalePullback Λ j).obj L).IsLE b := by
  obtain ⟨φ', h'⟩ := (baseChangeAlong_etale (Λ := Λ) j j).push (IsKernelPair.id_of_mono j) hφ hK (DerivedArrowOver.id_isCartesianOfDegree K)
  exact isLE_of_isCartesianOfDegree (DerivedArrowOver.id_isCartesianOfDegree _) ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 h') ‹_›
end EtaleCohomologyTheory
