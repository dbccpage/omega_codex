import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermFibreProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PullbackArrow
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {S Y : SmallScheme₂}
def IsPullbackArrow (g : Y ⟶ S) {m : ℤ} {M N : D Λ S} (ψ' : DerivedArrowOver (𝟙 Y) m ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N))
    (ψ : DerivedArrowOver (𝟙 S) m M N) : Prop :=
  ψ'.comp (DerivedArrowOver.cartesianArrow g N) g m = (DerivedArrowOver.cartesianArrow g M).comp ψ g m
theorem exists_isPullbackArrow (g : Y ⟶ S) {m : ℤ} {M N : D Λ S} (ψ : DerivedArrowOver (𝟙 S) m M N) :
    ∃ ψ' : DerivedArrowOver (𝟙 Y) m ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N), IsPullbackArrow g ψ' ψ :=
  ((DerivedArrowOver.cart_isCartesianOfDegree g N).bij (𝟙 Y) g (by simp) m m (by omega) _).2 _
theorem IsPullbackArrow.ext {g : Y ⟶ S} {m : ℤ} {M N : D Λ S} {ψ₁ ψ₂ : DerivedArrowOver (𝟙 Y) m ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N)}
    {ψ : DerivedArrowOver (𝟙 S) m M N} (h₁ : IsPullbackArrow g ψ₁ ψ) (h₂ : IsPullbackArrow g ψ₂ ψ) : ψ₁ = ψ₂ :=
  ((DerivedArrowOver.cart_isCartesianOfDegree g N).bij (𝟙 Y) g (by simp) m m (by omega) _).1 (h₁.trans h₂.symm)
theorem IsPullbackArrow.comp' {g : Y ⟶ S} {m n k : ℤ} {M N R : D Λ S} {α' : DerivedArrowOver (𝟙 Y) m ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N)}
    {β' : DerivedArrowOver (𝟙 Y) n ((derivedEtalePullback Λ g).obj N) ((derivedEtalePullback Λ g).obj R)} {α : DerivedArrowOver (𝟙 S) m M N} {β : DerivedArrowOver (𝟙 S) n N R}
    (h₁ : IsPullbackArrow g α' α) (h₂ : IsPullbackArrow g β' β) (hk : m + n = k) :
    IsPullbackArrow g (α'.comp β' (𝟙 Y) k) (α.comp β (𝟙 S) k) := by
  unfold IsPullbackArrow at *
  calc (α'.comp β' (𝟙 Y) k).comp (DerivedArrowOver.cartesianArrow g R) g k = α'.comp (β'.comp (DerivedArrowOver.cartesianArrow g R) g n) g k :=
        DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = α'.comp ((DerivedArrowOver.cartesianArrow g N).comp β g n) g k := by rw [h₂]
    _ = (α'.comp (DerivedArrowOver.cartesianArrow g N) g m).comp β g k := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = ((DerivedArrowOver.cartesianArrow g M).comp α g m).comp β g k := by rw [h₁]
    _ = (DerivedArrowOver.cartesianArrow g M).comp (α.comp β (𝟙 S) k) g k := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
theorem IsPullbackArrow.act' {g : Y ⟶ S} {m n k : ℤ} {M N : D Λ S} {ψ' : DerivedArrowOver (𝟙 Y) m ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N)}
    {ψ : DerivedArrowOver (𝟙 S) m M N} (h : IsPullbackArrow g ψ' ψ) (c : EtaleHypercohomology N n) (hk : m + n = k) :
    (DerivedArrowOver.cartesianArrow g M).act (ψ.act c k) k = ψ'.act ((DerivedArrowOver.cartesianArrow g N).act c n) k := by
  rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow g M) ψ c (ef := g) (by simp) hk (by omega) (by omega : (0 : ℤ) + m = m),
    DerivedArrowOver.act_act ψ' (DerivedArrowOver.cartesianArrow g N) c (ef := g) (by simp) (by omega) (by omega) (by omega : m + (0 : ℤ) = m)]
  exact congrArg (fun z => DerivedArrowOver.act z c k) h.symm
section tri
variable {K₁ K₂ K₃ L₁ L₂ L₃ : D Λ S} {T : Tri K₁ K₂ K₃} {T' : Tri L₁ L₂ L₃}
abbrev IsPullbackTriangle (g : Y ⟶ S) (P : Tri ((derivedEtalePullback Λ g).obj K₁) ((derivedEtalePullback Λ g).obj K₂) ((derivedEtalePullback Λ g).obj K₃)) (T : Tri K₁ K₂ K₃) : Prop :=
  Tri.Arr P T g (DerivedArrowOver.cartesianArrow g K₁) (DerivedArrowOver.cartesianArrow g K₂) (DerivedArrowOver.cartesianArrow g K₃)
theorem exists_isPullbackTriangle (g : Y ⟶ S) (T : Tri K₁ K₂ K₃) : ∃ P, IsPullbackTriangle g P T :=
  Tri.exists_pull T g _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree g _) (DerivedArrowOver.cart_isCartesianOfDegree g _) (DerivedArrowOver.cart_isCartesianOfDegree g _)
theorem triangleArrow_pullback {φ₁ : DerivedArrowOver (𝟙 S) 0 K₁ L₁} {φ₂ : DerivedArrowOver (𝟙 S) 0 K₂ L₂} {φ₃ : DerivedArrowOver (𝟙 S) 0 K₃ L₃}
    (A : Tri.Arr T T' (𝟙 S) φ₁ φ₂ φ₃) {g : Y ⟶ S}
    {P : Tri ((derivedEtalePullback Λ g).obj K₁) ((derivedEtalePullback Λ g).obj K₂) ((derivedEtalePullback Λ g).obj K₃)}
    {P' : Tri ((derivedEtalePullback Λ g).obj L₁) ((derivedEtalePullback Λ g).obj L₂) ((derivedEtalePullback Λ g).obj L₃)} (hP : IsPullbackTriangle g P T) (hP' : IsPullbackTriangle g P' T')
    {p₁ : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj K₁) ((derivedEtalePullback Λ g).obj L₁)} {p₂ : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj K₂) ((derivedEtalePullback Λ g).obj L₂)}
    {p₃ : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj K₃) ((derivedEtalePullback Λ g).obj L₃)} (h₁ : IsPullbackArrow g p₁ φ₁) (h₂ : IsPullbackArrow g p₂ φ₂) (h₃ : IsPullbackArrow g p₃ φ₃) :
    Tri.Arr P P' (𝟙 Y) p₁ p₂ p₃ where
  a := by
    have e₁ : IsPullbackArrow g (P.a.comp p₁ (𝟙 Y) 0) (T.a.comp φ₁ (𝟙 S) 0) := IsPullbackArrow.comp' hP.a h₁ (by omega)
    have e₂ : IsPullbackArrow g (p₂.comp P'.a (𝟙 Y) 0) (φ₂.comp T'.a (𝟙 S) 0) := IsPullbackArrow.comp' h₂ hP'.a (by omega)
    rw [A.a] at e₁
    exact e₁.ext e₂
  b := by
    have e₁ : IsPullbackArrow g (P.b.comp p₂ (𝟙 Y) 0) (T.b.comp φ₂ (𝟙 S) 0) := IsPullbackArrow.comp' hP.b h₂ (by omega)
    have e₂ : IsPullbackArrow g (p₃.comp P'.b (𝟙 Y) 0) (φ₃.comp T'.b (𝟙 S) 0) := IsPullbackArrow.comp' h₃ hP'.b (by omega)
    rw [A.b] at e₁
    exact e₁.ext e₂
  c := by
    have e₁ : IsPullbackArrow g (P.c.comp p₃ (𝟙 Y) 1) (T.c.comp φ₃ (𝟙 S) 1) := IsPullbackArrow.comp' hP.c h₃ (by omega)
    have e₂ : IsPullbackArrow g (p₁.comp P'.c (𝟙 Y) 1) (φ₁.comp T'.c (𝟙 S) 1) := IsPullbackArrow.comp' h₁ hP'.c (by omega)
    rw [A.c] at e₁
    exact e₁.ext e₂
end tri
theorem isCartesianOfDegree_comp_swap₂ {g : Y ⟶ S} {J₁ J₂ : D Λ Y} {M N : D Λ S} (ψ : DerivedArrowOver (𝟙 S) 0 M N) (β₁ : DerivedArrowOver g 0 J₁ M) (β₂ : DerivedArrowOver g 0 J₂ M)
    (h₁ : β₁.IsCartesianOfDegree) (h₂ : β₂.IsCartesianOfDegree) (h : (β₁.comp ψ g 0).IsCartesianOfDegree) : (β₂.comp ψ g 0).IsCartesianOfDegree := by
  obtain ⟨ι, hι⟩ := (h₁.bij (𝟙 Y) g (by simp) 0 0 (by simp) J₂).2 β₂
  simp only at hι
  have hc : ι.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := g) (k := 0) (by simp) (by simp) (by rw [hι]; exact h₂) h₁
  have e : β₂.comp ψ g 0 = ι.comp (β₁.comp ψ g 0) g 0 := by
    rw [← hι]; exact DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  rw [e]
  exact hc.comp h (by simp) (by simp)
theorem isCartesianOfDegree_pullbackArrow_of_comp {g : Y ⟶ S} {J : D Λ Y} {M N : D Λ S} {ψ : DerivedArrowOver (𝟙 S) 0 M N}
    {ψ' : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N)} (hP : IsPullbackArrow g ψ' ψ) (β : DerivedArrowOver g 0 J M) (hβ : β.IsCartesianOfDegree)
    (h : (β.comp ψ g 0).IsCartesianOfDegree) : ψ'.IsCartesianOfDegree := by
  have h2 := isCartesianOfDegree_comp_swap₂ ψ β (DerivedArrowOver.cartesianArrow g M) hβ (DerivedArrowOver.cart_isCartesianOfDegree g M) h
  rw [← show ψ'.comp (DerivedArrowOver.cartesianArrow g N) g 0 = (DerivedArrowOver.cartesianArrow g M).comp ψ g 0 from hP] at h2
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h2 (DerivedArrowOver.cart_isCartesianOfDegree g N)
theorem isCartesianOfDegree_of_isZero₂ {M N : D Λ Y} (hM : IsZero M) (hN : IsZero N) (s : DerivedArrowOver (𝟙 Y) 0 M N) : s.IsCartesianOfDegree := by
  have h1 : IsZero ((derivedEtalePullback Λ (𝟙 Y)).obj N) := hN.of_iso ((derivedPullbackIdIso Λ Y).app N)
  have h2 : IsZero (M⟦(0 : ℤ)⟧) := hM.of_iso ((shiftFunctorZero _ ℤ).app M)
  exact ⟨⟨h2.to_ _, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
theorem zero_hom_act {X Z : SmallScheme₂} {f : X ⟶ Z} {m n k : ℤ} {K : D Λ X} {L : D Λ Z} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k = 0 := by
  have := DerivedArrowOver.add_act (0 : DerivedArrowOver f m K L) 0 c h
  rw [add_zero] at this
  simpa using this
theorem actAct0 {X Z R : SmallScheme₂} {e : X ⟶ Z} {f : Z ⟶ R} {m n : ℤ} {J : D Λ X} {K : D Λ Z} {L : D Λ R} (α : DerivedArrowOver e 0 J K)
    (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (ef : X ⟶ R) (h : e ≫ f = ef) (k : ℤ) (hk : m + n = k) :
    α.act (φ.act c k hk) k = (α.comp φ ef m).act c k hk :=
  DerivedArrowOver.act_act α φ c h hk (by omega) (by omega)
theorem act_zero_class {X Z : SmallScheme₂} {f : X ⟶ Z} {m n k : ℤ} {K : D Λ X} {L : D Λ Z} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k = 0 := (φ.actLinearMap n k h).map_zero
theorem act_sub0 {X Z : SmallScheme₂} {f : X ⟶ Z} {m n k : ℤ} {K : D Λ X} {L : D Λ Z} (φ : DerivedArrowOver f m K L) (c d : EtaleHypercohomology L n)
    (h : m + n = k) : φ.act (c - d) k = φ.act c k - φ.act d k := by
  have := (φ.actLinearMap n k h).map_sub c d
  exact this
section push
variable {A C : SmallScheme₂} {K : D Λ S}
theorem isCartesianOfDegree_pullback_unit (p : A ⟶ S) [IsClosedImmersion p] {L : D Λ S} (a : DerivedArrowOver p 0 ((derivedEtalePullback Λ p).obj K) L) (ha : a.IsPush)
    (u : DerivedArrowOver (𝟙 S) 0 L K) (wu : a.comp u p 0 = DerivedArrowOver.cartesianArrow p K) (y : Y ⟶ A) (g : Y ⟶ S) (hy : y ≫ p = g)
    {u' : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj L) ((derivedEtalePullback Λ g).obj K)} (hu : IsPullbackArrow g u' u) : u'.IsCartesianOfDegree := by
  have hac : a.IsCartesianOfDegree := ha.isCartesianOfDegree_closed
  refine isCartesianOfDegree_pullbackArrow_of_comp hu ((DerivedArrowOver.cartesianArrow y _).comp a g 0) ((DerivedArrowOver.cart_isCartesianOfDegree y _).comp hac _ _) ?_
  have e : ((DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ p).obj K)).comp a g 0).comp u g 0 = (DerivedArrowOver.cartesianArrow y _).comp (DerivedArrowOver.cartesianArrow p K) g 0 := by
    rw [← wu]; exact DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  rw [e]
  exact (DerivedArrowOver.cart_isCartesianOfDegree y _).comp (DerivedArrowOver.cart_isCartesianOfDegree p K) _ _
theorem isCartesianOfDegree_pullback_restriction (pA : A ⟶ S) (pC : C ⟶ S) (r : C ⟶ A) (hr : r ≫ pA = pC) [IsClosedImmersion pA] [IsClosedImmersion pC]
    {LA LC : D Λ S} (a : DerivedArrowOver pA 0 ((derivedEtalePullback Λ pA).obj K) LA) (ha : a.IsPush) (e : DerivedArrowOver pC 0 ((derivedEtalePullback Λ pC).obj K) LC)
    (he : e.IsPush) (v : DerivedArrowOver (𝟙 S) 0 LC LA) (wv : e.comp v pC 0 = (DerivedArrowOver.tr K r pA pC hr).comp a pC 0) (y : Y ⟶ C)
    (g : Y ⟶ S) (hy : y ≫ pC = g) {v' : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj LC) ((derivedEtalePullback Λ g).obj LA)} (hv : IsPullbackArrow g v' v) :
    v'.IsCartesianOfDegree := by
  have hac : a.IsCartesianOfDegree := ha.isCartesianOfDegree_closed
  have hec : e.IsCartesianOfDegree := he.isCartesianOfDegree_closed
  refine isCartesianOfDegree_pullbackArrow_of_comp hv ((DerivedArrowOver.cartesianArrow y _).comp e g 0) ((DerivedArrowOver.cart_isCartesianOfDegree y _).comp hec _ _) ?_
  have e₁ : ((DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ pC).obj K)).comp e g 0).comp v g 0 =
      (DerivedArrowOver.cartesianArrow y _).comp ((DerivedArrowOver.tr K r pA pC hr).comp a pC 0) g 0 := by
    rw [← wv]; exact DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  rw [e₁]
  exact (DerivedArrowOver.cart_isCartesianOfDegree y _).comp ((DerivedArrowOver.tr_isCartesianOfDegree K r pA pC hr).comp hac _ _) _ _
theorem comp_comp_unit_eq_cart (p : A ⟶ S) (pC : C ⟶ S) (r : C ⟶ A) (hr : r ≫ p = pC) {L LC : D Λ S} (a : DerivedArrowOver p 0 ((derivedEtalePullback Λ p).obj K) L)
    (e : DerivedArrowOver pC 0 ((derivedEtalePullback Λ pC).obj K) LC) (u : DerivedArrowOver (𝟙 S) 0 L K) (v : DerivedArrowOver (𝟙 S) 0 LC L)
    (wu : a.comp u p 0 = DerivedArrowOver.cartesianArrow p K) (wv : e.comp v pC 0 = (DerivedArrowOver.tr K r p pC hr).comp a pC 0) :
    e.comp (v.comp u (𝟙 S) 0) pC 0 = DerivedArrowOver.cartesianArrow pC K :=
  calc e.comp (v.comp u (𝟙 S) 0) pC 0 = (e.comp v pC 0).comp u pC 0 := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = ((DerivedArrowOver.tr K r p pC hr).comp a pC 0).comp u pC 0 := by rw [wv]
    _ = (DerivedArrowOver.tr K r p pC hr).comp (a.comp u p 0) pC 0 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = (DerivedArrowOver.tr K r p pC hr).comp (DerivedArrowOver.cartesianArrow p K) pC 0 := by rw [wu]
    _ = DerivedArrowOver.cartesianArrow pC K := DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _
theorem tr_tr' {Z₁ Z₂ Z₃ : SmallScheme₂} (b : Z₂ ⟶ Z₁) (b' : Z₃ ⟶ Z₂) (s₁ : Z₁ ⟶ S) (s₂ : Z₂ ⟶ S) (s₃ : Z₃ ⟶ S)
    (h : b ≫ s₁ = s₂) (h' : b' ≫ s₂ = s₃) (bb : Z₃ ⟶ Z₁) (hb : b' ≫ b = bb) (hq : bb ≫ s₁ = s₃) :
    (DerivedArrowOver.tr K b' s₂ s₃ h').comp (DerivedArrowOver.tr K b s₁ s₂ h) bb 0 = DerivedArrowOver.tr K bb s₁ s₃ hq := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree s₁ K).bij bb s₃ hq 0 0 (by simp) _).1
  show ((DerivedArrowOver.tr K b' s₂ s₃ h').comp (DerivedArrowOver.tr K b s₁ s₂ h) bb 0).comp (DerivedArrowOver.cartesianArrow s₁ K) s₃ 0 = (DerivedArrowOver.tr K bb s₁ s₃ hq).comp (DerivedArrowOver.cartesianArrow s₁ K) s₃ 0
  calc _ = (DerivedArrowOver.tr K b' s₂ s₃ h').comp ((DerivedArrowOver.tr K b s₁ s₂ h).comp (DerivedArrowOver.cartesianArrow s₁ K) s₂ 0) s₃ 0 :=
        DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = (DerivedArrowOver.tr K b' s₂ s₃ h').comp (DerivedArrowOver.cartesianArrow s₂ K) s₃ 0 := by rw [DerivedArrowOver.tr_comp_cart_eq_cart]
    _ = DerivedArrowOver.cartesianArrow s₃ K := DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _
    _ = _ := (DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ _).symm
end push
theorem compat {S' A C U V' : SmallScheme₂} {K : D Λ S} {pA : A ⟶ S} {pC : C ⟶ S} {r : C ⟶ A} {hr : r ≫ pA = pC} {LA LC : D Λ S}
    {a : DerivedArrowOver pA 0 ((derivedEtalePullback Λ pA).obj K) LA} {e : DerivedArrowOver pC 0 ((derivedEtalePullback Λ pC).obj K) LC} {v : DerivedArrowOver (𝟙 S) 0 LC LA}
    (wv : e.comp v pC 0 = (DerivedArrowOver.tr K r pA pC hr).comp a pC 0) {P : S' ⟶ S} {pU : U ⟶ S'} {pW : V' ⟶ S'}
    {sU : U ⟶ A} {sW : V' ⟶ C} {k : V' ⟶ U} (hk : k ≫ pU = pW) (hPU : pU ≫ P = sU ≫ pA) (hPW : pW ≫ P = sW ≫ pC)
    (hrk : sW ≫ r = k ≫ sU) (hkq : k ≫ sU ≫ pA = sW ≫ pC)
    {a' : DerivedArrowOver pU 0 ((derivedEtalePullback Λ (sU ≫ pA)).obj K) ((derivedEtalePullback Λ P).obj LA)} {e' : DerivedArrowOver pW 0 ((derivedEtalePullback Λ (sW ≫ pC)).obj K) ((derivedEtalePullback Λ P).obj LC)}
    (wa : a'.comp (DerivedArrowOver.cartesianArrow P LA) (sU ≫ pA) 0 = (DerivedArrowOver.tr K sU pA (sU ≫ pA) rfl).comp a (sU ≫ pA) 0)
    (we : e'.comp (DerivedArrowOver.cartesianArrow P LC) (sW ≫ pC) 0 = (DerivedArrowOver.tr K sW pC (sW ≫ pC) rfl).comp e (sW ≫ pC) 0)
    {v' : DerivedArrowOver (𝟙 S') 0 ((derivedEtalePullback Λ P).obj LC) ((derivedEtalePullback Λ P).obj LA)} (hv : IsPullbackArrow P v' v) :
    e'.comp v' pW 0 = (DerivedArrowOver.tr K k (sU ≫ pA) (sW ≫ pC) hkq).comp a' pW 0 := by
  have hq : (k ≫ sU) ≫ pA = sW ≫ pC := by simpa using hkq
  have hv' : v'.comp (DerivedArrowOver.cartesianArrow P LA) P 0 = (DerivedArrowOver.cartesianArrow P LC).comp v P 0 := hv
  apply ((DerivedArrowOver.cart_isCartesianOfDegree P LA).bij pW (sW ≫ pC) hPW 0 0 (by simp) _).1
  show (e'.comp v' pW 0).comp (DerivedArrowOver.cartesianArrow P LA) (sW ≫ pC) 0 = ((DerivedArrowOver.tr K k _ _ hkq).comp a' pW 0).comp (DerivedArrowOver.cartesianArrow P LA) (sW ≫ pC) 0
  calc (e'.comp v' pW 0).comp (DerivedArrowOver.cartesianArrow P LA) (sW ≫ pC) 0
      = e'.comp (v'.comp (DerivedArrowOver.cartesianArrow P LA) P 0) (sW ≫ pC) 0 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = e'.comp ((DerivedArrowOver.cartesianArrow P LC).comp v P 0) (sW ≫ pC) 0 := by rw [hv']
    _ = (e'.comp (DerivedArrowOver.cartesianArrow P LC) (sW ≫ pC) 0).comp v (sW ≫ pC) 0 := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = ((DerivedArrowOver.tr K sW pC (sW ≫ pC) rfl).comp e (sW ≫ pC) 0).comp v (sW ≫ pC) 0 := by rw [we]
    _ = (DerivedArrowOver.tr K sW pC (sW ≫ pC) rfl).comp (e.comp v pC 0) (sW ≫ pC) 0 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = (DerivedArrowOver.tr K sW pC (sW ≫ pC) rfl).comp ((DerivedArrowOver.tr K r pA pC hr).comp a pC 0) (sW ≫ pC) 0 := by rw [wv]
    _ = ((DerivedArrowOver.tr K sW pC (sW ≫ pC) rfl).comp (DerivedArrowOver.tr K r pA pC hr) (k ≫ sU) 0 hrk).comp a (sW ≫ pC) 0 :=
        (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = (DerivedArrowOver.tr K (k ≫ sU) pA (sW ≫ pC) hq).comp a (sW ≫ pC) 0 := by
        rw [tr_tr' r sW pA pC (sW ≫ pC) hr rfl (k ≫ sU) hrk hq]
    _ = ((DerivedArrowOver.tr K k _ _ hkq).comp (DerivedArrowOver.tr K sU pA (sU ≫ pA) rfl) (k ≫ sU) 0).comp a (sW ≫ pC) 0 := by
        rw [tr_tr' sU k pA (sU ≫ pA) (sW ≫ pC) rfl hkq (k ≫ sU) rfl hq]
    _ = (DerivedArrowOver.tr K k _ _ hkq).comp ((DerivedArrowOver.tr K sU pA (sU ≫ pA) rfl).comp a (sU ≫ pA) 0) (sW ≫ pC) 0 :=
        DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = (DerivedArrowOver.tr K k _ _ hkq).comp (a'.comp (DerivedArrowOver.cartesianArrow P LA) (sU ≫ pA) 0) (sW ≫ pC) 0 := by rw [wa]
    _ = ((DerivedArrowOver.tr K k _ _ hkq).comp a' pW 0).comp (DerivedArrowOver.cartesianArrow P LA) (sW ≫ pC) 0 := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
end PullbackArrow
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace MayerVietorisTriangle
open PullbackArrow
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {S Y A B C : SmallScheme₂}
structure MayerVietorisData (K : D Λ S) (pA : A ⟶ S) (pB : B ⟶ S) (pC : C ⟶ S) (rA : C ⟶ A) (rB : C ⟶ B) (hA : rA ≫ pA = pC)
    (hB : rB ≫ pB = pC) where
  (LA LB LC F G : D Λ S)
  a : DerivedArrowOver pA 0 ((derivedEtalePullback Λ pA).obj K) LA
  b : DerivedArrowOver pB 0 ((derivedEtalePullback Λ pB).obj K) LB
  e : DerivedArrowOver pC 0 ((derivedEtalePullback Λ pC).obj K) LC
  ha : a.IsPush
  hb : b.IsPush
  he : e.IsPush
  uA : DerivedArrowOver (𝟙 S) 0 LA K
  uB : DerivedArrowOver (𝟙 S) 0 LB K
  vA : DerivedArrowOver (𝟙 S) 0 LC LA
  vB : DerivedArrowOver (𝟙 S) 0 LC LB
  wuA : a.comp uA pA 0 = DerivedArrowOver.cartesianArrow pA K
  wuB : b.comp uB pB 0 = DerivedArrowOver.cartesianArrow pB K
  wvA : e.comp vA pC 0 = (DerivedArrowOver.tr K rA pA pC hA).comp a pC 0
  wvB : e.comp vB pC 0 = (DerivedArrowOver.tr K rB pB pC hB).comp b pC 0
  TA : Tri F K LA
  TB : Tri G LB LC
  tA : TA.b = uA
  tB : TB.b = vB
  s : DerivedArrowOver (𝟙 S) 0 G F
  arr : Tri.Arr TB TA (𝟙 S) s uB vA
variable {K : D Λ S} {pA : A ⟶ S} {pB : B ⟶ S} {pC : C ⟶ S} {rA : C ⟶ A} {rB : C ⟶ B} {hA : rA ≫ pA = pC}
  {hB : rB ≫ pB = pC}
theorem nonempty_mayerVietorisData (K : D Λ S) (pA : A ⟶ S) (pB : B ⟶ S) (pC : C ⟶ S) (rA : C ⟶ A) (rB : C ⟶ B) (hA : rA ≫ pA = pC)
    (hB : rB ≫ pB = pC) [IsIntegralHom pA] [IsIntegralHom pB] [IsIntegralHom pC] :
    Nonempty (MayerVietorisData K pA pB pC rA rB hA hB) := by
  obtain ⟨LA, a, ha, -, -⟩ := exists_push_integral pA ((derivedEtalePullback Λ pA).obj K)
  obtain ⟨LB, b, hb, -, -⟩ := exists_push_integral pB ((derivedEtalePullback Λ pB).obj K)
  obtain ⟨LC, e, he, -, -⟩ := exists_push_integral pC ((derivedEtalePullback Λ pC).obj K)
  obtain ⟨uA, wuA⟩ := (ha.bij (𝟙 S) pA (by simp) 0 0 (by simp) K).2 (DerivedArrowOver.cartesianArrow pA K)
  obtain ⟨uB, wuB⟩ := (hb.bij (𝟙 S) pB (by simp) 0 0 (by simp) K).2 (DerivedArrowOver.cartesianArrow pB K)
  obtain ⟨vA, wvA⟩ := (he.bij (𝟙 S) pC (by simp) 0 0 (by simp) LA).2 ((DerivedArrowOver.tr K rA pA pC hA).comp a pC 0)
  obtain ⟨vB, wvB⟩ := (he.bij (𝟙 S) pC (by simp) 0 0 (by simp) LB).2 ((DerivedArrowOver.tr K rB pB pC hB).comp b pC 0)
  simp only at wuA wuB wvA wvB
  obtain ⟨F, TA, tA⟩ := Tri.exists_fiber uA
  obtain ⟨G, TB, tB⟩ := Tri.exists_fiber vB
  have sq : vB.comp uB (𝟙 S) 0 = vA.comp uA (𝟙 S) 0 :=
    (he.bij (𝟙 S) pC (by simp) 0 0 (by simp) K).1
      ((comp_comp_unit_eq_cart pB pC rB hB b e uB vB wuB wvB).trans (comp_comp_unit_eq_cart pA pC rA hA a e uA vA wuA wvA).symm)
  obtain ⟨s, arr⟩ := Tri.complete₁ TB TA uB vA (by rw [tA, tB]; exact sq)
  exact ⟨⟨LA, LB, LC, F, G, a, b, e, ha, hb, he, uA, uB, vA, vB, wuA, wuB, wvA, wvB, TA, TB, tA, tB, s, arr⟩⟩
namespace MayerVietorisData
variable (M : MayerVietorisData K pA pB pC rA rB hA hB)
theorem bounded_mayerVietoris_F (hK : Bdd K) : Bdd M.F := by
  have h : Bdd ((derivedEtalePullback Λ pA).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree pA K).bdd hK
  exact M.TA.bdd₁ hK (M.ha.bdd h)
theorem bounded_mayerVietoris_G (hK : Bdd K) : Bdd M.G := by
  have h : Bdd ((derivedEtalePullback Λ pB).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree pB K).bdd hK
  have h' : Bdd ((derivedEtalePullback Λ pC).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree pC K).bdd hK
  exact M.TB.bdd₁ (M.hb.bdd h) (M.he.bdd h')
theorem isCartesianOfDegree_pullback_fibreArrow [IsClosedImmersion pA] [IsClosedImmersion pB] [IsClosedImmersion pC] (g : Y ⟶ S)
    {s' : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj M.G) ((derivedEtalePullback Λ g).obj M.F)} (hs : IsPullbackArrow g s' M.s)
    (H : (∃ y : Y ⟶ C, y ≫ pC = g) ∨ ((∃ y : Y ⟶ A, y ≫ pA = g) ∧ IsZero ((derivedEtalePullback Λ g).obj M.LB) ∧ IsZero ((derivedEtalePullback Λ g).obj M.LC)) ∨
      ((∃ y : Y ⟶ B, y ≫ pB = g) ∧ IsZero ((derivedEtalePullback Λ g).obj M.LA) ∧ IsZero ((derivedEtalePullback Λ g).obj M.LC))) : s'.IsCartesianOfDegree := by
  obtain ⟨PA, aA⟩ := exists_isPullbackTriangle g M.TA
  obtain ⟨PB, aB⟩ := exists_isPullbackTriangle g M.TB
  obtain ⟨uA', huA⟩ := exists_isPullbackArrow g M.uA
  obtain ⟨uB', huB⟩ := exists_isPullbackArrow g M.uB
  obtain ⟨vA', hvA⟩ := exists_isPullbackArrow g M.vA
  obtain ⟨vB', hvB⟩ := exists_isPullbackArrow g M.vB
  have arr := triangleArrow_pullback M.arr aB aA hs huB hvA
  have cA : PA.b = uA' := IsPullbackArrow.ext (by have h : IsPullbackArrow g PA.b M.TA.b := aA.b; rwa [M.tA] at h) huA
  have cB : PB.b = vB' := IsPullbackArrow.ext (by have h : IsPullbackArrow g PB.b M.TB.b := aB.b; rwa [M.tB] at h) hvB
  rcases H with ⟨y, hy⟩ | ⟨⟨y, hy⟩, zB, zC⟩ | ⟨⟨y, hy⟩, zA, zC⟩
  · refine arr.isCartesian_one_of_two_three ?_ ?_
    · exact isCartesianOfDegree_pullback_unit pB M.b M.hb M.uB M.wuB (y ≫ rB) g (by rw [Category.assoc, hB, hy]) huB
    · exact isCartesianOfDegree_pullback_restriction pA pC rA hA M.a M.ha M.e M.he M.vA M.wvA y g hy hvA
  · have h1 : uA'.IsCartesianOfDegree := isCartesianOfDegree_pullback_unit pA M.a M.ha M.uA M.wuA y g hy huA
    have h2 : vB'.IsCartesianOfDegree := isCartesianOfDegree_of_isZero₂ zC zB vB'
    rw [← cA] at h1
    rw [← cB] at h2
    exact isCartesianOfDegree_of_isZero₂ (PB.isCartesianOfDegree_b_iff.1 h2) (PA.isCartesianOfDegree_b_iff.1 h1) s'
  · refine arr.isCartesian_one_of_two_three ?_ (isCartesianOfDegree_of_isZero₂ zC zA vA')
    exact isCartesianOfDegree_pullback_unit pB M.b M.hb M.uB M.wuB y g hy huB
theorem exists_lift [IsClosedImmersion pA] {n : ℤ} (c : EtaleHypercohomology K (n + 1)) (h₁ : (DerivedArrowOver.cartesianArrow pA K).act c (n + 1) = 0)
    (h₂ : (DerivedArrowOver.cartesianArrow pB K).act c (n + 1) = 0) :
    ∃ (f : EtaleHypercohomology M.F (n + 1)) (w : EtaleHypercohomology M.LC n), M.TA.a.act f (n + 1) = c ∧ M.s.act f (n + 1) = M.TB.c.act w (n + 1) := by
  have eA : M.uA.act c (n + 1) = 0 := by
    apply (M.ha.acyc (n + 1) (n + 1) (by simp)).1
    simp only
    rw [actAct0 M.a M.uA c pA (by simp) (n + 1) (by simp), M.wuA, h₁]
    exact (act_zero_class _ _).symm
  have eB : M.uB.act c (n + 1) = 0 := by
    apply (M.hb.acyc (n + 1) (n + 1) (by simp)).1
    simp only
    rw [actAct0 M.b M.uB c pB (by simp) (n + 1) (by simp), M.wuB, h₂]
    exact (act_zero_class _ _).symm
  obtain ⟨f, hf⟩ := M.TA.ex₂ (f := 𝟙 S) (n + 1) (done Λ S) c
    (by rw [M.tA, ← DerivedArrowOver.act_id_map M.uA c (by simp)]; exact eA)
  have hz : M.TB.a.comp (M.s.comp f (𝟙 S) (n + 1)) (𝟙 S) (n + 1) = 0 :=
    calc M.TB.a.comp (M.s.comp f (𝟙 S) (n + 1)) (𝟙 S) (n + 1)
        = (M.TB.a.comp M.s (𝟙 S) 0).comp f (𝟙 S) (n + 1) := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = (M.uB.comp M.TA.a (𝟙 S) 0).comp f (𝟙 S) (n + 1) := by rw [M.arr.a]
      _ = M.uB.comp (M.TA.a.comp f (𝟙 S) (n + 1)) (𝟙 S) (n + 1) := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = M.uB.comp c (𝟙 S) (n + 1) := by rw [hf]
      _ = 0 := by rw [← DerivedArrowOver.act_id_map M.uB c (by simp)]; exact eB
  obtain ⟨w, hw⟩ := M.TB.ex₁ (f := 𝟙 S) n (n + 1) (by omega) (done Λ S) _ hz
  exact ⟨f, w, by rw [DerivedArrowOver.act_id_map]; exact hf, by rw [DerivedArrowOver.act_id_map, DerivedArrowOver.act_id_map]; exact hw.symm⟩
theorem res_act {S' W' : SmallScheme₂} {K : D Λ S} {pC : C ⟶ S} {LC : D Λ S} {P : S' ⟶ S} {pW : W' ⟶ S'} {sW : W' ⟶ C}
    {qW : W' ⟶ S} {e : DerivedArrowOver pC 0 ((derivedEtalePullback Λ pC).obj K) LC} (hq : sW ≫ pC = qW) (hPW : pW ≫ P = qW)
    {e' : DerivedArrowOver pW 0 ((derivedEtalePullback Λ qW).obj K) ((derivedEtalePullback Λ P).obj LC)}
    (we : e'.comp (DerivedArrowOver.cartesianArrow P LC) qW 0 = (DerivedArrowOver.tr K sW pC qW hq).comp e qW 0) {n : ℤ} (w : EtaleHypercohomology LC n) :
    e'.act ((DerivedArrowOver.cartesianArrow P LC).act w n) n = PullbackHypercohomologyAlong.res (K := K) (a := pC) (e.act w n) sW qW hq := by
  rw [actAct0 e' (DerivedArrowOver.cartesianArrow P LC) w qW hPW n (by simp), we, ← actAct0 (DerivedArrowOver.tr K sW pC qW hq) e w qW hq n (by simp)]
  rfl
theorem kill [IsIntegralHom pA] [IsIntegralHom pB] [IsIntegralHom pC] (hK : Bdd K) {S' U V W' : SmallScheme₂} (P : S' ⟶ S)
    (pU : U ⟶ S') (pV : V ⟶ S') (pW : W' ⟶ S') (sU : U ⟶ A) (sV : V ⟶ B) (sW : W' ⟶ C) (kU : W' ⟶ U) (kV : W' ⟶ V)
    (sqU : IsPullback sU pU pA P) (sqV : IsPullback sV pV pB P) (sqW : IsPullback sW pW pC P)
    (hkU : kU ≫ pU = pW) (hkV : kV ≫ pV = pW) (hrA : sW ≫ rA = kU ≫ sU) (hrB : sW ≫ rB = kV ≫ sV)
    (qU : U ⟶ S) (qV : V ⟶ S) (qW : W' ⟶ S) (hU : sU ≫ pA = qU) (hV : sV ≫ pB = qV) (hW : sW ≫ pC = qW)
    (hkqU : kU ≫ qU = qW) (hkqV : kV ≫ qV = qW)
    {s' : DerivedArrowOver (𝟙 S') 0 ((derivedEtalePullback Λ P).obj M.G) ((derivedEtalePullback Λ P).obj M.F)} (hs : IsPullbackArrow P s' M.s) {n : ℤ}
    (hinj : Function.Injective fun z : EtaleHypercohomology ((derivedEtalePullback Λ P).obj M.F) (n + 1) => s'.act z (n + 1))
    (c : EtaleHypercohomology K (n + 1)) (f : EtaleHypercohomology M.F (n + 1)) (w : EtaleHypercohomology M.LC n) (h₁ : M.TA.a.act f (n + 1) = c)
    (h₂ : M.s.act f (n + 1) = M.TB.c.act w (n + 1)) (x : PullbackHypercohomologyAlong K qU n) (y : PullbackHypercohomologyAlong K qV n)
    (hη : PullbackHypercohomologyAlong.res (K := K) (a := pC) (M.e.act w n) sW qW hW = x.res kU qW hkqU - y.res kV qW hkqV) :
    (DerivedArrowOver.cartesianArrow P K).act c (n + 1) = 0 := by
  subst hU hV hW
  have hKA : Bdd ((derivedEtalePullback Λ pA).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree pA K).bdd hK
  have hKB : Bdd ((derivedEtalePullback Λ pB).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree pB K).bdd hK
  have hKC : Bdd ((derivedEtalePullback Λ pC).obj K) := (DerivedArrowOver.cart_isCartesianOfDegree pC K).bdd hK
  obtain ⟨PA, aA⟩ := exists_isPullbackTriangle P M.TA
  obtain ⟨PB, aB⟩ := exists_isPullbackTriangle P M.TB
  obtain ⟨a', wa⟩ := exists_isBC sqU M.a (DerivedArrowOver.tr K sU pA (sU ≫ pA) rfl) (DerivedArrowOver.cartesianArrow P M.LA)
    (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨b', wb⟩ := exists_isBC sqV M.b (DerivedArrowOver.tr K sV pB (sV ≫ pB) rfl) (DerivedArrowOver.cartesianArrow P M.LB)
    (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨e', we⟩ := exists_isBC sqW M.e (DerivedArrowOver.tr K sW pC (sW ≫ pC) rfl) (DerivedArrowOver.cartesianArrow P M.LC)
    (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have ia : a'.IsPush := baseChangeAlong_integral pA P a' M.a _ _ wa hKA M.ha
  have ib : b'.IsPush := baseChangeAlong_integral pB P b' M.b _ _ wb hKB M.hb
  have ie : e'.IsPush := baseChangeAlong_integral pC P e' M.e _ _ we hKC M.he
  obtain ⟨uB', huB⟩ := exists_isPullbackArrow P M.uB
  obtain ⟨vA', hvA⟩ := exists_isPullbackArrow P M.vA
  obtain ⟨vB', hvB⟩ := exists_isPullbackArrow P M.vB
  have arr := triangleArrow_pullback M.arr aB aA hs huB hvA
  have cB : PB.b = vB' := IsPullbackArrow.ext (by have h : IsPullbackArrow P PB.b M.TB.b := aB.b; rwa [M.tB] at h) hvB
  obtain ⟨x', rfl⟩ := (ia.acyc n n (by simp)).2 x
  obtain ⟨y', rfl⟩ := (ib.acyc n n (by simp)).2 y
  simp only at hη
  have hPU := sqU.w.symm
  have hPV := sqV.w.symm
  have hPW := sqW.w.symm
  have cU := compat M.wvA hkU hPU hPW hrA hkqU wa.w we.w hvA
  have cV := compat M.wvB hkV hPV hPW hrB hkqV wb.w we.w hvB
  have e1 : e'.act ((DerivedArrowOver.cartesianArrow P M.LC).act w n) n = e'.act (vA'.act x' n - vB'.act y' n) n := by
    rw [res_act rfl hPW we.w, hη, act_sub0,
      actAct0 e' vA' x' pW (by simp) n (by simp), cU, actAct0 e' vB' y' pW (by simp) n (by simp), cV,
      ← actAct0 (DerivedArrowOver.tr K kU _ _ hkqU) a' x' pW hkU n (by simp), ← actAct0 (DerivedArrowOver.tr K kV _ _ hkqV) b' y' pW hkV n (by simp)]
    rfl
  have hw : (DerivedArrowOver.cartesianArrow P M.LC).act w n = vA'.act x' n - vB'.act y' n := (ie.acyc n n (by simp)).1 e1
  have e2 : s'.act ((DerivedArrowOver.cartesianArrow P M.F).act f (n + 1)) (n + 1) = PB.c.act ((DerivedArrowOver.cartesianArrow P M.LC).act w n) (n + 1) := by
    rw [← IsPullbackArrow.act' hs f (by simp), h₂]
    exact IsPullbackArrow.act' aB.c w (by omega)
  have e3 : PB.c.act (vB'.act y' n) (n + 1) = 0 := by
    rw [DerivedArrowOver.act_act PB.c vB' y' (ef := 𝟙 S') (by simp) (by omega : (0 : ℤ) + n = n) (by omega : (1 : ℤ) + n = n + 1)
      (by simp : (1 : ℤ) + 0 = 1), ← cB, PB.c_b]
    exact zero_hom_act _ _
  have e4 : PB.c.act (vA'.act x' n) (n + 1) = s'.act (PA.c.act x' (n + 1)) (n + 1) := by
    rw [DerivedArrowOver.act_act PB.c vA' x' (ef := 𝟙 S') (by simp) (by omega : (0 : ℤ) + n = n) (by omega : (1 : ℤ) + n = n + 1)
      (by simp : (1 : ℤ) + 0 = 1), arr.c, ← actAct0 s' PA.c x' (𝟙 S') (by simp) (n + 1) (by omega)]
  have e5 : (DerivedArrowOver.cartesianArrow P M.F).act f (n + 1) = PA.c.act x' (n + 1) := by
    apply hinj
    simp only
    rw [e2, hw, act_sub0, e3, e4, sub_zero]
  rw [← h₁, IsPullbackArrow.act' aA.a f (by omega), e5,
    actAct0 PA.a PA.c x' (𝟙 S') (by simp) (n + 1) (by omega), PA.a_c]
  exact zero_hom_act _ _
end MayerVietorisData
end MayerVietorisTriangle
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace StalkwiseIsomorphism
variable {T : Type} [TopologicalSpace T] {Λ : Type} [CommRing Λ]

theorem iUnion_range_id : ⋃ _ : Unit, Set.range (𝟙 (Sp ℂ) : Sp ℂ ⟶ Sp ℂ) = Set.univ :=
  Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ⟨(), p, rfl⟩

theorem isIso_pullback_of_isIso_stalk {F G : Sh Λ (SpecContinuousFunctions T)} (a : F ⟶ G) (t : T) (h : IsIso ((stalk Λ (evalPoint t)).map a)) :
    IsIso ((pb Λ (evalPoint t)).map a) := by
  refine isIso_of_stalks_3a (Λ := Λ) (s := fun _ : Unit => 𝟙 (Sp ℂ)) iUnion_range_id _ fun _ => ?_
  have h1 : IsIso ((stalk Λ (𝟙 (Sp ℂ) ≫ evalPoint t)).map a) := by rwa [Category.id_comp]
  exact (NatIso.isIso_map_iff (stalkPullbackIso₂ Λ (evalPoint t) (𝟙 (Sp ℂ))) a).2 h1

theorem exact_pullback_of_exact_stalk (S : ShortComplex (Sh Λ (SpecContinuousFunctions T))) (t : T) (h : (S.map (stalk Λ (evalPoint t))).Exact) :
    (S.map (pb Λ (evalPoint t))).Exact := by
  have h1 : (S.map (stalk Λ (𝟙 (Sp ℂ) ≫ evalPoint t))).Exact := by rwa [Category.id_comp]
  have h2 : ((S.map (pb Λ (evalPoint t))).map (stalk Λ (𝟙 (Sp ℂ)))).Exact :=
    (ShortComplex.exact_iff_of_iso (S.mapNatIso (stalkPullbackIso₂ Λ (evalPoint t) (𝟙 (Sp ℂ))))).2 h1
  rw [ShortComplex.exact_iff_isZero_homology] at h2 ⊢
  exact isZero_of_family_3a (Λ := Λ) (s := fun _ : Unit => 𝟙 (Sp ℂ)) iUnion_range_id _
    fun _ => h2.of_iso ((S.map (pb Λ (evalPoint t))).mapHomologyIso (stalk Λ (𝟙 (Sp ℂ)))).symm

theorem cIso_of_stalk {F G : Sh Λ (SpecContinuousFunctions T)} (a : F ⟶ G) (h : ∀ t, IsIso ((stalk Λ (evalPoint t)).map a)) :
    CartesianAtClosedPoints (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map a)) := by
  intro t
  have ha := isIso_pullback_of_isIso_stalk a t (h t)
  have hφ : (DerivedArrowOver.ofSh (𝟙 ((pb Λ (evalPoint t)).obj G))).IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  obtain ⟨β, hβ⟩ := (hφ.bij (𝟙 (Sp ℂ)) (evalPoint t) (Category.id_comp _) 0 0 rfl
    ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj G))).2 (DerivedArrowOver.cartesianArrow (evalPoint t) _)
  simp only at hβ
  have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ
  rw [← hβ, DerivedArrowOver.comp_assoc β _ _ (Category.id_comp _) (Category.comp_id _) rfl (zero_add 0) (zero_add 0) (zero_add 0),
    ofSh_comp_ofD_single_map]
  exact hβc.comp ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) _ _

end StalkwiseIsomorphism
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CartesianAtPoint
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂} (f : X ⟶ Y) {F : Sh Λ Y} {G : Sh Λ X}
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

theorem germ_rep (m : (stalk Λ s).obj ((pb Λ f).obj F)) : ∃ (V : Y.Etale)
    (e : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V)) (t : F.obj.obj (op V)),
    (Scheme.pointSmallEtale s).toPresheafFiber _ e ((pb Λ f).obj F).obj (adjointOnSections (𝟙 _) V t) = m := by
  let I := (Scheme.pointSmallEtale s).sheafFiberComapIso (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ)
  obtain ⟨m', rfl⟩ : ∃ m', I.hom.app F m' = m := ⟨I.inv.app F m, by
    exact Iso.inv_hom_id_apply (I.app F) m⟩
  obtain ⟨V, e, t, rfl⟩ :=
    ((Scheme.pointSmallEtale s).comap (bcE f) (etaleBaseChange_coverPreserving f)).toPresheafFiber_jointly_surjective m'
  refine ⟨V, e, t, ?_⟩
  have h := lb_germ_sec f F (etaleBaseChangeFst f V) (etaleBaseChange_isPullback f V).w s e t
  rw [sec_fst, etaleBaseChangeLift_self₂] at h
  rw [h]
  rfl

theorem germ_map (a : F ⟶ (push Λ f).obj G) (V : Y.Etale)
    (e : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V)) (t : F.obj.obj (op V)) :
    (stalk Λ s).map (((etalePullbackPushAdj Λ f).homEquiv _ _).symm a)
      ((Scheme.pointSmallEtale s).toPresheafFiber _ e ((pb Λ f).obj F).obj (adjointOnSections (𝟙 _) V t)) =
    (Scheme.pointSmallEtale s).toPresheafFiber _ e G.obj (a.hom.app (op V) t) := by
  have h1 := adjointOnSections_comp (𝟙 ((pb Λ f).obj F)) (((etalePullbackPushAdj Λ f).homEquiv _ _).symm a) V
  rw [Category.id_comp, adjointOnSections_homEquiv_symm] at h1
  rw [h1]
  exact GrothendieckTopology.Point.toPresheafFiber_naturality_apply _ _ _ _ _

theorem stalk_iso (a : F ⟶ (push Λ f).obj G)
    (hs : ∀ g : (stalk Λ s).obj G, ∃ (V : Y.Etale) (e : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V))
      (t : F.obj.obj (op V)), (Scheme.pointSmallEtale s).toPresheafFiber _ e G.obj (a.hom.app (op V) t) = g)
    (hi : ∀ (V : Y.Etale) (e : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V)) (t : F.obj.obj (op V)),
      (Scheme.pointSmallEtale s).toPresheafFiber _ e G.obj (a.hom.app (op V) t) = 0 →
      ∃ (V' : Y.Etale) (p : V' ⟶ V) (e' : (Scheme.pointSmallEtale s).fiber.obj ((bcE f).obj V')),
        (Scheme.pointSmallEtale s).fiber.map ((bcE f).map p) e' = e ∧ F.obj.map p.op t = 0) :
    IsIso ((stalk Λ s).map (((etalePullbackPushAdj Λ f).homEquiv _ _).symm a)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨V, e, t, rfl⟩ := germ_rep f s m
    rw [germ_map] at hm
    obtain ⟨V', p, e', rfl, hp⟩ := hi V e t hm
    rw [← GrothendieckTopology.Point.toPresheafFiber_w_apply]
    have h2 := congrArg (fun g => g t) (adjointOnSections_naturality (𝟙 ((pb Λ f).obj F)) p)
    simp only [ConcreteCategory.comp_apply] at h2
    rw [← h2, hp, map_zero, map_zero]; rfl
  · intro g
    obtain ⟨V, e, t, rfl⟩ := hs g
    exact ⟨_, germ_map f s a V e t⟩

section
variable {T : Type} [TopologicalSpace T]

theorem isCartesian_evalPoint_of_isIso_stalk {F G : Sh Λ (SpecContinuousFunctions T)} (a : F ⟶ G) (t : T) (h : IsIso ((stalk Λ (evalPoint t)).map a)) :
    ((DerivedArrowOver.cartesianArrow (evalPoint t) ((singleTerm₂ Λ _).obj G)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map a)) (evalPoint t ≫ 𝟙 _) 0).IsCartesianOfDegree := by
  have ha := StalkwiseIsomorphism.isIso_pullback_of_isIso_stalk a t h
  have hφ : (DerivedArrowOver.ofSh (𝟙 ((pb Λ (evalPoint t)).obj G))).IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  obtain ⟨β, hβ⟩ := (hφ.bij (𝟙 (Sp ℂ)) (evalPoint t) (Category.id_comp _) 0 0 rfl
    ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj G))).2 (DerivedArrowOver.cartesianArrow (evalPoint t) _)
  simp only at hβ
  have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) hφ
  rw [← hβ, DerivedArrowOver.comp_assoc β _ _ (Category.id_comp _) (Category.comp_id _) rfl (zero_add 0) (zero_add 0) (zero_add 0),
    ofSh_comp_ofD_single_map]
  exact hβc.comp ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) _ _

theorem isCartesianOfDegree_comp_ofSh {Z : SmallScheme₂} (ψ : SpecContinuousFunctions T ⟶ Z) {F : Sh Λ Z} {G : Sh Λ (SpecContinuousFunctions T)} (a : (pb Λ ψ).obj F ⟶ G) (t : T)
    (h : IsIso ((stalk Λ (evalPoint t)).map a)) :
    ((DerivedArrowOver.cartesianArrow (evalPoint t) ((singleTerm₂ Λ _).obj G)).comp (DerivedArrowOver.ofSh a) (evalPoint t ≫ ψ) 0).IsCartesianOfDegree := by
  have e : DerivedArrowOver.ofSh a = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map a)).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ ψ).obj F))) ψ 0 := by
    rw [ofD_single_map_comp_ofSh, Category.id_comp]
  rw [e, ← DerivedArrowOver.comp_assoc _ _ _ (ef := evalPoint t ≫ 𝟙 _) rfl (Category.id_comp _) (by rw [Category.comp_id])
    (zero_add 0) (zero_add 0) (zero_add 0)]
  exact (isCartesian_evalPoint_of_isIso_stalk a t h).comp ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) _ _
end

end CartesianAtPoint
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClosedSubsetPullbackSquare
set_option linter.unusedSectionVars false
variable {T T' Y : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  [TopologicalSpace Y] [CHaus Y]
theorem exists_bound (φ : C(T', T)) {Z : Set T} (hZ : IsClosed Z) (g : C(T', ℂ)) (hg : ∀ t, φ t ∈ Z → g t = 0) :
    ∃ (h : C(T, ℝ)) (M : ℝ), (∀ z ∈ Z, h z = 0) ∧ (∀ t, 0 ≤ h t) ∧ 0 < M ∧ ∀ t, ‖g t‖ ≤ M * h (φ t) ^ 2 := by
  set M₀ : ℝ := ‖g‖ + 1 with hM₀
  have hM₀p : 0 < M₀ := by positivity
  let ε : ℕ → ℝ := fun k => M₀ * (1 / 4) ^ k
  have hεp : ∀ k, 0 < ε k := fun k => by positivity
  let E : ℕ → Set T' := fun k => {t | ε k ≤ ‖g t‖}
  have hEc : ∀ k, IsClosed (E k) := fun k => isClosed_le continuous_const g.continuous.norm
  have hIm : ∀ k, IsClosed (φ '' E k) := fun k =>
    ((hEc k).isCompact.image φ.continuous).isClosed
  have hdis : ∀ k, Disjoint Z (φ '' E k) := by
    intro k
    rw [Set.disjoint_left]
    rintro _ hz ⟨t, ht, rfl⟩
    have h0 := hg t hz
    have : ε k ≤ ‖g t‖ := ht
    rw [h0, norm_zero] at this
    exact absurd this (not_le.2 (hεp k))
  have hU : ∀ k, ∃ f : C(T, ℝ), Set.EqOn f 0 Z ∧ Set.EqOn f 1 (φ '' E k) ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    exists_continuous_zero_one_of_isClosed hZ (hIm k) (hdis k)
  choose f hf0 hf1 hfI using hU
  have hs : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : ∀ (k : ℕ) (x : T), ‖((1 : ℝ) / 2) ^ k * f k x‖ ≤ ((1 : ℝ) / 2) ^ k := by
    intro k x
    rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k), Real.norm_of_nonneg (hfI k x).1]
    exact mul_le_of_le_one_right (by positivity) (hfI k x).2
  have hcont : Continuous fun x => ∑' k, ((1 : ℝ) / 2) ^ k * f k x :=
    continuous_tsum (fun k => continuous_const.mul (f k).continuous) hs hb
  have hsum : ∀ x, Summable fun k => ((1 : ℝ) / 2) ^ k * f k x := fun x =>
    Summable.of_norm_bounded hs (fun k => hb k x)
  refine ⟨⟨_, hcont⟩, 4 * M₀, ?_, ?_, by positivity, ?_⟩
  · intro z hz
    show ∑' k, ((1 : ℝ) / 2) ^ k * f k z = 0
    simp [show ∀ k, f k z = 0 from fun k => hf0 k hz]
  · intro x
    exact tsum_nonneg fun k => mul_nonneg (by positivity) (hfI k x).1
  · intro t
    show ‖g t‖ ≤ 4 * M₀ * (∑' k, ((1 : ℝ) / 2) ^ k * f k (φ t)) ^ 2
    by_cases h0 : g t = 0
    · rw [h0, norm_zero]; positivity
    have hpos : 0 < ‖g t‖ := norm_pos_iff.2 h0
    have hex : ∃ k, ε k ≤ ‖g t‖ := by
      have ht : Filter.Tendsto (fun k : ℕ => M₀ * ((1 : ℝ) / 4) ^ k) Filter.atTop (nhds (M₀ * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at ht
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
      exact ⟨k, hk.le⟩
    classical
    let k := Nat.find hex
    have hk : ε k ≤ ‖g t‖ := Nat.find_spec hex
    have hup : ‖g t‖ ≤ 4 * ε k := by
      by_cases hk0 : k = 0
      · have : ε k = M₀ := by simp [ε, hk0]
        rw [this]
        have := g.norm_coe_le_norm t
        nlinarith
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hlt := Nat.find_min hex (m := j) (by show j < k; omega)
        have hlt' : ‖g t‖ < ε j := not_le.1 hlt
        have : ε k * 4 = ε j := by
          simp only [ε]; rw [hj, pow_succ]; ring
        linarith
    have hone : f k (φ t) = 1 := hf1 k ⟨t, hk, rfl⟩
    have hlow : ((1 : ℝ) / 2) ^ k ≤ ∑' j, ((1 : ℝ) / 2) ^ j * f j (φ t) := by
      have := (hsum (φ t)).le_tsum k (fun j _ => mul_nonneg (by positivity) (hfI j _).1)
      simpa [hone] using this
    have hsq : (((1 : ℝ) / 2) ^ k) ^ 2 ≤ (∑' j, ((1 : ℝ) / 2) ^ j * f j (φ t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have he : ε k = M₀ * (((1 : ℝ) / 2) ^ k) ^ 2 := by
      simp only [ε]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    calc ‖g t‖ ≤ 4 * ε k := hup
      _ = 4 * M₀ * (((1 : ℝ) / 2) ^ k) ^ 2 := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
theorem exists_factor (φ : C(T', T)) {Z : Set T} (hZ : IsClosed Z) (g : C(T', ℂ)) (hg : ∀ t, φ t ∈ Z → g t = 0) :
    ∃ (h : C(T, ℂ)) (g' : C(T', ℂ)), (∀ z ∈ Z, h z = 0) ∧ g = g' * h.comp φ := by
  obtain ⟨h, M, hz, hnn, hM, hb⟩ := exists_bound φ hZ g hg
  let s : T' → ℂ := fun t => ((h (φ t) : ℝ) : ℂ)
  have hsc : Continuous s := Complex.continuous_ofReal.comp (h.continuous.comp φ.continuous)
  have hdiv : ∀ t, ‖g t / s t‖ ≤ M * h (φ t) := by
    intro t
    by_cases h0 : h (φ t) = 0
    · simp [s, h0]
    have hp : 0 < h (φ t) := lt_of_le_of_ne (hnn _) (Ne.symm h0)
    have hs : ‖s t‖ = h (φ t) := by simp [s, abs_of_pos hp]
    rw [norm_div, hs, div_le_iff₀ hp]
    have := hb t
    nlinarith
  have hcont : Continuous fun t => g t / s t := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h0 : h (φ t) = 0
    · have hv : g t / s t = 0 := by simp [s, h0]
      change Filter.Tendsto (fun u => g u / s u) (nhds t) (nhds (g t / s t))
      rw [hv]
      have hl : Filter.Tendsto (fun u => M * h (φ u)) (nhds t) (nhds 0) := by
        have := ((h.continuous.comp φ.continuous).tendsto t).const_mul M
        simpa [h0] using this
      exact squeeze_zero_norm hdiv hl
    · exact g.continuous.continuousAt.div hsc.continuousAt (by simpa [s] using h0)
  refine ⟨(⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp h, ⟨_, hcont⟩, ?_, ?_⟩
  · intro z hzz
    simp [hz z hzz]
  · ext t
    show g t = g t / s t * s t
    by_cases h0 : s t = 0
    · have h1 : h (φ t) = 0 := by simpa [s] using h0
      have := hb t
      rw [h1] at this
      have h2 : ‖g t‖ ≤ 0 := by simpa using this
      rw [norm_le_zero_iff.1 h2]; simp
    · field_simp
theorem sq_closed (φ : C(T', T)) {Z : Set T} (hZ : IsClosed Z) (ι : C(Y, T')) (ψ : C(Y, Z))
    (hι : Function.Injective ι) (hr : Set.range ι = φ ⁻¹' Z) (h : spc ψ ≫ spc (incl Z) = spc ι ≫ spc φ) :
    IsPullback (spc ψ) (spc ι) (spc (incl Z)) (spc φ) := by
  have : CHaus Z := CHaus.closed hZ
  let rφ : C(T, ℂ) →+* C(T', ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ φ).toRingHom
  let rZ : C(T, ℂ) →+* C(Z, ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ (incl Z)).toRingHom
  let rι : C(T', ℂ) →+* C(Y, ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ ι).toRingHom
  let rψ : C(Z, ℂ) →+* C(Y, ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ ψ).toRingHom
  have hw : rι.comp rφ = rψ.comp rZ := by
    have e : Spec.map (CommRingCat.ofHom rφ ≫ CommRingCat.ofHom rι) = Spec.map (CommRingCat.ofHom rZ ≫ CommRingCat.ofHom rψ) := by
      rw [Spec.map_comp, Spec.map_comp]; exact h.symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have sι : Function.Surjective rι := by
    intro f
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension (ι.continuous.isClosedEmbedding hι) f
    exact ⟨g, by ext y; exact DFunLike.congr_fun hg y⟩
  have sZ : Function.Surjective rZ := by
    intro f
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension
      ((incl Z).continuous.isClosedEmbedding Subtype.val_injective) f
    exact ⟨g, by ext y; exact DFunLike.congr_fun hg y⟩
  have hw' : CommRingCat.ofHom rφ ≫ CommRingCat.ofHom rι = CommRingCat.ofHom rZ ≫ CommRingCat.ofHom rψ := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hw]
  have hker : ∀ (s : PushoutCocone (CommRingCat.ofHom rφ) (CommRingCat.ofHom rZ)), RingHom.ker rι ≤ RingHom.ker s.inl.hom := by
    intro s g hg
    have hg0 : ∀ t, φ t ∈ Z → g t = 0 := by
      intro t ht
      obtain ⟨y, rfl⟩ : t ∈ Set.range ι := by rw [hr]; exact ht
      exact DFunLike.congr_fun (RingHom.mem_ker.1 hg) y
    obtain ⟨h₁, g', hz, rfl⟩ := exists_factor φ hZ g hg0
    have h2 : rZ h₁ = 0 := by
      ext z
      exact hz z z.2
    have h3 : s.inl.hom (rφ h₁) = s.inr.hom (rZ h₁) := congrArg (fun m => m.hom h₁) s.condition
    rw [RingHom.mem_ker, map_mul]
    show s.inl.hom g' * s.inl.hom (rφ h₁) = 0
    rw [h3, h2, map_zero, mul_zero]
  have hl : ∀ (s : PushoutCocone (CommRingCat.ofHom rφ) (CommRingCat.ofHom rZ)) (x : C(T', ℂ)),
      (RingHom.liftOfSurjective rι sι ⟨s.inl.hom, hker s⟩) (rι x) = s.inl.hom x := fun s x =>
    RingHom.liftOfRightInverse_comp_apply rι _ _ ⟨s.inl.hom, hker s⟩ x
  have po : IsPushout (CommRingCat.ofHom rφ) (CommRingCat.ofHom rZ) (CommRingCat.ofHom rι) (CommRingCat.ofHom rψ) := by
    refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hw') ?_
    refine PushoutCocone.IsColimit.mk hw' (fun s => CommRingCat.ofHom (RingHom.liftOfSurjective rι sι ⟨s.inl.hom, hker s⟩)) ?_ ?_ ?_
    · intro s
      ext x
      exact hl s x
    · intro s
      ext x
      obtain ⟨y, rfl⟩ := sZ x
      have h1 : rψ (rZ y) = rι (rφ y) := (DFunLike.congr_fun hw y).symm
      show (RingHom.liftOfSurjective rι sι ⟨s.inl.hom, hker s⟩) (rψ (rZ y)) = s.inr.hom (rZ y)
      rw [h1]
      exact (hl s (rφ y)).trans (congrArg (fun m => m.hom y) s.condition)
    · intro s m h₁ h₂
      ext x
      obtain ⟨y, rfl⟩ := sι x
      have h3 := congrArg (fun m => m.hom y) h₁
      exact h3.trans (hl s y).symm
  exact isPullback_SpecMap_of_isPushout _ _ _ _ po.flip
theorem evalPoint_closedPoint_notMem_range {Z : Set T} (hZ : IsClosed Z) {t : T} (ht : t ∉ Z) :
    (evalPoint t) (IsLocalRing.closedPoint ℂ) ∉ Set.range (spc (incl Z)) := by
  have : CHaus Z := CHaus.closed hZ
  intro hm
  have := GermFibreProduct.isClosedImmersion_spc (incl Z) Subtype.val_injective
  obtain ⟨y, hy⟩ := lift_closed4j (evalPoint t) hm
  let rZ : C(T, ℂ) →+* C(Z, ℂ) := (ContinuousMap.compRightAlgHom ℂ ℂ (incl Z)).toRingHom
  have e : Spec.map (CommRingCat.ofHom rZ ≫ Spec.preimage y) =
      Spec.map (CommRingCat.ofHom (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom) := by
    rw [Spec.map_comp, Spec.map_preimage]; exact hy
  have e' := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hZ (isClosed_singleton (x := t))
    (Set.disjoint_singleton_right.2 ht)
  let F : C(T, ℂ) := (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp f
  have h1 : rZ F = 0 := by
    ext z
    have : f z = 0 := hf0 z.2
    simp [rZ, F, incl, this]
  have h2 := DFunLike.congr_fun e' F
  have h3 : F t = (Spec.preimage y).hom (rZ F) := h2.symm
  rw [h1, map_zero] at h3
  have : f t = 1 := hf1 rfl
  simp [F, this] at h3
end ClosedSubsetPullbackSquare
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace MayerVietorisPointwise
open PullbackArrow MayerVietorisTriangle ClosedSubsetPullbackSquare
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {S S' Y : SmallScheme₂}
theorem isCartesianOfDegree_pullback_of_image (P : S' ⟶ S) (ev : Y ⟶ S') (g : Y ⟶ S) (hg : ev ≫ P = g) {M N : D Λ S} {ψ : DerivedArrowOver (𝟙 S) 0 M N}
    {ψ' : DerivedArrowOver (𝟙 S') 0 ((derivedEtalePullback Λ P).obj M) ((derivedEtalePullback Λ P).obj N)} (hψ : IsPullbackArrow P ψ' ψ)
    (hc : ∀ ψ₂ : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj N), IsPullbackArrow g ψ₂ ψ → ψ₂.IsCartesianOfDegree) (fg : Y ⟶ S')
    (hfg : ev ≫ 𝟙 S' = fg) : ((DerivedArrowOver.cartesianArrow ev ((derivedEtalePullback Λ P).obj M)).comp ψ' fg 0 hfg).IsCartesianOfDegree := by
  obtain rfl : ev = fg := by simpa using hfg
  obtain ⟨ψ₂, h₂⟩ := exists_isPullbackArrow g ψ
  have h₃ : ((DerivedArrowOver.cartesianArrow g M).comp ψ g 0).IsCartesianOfDegree := by
    rw [← show ψ₂.comp (DerivedArrowOver.cartesianArrow g N) g 0 = (DerivedArrowOver.cartesianArrow g M).comp ψ g 0 from h₂]
    exact (hc ψ₂ h₂).comp (DerivedArrowOver.cart_isCartesianOfDegree g N) _ _
  have hβ : ((DerivedArrowOver.cartesianArrow ev ((derivedEtalePullback Λ P).obj M)).comp (DerivedArrowOver.cartesianArrow P M) g 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree ev _).comp (DerivedArrowOver.cart_isCartesianOfDegree P M) _ _
  have h₄ := isCartesianOfDegree_comp_swap₂ ψ (DerivedArrowOver.cartesianArrow g M) _ (DerivedArrowOver.cart_isCartesianOfDegree g M) hβ h₃
  have hψ' : ψ'.comp (DerivedArrowOver.cartesianArrow P N) P 0 = (DerivedArrowOver.cartesianArrow P M).comp ψ P 0 := hψ
  have e : ((DerivedArrowOver.cartesianArrow ev ((derivedEtalePullback Λ P).obj M)).comp ψ' ev 0).comp (DerivedArrowOver.cartesianArrow P N) g 0 =
      ((DerivedArrowOver.cartesianArrow ev ((derivedEtalePullback Λ P).obj M)).comp (DerivedArrowOver.cartesianArrow P M) g 0).comp ψ g 0 :=
    calc _ = (DerivedArrowOver.cartesianArrow ev ((derivedEtalePullback Λ P).obj M)).comp (ψ'.comp (DerivedArrowOver.cartesianArrow P N) P 0) g 0 :=
          DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = (DerivedArrowOver.cartesianArrow ev ((derivedEtalePullback Λ P).obj M)).comp ((DerivedArrowOver.cartesianArrow P M).comp ψ P 0) g 0 := by rw [hψ']
      _ = _ := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
  rw [← e] at h₄
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h₄ (DerivedArrowOver.cart_isCartesianOfDegree P N)
variable {T : Type} [TopologicalSpace T] [CHaus T]
theorem zero_at {Z : Set T} (hZ : IsClosed Z) {K : D Λ (SpecContinuousFunctions Z)} {L : D Λ (SpecContinuousFunctions T)} {a : DerivedArrowOver (spc (incl Z)) 0 K L}
    [IsClosedImmersion (spc (incl Z))] (h : a.IsPush) {t : T} (ht : t ∉ Z) : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj L) :=
  h.vanOn_closed (⟨ℂ, evalPoint t⟩ : GPt (SpecContinuousFunctions T)) (evalPoint_closedPoint_notMem_range hZ ht)
theorem pt_lift {Z : Set T} {t : T} (ht : t ∈ Z) : ∃ y : Sp ℂ ⟶ SpecContinuousFunctions Z, y ≫ spc (incl Z) = evalPoint t :=
  ⟨evalPoint ⟨t, ht⟩, evc_comp_spc _ _⟩
end MayerVietorisPointwise
open PullbackArrow MayerVietorisTriangle ClosedSubsetPullbackSquare MayerVietorisPointwise
variable (Λ : Type) [CommRing Λ]
theorem closedMayerVietoris_of_closedPointIsoCriterion (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) : ClosedMayerVietoris Λ := by
  intro T _ _ A B K n c hA hB hAB hK h₁ h₂
  have hC : IsClosed (A ∩ B) := hA.inter hB
  have : CHaus A := CHaus.closed hA
  have : CHaus B := CHaus.closed hB
  have : CHaus (A ∩ B : Set T) := CHaus.closed hC
  have : IsClosedImmersion (spc (incl A)) := GermFibreProduct.isClosedImmersion_spc _ Subtype.val_injective
  have : IsClosedImmersion (spc (incl B)) := GermFibreProduct.isClosedImmersion_spc _ Subtype.val_injective
  have : IsClosedImmersion (spc (incl (A ∩ B))) := GermFibreProduct.isClosedImmersion_spc _ Subtype.val_injective
  let rA : C((A ∩ B : Set T), A) := ⟨fun z => ⟨z.1, z.2.1⟩, by fun_prop⟩
  let rB : C((A ∩ B : Set T), B) := ⟨fun z => ⟨z.1, z.2.2⟩, by fun_prop⟩
  have hrA : spc rA ≫ spc (incl A) = spc (incl (A ∩ B)) := by rw [spc_comp_spc]; rfl
  have hrB : spc rB ≫ spc (incl B) = spc (incl (A ∩ B)) := by rw [spc_comp_spc]; rfl
  obtain ⟨M⟩ := nonempty_mayerVietorisData K _ _ _ (spc rA) (spc rB) hrA hrB
  obtain ⟨f, w, hf, hw⟩ := M.exists_lift c h₁ h₂
  refine ⟨M.e.act w n, ?_⟩
  intro T' W U V _ _ _ _ _ _ _ _ φ κ ψ α β κα κβ hκ hκr hα hαr hβ hβr hαk hβk h x y hη
  let ψA : C(U, A) := ⟨fun u => ⟨φ (α u), by
    have : α u ∈ φ ⁻¹' A := hαr ▸ ⟨u, rfl⟩
    exact this⟩, by fun_prop⟩
  let ψB : C(V, B) := ⟨fun u => ⟨φ (β u), by
    have : β u ∈ φ ⁻¹' B := hβr ▸ ⟨u, rfl⟩
    exact this⟩, by fun_prop⟩
  have hU : spc ψA ≫ spc (incl A) = spc (φ.comp α) := by rw [spc_comp_spc]; rfl
  have hV : spc ψB ≫ spc (incl B) = spc (φ.comp β) := by rw [spc_comp_spc]; rfl
  have sqU := sq_closed φ hA α ψA hα hαr (hU.trans (spc_comp_spc α φ).symm)
  have sqV := sq_closed φ hB β ψB hβ hβr (hV.trans (spc_comp_spc β φ).symm)
  have sqW := sq_closed φ hC κ ψ hκ hκr (h.trans (spc_comp_spc κ φ).symm)
  have hkU : spc κα ≫ spc α = spc κ := by rw [spc_comp_spc, hαk]
  have hkV : spc κβ ≫ spc β = spc κ := by rw [spc_comp_spc, hβk]
  have hkqU : spc κα ≫ spc (φ.comp α) = spc (φ.comp κ) := by rw [spc_comp_spc, ContinuousMap.comp_assoc, hαk]
  have hkqV : spc κβ ≫ spc (φ.comp β) = spc (φ.comp κ) := by rw [spc_comp_spc, ContinuousMap.comp_assoc, hβk]
  have hrA' : spc ψ ≫ spc rA = spc κα ≫ spc ψA := by
    rw [← cancel_mono (spc (incl A)), Category.assoc, Category.assoc, hrA, h, hU, hkqU]
  have hrB' : spc ψ ≫ spc rB = spc κβ ≫ spc ψB := by
    rw [← cancel_mono (spc (incl B)), Category.assoc, Category.assoc, hrB, h, hV, hkqV]
  obtain ⟨s', hs⟩ := exists_isPullbackArrow (spc φ) M.s
  have hci : CartesianAtClosedPoints s' := by
    intro t'
    refine isCartesianOfDegree_pullback_of_image (spc φ) (evalPoint t') (evalPoint (φ t')) (evc_comp_spc φ t') hs (fun ψ₂ h₂ => ?_) _ _
    refine M.isCartesianOfDegree_pullback_fibreArrow (evalPoint (φ t')) h₂ ?_
    by_cases a₁ : φ t' ∈ A
    · by_cases a₂ : φ t' ∈ B
      · exact Or.inl (pt_lift ⟨a₁, a₂⟩)
      · exact Or.inr (Or.inl ⟨pt_lift a₁, zero_at hB M.hb a₂, zero_at hC M.he fun z => a₂ z.2⟩)
    · have a₂ : φ t' ∈ B := by
        have : φ t' ∈ A ∪ B := hAB ▸ Set.mem_univ _
        exact this.resolve_left a₁
      exact Or.inr (Or.inr ⟨pt_lift a₂, zero_at hA M.ha a₁, zero_at hC M.he fun z => a₁ z.1⟩)
  have hac := closedPointIsoCriterion₂ T' 0 _ _ s' ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (M.bounded_mayerVietoris_G hK)) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (M.bounded_mayerVietoris_F hK)) hci
  exact M.kill hK (spc φ) (spc α) (spc β) (spc κ) (spc ψA) (spc ψB) (spc ψ) (spc κα) (spc κβ) sqU sqV sqW hkU hkV hrA' hrB'
    _ _ _ hU hV h hkqU hkqV hs (hac (n + 1) (n + 1) (by simp)).1 c f w hf hw x y hη
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace StalkBijective
open FreeSheafStalks StalkwiseIsomorphism
variable {T : Type} [TopologicalSpace T] [CHaus T] {Λ : Type} [CommRing Λ]

theorem stalk_bij {q q' : LocalHomeoOver T} (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
    (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f)) (t : T)
    (hb : Set.BijOn F ((Fib q t : Submodule Λ _) : Set (q.E →₀ Λ)) ((Fib q' t : Submodule Λ _) : Set (q'.E →₀ Λ))) :
    Function.Bijective ((stalk Λ (evalPoint t)).map (pHom F hF)) := by
  refine ⟨fun z₁ z₂ h => ?_, fun w => ?_⟩
  · have e := congrArg (fun z => (stalkEquiv Λ q' t z : q'.E →₀ Λ)) h
    simp only [stalkEquiv_pHom] at e
    exact (stalkEquiv Λ q t).injective (Subtype.ext (hb.injOn (stalkEquiv Λ q t z₁).2 (stalkEquiv Λ q t z₂).2 e))
  · obtain ⟨y, hy, hFy⟩ := hb.surjOn (stalkEquiv Λ q' t w).2
    refine ⟨(stalkEquiv Λ q t).symm ⟨y, hy⟩, (stalkEquiv Λ q' t).injective (Subtype.ext ?_)⟩
    rw [stalkEquiv_pHom, LinearEquiv.apply_symm_apply]
    exact hFy

end StalkBijective

open StalkBijective FreeSheafStalks StalkwiseIsomorphism in
theorem stGerm (Λ : Type) [CommRing Λ] : StGerm Λ := by
  intro T _ _ q q' F hF hb
  refine cIso_of_stalk _ fun t => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact stalk_bij F hF t (hb t)

open FreeSheafStalks StalkwiseIsomorphism in
theorem stGermEx (Λ : Type) [CommRing Λ] : StGermEx Λ := by
  intro T _ _ q₁ q₂ q₃ F G hF hG w hex t
  refine exact_pullback_of_exact_stalk _ t ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  have e : G (stalkEquiv Λ q₂ t z : q₂.E →₀ Λ) = 0 := by
    rw [← stalkEquiv_pHom G hG t z]
    exact (congrArg (fun z => (stalkEquiv Λ q₃ t z : q₃.E →₀ Λ)) hz).trans (congrArg Subtype.val (map_zero (stalkEquiv Λ q₃ t)))
  obtain ⟨x, hx, hFx⟩ := hex t _ (stalkEquiv Λ q₂ t z).2 e
  refine ⟨(stalkEquiv Λ q₁ t).symm ⟨x, hx⟩, (stalkEquiv Λ q₂ t).injective (Subtype.ext ?_)⟩
  show (stalkEquiv Λ q₂ t ((stalk Λ (evalPoint t)).map (pHom F hF) _) : q₂.E →₀ Λ) = _
  rw [stalkEquiv_pHom, LinearEquiv.apply_symm_apply]
  exact hFx

end UniformisedCohomology
end
end
