import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.PairingPullback
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.StrictLocalization
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.EtaleDescent
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ComparisonArrowLimit
variable {Λ : Type} [Field Λ] {X Y Z V W : SmallScheme₂} {T : DerivedTensorData Λ}

theorem exists_pullback_comparison_arrow {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') (a : Y ⟶ W) :
    ∃ d : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ a).obj E₀) ((derivedEtalePullback Λ a).obj E'),
      d.comp (DerivedArrowOver.cartesianArrow a E') a 0 = (DerivedArrowOver.cartesianArrow a E₀).comp c a 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree a E').bij (𝟙 Y) a (by simp) 0 0 (by omega) _).2 _

def PullbackArrow₂ {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') (a : Y ⟶ W) : DerivedArrowOver (𝟙 Y) 0 ((derivedEtalePullback Λ a).obj E₀) ((derivedEtalePullback Λ a).obj E') :=
  (exists_pullback_comparison_arrow c a).choose

theorem Ca_comp_cart {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') (a : Y ⟶ W) :
    (PullbackArrow₂ c a).comp (DerivedArrowOver.cartesianArrow a E') a 0 = (DerivedArrowOver.cartesianArrow a E₀).comp c a 0 := (exists_pullback_comparison_arrow c a).choose_spec

theorem Ca_naturality {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') {a : Y ⟶ W} {a' : X ⟶ W} (b : X ⟶ Y) (h : b ≫ a = a') :
    (PullbackArrow₂ c a').comp (DerivedArrowOver.tr E' b a a' h) b 0 = (DerivedArrowOver.tr E₀ b a a' h).comp (PullbackArrow₂ c a) b 0 := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree a E').bij b a' h 0 0 (by omega) _).1
  show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
  rw [DerivedArrowOver.comp_assoc _ _ _ (ef := b) (fg := a') (efg := a') (a := 0) (b := 0) (c := 0) (by simp) h h
      (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart, Ca_comp_cart,
    DerivedArrowOver.comp_assoc _ _ _ (ef := b) (fg := a) (efg := a') (a := 0) (b := 0) (c := 0) (by simp) (by simp) h
      (by omega) (by omega) (by omega), Ca_comp_cart,
    ← DerivedArrowOver.comp_assoc _ _ _ (ef := a') (fg := a) (efg := a') (a := 0) (b := 0) (c := 0) h (by simp) (by simp)
      (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart]

theorem Ca_restriction {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') {a : Y ⟶ W} {a' : X ⟶ W} (b : X ⟶ Y) (h : b ≫ a = a')
    {n : ℤ} (x : PullbackHypercohomologyAlong E' a n) :
    PullbackHypercohomologyAlong.res (K := E₀) (a := a) (n := n) ((PullbackArrow₂ c a).act x n) b a' h = (PullbackArrow₂ c a').act (x.res b a' h) n := by
  show (DerivedArrowOver.tr E₀ b a a' h).act ((PullbackArrow₂ c a).act x n) n = (PullbackArrow₂ c a').act ((DerivedArrowOver.tr E' b a a' h).act x n) n
  rw [DerivedArrowOver.act_act _ _ _ (ef := b) (d := 0) (by simp) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act _ _ _ (ef := b) (d := 0) (by simp) (by omega) (by omega) (by omega), Ca_naturality c b h]

theorem Ca_acyclic_limit_of_neighbourhoods [IsQuasiCompactSeparated W] {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') (hE₀ : Bdd E₀) (hE' : Bdd E')
    {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over W) (cn : Cone F) (hc : IsLimit cn)
    [∀ i, IsQuasiCompactSeparated (F.obj i).left] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    (H : ∀ k, ∃ (Q : SmallScheme₂) (q : Q ⟶ (F.obj k).left) (a : cn.pt.left ⟶ Q),
      a ≫ q = (cn.π.app k).left ∧ (PullbackArrow₂ c (q ≫ (F.obj k).hom)).Acyc) : (PullbackArrow₂ c cn.pt.hom).Acyc := by
  intro n k hk
  obtain rfl : k = n := by omega
  have wk : ∀ k, (cn.π.app k).left ≫ (F.obj k).hom = cn.pt.hom := fun k => Over.w (cn.π.app k)
  constructor
  · have inj : ∀ x : PullbackHypercohomologyAlong E' cn.pt.hom k, (PullbackArrow₂ c cn.pt.hom).act x k = 0 → x = 0 := by
      intro x hx
      obtain ⟨i, y, hy⟩ := lim_surj F cn hc E' hE' k x
      have hy2 : y.res (cn.π.app i).left cn.pt.hom (wk i) = x := hy
      subst hy2
      have h2 : PullbackHypercohomologyAlong.res (K := E₀) (a := (F.obj i).hom) (n := k) ((PullbackArrow₂ c (F.obj i).hom).act y k) (cn.π.app i).left
          cn.pt.hom (wk i) = 0 := by
        rw [Ca_restriction]; exact hx
      obtain ⟨j, a, hj⟩ := lim_inj F cn hc E₀ hE₀ k i _ h2
      rw [Ca_restriction] at hj
      obtain ⟨Q, q, b, hb, hQ⟩ := H j
      set y' := y.res (F.map a).left (F.obj j).hom (Over.w _) with hy'
      have h3 : (PullbackArrow₂ c (q ≫ (F.obj j).hom)).act (y'.res q (q ≫ (F.obj j).hom) rfl) k = 0 := by
        rw [← Ca_restriction, hj]; exact res_zero _ _ _
      have h4 : y'.res q (q ≫ (F.obj j).hom) rfl = 0 :=
        (hQ k k (by omega)).1 (h3.trans (DerivedArrowOver.act_zero _ (by omega)).symm)
      have e : (cn.π.app j).left ≫ (F.map a).left = (cn.π.app i).left := congrArg CommaMorphism.left (cn.w a)
      have e3 : y.res (cn.π.app i).left cn.pt.hom (wk i) =
          (y'.res q (q ≫ (F.obj j).hom) rfl).res b cn.pt.hom (by rw [← Category.assoc, hb, wk]) := by
        rw [hy', PullbackHypercohomologyAlong.res_res, PullbackHypercohomologyAlong.res_res]
        exact res_congr y (by rw [Category.assoc, ← e, ← hb, Category.assoc]) _ _
      rw [e3, h4]; exact res_zero _ _ _
    exact (injective_iff_map_eq_zero (DerivedArrowOver.actLinearMap (PullbackArrow₂ c cn.pt.hom) k k (by omega))).2 inj
  · intro x
    obtain ⟨i, y, hy⟩ := lim_surj F cn hc E₀ hE₀ k x
    have hy2 : y.res (cn.π.app i).left cn.pt.hom (wk i) = x := hy
    subst hy2
    obtain ⟨Q, q, b, hb, hQ⟩ := H i
    obtain ⟨z, hz⟩ := (hQ k k (by omega)).2 (y.res q (q ≫ (F.obj i).hom) rfl)
    have hz' : (PullbackArrow₂ c (q ≫ (F.obj i).hom)).act z k = y.res q (q ≫ (F.obj i).hom) rfl := hz
    refine ⟨PullbackHypercohomologyAlong.res (K := E') (a := q ≫ (F.obj i).hom) (n := k) z b cn.pt.hom (by rw [← Category.assoc, hb, wk]), ?_⟩
    show (PullbackArrow₂ c cn.pt.hom).act _ k = _
    rw [← Ca_restriction, hz', PullbackHypercohomologyAlong.res_res]
    exact res_congr y hb _ _
end ComparisonArrowLimit
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ComparisonArrowLimit
variable {Λ : Type} [Field Λ] {X Y Z V W : SmallScheme₂} {T : DerivedTensorData Λ}

theorem toHom_of_canon (h1 : DualityFormalProperties T) {ω E B : D Λ V} {t : Y ⟶ V} (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B))
    {ω₁ E₁ B₁ : D Λ Y} (π₁ : DerivedArrowOver (𝟙 _) 0 ω₁ (T.ten E₁ B₁)) (w : DerivedArrowOver t 0 ω₁ ω) (e : DerivedArrowOver t 0 E₁ E) (b : DerivedArrowOver t 0 B₁ B)
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hO : T.PairingLiesOver π₁ π w e b) (m : ℤ)
    (hcan : Function.Bijective (T.toHom (pc h1 π t) m)) : Function.Bijective (T.toHom π₁ m) := by
  obtain ⟨w₀, hw₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree t ω).bij (𝟙 _) t (by simp) 0 0 (by omega) ω₁).2 w
  obtain ⟨e₀, he₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree t E).bij (𝟙 _) t (by simp) 0 0 (by omega) E₁).2 e
  obtain ⟨b₀, hb₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree t B).bij (𝟙 _) t (by simp) 0 0 (by omega) B₁).2 b
  have cw : w₀.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := t) (k := 0) (by simp) (by omega)
    (by simp only at hw₀; rw [hw₀]; exact hw) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have ce : e₀.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := t) (k := 0) (by simp) (by omega)
    (by simp only at he₀; rw [he₀]; exact he) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have cb : b₀.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := t) (k := 0) (by simp) (by omega)
    (by simp only at hb₀; rw [hb₀]; exact hb) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hO₀ : T.PairingLiesOver π₁ (pc h1 π t) w₀ e₀ b₀ :=
    pairingOver_of_comp h1 (a := 𝟙 _) (by simp) π₁ (pc h1 π t) π w e b _ _ _ w₀ e₀ b₀ ce cb he hb hO (ov_pc_cart h1 π t) hw₀ he₀ hb₀
  exact toHom_transfer h1 π₁ (pc h1 π t) w₀ e₀ b₀ cw ce cb hO₀ m hcan

theorem good_nbhd (h1 : DualityFormalProperties T) (hL : StLimHom Λ) [IsQuasiCompactSeparated V] [IsNoetherian V] {ω E B : D Λ V}
    (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : IsConstructibleComplex B) (hω : Bdd ω) (hE : Bdd E)
    {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over V) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ i, Etale (F.obj i).hom ∧ IsAffineHom (F.obj i).hom)
    {i : I} {W' : SmallScheme₂} (w' : W' ⟶ (F.obj i).left) [Etale w'] [IsAffine W']
    {ω₁ E₁ B₁ : D Λ (pullback (c.π.app i).left w')} (π₁ : DerivedArrowOver (𝟙 _) 0 ω₁ (T.ten E₁ B₁))
    (w : DerivedArrowOver (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) 0 ω₁ ω)
    (e : DerivedArrowOver (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) 0 E₁ E)
    (b : DerivedArrowOver (pullback.fst (c.π.app i).left w' ≫ c.pt.hom) 0 B₁ B)
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hO : T.PairingLiesOver π₁ π w e b) (m : ℤ) :
    Function.Bijective (T.toHom π₁ m) := by
  have hQ : ∀ j, IsQuasiCompactSeparated ((F ⋙ Over.forget V).obj j) := fun j => over_isQuasiCompactSeparated_left (F.obj j) (hF j).2
  have hA : ∀ {j k} (a : j ⟶ k), IsAffineHom ((F ⋙ Over.forget V).map a) := fun a =>
    over_isAffineHom_left (F.map a) (hF _).2 (hF _).2
  have hEt : ∀ {j k} (a : j ⟶ k), Etale ((F ⋙ Over.forget V).map a) := fun a =>
    over_etale_left (F.map a) (hF _).1 (hF _).1
  have : IsQuasiCompactSeparated W' := ⟨inferInstance, inferInstance⟩
  have := hQ i
  have : IsAffineHom w' := affHom_of_affine4b (V := (F ⋙ Over.forget V).obj i) w'
  let c' := (Over.forget V).mapCone c
  have hc' : IsLimit c' := isLimit_forget F c hc
  let s : baseChangeDiagram (F ⋙ Over.forget V) w' ⟶ (Functor.const (Over i)).obj V :=
    { app := fun j => pullback.snd ((F ⋙ Over.forget V).map j.hom) w' ≫ w' ≫ (F.obj i).hom
      naturality := fun j k a => (pullback.lift_snd_assoc _ _ _ _).trans (Category.comp_id _).symm }
  have hp : ∀ j, (baseChangeCone (F ⋙ Over.forget V) c' w').π.app j ≫ s.app j =
      pullback.fst (c.π.app i).left w' ≫ c.pt.hom := fun j => by
    have e : (c.π.app i).left ≫ (F.obj i).hom = c.pt.hom := Over.w (c.π.app i)
    have e2 := pullback.condition_assoc (f := (c.π.app i).left) (g := w') (F.obj i).hom
    rw [← e, e2]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (by simp only [Category.comp_id]; rfl)
  have : Nonempty (Over i) := ⟨Over.mk (𝟙 i)⟩
  let G := Over.lift (baseChangeDiagram (F ⋙ Over.forget V) w') s
  have hG := Over.isLimitLiftCone (baseChangeDiagram (F ⋙ Over.forget V) w') s (baseChangeCone (F ⋙ Over.forget V) c' w') _ hp
    (baseChangeConeIsLimit (F ⋙ Over.forget V) c' hc' w')
  have : ∀ j, IsQuasiCompactSeparated (G.obj j).left := fun j => qsBaseChangeDiagramObj (F ⋙ Over.forget V) w' j
  have : ∀ {j k} (a : j ⟶ k), IsAffineHom (G.map a).left := fun a => baseChangeDiagram_aff (F ⋙ Over.forget V) w' a
  have hGe : ∀ j, Etale (G.obj j).hom := fun j =>
    etale_comp_comp _ _ _ (etale_pullback_snd _ _ (hEt j.hom)) inferInstance (hF i).1
  have hcan := lim_canon h1 hL π hd hB hω hE G _ hG hGe m
  exact toHom_of_canon h1 π π₁ w e b hw he hb hO m hcan

theorem acyclic_of_pullbackArrow_acyclic {S' X' : SmallScheme₂} {E₀ E' : D Λ W} (c : DerivedArrowOver (𝟙 W) 0 E₀ E') {s : S' ⟶ W} {p' : X' ⟶ S'} {g' : X' ⟶ W}
    {K' : D Λ X'} {L' : D Λ S'} (φ' : DerivedArrowOver p' 0 K' L') (ψ : DerivedArrowOver g' 0 K' E₀) (χ : DerivedArrowOver s 0 L' E') (h : IsBC φ' c ψ χ)
    (H : (PullbackArrow₂ c s).Acyc) : φ'.Acyc := by
  have hw := h.w
  have hsq := h.sq.w
  have : IsIso p' := h.sq.isIso_snd_of_isIso
  have hpg : p' ≫ s = g' := by simpa using hsq.symm
  obtain ⟨χ₀, hχ₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s E').bij (𝟙 _) s (by simp) 0 0 (by omega) L').2 χ
  obtain ⟨ψ₁, hψ₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s E₀).bij p' g' hpg 0 0 (by omega) K').2 ψ
  simp only at hχ₀ hψ₁
  have cχ : χ₀.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := s) (k := 0) (by simp) (by omega)
    (by rw [hχ₀]; exact h.c₂) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have cψ : ψ₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := g') (k := 0) hpg (by omega)
    (by rw [hψ₁]; exact h.c₁) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have aχ : χ₀.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree χ₀).2 cχ).acyc
  have aψ : ψ₁.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ₁).2 cψ).acyc
  have key : φ'.comp χ₀ p' 0 = ψ₁.comp (PullbackArrow₂ c s) p' 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree s E').bij p' (g' ≫ 𝟙 W) hsq.symm 0 0 (by omega) K').1
    show DerivedArrowOver.comp _ _ _ _ _ _ = DerivedArrowOver.comp _ _ _ _ _ _
    rw [DerivedArrowOver.comp_assoc _ _ _ (ef := p') (fg := s) (efg := g' ≫ 𝟙 W) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
        hsq.symm (by omega) (by omega) (by omega), hχ₀, hw,
      DerivedArrowOver.comp_assoc _ _ _ (ef := p') (fg := s) (efg := g' ≫ 𝟙 W) (a := 0) (b := 0) (c := 0) (by simp) (by simp)
        hsq.symm (by omega) (by omega) (by omega), Ca_comp_cart,
      ← DerivedArrowOver.comp_assoc _ _ _ (ef := g') (fg := s) (efg := g' ≫ 𝟙 W) (a := 0) (b := 0) (c := 0) hpg (by simp) rfl
        (by omega) (by omega) (by omega), hψ₁]
  have A : (φ'.comp χ₀ p' 0).Acyc := by
    rw [key]; exact DerivedArrowOver.Acyc.comp aψ H _ _
  exact DerivedArrowOver.Acyc.of_comp_right (by simp) (by omega) A aχ
end ComparisonArrowLimit
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ComparisonArrowLimit
variable {Λ : Type} [Field Λ] {X Y Z V W : SmallScheme₂} {T : DerivedTensorData Λ}

theorem bd_le {K : D Λ X} (h : Bd K) : ∃ b : ℤ, K.IsLE b := by
  obtain ⟨_, b, _, hb⟩ := h; exact ⟨b, hb⟩

theorem bdd_dual (h1 : DualityFormalProperties T) {ω E B : D Λ X} (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B)) (hd : T.IsDual π) (hω : Bdd ω)
    {b : ℤ} (hb : B.IsLE b) : Bdd E := by
  obtain ⟨a, ha⟩ := hω
  exact ⟨a - b, h1.ge π a b hd ha hb⟩

theorem exists_neighbourhood_Ca_acyclic (h1 : DualityFormalProperties T) (hL : StLimHom Λ) [IsQuasiCompactSeparated V] [IsNoetherian V] {ω E B : D Λ V}
    (π : DerivedArrowOver (𝟙 V) 0 ω (T.ten E B)) (hd : T.IsDual π) (hB : IsConstructibleComplex B) (hω : Bdd ω) (hE : Bdd E)
    {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over V) (cn : Cone F) (hc : IsLimit cn)
    (hF : ∀ i, Etale (F.obj i).hom ∧ IsAffineHom (F.obj i).hom)
    {ω' E' B' E₀ : D Λ cn.pt.left} (π' : DerivedArrowOver (𝟙 _) 0 ω' (T.ten E' B')) (π₀ : DerivedArrowOver (𝟙 _) 0 ω' (T.ten E₀ B'))
    (hd₀ : T.IsDual π₀) (w : DerivedArrowOver cn.pt.hom 0 ω' ω) (e : DerivedArrowOver cn.pt.hom 0 E' E) (b : DerivedArrowOver cn.pt.hom 0 B' B)
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hO : T.PairingLiesOver π' π w e b) (c : DerivedArrowOver (𝟙 _) 0 E₀ E')
    (hadj : T.Adj π₀ π' (DerivedArrowOver.id B') c) {A : Type} [CommRing A] [IsLocalRing A] {U : SmallScheme₂} (u : U ⟶ cn.pt.left)
    [Etale u] (πk : Sp A ⟶ U) :
    ∃ (Q : SmallScheme₂) (q : Q ⟶ U) (a : Sp A ⟶ Q), a ≫ q = πk ∧ (PullbackArrow₂ c (q ≫ u)).Acyc := by
  have hQ : ∀ j, IsQuasiCompactSeparated ((F ⋙ Over.forget V).obj j) := fun j => over_isQuasiCompactSeparated_left (F.obj j) (hF j).2
  have hA : ∀ {j k} (a : j ⟶ k), IsAffineHom ((F ⋙ Over.forget V).map a) := fun a =>
    over_isAffineHom_left (F.map a) (hF _).2 (hF _).2
  have hu : @Etale U ((Over.forget V).mapCone cn).pt u := ‹Etale u›
  obtain ⟨i, W', w', hw1, hw2, bb, hbo, hbw, hz⟩ := desc_nbhd (F ⋙ Over.forget V) ((Over.forget V).mapCone cn)
    (isLimit_forget F cn hc) (W := U) u (πk (IsLocalRing.closedPoint A))
  have hrange : Set.range πk ⊆ Set.range bb := by
    rintro _ ⟨y, rfl⟩
    have hs : y ⤳ IsLocalRing.closedPoint A := IsLocalRing.specializes_closedPoint y
    exact (hs.map πk.continuous).mem_open bb.isOpenEmbedding.isOpen_range hz
  refine ⟨_, bb, IsOpenImmersion.lift bb πk hrange, IsOpenImmersion.lift_fac _ _ _, ?_⟩
  have hbw' : bb ≫ u = pullback.fst (cn.π.app i).left w' := hbw
  have hfe : Etale (bb ≫ u) := inferInstance
  generalize hf : bb ≫ u = f at hfe hbw' ⊢
  obtain ⟨π₀Q, hO₀, -⟩ := h1.overExists π₀ (DerivedArrowOver.cartesianArrow f ω') (DerivedArrowOver.cartesianArrow f E₀) (DerivedArrowOver.cartesianArrow f B') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨π'Q, hO', -⟩ := h1.overExists π' (DerivedArrowOver.cartesianArrow f ω') (DerivedArrowOver.cartesianArrow f E') (DerivedArrowOver.cartesianArrow f B') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hdQ : T.IsDual π₀Q := T.et f _ π₀ _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hO₀ hd₀
  have hA' : T.Adj π₀Q π'Q (DerivedArrowOver.id _) (PullbackArrow₂ c f) :=
    h1.over_adj π₀Q π'Q π₀ π' (DerivedArrowOver.cartesianArrow f ω') (DerivedArrowOver.cartesianArrow f E₀) (DerivedArrowOver.cartesianArrow f B') (DerivedArrowOver.cartesianArrow f E') (DerivedArrowOver.cartesianArrow f B') (DerivedArrowOver.id B') c
      (DerivedArrowOver.id _) (PullbackArrow₂ c f) hO₀ hO' (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hadj ((DerivedArrowOver.id_comp _).trans (DerivedArrowOver.comp_id _).symm) (Ca_comp_cart c f)
  have hfg : f ≫ cn.pt.hom = pullback.fst (cn.π.app i).left w' ≫ cn.pt.hom := by rw [hbw']; skip
  have hOQ := h1.overComp₂ hfg π'Q π' π (DerivedArrowOver.cartesianArrow f ω') (DerivedArrowOver.cartesianArrow f E') (DerivedArrowOver.cartesianArrow f B') w e b hO' hO
  intro n k hk
  obtain rfl : k = n := by omega
  have b₀ := h1.toHom_bij π₀Q k hdQ
  have hw3 : @Etale W' (F.obj i).left w' := hw1
  have b' := good_nbhd h1 hL π hd hB hω hE F cn hc hF w' π'Q _ _ _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hw _ _)
    ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he _ _) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hb _ _) hOQ k
  have key : (T.toHom π₀Q k) ∘ (fun x => (PullbackArrow₂ c f).act x k) = T.toHom π'Q k := by
    funext x
    refine (h1.toHom_adj π₀Q π'Q _ _ hA' k x).trans ?_
    simp
  exact (Function.Bijective.of_comp_iff' b₀ _).1 (Eq.mp (congrArg Function.Bijective key.symm) b')

end ComparisonArrowLimit

theorem stProEt {Λ : Type} [Field Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (hL : StLimHom Λ) : StProEt T := by
  intro W V _ _ g hg ω' E' B' ω E B π' π w e b hw he hb hO hω hB hd
  have hgA : IsAffineHom g := IsProEt.isAffineHom hg
  have : IsQuasiCompactSeparated W := isQuasiCompactSeparated_of_isAffineHom g
  obtain ⟨I, _, _, F, p, ⟨hl⟩, hF⟩ := hg
  have hω' : Bdd ω' := DerivedArrowOver.IsCartesianOfDegree.bdd hw hω
  obtain ⟨b₀, hb₀⟩ := ComparisonArrowLimit.bd_le hB.1
  have hb₀' : B'.IsLE b₀ := EtaleCohomologyTheory.IsCartesianOfDegree.isLE hb b₀ b₀ (by omega)
  obtain ⟨E₀, π₀, hd₀⟩ := T.ex ω' B' hω'
  have hE : Bdd E := ComparisonArrowLimit.bdd_dual h1 π hd hω hb₀
  have hE' : Bdd E' := DerivedArrowOver.IsCartesianOfDegree.bdd he hE
  have hE₀ : Bdd E₀ := ComparisonArrowLimit.bdd_dual h1 π₀ hd₀ hω' hb₀'
  obtain ⟨c, hadj, -⟩ := h1.adj_ex π₀ π' (DerivedArrowOver.id B') hd₀
  refine (h1.adjoint_isCartesian π₀ π' _ c hadj (DerivedArrowOver.id_isCartesianOfDegree _) hd₀).2 ?_
  refine (DerivedArrowOver.isPush_iff_isCartesianOfDegree c).1 ?_
  refine DerivedArrowOver.isPush_of_strLoc c hE₀ hE' (fun x => x.Small) (fun M h => isZero_of_small M h) ?_
  intro x _ A _ _ s r hs _ _ X' p' g' K' L' φ' ψ χ hBC
  refine ComparisonArrowLimit.acyclic_of_pullbackArrow_acyclic c φ' ψ χ hBC ?_
  obtain ⟨I₂, _, _, F₂, p₂, ⟨hl₂⟩, hF₂⟩ := hs
  have hQ₂ : ∀ j, IsQuasiCompactSeparated (F₂.obj j).left := fun j => over_isQuasiCompactSeparated_left (F₂.obj j) (hF₂ j).2
  have hA₂ : ∀ {j k} (a : j ⟶ k), IsAffineHom (F₂.map a).left := fun a =>
    over_isAffineHom_left (F₂.map a) (hF₂ _).2 (hF₂ _).2
  refine ComparisonArrowLimit.Ca_acyclic_limit_of_neighbourhoods c hE₀ hE' F₂ (Cone.mk _ p₂) hl₂ fun k => ?_
  have := (hF₂ k).1
  exact ComparisonArrowLimit.exists_neighbourhood_Ca_acyclic h1 hL π hd hB hω hE F (Cone.mk _ p) hl hF π' π₀ hd₀ w e b hw he hb hO c hadj
    (F₂.obj k).hom (p₂.app k).left

theorem stBidOpen {Λ : Type} [Field Λ] (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ) : BidualityRestrictsToOpen T := by
  intro U X _ _ j _ ω' ω w hw hω hBid E' B' π' hd' hB'
  have hω' : Bdd ω' := DerivedArrowOver.IsCartesianOfDegree.bdd hw hω
  obtain ⟨b₀, hb₀⟩ := ComparisonArrowLimit.bd_le hB'.1
  obtain ⟨a₀, ha₀⟩ := ComparisonArrowLimit.bdd_dual h1 π' hd' hω' hb₀
  obtain ⟨B, b, hb, -, -⟩ := exists_isExt0 j B'
  obtain ⟨E, e, -, he⟩ := DerivedArrowOver.exists_push j E' a₀
  obtain ⟨π, hO, hd⟩ := h2.ext0 j π' w e b hw he hb hd'
  have hB : IsConstructibleComplex B := hCD.ext0 j b hb hB'
  obtain ⟨hE, hfl⟩ := hBid π hd hB
  have he' : e.IsCartesianOfDegree := he.isCartesianOfDegree_open ⟨a₀, ha₀⟩
  refine ⟨hCD.cart j e he' hE, ?_⟩
  exact T.et j _ _ w b e hw hb.1 he' ((h1.over_flip π' π w e b).1 hO) hfl
end EtaleDuality
end
end
