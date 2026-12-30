import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianAbelianSchemeByFiniteFlatSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianAffineNeighbourhoodHenselian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreFiniteSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing.AbelianSchemeProduct
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {R : Type} [CommRing R] {g : ℕ}
def prodAb (X Y : AbS R g) : AbS R (g + g) where
  A := pullback X.f Y.f
  f := prodStr X.f Y.f
  L := X.L.prod Y.L
  comm := RelativeGroupLaw.IsCommutative.prod X.comm Y.comm
  bundle := X.bundle.prodStr_commRing Y.bundle
  dim s := by
    have := X.bundle.smooth
    have := Y.bundle.smooth
    have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
    have := Y.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g Y.dim
    have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{0} g
    have : SmoothOfRelativeDimension g (pullback.fst X.f Y.f) := MorphismProperty.pullback_fst _ _ ‹_›
    have : SmoothOfRelativeDimension (g + g) (prodStr X.f Y.f) := inferInstance
    exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ _ s
      ((X.bundle.prodStr_commRing Y.bundle).connectedFibres s).nonempty
variable {X Y : AbS R g} {T T' : SmallScheme₄} {t : T ⟶ Sp R}
def productPointFst (z : (prodAb X Y).Pt t) : X.Pt t := prodFstPt z
def productPointSnd (z : (prodAb X Y).Pt t) : Y.Pt t := prodSndPt z
def productPointPair (x : X.Pt t) (y : Y.Pt t) : (prodAb X Y).Pt t := prodPairPt x y
@[simp] theorem productPointFst_productPointPair (x : X.Pt t) (y : Y.Pt t) : productPointFst (productPointPair x y) = x := prodFstPt_prodPairPt x y
@[simp] theorem productPointSnd_productPointPair (x : X.Pt t) (y : Y.Pt t) : productPointSnd (productPointPair x y) = y := prodSndPt_prodPairPt x y
theorem zero_eq : (0 : (prodAb X Y).Pt t) = productPointPair 0 0 := rfl
@[simp] theorem productPointFst_zero : productPointFst (0 : (prodAb X Y).Pt t) = 0 := by rw [zero_eq, productPointFst_productPointPair]
@[simp] theorem productPointSnd_zero : productPointSnd (0 : (prodAb X Y).Pt t) = 0 := by rw [zero_eq, productPointSnd_productPointPair]
theorem productPointFst_res {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t') (z : (prodAb X Y).Pt t) :
    productPointFst (Pt.res (prodAb X Y) ψ h z) = Pt.res X ψ h (productPointFst z) := Subtype.ext (Category.assoc _ _ _)
theorem productPointSnd_res {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t') (z : (prodAb X Y).Pt t) :
    productPointSnd (Pt.res (prodAb X Y) ψ h z) = Pt.res Y ψ h (productPointSnd z) := Subtype.ext (Category.assoc _ _ _)
theorem torsion_free [IsNoetherianRing R] (B : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R), X.Pt t → Y.Pt t → Pic T)
    (zl : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (y : Y.Pt t), B T t 0 y = 0)
    (zr : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t), B T t x 0 = 0)
    (nat : ∀ (T T' : SmallScheme₄) (t : T ⟶ Sp R) (t' : T' ⟶ Sp R) (ψ : T' ⟶ T) (h : ψ ≫ t = t') (x : X.Pt t) (y : Y.Pt t),
      pbc ψ (B T t x y) = B T' t' (Pt.res X ψ h x) (Pt.res Y ψ h y))
    {n : ℕ} (hn : 0 < n) (tor : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t) (y : Y.Pt t), n • B T t x y = 0)
    (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t) (y : Y.Pt t) : B T t x y = 0 := by
  let Q : Pic (pullback (prodAb X Y).f (prodAb X Y).f) := B _ _ (productPointFst (p1 (prodAb X Y))) (productPointSnd (p2 (prodAb X Y)))
  have hQ : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (a b : (prodAb X Y).Pt t), pbc (pair a b) Q = B T t (productPointFst a) (productPointSnd b) := by
    intro T t a b
    rw [nat _ _ _ t _ (pair_over a b), ← productPointFst_res, ← productPointSnd_res, res_pair_p1, res_pair_p2]
  have hB : IsBirigidified Q := fun T t a => ⟨by rw [hQ, productPointSnd_zero, zr], by rw [hQ, productPointFst_zero, zl]⟩
  have h0 : Q = 0 := eq_zero_of_nsmul bcEx_holds hB hn (tor _ _ _ _)
  have := hQ T t (productPointPair x 0) (productPointPair 0 y)
  rwa [h0, map_zero, productPointFst_productPointPair, productPointSnd_productPointPair, eq_comm] at this
end MiddleDegreeVanishing.AbelianSchemeProduct
namespace MiddleDegreeVanishing.AbelianSchemeProduct
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {X Y Z : AbS R g}
  {c : Pic X.A} {c' : Pic Y.A} {c'' : Pic Z.A}
omit [IsNoetherianRing R] in
theorem app_of_comp {f : Hom X Y} {f' : Hom Y X} {n : ℕ} (h : Hom.comp f' f = n • Hom.id X) {T : SmallScheme₄}
    (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app f' t (Hom.app f t x) = n • x := by
  rw [← Hom.comp_app, h, app_nsmul_id]
theorem adj_of {f : Hom X Y} {f' : Hom Y X} {m : ℕ} (hm : 0 < m) (hM : Mult c c' f m)
    (hc : Hom.comp f' f = m • Hom.id X) : Adj c c' f f' := by
  have hc' := (isogOf_holds R g X Y f f' m hm hc).2
  intro T s x y
  refine sub_eq_zero.1 (torsion_free (X := X) (Y := Y)
    (fun T t x y => bil c' (Hom.app f t x) y - bil c x (Hom.app f' t y)) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun T T' t t' ψ h x y => ?_) hm (fun T t x y => ?_) T s x y)
  · simp only [map_sub, picPullback_bil_eq_bil_res ψ h, Hom.app_res]
  · have e : m • y = Hom.app f t (Hom.app f' t y) := (app_of_comp hc' t y).symm
    rw [smul_sub, ← bil_nsmul_right, e, hM, sub_self]
theorem mult_of {f : Hom X Y} {f' : Hom Y X} {m : ℕ} (hm : 0 < m) (hM : Mult c c' f m)
    (hc : Hom.comp f' f = m • Hom.id X) : Mult c' c f' m := by
  have hc' := (isogOf_holds R g X Y f f' m hm hc).2
  intro T s x y
  rw [← adj_of hm hM hc, app_of_comp hc', bil_nsmul_left]
theorem mult_div {f : Hom X Y} {m n : ℕ} (hn : 0 < n) (h : Mult c c' (n • f) (n ^ 2 * m)) : Mult c c' f m := by
  intro T s x y
  refine sub_eq_zero.1 (torsion_free (X := X) (Y := X)
    (fun T t x y => bil c' (Hom.app f t x) (Hom.app f t y) - m • bil c x y) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun T T' t t' ψ h x y => ?_) (pow_pos hn 2) (fun T t x y => ?_) T s x y)
  · simp only [map_sub, map_nsmul, picPullback_bil_eq_bil_res ψ h, Hom.app_res]
  · have := h T t x y
    rw [Hom.app_nsmul, Hom.app_nsmul, bil_nsmul_left, bil_nsmul_right] at this
    rw [smul_sub, smul_smul, sub_eq_zero, ← this, sq, mul_smul]
theorem mult_cancel {f : Hom X Y} {f' : Hom Y X} {h : Hom Y Z} {m n N : ℕ} (hN : 0 < N)
    (hc : Hom.comp f' f = N • Hom.id X) (hM : Mult c c' f m) (hH : Mult c c'' (Hom.comp h f) (m * n)) :
    Mult c' c'' h n := by
  have hc' := (isogOf_holds R g X Y f f' N hN hc).2
  intro T s x y
  refine sub_eq_zero.1 (torsion_free (X := Y) (Y := Y)
    (fun T t x y => bil c'' (Hom.app h t x) (Hom.app h t y) - n • bil c' x y) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun T T' t t' ψ h x y => ?_) (Nat.mul_pos hN hN) (fun T t u v => ?_) T s x y)
  · simp only [map_sub, map_nsmul, picPullback_bil_eq_bil_res ψ h, Hom.app_res]
  · have h1 := hH T t (Hom.app f' t u) (Hom.app f' t v)
    have h2 := hM T t (Hom.app f' t u) (Hom.app f' t v)
    simp only [Hom.comp_app, app_of_comp hc', map_nsmul, bil_nsmul_left, bil_nsmul_right] at h1 h2
    rw [smul_sub, smul_smul, sub_eq_zero, mul_smul, h1, mul_comm m n, mul_smul, mul_comm N N, mul_smul,
      ← h2, smul_smul, smul_smul, smul_smul]
    congr 1; ring
theorem eq_zero_of_coprime {G : Type*} [AddCommGroup G] {t N : ℕ} (h : Nat.Coprime t N) {z : G}
    (h1 : t • z = 0) (h2 : N • z = 0) : z = 0 := by
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [h.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at this
  exact this
theorem isog_nsmul {N : ℕ} (hN : 0 < N) : IsIsog (N • Hom.id X) :=
  (isogOf_holds R g X X (N • Hom.id X) (Hom.id X) N hN (Hom.ext' (Category.comp_id _))).1
theorem divide {O : Type} [CommRing O] [StarRing O] {i : O →+* End Y} {t N : ℕ} {h : Hom X Y} {h' k' : Hom Y X}
    (hP : IsPol ⟨Y, i⟩ c' t) (hN : 0 < N) (hco : Nat.Coprime t N) (hA : Adj c c' h h') (hk : h' = N • k') :
    ∃ k, h = N • k := by
  refine (factor_holds R g g g X X Y (N • Hom.id X) h (isog_nsmul hN) fun T _ _ x hx => ?_).exists.imp
    fun k e => by rw [← e, Hom.comp_nsmul_id]
  rw [app_nsmul_id] at hx
  refine eq_zero_of_coprime hco (hP.ker T (Hom.app h _ x) fun T' ψ y => ?_) (by rw [← map_nsmul, hx, map_zero])
  rw [← Hom.app_res, hA, hk, Hom.app_nsmul, bil_nsmul_right, ← bil_nsmul_left, ← map_nsmul, hx, map_zero,
    bil_zero_left]
end MiddleDegreeVanishing.AbelianSchemeProduct
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl MiddleDegreeVanishing.AbelianSchemeProduct
theorem adjointCalculus_holds₂ : AdjCalc := fun _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ _ hm hM hc => ⟨adj_of hm hM hc, mult_of hm hM hc⟩, fun _ _ _ hn h => mult_div hn h,
    fun _ _ _ _ _ _ _ _ hN _ hc hM hH => mult_cancel hN hc hM hH,
    fun _ _ _ _ _ _ _ _ _ hP hN hco hA hk => divide hP hN hco hA hk⟩
end MiddleDegreeVanishing
namespace MiddleDegreeVanishing.AbelianSchemeProduct
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g}
  {c : Pic X.X.A} {c₁ : Pic Y₁.X.A} {c₂ : Pic Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
  {g₁ : Hom Y₁.X X.X} {g₂ : Hom Y₂.X X.X}
omit [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [Fintype W] [IsNoetherianRing R] [StarRing O] in
theorem comp_assoc' {g' g'' g''' g'''' : ℕ} {A : AbS R g'} {B : AbS R g''} {C : AbS R g'''} {D : AbS R g''''}
    (a : Hom C D) (b : Hom B C) (d : Hom A B) : Hom.comp (Hom.comp a b) d = Hom.comp a (Hom.comp b d) :=
  Hom.ext' (Category.assoc _ _ _).symm
variable {L} in
theorem dividesAt_trans_of_calculus (dv : DivisibilityAtPlaceCalculus) {w : W} {f₃ : Hom X.X Y₃.X} (h : L.DividesAtPlace₂ w f₁ f₂) (h' : L.DividesAtPlace₂ w f₂ f₃) : L.DividesAtPlace₂ w f₁ f₃ := by
  obtain ⟨b, ρ, hb, e⟩ := h
  obtain ⟨b', ρ', hb', e'⟩ := h'
  refine ⟨b' * b, Hom.comp ρ' ρ, ((dv O W L g R).1 w).2.2.1 b' b hb' hb, ?_⟩
  have k : End.h (X.i (b' * b)) = Hom.comp (End.h (X.i b')) (End.h (X.i b)) := by rw [map_mul]; rfl
  rw [k, ← comp_assoc', e', comp_assoc', e, comp_assoc']
variable {L} in
theorem dual (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) {w : W} {r t : ℕ} (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    (l₁ : IsOrderLinearHom X.i Y₁.i f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (e₁ : Hom.comp g₁ f₁ = L.mul X r)
    (e₂ : Hom.comp g₂ f₂ = L.mul X r) (m₁ : Mult c c₁ f₁ (L.l ^ r)) (m₂ : Mult c c₂ f₂ (L.l ^ r))
    (h : L.DividesAtPlace₂ w f₁ f₂) : L.DividesAtPlace₂ (L.c w) f₂ f₁ := by
  obtain ⟨b, ρ, hb, hρ⟩ := h
  obtain ⟨d1, d2, -, d4, d5, -⟩ := dv O W L g R
  have hN : 0 < L.l ^ r := pow_pos L.prime.pos r
  have hco : Nat.Coprime t (L.l ^ r) :=
    Nat.Coprime.pow_right r (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 ht))
  have A₁ : Adj c c₁ f₁ g₁ := ((ad R g X.X Y₁.X c c₁).1 f₁ g₁ _ hN m₁ e₁).1
  have A₂ : Adj c c₂ f₂ g₂ := ((ad R g X.X Y₂.X c c₂).1 f₂ g₂ _ hN m₂ e₂).1
  have k₁ : Hom.comp f₁ g₁ = L.l ^ r • Hom.id Y₁.X := (d4 X Y₁ f₁ g₁ _ hN l₁ e₁).2
  have hh : L.l ^ r • ρ = Hom.comp (End.h (Y₂.i b)) (Hom.comp f₂ g₁) := by
    rw [← Hom.comp_nsmul_id ρ, ← k₁, ← comp_assoc', ← hρ, l₂ b, comp_assoc']
  have A : Adj c₂ c₁ (Hom.comp f₁ (Hom.comp g₂ (End.h (Y₂.i (star b))))) (L.l ^ r • ρ) := by
    intro T s y₂ y₁
    rw [hh]
    simp only [Hom.comp_app]
    have h1 := A₁ T s (Hom.app g₂ s (Hom.app (End.h (Y₂.i (star b))) s y₂)) y₁
    have h2 := p₂.ros b T s (Hom.app f₂ s (Hom.app g₁ s y₁)) y₂
    have h3 := A₂ T s (Hom.app g₁ s y₁) (Hom.app (End.h (Y₂.i (star b))) s y₂)
    rw [h1, bil_comm c₂, bil_comm c]
    exact (h2.trans h3).symm
  obtain ⟨ρ', hρ'⟩ := (ad R g Y₂.X Y₁.X c₂ c₁).2.2.2 O Y₁.i t (L.l ^ r) _ _ ρ p₁ hN hco A rfl
  refine ⟨star b, ρ', ((d1 w).2.2.2.1 b).1 hb, ?_⟩
  refine (d5 X X Y₁ (End.h (X.i 1)) _ _ (d2 X 1 one_ne_zero)).2.2.2 _ hN ?_
  rw [← Hom.nsmul_comp _ ρ' f₂, ← hρ', comp_assoc', comp_assoc', ← l₂ (star b), ← comp_assoc' g₂, e₂, Hom.nsmul_id_comp,
    Hom.comp_nsmul]
variable {L} in
theorem first (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) {w : W} {r t : ℕ} (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    (l₁ : IsOrderLinearHom X.i Y₁.i f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (e₁ : Hom.comp g₁ f₁ = L.mul X r)
    (e₂ : Hom.comp g₂ f₂ = L.mul X r) (m₁ : Mult c c₁ f₁ (L.l ^ r)) (m₂ : Mult c c₂ f₂ (L.l ^ r)) :
    (L.DividesAtPlace₂ w f₁ f₂ ↔ L.DividesAtPlace₂ (L.c w) f₂ f₁) ∧ ((∀ u, L.Eqv u f₁ f₂ ∨ L.Eqv (L.c u) f₁ f₂) → IsoBy c₁ c₂ f₁ f₂) := by
  have D₁ : ∀ u, L.DividesAtPlace₂ u f₁ f₂ → L.DividesAtPlace₂ (L.c u) f₂ f₁ := fun u => dual dv ad ht p₁ p₂ l₁ l₂ e₁ e₂ m₁ m₂
  have D₂ : ∀ u, L.DividesAtPlace₂ u f₂ f₁ → L.DividesAtPlace₂ (L.c u) f₁ f₂ := fun u => dual dv ad ht p₂ p₁ l₂ l₁ e₂ e₁ m₂ m₁
  refine ⟨⟨D₁ w, fun h => L.cc w ▸ D₂ _ h⟩, fun h => ?_⟩
  have E : ∀ u, L.Eqv u f₁ f₂ := fun u => (h u).elim id fun k =>
    ⟨L.cc u ▸ D₂ _ k.2, L.cc u ▸ D₁ _ k.1⟩
  obtain ⟨-, -, -, d4, d5, d6⟩ := dv O W L g R
  have hN : 0 < L.l ^ r := pow_pos L.prime.pos r
  have q₁ : IsLinearWithQuasiInverse (X := X) (Y := Y₁) f₁ := ⟨l₁, g₁, _, hN, e₁⟩
  have q₂ : IsLinearWithQuasiInverse (X := X) (Y := Y₂) f₂ := ⟨l₂, g₂, _, hN, e₂⟩
  obtain ⟨θ, hθ⟩ := (d6 w X Y₁ Y₂ f₁ f₂ q₁ l₂).2.2.2 r g₁ e₁ fun u => (E u).1
  obtain ⟨θ', hθ'⟩ := (d6 w X Y₂ Y₁ f₂ f₁ q₂ l₁).2.2.2 r g₂ e₂ fun u => (E u).2
  have i₁ : Hom.comp θ' θ = Hom.id Y₁.X := (d5 X Y₁ Y₁ f₁ _ _ q₁).1 (by
    rw [comp_assoc', hθ, hθ']; exact Hom.ext' (Category.comp_id _).symm)
  have i₂ : Hom.comp θ θ' = Hom.id Y₂.X := (d5 X Y₂ Y₂ f₂ _ _ q₂).1 (by
    rw [comp_assoc', hθ', hθ]; exact Hom.ext' (Category.comp_id _).symm)
  refine ⟨θ, ⟨Hom.m θ', congrArg Hom.m i₁, congrArg Hom.m i₂⟩, (d5 X Y₁ Y₂ f₁ θ θ q₁).2.1 (hθ ▸ l₂),
    (ad R g X.X Y₁.X c c₁).2.2.1 Y₂.X c₂ f₁ g₁ θ _ 1 _ hN hN e₁ m₁ ?_, hθ⟩
  rw [hθ, mul_one]; exact m₂
end MiddleDegreeVanishing.AbelianSchemeProduct
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.AbelianSchemeProduct
theorem isogenyDeterminedByKernelAtPlace_of_calculus (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) : IsogenyDeterminedByKernelAtPlace := by
  intro O _ _ _ _ _ W _ L g R _ _ w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂
  refine ⟨fun g₁ g₂ l₁ l₂ e₁ e₂ m₁ m₂ => first dv ad ht p₁ p₂ l₁ l₂ e₁ e₂ m₁ m₂, fun a₁ a₂ h => ?_⟩
  obtain ⟨g₁, e₁⟩ := a₁.qi
  obtain ⟨g₂, e₂⟩ := a₂.qi
  refine (first (w := w) dv ad ht p₁ p₂ a₁.lin a₂.lin e₁ e₂ a₁.mult a₂.mult).2 fun u => ?_
  by_cases hw : u = w
  · subst hw; exact h
  by_cases hc : u = L.c w
  · subst hc; rw [L.cc]; exact h.symm
  exact Or.inl ⟨dividesAt_trans_of_calculus dv (a₁.off u hw hc).1 (a₂.off u hw hc).2, dividesAt_trans_of_calculus dv (a₂.off u hw hc).1 (a₁.off u hw hc).2⟩
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace MiddleDegreeVanishing.SG.ZeroSectionKernelQuotient
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

variable {R : Type} [CommRing R] {g g' : ℕ}

def zeroSection₂ (X : AbS R g) : Sp R ⟶ X.A := (0 : X.Pt (𝟙 _)).1

theorem zsec_comp_f_eq_id (X : AbS R g) : zeroSection₂ X ≫ X.f = 𝟙 _ := (0 : X.Pt (𝟙 _)).2

theorem zero_val (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) : (0 : X.Pt t).1 = t ≫ zeroSection₂ X :=
  (congrArg Subtype.val (map_zero (Pt.res X t (Category.comp_id t)))).symm

instance isClosedImmersion_zsec (X : AbS R g) : IsClosedImmersion (zeroSection₂ X) := by
  have := X.bundle.proper
  have : IsClosedImmersion (zeroSection₂ X ≫ X.f) := by rw [zsec_comp_f_eq_id]; infer_instance
  exact IsClosedImmersion.of_comp (zeroSection₂ X) X.f

theorem ker_snd {X : AbS R g} {Y : AbS R g'} (φ : Hom X Y) :
    pullback.fst (Hom.m φ) (zeroSection₂ Y) ≫ X.f = pullback.snd (Hom.m φ) (zeroSection₂ Y) := by
  rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, zsec_comp_f_eq_id, Category.comp_id]

theorem ker_iff {X : AbS R g} {Y : AbS R g'} (φ : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app φ t x = 0 ↔ ∃ s : T ⟶ pullback (Hom.m φ) (zeroSection₂ Y), s ≫ pullback.fst _ _ = x.1 := by
  constructor
  · intro h
    have h' : x.1 ≫ Hom.m φ = t ≫ zeroSection₂ Y := (congrArg Subtype.val h).trans (zero_val Y t)
    exact ⟨pullback.lift x.1 t h', pullback.lift_fst _ _ _⟩
  · rintro ⟨s, hs⟩
    have ht : s ≫ pullback.snd _ _ = t := by rw [← ker_snd, ← Category.assoc, hs, x.2]
    apply Subtype.ext
    show x.1 ≫ Hom.m φ = _
    rw [zero_val, ← hs, Category.assoc, pullback.condition, ← Category.assoc, ht]

theorem app_nsmul_id (X : AbS R g) (n : ℕ) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • Hom.id X) t x = n • x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact map_zero (Pt.res X x.1 x.2)
  | succ n ih =>
    rw [succ_nsmul, Hom.add_app, ih, succ_nsmul]
    exact congrArg _ (Subtype.ext (Category.comp_id _))

section
variable {R' : Type} [CommRing R'] {φ₀ : R →+* R'} {X : AbS R g} {X' : AbS R' g} {gA : X'.A ⟶ X.A}

def baseChangePoint (h : IsBC φ₀ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp R') : X'.Pt t' →+ X.Pt (t' ≫ spm φ₀) :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ gA, by rw [Category.assoc, h.pb.w, ← Category.assoc, x.2]⟩)
    fun x y => Subtype.ext (h.add t' x y)

@[simp] theorem baseChangePoint_val₃ (h : IsBC φ₀ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp R') (x : X'.Pt t') :
    (baseChangePoint h t' x).1 = x.1 ≫ gA := rfl

theorem baseChangePoint_inj (h : IsBC φ₀ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp R') : Function.Injective (baseChangePoint h t') :=
  fun x y e => Subtype.ext (h.pb.hom_ext (congrArg Subtype.val e) (x.2.trans y.2.symm))
end

theorem exists_lift_closedImmersion_of_flat {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {P G A E : SmallScheme₄} (tP : P ⟶ Sp O) [Flat tP] (jG : G ⟶ P) (kG : G ⟶ Sp K)
    (hG : IsPullback jG kG tP (spm (algebraMap O K))) (a : P ⟶ A) (c : E ⟶ A) [IsClosedImmersion c]
    (s : G ⟶ E) (hs : s ≫ c = jG ≫ a) : ∃ w : P ⟶ E, w ≫ c = a := by
  have hW : IsIso (pullback.fst a c) := ((clos_holds O K).2 P G tP kG jG hG).1 (pullback a c) (pullback.fst a c)
    ⟨pullback.lift jG s hs.symm, pullback.lift_fst _ _ _⟩
  exact ⟨inv (pullback.fst a c) ≫ pullback.snd a c, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem paste {A A' B B' S S' : SmallScheme₄} {σ : S' ⟶ S} {gA : A' ⟶ A} {fA : A ⟶ S} {fA' : A' ⟶ S'}
    (hA : IsPullback gA fA' fA σ) {gB : B' ⟶ B} {fB : B ⟶ S} {fB' : B' ⟶ S'} (hB : IsPullback gB fB' fB σ)
    {u : A ⟶ B} (hu : u ≫ fB = fA) {u' : A' ⟶ B'} (hu' : u' ≫ fB' = fA') (hc : u' ≫ gB = gA ≫ u) :
    IsPullback gA u' u gB := by
  have s : IsPullback (u' ≫ fB') gA σ (u ≫ fB) := by rw [hu', hu]; exact hA.flip
  exact (IsPullback.of_right s hc hB.flip).flip

section

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {g : ℕ}

theorem quot (X : AbS O g) (XK : AbS K g) (gX : XK.A ⟶ X.A) (hX : IsBC (algebraMap O K) X XK gX) (Z : AbS K g)
    (φ : Hom XK Z) (ψ : Hom Z XK) (m : ℕ) (hm : 0 < m) (hψφ : Hom.comp ψ φ = m • Hom.id XK) :
    ∃ (Y : AbS O g) (p : Hom X Y), IsIsog p ∧ ∀ {T : SmallScheme₄} (t : T ⟶ Sp K) (x : XK.Pt t),
      Hom.app p _ (baseChangePoint hX t x) = 0 ↔ Hom.app φ t x = 0 := by
  have := X.bundle.proper
  have := X.bundle.smooth
  let S := pullback (Hom.m φ) (zeroSection₂ Z)
  let ιS : S ⟶ XK.A := pullback.fst _ _
  let fS : S ⟶ Sp K := pullback.snd _ _
  have hιf : ιS ≫ XK.f = fS := ker_snd φ
  have memS : ∀ {T : SmallScheme₄} (t : T ⟶ Sp K) (x : XK.Pt t), Hom.app φ t x = 0 ↔ ∃ s : T ⟶ S, s ≫ ιS = x.1 :=
    fun t x => ker_iff φ t x
  have h₀ : (ιS ≫ gX) ≫ X.f = fS ≫ spm (algebraMap O K) := by
    rw [Category.assoc, hX.pb.w, ← Category.assoc, hιf]
  have hci : IsClosedImmersion (pullback.lift (ιS ≫ gX) fS h₀) := by
    have e : pullback.lift (ιS ≫ gX) fS h₀ = ιS ≫ hX.pb.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, hιf]
    rw [e]; infer_instance
  obtain ⟨E, c, j, hc, hjc, hpbE, hfl⟩ := (clos_holds O K).1 X.A S X.f fS (ιS ≫ gX) h₀ hci
  haveI := hc
  haveI := hfl
  have happEqZero : Hom.app φ fS ⟨ιS, hιf⟩ = 0 := (memS fS _).2 ⟨𝟙 _, Category.id_comp _⟩
  have hone : ∃ w : Sp O ⟶ E, w ≫ c = zeroSection₂ X := by
    obtain ⟨s, hs⟩ := (memS _ _).1 (map_zero (Hom.app φ (𝟙 (Sp K))))
    refine exists_lift_closedImmersion_of_flat (𝟙 _) (spm (algebraMap O K)) (𝟙 _) (IsPullback.of_vert_isIso ⟨by simp⟩) (zeroSection₂ X) c
      (s ≫ j) ?_
    have e := congrArg Subtype.val (map_zero (baseChangePoint hX (𝟙 (Sp K))))
    rw [baseChangePoint_val₃, zero_val, zero_val] at e
    rw [Category.assoc, hjc, ← Category.assoc, hs, zero_val]
    simpa using e
  let c0 : X.Pt (c ≫ X.f) := ⟨c, rfl⟩
  have hinv : ∃ w : E ⟶ E, w ≫ c = (-c0).1 := by
    obtain ⟨s, hs⟩ := (memS _ _).1 (show Hom.app φ fS (-⟨ιS, hιf⟩) = 0 by rw [map_neg, happEqZero, neg_zero])
    refine exists_lift_closedImmersion_of_flat (c ≫ X.f) j fS hpbE _ c (s ≫ j) ?_
    have e2 : Pt.res X j hpbE.w c0 = baseChangePoint hX fS ⟨ιS, hιf⟩ := Subtype.ext (by simp [c0, hjc])
    have e3 := congrArg Subtype.val (map_neg (Pt.res X j hpbE.w) c0)
    rw [e2, ← map_neg, baseChangePoint_val₃, Pt.res_val] at e3
    rw [Category.assoc, hjc, ← Category.assoc, hs, e3]
  let tP : pullback (c ≫ X.f) (c ≫ X.f) ⟶ Sp O := pullback.fst _ _ ≫ c ≫ X.f
  let x1 : X.Pt tP := ⟨pullback.fst _ _ ≫ c, Category.assoc _ _ _⟩
  let x2 : X.Pt tP := ⟨pullback.snd _ _ ≫ c, by rw [Category.assoc, ← pullback.condition]⟩
  have hmul0 : ∃ w : pullback (c ≫ X.f) (c ≫ X.f) ⟶ E, w ≫ c = (x1 + x2).1 := by
    let q := pullback.fst tP (spm (algebraMap O K))
    let k := pullback.snd tP (spm (algebraMap O K))
    have hq : q ≫ tP = k ≫ spm (algebraMap O K) := pullback.condition
    let z1 := hpbE.lift (q ≫ pullback.fst _ _) k (by rw [← hq] <;> simp [tP])
    let z2 := hpbE.lift (q ≫ pullback.snd _ _) k (by
      rw [← hq, Category.assoc, ← pullback.condition] <;> simp [tP])
    have hz1 : z1 ≫ j = q ≫ pullback.fst _ _ := hpbE.lift_fst _ _ _
    have hz2 : z2 ≫ j = q ≫ pullback.snd _ _ := hpbE.lift_fst _ _ _
    let y1 : XK.Pt k := ⟨z1 ≫ ιS, by rw [Category.assoc, hιf, hpbE.lift_snd]⟩
    let y2 : XK.Pt k := ⟨z2 ≫ ιS, by rw [Category.assoc, hιf, hpbE.lift_snd]⟩
    have hy : ∀ y : XK.Pt k, (∃ z, z ≫ ιS = y.1) → Hom.app φ k y = 0 := fun y h => (memS k y).2 h
    obtain ⟨s, hs⟩ := (memS _ _).1 (show Hom.app φ k (y1 + y2) = 0 by
      rw [map_add, hy y1 ⟨z1, rfl⟩, hy y2 ⟨z2, rfl⟩, add_zero])
    refine exists_lift_closedImmersion_of_flat tP q k (IsPullback.of_hasPullback _ _) _ c (s ≫ j) ?_
    have r1 : Pt.res X q hq x1 = baseChangePoint hX k y1 := Subtype.ext (by
      simp only [Pt.res_val, baseChangePoint_val₃, y1, x1, Category.assoc, ← hjc]
      rw [← Category.assoc z1, hz1, Category.assoc])
    have r2 : Pt.res X q hq x2 = baseChangePoint hX k y2 := Subtype.ext (by
      simp only [Pt.res_val, baseChangePoint_val₃, y2, x2, Category.assoc, ← hjc]
      rw [← Category.assoc z2, hz2, Category.assoc])
    have e3 := congrArg Subtype.val (map_add (Pt.res X q hq) x1 x2)
    rw [r1, r2, ← map_add, baseChangePoint_val₃, Pt.res_val] at e3
    rw [Category.assoc, hjc, ← Category.assoc, hs, e3]
  obtain ⟨wm, hwm⟩ := hmul0
  have hmX : IsFinite (Hom.m (m • Hom.id X)) :=
    (isogOf_holds O g X X (m • Hom.id X) (Hom.id X) m hm (Hom.ext' (Category.comp_id _))).1.1
  let ιm := pullback.fst (Hom.m (m • Hom.id X)) (zeroSection₂ X)
  obtain ⟨wf, hwf⟩ : ∃ w : E ⟶ pullback (Hom.m (m • Hom.id X)) (zeroSection₂ X), w ≫ ιm = c := by
    have hk0 : Hom.app (m • Hom.id X) _ (baseChangePoint hX fS ⟨ιS, hιf⟩) = 0 := by
      rw [app_nsmul_id, ← map_nsmul, ← app_nsmul_id, ← hψφ, Hom.comp_app, happEqZero, map_zero, map_zero]
    obtain ⟨s, hs⟩ := (ker_iff _ _ _).1 hk0
    exact exists_lift_closedImmersion_of_flat (c ≫ X.f) j fS hpbE c ιm s (by rw [hs, baseChangePoint_val₃, hjc])
  have hfin : IsFinite (c ≫ X.f) := by
    have : IsClosedImmersion (wf ≫ ιm) := by rw [hwf]; infer_instance
    have : IsClosedImmersion wf := IsClosedImmersion.of_comp wf ιm
    rw [← hwf, Category.assoc, ker_snd]; infer_instance
  have : LocallyOfFinitePresentation (c ≫ X.f) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  obtain ⟨wo, hwo⟩ := hone
  obtain ⟨wi, hwi⟩ := hinv
  obtain ⟨P, gP, LP, p, hg, -, hb, hcm, hpf, hpfl, -, hps, hpm, hk, -, -⟩ :=
    X.L.exists_quotient_abelianSchemePropertyBundle_of_finiteFlat_subgroup X.bundle (fun t x y => X.comm t x y)
      (X.L.exists_isAffineOpen_forall_mem_of_smooth_of_henselianLocalRing) c
      (fun t => ⟨t ≫ wo, by rw [Category.assoc, hwo]; exact (zero_val X t).symm⟩)
      (fun {T} t x y ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => by
        obtain ⟨r, hr1, hr2⟩ : ∃ r : T ⟶ pullback (c ≫ X.f) (c ≫ X.f),
            r ≫ pullback.fst _ _ = e₁ ∧ r ≫ pullback.snd _ _ = e₂ :=
          ⟨pullback.lift e₁ e₂ (by rw [← Category.assoc, h₁, x.2, ← Category.assoc, h₂, y.2]),
            pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
        have hr : r ≫ tP = t := by
          show r ≫ pullback.fst _ _ ≫ c ≫ X.f = t
          rw [← Category.assoc, hr1, ← Category.assoc, h₁, x.2]
        have ex : Pt.res X r hr x1 = x := Subtype.ext (by
          show r ≫ pullback.fst _ _ ≫ c = x.1
          rw [← Category.assoc, hr1, h₁])
        have ey : Pt.res X r hr x2 = y := Subtype.ext (by
          show r ≫ pullback.snd _ _ ≫ c = y.1
          rw [← Category.assoc, hr2, h₂])
        refine ⟨r ≫ wm, ?_⟩
        rw [Category.assoc, hwm, ← Pt.res_val (X := X) r hr (x1 + x2), map_add, ex, ey]
        rfl)
      (fun {T} t x ⟨e₁, h₁⟩ => by
        have he : e₁ ≫ (c ≫ X.f) = t := by rw [← Category.assoc, h₁, x.2]
        have ex : Pt.res X e₁ he c0 = x := Subtype.ext h₁
        refine ⟨e₁ ≫ wi, ?_⟩
        rw [Category.assoc, hwi, ← Pt.res_val (X := X) e₁ he (-c0), map_neg, ex]
        rfl)
  have := hb.smooth
  obtain ⟨d, hd⟩ := LP.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have hw : (gX ≫ p) ≫ gP = XK.f ≫ spm (algebraMap O K) := by rw [Category.assoc, hg, hX.pb.w]
  have hsq := paste hX.pb (IsPullback.of_hasPullback gP (spm (algebraMap O K))) hg
    (pullback.lift_snd (gX ≫ p) XK.f hw) (pullback.lift_fst _ _ _)
  have : IsFinite (pullback.lift (gX ≫ p) XK.f hw) := MorphismProperty.of_isPullback hsq hpf
  have : Surjective (pullback.lift (gX ≫ p) XK.f hw) := MorphismProperty.of_isPullback hsq hps
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
  have : SmoothOfRelativeDimension d (pullback.snd gP (spm (algebraMap O K))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback gP _) hd
  obtain ⟨x, hx⟩ := (XK.bundle.connectedFibres (IsLocalRing.closedPoint K)).nonempty
  have hne : ((pullback.snd gP (spm (algebraMap O K))).base ⁻¹' {IsLocalRing.closedPoint K}).Nonempty := by
    refine ⟨(pullback.lift (gX ≫ p) XK.f hw).base x, ?_⟩
    show (pullback.snd gP _).base ((pullback.lift _ _ hw).base x) ∈ ({_} : Set _)
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    exact hx
  have hdg : d = g := by
    have h1 := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ d _ hne
    rw [topologicalKrullDim_preimage_eq_of_isFinite_of_surjective XK.f _ _ (pullback.lift_snd _ _ hw),
      XK.dim] at h1
    exact_mod_cast h1.symm
  rw [hdg] at hd
  let Y : AbS O g := ⟨P, gP, LP, fun t x y => hcm t x y, hb, fun s =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq gP g s (hb.connectedFibres s).nonempty⟩
  let πY : Hom X Y := ⟨⟨p, hg⟩, fun t x y => hpm t x y⟩
  refine ⟨Y, πY, ⟨hpf, hpfl, hps⟩, fun {T} t x => ?_⟩
  have key : Hom.app πY _ (baseChangePoint hX t x) = 0 ↔ ∃ e : T ⟶ E, e ≫ c = x.1 ≫ gX := hk _ (baseChangePoint hX t x)
  rw [key]
  constructor
  · rintro ⟨e, he⟩
    have hw : e ≫ c ≫ X.f = t ≫ spm (algebraMap O K) := by
      rw [← Category.assoc, he, Category.assoc, hX.pb.w, ← Category.assoc, x.2]
    refine (memS t x).2 ⟨hpbE.lift e t hw, hX.pb.hom_ext ?_ ?_⟩
    · rw [Category.assoc, ← hjc, ← Category.assoc, hpbE.lift_fst, he]
    · rw [Category.assoc, hιf, hpbE.lift_snd, x.2]
  · intro h
    obtain ⟨s, hs⟩ := (memS t x).1 h
    exact ⟨s ≫ j, by rw [Category.assoc, hjc, ← Category.assoc, hs]⟩

end
end MiddleDegreeVanishing.SG.ZeroSectionKernelQuotient
end
end
