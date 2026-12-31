import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.ContinuousSections
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ShriekUnit
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteEtaleTrace
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CupProductUniqueness
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension EtaleSectionMultiplication EtaleSectionRestriction
variable {Λ : Type} [CommRing Λ]

theorem cup_unique {X Y Vs W : SmallScheme₂} {j : X ⟶ Y} [IsOpenImmersion j] {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y}
    {e : DerivedArrowOver j 0 K L} (he : e.IsExt0) {ε : W ⟶ Y} {jV : Vs ⟶ W} {eV : Vs ⟶ X} (sq : IsPullback jV eV ε j)
    {Q : EtaleCohomologyTheory.D Λ W} {Q' : EtaleCohomologyTheory.D Λ Vs} (χ : DerivedArrowOver jV 0 Q' Q) (hχ : χ.IsCartesianOfDegree) (w : DerivedArrowOver eV 0 Q' K) (E : DerivedArrowOver ε 0 Q L)
    (hE : χ.comp E (jV ≫ ε) 0 = w.comp e (jV ≫ ε) 0 sq.w.symm)
    (v : DerivedArrowOver (𝟙 Y) 0 L L) (x : DerivedArrowOver (𝟙 X) 0 K K) (hv : e.comp v j 0 = x.comp e j 0)
    (m : DerivedArrowOver (𝟙 W) 0 Q Q) (m' : DerivedArrowOver (𝟙 Vs) 0 Q' Q') (hm : m'.comp χ jV 0 = χ.comp m jV 0)
    (hw : m'.comp w eV 0 = w.comp x eV 0) :
    E.comp v ε 0 = m.comp E ε 0 := by
  refine (he.bij sq χ hχ 0 (w.comp x eV 0)).unique ?_ ?_
  · rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := jV ≫ ε) (fg := ε) (efg := jV ≫ ε) χ E v rfl (by simp) (by simp)
        (by omega) (by omega) (by omega), hE,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := jV ≫ ε) (fg := j) (efg := jV ≫ ε) w e v sq.w.symm (by simp) (by simp)
        (by omega) (by omega) (by omega), hv,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := eV) (fg := j) (efg := jV ≫ ε) w x e (by simp) (by simp) sq.w.symm
        (by omega) (by omega) (by omega)]
  · rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := jV) (fg := ε) (efg := jV ≫ ε) χ m E (by simp) (by simp) rfl
        (by omega) (by omega) (by omega), ← hm,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := jV) (fg := jV ≫ ε) (efg := jV ≫ ε) m' χ E (by simp) rfl (by simp)
        (by omega) (by omega) (by omega), hE,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := eV) (fg := jV ≫ ε) (efg := jV ≫ ε) m' w e (by simp) sq.w.symm sq.w.symm
        (by omega) (by omega) (by omega), hw]

theorem mul_gen {Y X : SmallScheme₂} {Q : EtaleCohomologyTheory.D Λ Y} {e : Y ⟶ X} (m : DerivedArrowOver (𝟙 Y) 0 Q Q) (c : EtaleHypercohomology Q 0) (x : EtaleHypercohomology (done Λ X) 0)
    (h : m.comp c (𝟙 Y) 0 (Category.id_comp _) = c.comp ((DerivedArrowOver.u e).act x 0) (𝟙 Y) 0 (Category.id_comp _)) :
    m.comp (c.comp (DerivedArrowOver.u e) e 0 (Category.id_comp _)) e 0 (Category.id_comp _) =
      (c.comp (DerivedArrowOver.u e) e 0 (Category.id_comp _)).comp x e 0 (Category.comp_id _) := by
  rw [← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := 𝟙 _) (fg := e) (efg := e) _ _ (DerivedArrowOver.u e)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega), h,
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := 𝟙 _) (fg := e) (efg := e) _ _ (DerivedArrowOver.u e)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_comp_u _ _ (add_zero 0),
    DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (ef := e) (fg := e) (efg := e) _ (DerivedArrowOver.u e) x
      (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]

section bar
variable {T G D S : Type} [TopologicalSpace T] [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S]
  (B : BarDat T G D S) (hf : ∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s')
  (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s)

def funIm (e : {t | ∃ x s, B.u x s = t}) : Λ := a (Exists.choose_spec e.2).choose

include hf ha in
theorem funIm_eq (e : {t | ∃ x s, B.u x s = t}) (x : D) (s : S) (h : B.u x s = e.1) : funIm B a e = a s := by
  have h1 := (Exists.choose_spec e.2).choose_spec
  obtain ⟨g, -, hg⟩ := hf _ _ x s (h1.trans h.symm)
  rw [← hg, ha]; rfl

include hf ha in
theorem funIm_lc : IsLocallyConstant (show B.im.E → Λ from funIm B a) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ?_
  obtain ⟨x, s, h⟩ := e.2
  refine ⟨Subtype.val ⁻¹' (Set.range fun x => B.u x s),
    ((B.loc s).isOpenMap.isOpen_range).preimage continuous_subtype_val, ⟨x, h⟩, ?_⟩
  rintro e' ⟨x', h'⟩
  exact (funIm_eq B hf a ha e' x' s h').trans (funIm_eq B hf a ha e x s h).symm

def funBar (k : ℕ) (e : (B.bar k).E) : Λ := a e.1.2

theorem funBar_lc (k : ℕ) : IsLocallyConstant (funBar (Λ := Λ) B a k) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ?_
  obtain ⟨i, x⟩ := e
  exact ⟨Set.range (Sigma.mk i), isOpen_range_sigmaMk, ⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; rfl⟩
end bar

variable {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U)
  (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s)

def mulImg : P Λ (M hH hP hO A) ⟶ P Λ (M hH hP hO A) :=
  locallyConstantMul _ _ (funIm_lc (bar hH hP hO A) (bar_fib hH hP hO A) a ha)

theorem cls_mul (x : EtaleHypercohomology (done Λ U.X) 0) (hxa : ∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s)
    (φ : DerivedArrowOver (𝟙 (PreimageEtaleScheme A).left) 0 ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (M hH hP hO A)))
      ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (M hH hP hO A))))
    (hφ : φ.comp (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _) (eh (PreimageEtaleScheme A)) 0 (Category.id_comp _) =
      (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (mulImg hH hP hO A a ha))) (eh (PreimageEtaleScheme A)) 0
        (Category.comp_id _)) :
    φ.act (cls hH hP hO A) 0 = (cls hH hP hO A).comp ((DerivedArrowOver.u (eV A)).act x 0) (𝟙 _) 0 (Category.id_comp _) := by
  apply (etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A)).injective
  rw [etSec_nat (mulImg hH hP hO A a ha) (PreimageEtaleScheme A) φ hφ]
  apply Subtype.ext
  funext v
  have L := etSec_comp (M hH hP hO A) (PreimageEtaleScheme A) (cls hH hP hO A) ((DerivedArrowOver.u (eV A)).act x 0) v
  refine Eq.trans ?_ L.symm
  have hs : etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A) (cls hH hP hO A) = ⟨one hH hP hO A, good_one hH hP hO A⟩ :=
    LinearEquiv.apply_symm_apply _ _
  obtain ⟨z, s, hz⟩ := mem_of_cpt hH hP hO A v
  have hb : funIm (bar hH hP hO A) a ⟨v.tp, mem_of_cpt hH hP hO A v⟩ = a s :=
    funIm_eq _ (bar_fib hH hP hO A) a ha _ z s hz
  have hv : v.1 ≫ eV A = (U.u z s).1 := by
    apply (cancel_mono U.j).1
    have h1 : v.1 ≫ preimageOpenImmersion A = evalPoint v.tp := v.complexPoint_comp_eq_evalPoint
    have h2 : evalPoint v.tp ≫ A.ε = (U.u z s).1 ≫ U.j := hz ▸ evalPoint_uniformisation_comp hH A z s
    exact (Category.assoc _ _ _).trans ((congrArg (fun g => v.1 ≫ g) (sq A).w.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.ε) h1).trans h2)))
  have hr : lcEquiv (PreimageEtaleScheme A).left (ModuleCat.of Λ Λ) ((DerivedArrowOver.u (eV A)).act x 0) (v.1 (IsLocalRing.closedPoint ℂ)) = a s := by
    refine (lcEquiv_act (eV A) (ModuleCat.of Λ Λ) x (v.1 (IsLocalRing.closedPoint ℂ))).trans ?_
    rw [← hxa z s]
    have : (eV A) (v.1 (IsLocalRing.closedPoint ℂ)) = (U.u z s).pt := by
      show _ = (U.u z s).1 _
      rw [← hv]; rfl
    rw [this]
  rw [hr, hs]
  show finsuppMulCoeff (funIm (bar hH hP hO A) a) (Finsupp.single ⟨v.tp, mem_of_cpt hH hP hO A v⟩ 1) =
    a s • Finsupp.single ⟨v.tp, mem_of_cpt hH hP hO A v⟩ 1
  rw [finsuppMulCoeff_single, Finsupp.smul_single, hb]
  simp

theorem ext_mul (x : EtaleHypercohomology (done Λ U.X) 0) (v : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J) (hv : U.IsCup x v)
    (hxa : ∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s) :
    (ext hH hP hO A).comp v A.ε 0 (Category.comp_id _) =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (mulImg hH hP hO A a ha))).comp (ext hH hP hO A) A.ε 0 (Category.id_comp _) := by
  let y : ShiftedHom (LocalHomeoSheafComplex Λ (M hH hP hO A)) (LocalHomeoSheafComplex Λ (M hH hP hO A)) (0 : ℤ) :=
    ShiftedHom.mk₀ (0 : ℤ) rfl ((singleTerm₂ Λ _).map (mulImg hH hP hO A a ha))
  have hn := cart_naturality (f := preimageOpenImmersion A) y
  refine cup_unique U.he (sq A) (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    ((cls hH hP hO A).comp (DerivedArrowOver.u (eV A)) (eV A) 0 (Category.id_comp _)) _ (ext_spec hH hP hO A) v x hv _
    (DerivedArrowOver.ofD (y.map (derivedEtalePullback Λ (preimageOpenImmersion A)))) hn ?_
  have h1 := cls_mul hH hP hO A a ha x hxa (DerivedArrowOver.ofD (y.map (derivedEtalePullback Λ (preimageOpenImmersion A)))) hn
  rw [DerivedArrowOver.act_id_map _ _ (add_zero 0)] at h1
  exact mul_gen _ _ _ h1

end CupProductUniqueness
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CupProductChainMultiplication
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension BarChainComplex EtaleSectionMultiplication CupProductUniqueness
variable {Λ : Type} [CommRing Λ]

theorem pushforward_locallyConstantMul_eq_smul {T : Type} [TopologicalSpace T] [CHaus T] {q q' : LocalHomeoOver T} (c : q'.E → q.E) (hc : Continuous c)
    (hq : ∀ x, q.q (c x) = q'.q x) (b : q.E → Λ) (hb : IsLocallyConstant b) (r : Λ) (h : ∀ x, b (c x) = r) :
    freeSheafPushforward c hc hq ≫ locallyConstantMul q b hb = r • freeSheafPushforward c hc hq := by
  have e : finsuppMulCoeff b ∘ₗ Finsupp.lmapDomain Λ Λ c = r • Finsupp.lmapDomain Λ Λ c := by
    refine Finsupp.lhom_ext fun x s => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      finsuppMulCoeff_single, Finsupp.smul_single, h, smul_eq_mul, mul_comm]
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  exact congr($e (f.1 v))

theorem act_scale {X : SmallScheme₂} {F F' : Sh Λ X} {n : ℤ} (p : F ⟶ F') (m : F' ⟶ F') (r : Λ) (h : p ≫ m = r • p)
    (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map m)).act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map p)).act c n) n =
      r • (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map p)).act c n := by
  rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _),
    ofD0_sgl_map_comp, h, DerivedArrowOver.ofD_degreeZero_single_map, Linear.comp_smul, DerivedArrowOver.ofSh_smul, ← DerivedArrowOver.ofD_degreeZero_single_map,
    DerivedArrowOver.smul_act _ _ _ (zero_add _)]

section bar
variable {T G D S : Type} [TopologicalSpace T] [CHaus T] [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S]
  (B : BarDat T G D S) (hf : ∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s')
  (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s)

def mulBar (k : ℕ) : P Λ (B.bar k) ⟶ P Λ (B.bar k) := locallyConstantMul _ _ (funBar_lc B a k)

def mulIm : P Λ B.im ⟶ P Λ B.im := locallyConstantMul _ _ (funIm_lc B hf a ha)

include ha in
theorem face_b (k : ℕ) (j : Fin (k + 2)) (x) : funBar (Λ := Λ) B a k (B.face k j x) = funBar B a (k + 1) x := by
  by_cases h : j = 0
  · simp only [BarDat.face, h, dite_true, funBar]
    have := ha (x.1.1 0)⁻¹ x.1.2
    exact this
  · simp only [BarDat.face, h, dite_false, funBar]

include ha in
theorem d_comp_mulBar (k : ℕ) : B.d Λ k ≫ mulBar B a k = mulBar B a (k + 1) ≫ B.d Λ k := by
  unfold BarDat.d
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  exact pushforward_comp_locallyConstantMul _ _ _ _ _ _ _ (face_b B a ha k j)

theorem augmentation_comp_mulIm : B.ε Λ ≫ mulIm B hf a ha = mulBar B a 0 ≫ B.ε Λ :=
  pushforward_comp_locallyConstantMul _ _ _ _ _ _ _ fun x => funIm_eq B hf a ha _ x.2 x.1.2 rfl

theorem pushH_mul_on_sheet (k : ℕ) (i : (Fin k → G) × S) :
    freeSheafPushforward (q := B.bar k) (q' := B.sheet i.2) (fun x : D => (⟨i, x⟩ : Σ i : (Fin k → G) × S, D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D)) (fun _ => rfl) ≫ mulBar B a k =
    a i.2 • freeSheafPushforward (q := B.bar k) (q' := B.sheet i.2) (fun x : D => (⟨i, x⟩ : Σ i : (Fin k → G) × S, D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D)) (fun _ => rfl) :=
  pushforward_locallyConstantMul_eq_smul _ _ _ _ _ _ fun _ => rfl

theorem act_sheet {n : ℕ} (o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n) (k : ℕ) (i : (Fin k → G) × S) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (mulBar B a k))).act (zb B o k i) n = a i.2 • zb B o k i :=
  act_scale _ _ _ (pushH_mul_on_sheet B a k i) _
end bar

variable {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s)

def barMultiplicationMap : (hd h A).Map (hd h A) where
  f k := mulBar (B h A) a k
  a := mulIm (B h A) (bar_fib h.hH h.hP h.hO A) a ha
  wd k := d_comp_mulBar (B h A) a ha k
  wε := augmentation_comp_mulIm (B h A) (bar_fib h.hH h.hP h.hO A) a ha

theorem mulRep_single (s : U.S) :
    (mulRep Λ G a ha).hom (MonoidAlgebra.single s (1 : Λ)) = MonoidAlgebra.single s (a s) := by
  show Finsupp.linearCombination Λ (fun s => MonoidAlgebra.single s (a s))
    ((MonoidAlgebra.coeffLinearEquiv Λ) (MonoidAlgebra.single s (1 : Λ))) = _
  simp

theorem mulBar_act_eq_chainsMap (k : ℕ) (w : EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ ((B h A).bar k))) n) :
    (cx h A).ψ k ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (mulBar (B h A) a k))).act w n) =
      (groupHomology.chainsMap (MonoidHom.id G) (mulRep Λ G a ha)).f k ((cx h A).ψ k w) := by
  let ψ : EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ ((B h A).bar k))) n ≃ₗ[Λ]
      ((groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G U.S)).X k) := (cx h A).ψ k
  let F : EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ ((B h A).bar k))) n →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ ((B h A).bar k))) n :=
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (mulBar (B h A) a k))).actLinearMap n n (zero_add _)
  have key : (ψ.toLinearMap ∘ₗ F ∘ₗ ψ.symm.toLinearMap) =
      ((groupHomology.chainsMap (MonoidHom.id G) (mulRep Λ G a ha)).f k).hom := by
    refine Finsupp.lhom_ext' fun g => MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    have hb := sheet_class_eq_single h A k (g, s)
    show ψ (F (ψ.symm (Finsupp.single g (MonoidAlgebra.single s 1)))) =
      ((groupHomology.chainsMap (MonoidHom.id G) (mulRep Λ G a ha)).f k).hom
        (Finsupp.single g (MonoidAlgebra.single s 1))
    have hb' : ψ.symm (Finsupp.single g (MonoidAlgebra.single s 1)) = zb (B h A) h.o k (g, s) :=
      (LinearEquiv.symm_apply_eq _).2 hb.symm
    rw [groupHomology.chainsMap_f_single, hb']
    have h1 : F (zb (B h A) h.o k (g, s)) = a s • zb (B h A) h.o k (g, s) := act_sheet (B h A) a h.o k (g, s)
    rw [h1, map_smul]
    have h2 : ψ (zb (B h A) h.o k (g, s)) = Finsupp.single g (MonoidAlgebra.single s 1) := hb
    rw [h2, mulRep_single]
    simp [Finsupp.smul_single]
  have h3 := congr($key (ψ w))
  have h4 : (ψ.toLinearMap ∘ₗ F ∘ₗ ψ.symm.toLinearMap) (ψ w) = ψ (F w) := by
    show ψ (F (ψ.symm (ψ w))) = ψ (F w)
    rw [LinearEquiv.symm_apply_apply]
  exact h4.symm.trans h3

end CupProductChainMultiplication
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CupProductAction
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension BarChainComplex BarCohomologyComparison EtaleSectionMultiplication CupProductUniqueness CupProductChainMultiplication
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U : UniformisationData₃ Λ G D}

theorem cohomologyDegreeCast_act {X : SmallScheme₂} {K : EtaleCohomologyTheory.D Λ X} (v : DerivedArrowOver (𝟙 X) 0 K K) {a b : ℤ} (e : a = b) (y : EtaleHypercohomology K a) :
    cohomologyDegreeCast K e (v.act y a) = v.act (cohomologyDegreeCast K e y) b := by
  subst e; rfl

variable (A : CompactAnalyticModel U) (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s)

abbrev mAct (m : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) m) : EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) m :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (barMultiplicationMap h A a ha).a)).act c m

theorem E1_mul (x : EtaleHypercohomology (done Λ U.X) 0) (v : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J) (hv : U.IsCup x v)
    (hxa : ∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s) (m : ℤ) (y : EtaleHypercohomology U.J m) :
    E1 h A m (v.act y m) = mAct h A a ha m (E1 h A m y) := by
  rw [E1_apply, E1_apply, DerivedArrowOver.act_act (a := m) (b := m) (d := 0) _ _ _ (Category.comp_id _) (zero_add _) (zero_add _)
    (zero_add _), ext_mul h.hH h.hP h.hO A a ha x v hv hxa,
    ← DerivedArrowOver.act_act (a := m) (b := m) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _)]
  rfl

abbrev chainMul (k : ℕ) : (cx h A).V k →ₗ[Λ] (cx h A).V k :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (mulBar (B h A) a k))).actLinearMap n n (zero_add _)

theorem chainMul_spec (k : ℕ) (w : (cx h A).V k) : (cx h A).ψ k (chainMul h A a k w) =
    (groupHomology.chainsMap (MonoidHom.id G) (mulRep Λ G a ha)).f k ((cx h A).ψ k w) :=
  mulBar_act_eq_chainsMap h A a ha k w

theorem Q0_mk (w : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((hd h A).P 0)) n) :
    Q0 h A (Submodule.Quotient.mk w) = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A).ε)).act w n := rfl

theorem step0 (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) n) :
    I0 h A ((Q0 h A).symm (mAct h A a ha n c)) =
      groupHomology.map (MonoidHom.id G) (mulRep Λ G a ha) 0 (I0 h A ((Q0 h A).symm c)) := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ ((Q0 h A).symm c)
  have hc : c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A).ε)).act w n := by
    rw [← Q0_mk, hw, LinearEquiv.apply_symm_apply]
  have h2 : mAct h A a ha n c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A).ε)).act
      ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((barMultiplicationMap h A a ha).f 0))).act w n) n := by
    rw [hc, mAct, DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _),
      DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _),
      ofD0_sgl_map_comp, ofD0_sgl_map_comp, (barMultiplicationMap h A a ha).wε]
  have h3 : (Q0 h A).symm (mAct h A a ha n c) = Submodule.Quotient.mk (chainMul h A a 0 w) :=
    (LinearEquiv.symm_apply_eq _).2 h2
  rw [h3, ← hw]
  exact InhomogeneousChainModel.Cx.cokerEquivHomologyZero_naturality (cx h A) (cx h A) (mulRep Λ G a ha) (chainMul h A a) (chainMul_spec h A a ha) w

theorem step1 (k : ℕ) (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) (n - (k + 1))) :
    I1 h A k (augmentedComparisonMap h A.T (hB A) (hd h A) k (mAct h A a ha _ c)) =
      groupHomology.map (MonoidHom.id G) (mulRep Λ G a ha) (k + 1) (I1 h A k (augmentedComparisonMap h A.T (hB A) (hd h A) k c)) := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (augmentedComparisonMap h A.T (hB A) (hd h A) k c)
  obtain ⟨hx', e⟩ := (h.hHA n).2.2.choose_spec.1 A.T (hB A) (hd h A) (hd h A) (barMultiplicationMap h A a ha) k c x hx.symm
  have e' : augmentedComparisonMap h A.T (hB A) (hd h A) k (mAct h A a ha _ c) = Submodule.Quotient.mk ⟨_, hx'⟩ := e
  rw [e', ← hx]
  exact InhomogeneousChainModel.Cx.hIso_nat (cx h A) (cx h A) (mulRep Λ G a ha) (chainMul h A a) (chainMul_spec h A a ha) k x hx'

end CupProductAction

open BarChainComplex BarCohomologyComparison CupProductAction in
theorem stHcCup {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
    (h : BarChainComplex.Hy Λ G D n) : StHcCup h := by
  intro U x v hv a ha hxa k y
  cases k with
  | zero =>
    have h1 : ∀ z, θ h U 0 z = I0 h (an h U) ((Q0 h (an h U)).symm (E1 h (an h U) n (cohomologyDegreeCast U.J (by simp) z))) :=
      fun _ => rfl
    rw [h1, h1, cohomologyDegreeCast_act, E1_mul h (an h U) a ha x v hv hxa]
    exact step0 h (an h U) a ha _
  | succ k =>
    have h1 : ∀ z, θ h U (k + 1) z = I1 h (an h U) k (augmentedComparisonMap h (an h U).T (hB (an h U)) (hd h (an h U)) k
        (E1 h (an h U) _ (cohomologyDegreeCast U.J (by push_cast; ring) z))) := fun _ => rfl
    rw [h1, h1, cohomologyDegreeCast_act, E1_mul h (an h U) a ha x v hv hxa]
    exact step1 h (an h U) a ha k _

end UniformisedCohomology
end
end
