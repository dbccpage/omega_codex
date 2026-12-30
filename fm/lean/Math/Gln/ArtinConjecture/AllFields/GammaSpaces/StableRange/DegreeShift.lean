import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.SmashSum
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

open HomologicalComplex
variable {R : Type} [CommRing R]

section
variable {K L : ChainComplex (ModuleCat.{0} R) ℕ}

lemma next_eq (i : ℕ) : (ComplexShape.down ℕ).next i = i - 1 := by cases i <;> simp
lemma d_f (f : K ⟶ L) (i j x) : L.d i j (f.f i x) = f.f j (K.d i j x) := ConcreteCategory.congr_hom (f.comm i j) x
lemma d_d (i j k x) : K.d j k (K.d i j x) = 0 := ConcreteCategory.congr_hom (K.d_comp_d i j k) x

lemma cycle_iff (i x) : K.d i (i - 1) x = 0 ↔ ∃ z, K.iCycles i z = x :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (K.iCycles_d i (i - 1))) (K.cyclesIsKernel i _ (next_eq i))) x

lemma boundary_iff (i z) : (∃ y, K.d (i + 1) i y = K.iCycles i z) ↔ K.homologyπ i z = 0 := by
  refine .trans (exists_congr fun y => ?_) ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (K.toCycles_comp_homologyπ (i + 1) i)) (K.homologyIsCokernel _ i (by simp))) z).symm
  rw [← K.toCycles_i]
  exact ((ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance).eq_iff

lemma exists_d {i x} (h : IsZero (K.homology i)) (hx : K.d i (i - 1) x = 0) : ∃ y, K.d (i + 1) i y = x := by
  obtain ⟨z, rfl⟩ := (cycle_iff i x).1 hx
  exact (boundary_iff i z).2 ((ModuleCat.subsingleton_of_isZero h).elim _ _)

lemma quasiIsoAt_elements (f : K ⟶ L) (i : ℕ) : QuasiIsoAt f i ↔
    (∀ x, K.d i (i - 1) x = 0 → (∃ y, L.d (i + 1) i y = f.f i x) → ∃ y, K.d (i + 1) i y = x) ∧
    ∀ z, L.d i (i - 1) z = 0 → ∃ x, K.d i (i - 1) x = 0 ∧ ∃ y, L.d (i + 1) i y = f.f i x - z := by
  have s (K : ChainComplex (ModuleCat.{0} R) ℕ) := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance
  have a (z) : f.f i (K.iCycles i z) = L.iCycles i (cyclesMap f i z) := ConcreteCategory.congr_hom (cyclesMap_i f i).symm z
  have b (z) : homologyMap f i (K.homologyπ i z) = L.homologyπ i (cyclesMap f i z) := ConcreteCategory.congr_hom (homologyπ_naturality f i) z
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  simp only [cycle_iff, exists_exists_eq_and]
  refine and_congr ((injective_iff_map_eq_zero _).trans ((s K).forall.trans (.trans ?_ Set.forall_mem_range.symm)))
    ((s L).forall.trans (.trans ?_ Set.forall_mem_range.symm))
  · simp only [a, b, boundary_iff]
  · simp only [a, ← map_sub, boundary_iff]
    simp only [(s K).exists, b, map_sub, sub_eq_zero]

lemma raise_cycle (i) (x : K.X i) : ((raise R).obj K).d (i + 1) i x = 0 ↔ K.d i (i - 1) x = 0 := by
  cases i
  · exact iff_of_true rfl (by simp)
  · rfl

lemma quasiIso_from_raise (τ : (raise R).obj K ⟶ L) (t : ∀ i, K.X i ⟶ L.X (i + 1)) (ht : ∀ i, τ.f (i + 1) = t i)
    (h0 : Function.Surjective (L.d 1 0))
    (h1 : ∀ i x, K.d i (i - 1) x = 0 → (∃ y, L.d (i + 1 + 1) (i + 1) y = t i x) → ∃ y, K.d (i + 1) i y = x)
    (h2 : ∀ i z, L.d (i + 1) i z = 0 → ∃ x, K.d i (i - 1) x = 0 ∧ ∃ y, L.d (i + 1 + 1) (i + 1) y = t i x - z) : QuasiIso τ := by
  obtain rfl : (fun i => τ.f (i + 1)) = t := funext ht
  refine ⟨fun i => (quasiIsoAt_elements τ i).2 ?_⟩
  obtain _ | i := i
  · exact ⟨fun _ _ _ => ⟨0, rfl⟩, fun _ _ => ⟨0, rfl, h0 _⟩⟩
  · exact ⟨fun x hx => h1 i x ((raise_cycle i x).1 hx), fun z hz => (h2 i z hz).imp fun x => .imp_left (raise_cycle i x).2⟩

lemma quasiIso_raise (f : K ⟶ L) (h : QuasiIso f) : QuasiIso ((raise R).map f) :=
  have k (i) := (quasiIsoAt_elements f i).1 inferInstance
  quasiIso_from_raise _ f.f (fun _ => rfl) (fun _ => ⟨0, rfl⟩) (fun i => (k i).1) fun i z hz => (k i).2 z ((raise_cycle i z).1 hz)

lemma htpy_comm {f g : K ⟶ L} (k : Homotopy f g) (i) :
    f.f i = K.d i (i - 1) ≫ k.hom _ _ + k.hom i (i + 1) ≫ L.d _ _ + g.f i := by
  rw [k.comm i, dNext_nat, Homotopy.prevD_chainComplex]

def ofLoop {f g : K ⟶ L} (k : Homotopy f g) (h : f = g) : (raise R).obj K ⟶ L where
  f i := Nat.casesOn i 0 fun i => (((-1 : ℤ) ^ i • k.hom i (i + 1) :) : K.X i ⟶ L.X (i + 1))
  comm' := by
    subst h
    have e (i) := eq_neg_of_add_eq_zero_right (right_eq_add.1 (htpy_comm k i))
    rintro _ (_ | j) rfl
    · change ((-1 : ℤ) ^ 0 • k.hom 0 (0 + 1)) ≫ L.d _ _ = 0
      rw [Preadditive.zsmul_comp, e]; simp
    · change ((-1 : ℤ) ^ (j + 1) • k.hom (j + 1) (j + 1 + 1)) ≫ L.d _ _ = K.d (j + 1) j ≫ ((-1 : ℤ) ^ j • k.hom j (j + 1))
      rw [Preadditive.zsmul_comp, e]; simp [pow_succ]

lemma ofLoop_nat {K' L' M M' N N' : ChainComplex (ModuleCat.{0} R) ℕ} {f g : K ⟶ L} {f' g' : K' ⟶ L'} (k : Homotopy f g) (k' : Homotopy f' g')
    (a : M ⟶ K) (a' : M' ⟶ K') (b : L ⟶ N) (b' : L' ⟶ N') (h h') {x y z w} (e₁ : x ≫ a' = a ≫ y) (e₃ : z ≫ b' = b ≫ w)
    (e₂ : ∀ i, y.f i ≫ k'.hom i (i + 1) = k.hom i (i + 1) ≫ z.f _) :
    (raise R).map x ≫ ofLoop ((k'.compLeft a').compRight b') h' = ofLoop ((k.compLeft a).compRight b) h ≫ w := by
  refine hom_ext _ _ fun i => ?_
  obtain _ | i := i
  · exact (CompatibilityTheory.CategoryTheory.Limits.zero_comp (X := ModuleCat.of R PUnit) (f := w.f 0)).symm
  change x.f i ≫ ((-1 : ℤ) ^ i • ((a'.f i ≫ k'.hom i (i + 1)) ≫ b'.f _)) = ((-1 : ℤ) ^ i • ((a.f i ≫ k.hom i (i + 1)) ≫ b.f _)) ≫ w.f _
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  rw [← comp_f_assoc, e₁, comp_f_assoc, reassoc_of% e₂, ← comp_f, e₃, comp_f]

lemma quasiIso_of_shortExact {S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)} (hS : S.ShortExact) (h : ∀ i, IsZero (S.X₂.homology i))
    (hK : ∀ i, IsZero (K.homology i)) (p : S.X₁ ⟶ K) (q) {f g : S.X₁ ⟶ S.X₂} (k : Homotopy f g) (e : f = p ≫ q ≫ S.f - S.f + g)
    (τ : (raise R).obj S.X₁ ⟶ S.X₃) (t : ∀ i, S.X₁.X i ⟶ S.X₃.X (i + 1)) (hτ : ∀ i, τ.f (i + 1) = t i)
    (ht : ∀ i, t i = (-1 : ℤ) ^ i • k.hom i (i + 1) ≫ S.g.f _) : QuasiIso τ := by
  have E (i) := hS.map_of_exact (eval _ _ i)
  have inj (i) : Function.Injective (S.f.f i) := (E i).moduleCat_injective_f
  have sur (i) : Function.Surjective (S.g.f i) := (E i).moduleCat_surjective_g
  have ex (i) : Function.Exact (S.f.f i) (S.g.f i) := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (E i).exact
  have key (i a) (ha : S.X₁.d i (i - 1) a = 0) : ∃ y, S.X₂.d (i + 1) i y = S.f.f i (-(-1 : ℤ) ^ i • a) ∧ S.g.f _ y = t i a := by
    obtain ⟨c, hc⟩ := exists_d (hK i) (x := p.f i a) (by rw [d_f, ha, map_zero])
    have : S.X₂.d (i + 1) i (k.hom i (i + 1) a) = S.f.f i (q.f i (p.f i a)) - S.f.f i a := by
      simpa [ha, e] using (ConcreteCategory.congr_hom (htpy_comm k i) a).symm
    exact ⟨(-1 : ℤ) ^ i • (k.hom i (i + 1) a - S.f.f _ (q.f _ c)), by simp [this, d_f, hc], by simp [ht, (ex _).apply_apply_eq_zero]⟩
  have sg (i) (a : S.X₁.X i) : -(-1 : ℤ) ^ i • -(-1 : ℤ) ^ i • a = a := by simp [smul_smul, ← mul_pow]
  refine quasiIso_from_raise τ t hτ (fun z => ?_) (fun i a ha ⟨z, hz⟩ => ?_) fun i z hz => ?_ <;> obtain ⟨b, rfl⟩ := sur _ z
  · obtain ⟨w, rfl⟩ := exists_d (h 0) (x := b) (by simp)
    exact ⟨_, d_f _ _ _ _⟩
  · obtain ⟨y, h₁, h₂⟩ := key i a ha
    obtain ⟨c, hc⟩ := (ex _ (y - S.X₂.d _ _ b)).1 (by rw [map_sub, h₂, ← d_f, hz, sub_self])
    have : S.X₁.d (i + 1) i c = -(-1 : ℤ) ^ i • a := inj _ (by rw [← d_f, hc, map_sub, d_d, h₁, sub_zero])
    exact ⟨-(-1 : ℤ) ^ i • c, by rw [map_zsmul, this, sg]⟩
  · obtain ⟨a, ha⟩ := (ex i (S.X₂.d _ _ b)).1 (by rw [← d_f, hz])
    have : S.X₁.d i (i - 1) a = 0 := inj _ (by rw [← d_f, ha, d_d, map_zero])
    have : S.X₁.d i (i - 1) (-(-1 : ℤ) ^ i • a) = 0 := by rw [map_zsmul, this, zsmul_zero]
    obtain ⟨y, h₁, h₂⟩ := key i _ this
    obtain ⟨w, hw⟩ := exists_d (h (i + 1)) (show S.X₂.d (i + 1) i (y - b) = 0 by rw [map_sub, h₁, sg, ha, sub_self])
    exact ⟨_, this, S.g.f _ w, by rw [d_f, hw, map_sub, h₂]⟩

lemma isZero_biprod {i} (h : IsZero (K.homology i)) (h' : IsZero (L.homology i)) : IsZero ((K ⊞ L).homology i) := by
  rw [IsZero.iff_id_eq_zero, ← homologyMap_id, ← biprod.total, homologyMap_add, homologyMap_comp, homologyMap_comp,
    h.eq_of_src (homologyMap _ i) 0, h'.eq_of_src (homologyMap _ i) 0, comp_zero, comp_zero, add_zero]

lemma quasiIso_ofLoop {A D} {f : A ⟶ K} {g : A ⟶ L} {u : K ⟶ D} {v} [Mono f] (s : IsPushout f g u v) (hK : ∀ i, IsZero (K.homology i))
    (hL : ∀ i, IsZero (L.homology i)) (b) (hb : b ≫ g = 𝟙 _) {x y : A ⟶ K} (k : Homotopy x y) (hx : x = g ≫ b ≫ f) (hy : y = f) (h) :
    QuasiIso (ofLoop (k.compRight u) h) := by
  refine quasiIso_of_shortExact (S := .mk (biprod.lift f (-g)) (biprod.desc u v) s.shortComplex.zero) (Formal.shortExact_square s)
    (fun i => isZero_biprod (hK i) (hL i)) hL g b (k.compRight biprod.inl) ?_ _
    (fun i => (-1 : ℤ) ^ i • (k.compRight u).hom i (i + 1)) (fun _ => rfl) (by simp)
  apply biprod.hom_ext <;> simp [hx, hy, hb]

lemma sHtpy_nat {M N : SimplicialObject (ModuleCat.{0} R)} {f g : M ⟶ M} {f' g' : N ⟶ N} (k : SimplicialObjectHomotopy f g) (k' : SimplicialObjectHomotopy f' g') (u : M ⟶ N)
    (h : ∀ n α, u.app n ≫ k'.h n α = k.h n α ≫ u.app n) (i) :
    u.app _ ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom k'.toHomotopy i (i + 1) =
      SimplicialObject.Homotopy.ToChainHomotopy.hom k.toHomotopy i (i + 1) ≫ u.app _ := by
  simp [Preadditive.comp_sum, Preadditive.sum_comp, SimplicialObjectHomotopy.toHomotopy, SimplicialObjectHomotopy.step, ← h]
end

def coneContraction₂ (X : GSp) : SimplicialObjectHomotopy (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X) (𝟙 _) where
  h n α := contrAt X (SSet.stdSimplex.objMk (OrderHom.comp (⟨fun b => bif b then 1 else 0, by decide⟩ : Bool →o Fin 2) α))
  nat θ _ := (contrAt_map X _ θ).symm
  h₀ _ := contrAt_zero X
  h₁ _ := contrAt_one X

variable (R)

lemma acyclic_base (X : GSp) : Acyclic R (base.obj X) := (show cst.obj ((level .nil).obj X) = base.obj X from rfl) ▸ acyclic_const R _

lemma acyclic_P (X : GSp) : Acyclic R (P.obj X) := fun i => by
  rw [IsZero.iff_id_eq_zero, ← (H R i).map_id, ← (coneContraction₂ X).H_eq R i, Functor.map_comp, (acyclic_base R X i).eq_of_tgt ((H R i).map _) 0, zero_comp]

lemma exists_quasiIso_raise_to_suspension (F : GSp ⥤ SimplicialObject (ModuleCat.{0} R)) (C : GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ)
    (hC : C = F ⋙ alternatingFaceMapComplex _) [C.PreservesMonomorphisms] [PreservesColimitsOfSize.{0, 0} C]
    (hP : ∀ X i, IsZero ((C.obj (P.obj X)).homology i)) (hb : ∀ X i, IsZero ((C.obj (base.obj X)).homology i))
    (k : ∀ X, SimplicialObjectHomotopy (F.map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X)) (F.map (𝟙 _)))
    (hk : ∀ {X Y} (f : X ⟶ Y) n α, (F.map (P.map f)).app n ≫ (k Y).h n α = (k X).h n α ≫ (F.map (P.map f)).app n) :
    ∃ τ : C ⋙ raise R ⟶ RelativeSuspension ⋙ C, ∀ X, QuasiIso (τ.app X) := by
  obtain ⟨k, hk⟩ : ∃ k : ∀ X, Homotopy (C.map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X)) (C.map (𝟙 _)),
      ∀ {X Y} (f : X ⟶ Y) i, (C.map (P.map f)).f i ≫ (k Y).hom i (i + 1) = (k X).hom i (i + 1) ≫ (C.map (P.map f)).f _ := by
    subst hC
    exact ⟨fun X => (k X).toHomotopy.toChainHomotopy, fun f => sHtpy_nat _ _ _ (hk f)⟩
  have e₁ (X) : C.map (β X) ≫ C.map (ε.app X) = 𝟙 _ := (C.map_comp _ _).symm.trans ((C.congr_map (β_ε X)).trans (C.map_id _))
  have e₂ (X) : C.map (ιP.app X) ≫ C.map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X) = C.map (ε.app X) ≫ C.map (β X) ≫ C.map (ιP.app X) := by
    rw [C.map_comp, ← C.map_comp_assoc, ιP_π, C.map_comp]
  have e (X) : (C.map (ιP.app X) ≫ C.map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X)) ≫ C.map (sl.app X) =
      (C.map (ιP.app X) ≫ C.map (𝟙 _)) ≫ C.map (sl.app X) := by
    rw [e₂, C.map_id, Category.comp_id, Category.assoc, Category.assoc]
    have w := ((sq X).map C).w
    exact (_ ≫= (_ ≫= w).trans (e₁ X =≫ _)).trans w.symm
  exact ⟨⟨fun X => ofLoop (((k X).compLeft (C.map (ιP.app X))).compRight (C.map (sl.app X))) (e X), fun X Y f =>
    ofLoop_nat _ _ _ _ _ _ (e X) (e Y) ((Functor.whiskerRight ιP C).naturality f) ((Functor.whiskerRight sl C).naturality f) (hk f)⟩,
    fun X => quasiIso_ofLoop ((sq X).map C) (hP X) (hb X) (C.map (β X)) (e₁ X) _ (e₂ X) (by rw [C.map_id, Category.comp_id]) (e X)⟩

theorem exists_raise_T : ∃ τ : ch R ⋙ raise R ⟶ T ⋙ ch R, ∀ X, QuasiIso (τ.app X) := by
  obtain ⟨τ, h⟩ := exists_quasiIso_raise_to_suspension R (stableSimplicialChains R) (ch R) rfl (acyclic_P R) (acyclic_base R) (fun X => (coneContraction₂ X).stable R) fun {X Y} f n α =>
    (CommSq.map (bar ⋙ (evaluation _ _).obj n ⋙ lin R) (f := (P.map f).app n) (g := (coneContraction₂ X).h n α) (h := (coneContraction₂ Y).h n α)
      (i := (P.map f).app n) ⟨(contrAt_nat f _).symm⟩).w
  refine ⟨τ ≫ Functor.whiskerRight toT (ch R), fun X => ?_⟩
  have : QuasiIso ((Functor.whiskerRight toT (ch R)).app X) := isEquivalence_suspension_toCircleSmash R X
  rw [NatTrans.comp_app]; infer_instance

lemma isEqv_T {X Y : GSp} {f : X ⟶ Y} (h : IsEqv R f) : IsEqv R (T.map f) := by
  obtain ⟨τ, hτ⟩ := exists_raise_T R
  have : QuasiIso ((ch R ⋙ raise R).map f) := quasiIso_raise _ h
  refine (quasiIso_iff_comp_left (τ.app X) ((T ⋙ ch R).map f)).1 ?_
  rw [← τ.naturality]; infer_instance

end ArtinAllFields.GammaSpaceModel.StableRange
