import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.ConeReduction
import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.Triangles
open CategoryTheory Limits Pretriangulated Filter HomologicalComplex Abelian
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
open FiniteProjectiveDimension₂

variable {A : Type 1} [Category.{0} A] [Abelian A] {K L N : ChainComplex A ℕ} {f : K ⟶ L} {S T : ShortComplex (ChainComplex A ℕ)}

scoped instance hasExt : HasExt.{1} A := HasExt.standard A

lemma shortExact_extend (h : S.ShortExact) : (S.map (ComplexShape.embeddingDownNat.extendFunctor A)).ShortExact := by
  let e := ComplexShape.embeddingDownNat
  refine shortExact_of_degreewise_shortExact _ fun j => ?_
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    have w {K L : ChainComplex A ℕ} (f : K ⟶ L) : (extendMap f e).f j ≫ (L.extendXIso e hi).hom = (K.extendXIso e hi).hom ≫ f.f i := by
      simp [extendMap_f f e hi]
    let u : e.extendFunctor A ⋙ eval _ _ j ≅ eval _ _ i := NatIso.ofComponents (fun K => K.extendXIso e hi) w
    exact ShortComplex.shortExact_of_iso (S.mapNatIso u.symm) (h.map_of_exact _)
  · have z (K : ChainComplex A ℕ) := K.isZero_extend_X e j (not_exists.1 hj)
    exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (z _)) ((z _).mono _) ((z _).epi _)

lemma projective_X₁ {S : ShortComplex A} (h : S.ShortExact) (_ : Projective S.X₂) (_ : Projective S.X₃) : Projective S.X₁ :=
  Retract.projective ⟨S.f, _, h.splittingOfProjective.f_r⟩

variable [HasDerivedCategory.{1} A]

instance (f : K ⟶ L) [QuasiIso f] : IsIso (der.map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 ((quasiIso_extendMap_iff f ComplexShape.embeddingDownNat).2 ‹_›)

def derSing (n : ℕ) (M : A) : der.obj (sing n M) ≅ sg (-n) M :=
  DerivedCategory.Q.mapIso (extendSingleIso ComplexShape.embeddingDownNat M n (-n) rfl)

def derHomology (n : ℕ) : der ⋙ DerivedCategory.homologyFunctor A (-n) ≅ homologyFunctor A _ n :=
  Functor.isoWhiskerLeft (ComplexShape.embeddingDownNat.extendFunctor A) (DerivedCategory.homologyFunctorFactors A (-n)) ≪≫
    NatIso.ofComponents (fun K => K.extendHomologyIso ComplexShape.embeddingDownNat (j := n) rfl)
      fun f => extendHomologyIso_hom_naturality f ComplexShape.embeddingDownNat (j := n) rfl

lemma cone_triangle (h : IsCone f N) : ∃ (g : der.obj L ⟶ der.obj N) (δ : _), Triangle.mk (der.map f) g δ ∈ distTriang _ := by
  obtain ⟨L', i, q, π, w, rfl, _, hS⟩ := h
  obtain ⟨δ, hδ⟩ : ∃ δ, Triangle.mk (der.map i) (der.map π) δ ∈ distTriang _ :=
    ⟨_, DerivedCategory.triangleOfSES_distinguished (shortExact_extend hS)⟩
  refine ⟨inv (der.map q) ≫ der.map π, δ, isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (Iso.refl (der.obj K)) (asIso (der.map q)).symm (Iso.refl (der.obj N)) ?_ (Category.comp_id _) ?_)⟩
  · change der.map (i ≫ q) ≫ inv (der.map q) = 𝟙 _ ≫ der.map i
    simp
  · change δ ≫ (𝟙 (der.obj K))⟦(1 : ℤ)⟧' = 𝟙 _ ≫ δ
    simp

lemma eventually_orthogonal_iff_exists_projectiveDimension_le : (∀ᶠ j in atBot, ∀ M, Orth (der.obj K) (sg j M)) ↔ ∃ d, ProjectiveDimensionLE₂ K d := by
  rw [eventually_atBot]
  refine ⟨fun ⟨d, h⟩ => ⟨d.natAbs, fun n hn => h _ (by omega)⟩, fun ⟨d, h⟩ => ⟨-d - 1, fun j hj => ?_⟩⟩
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (a := j) (by omega)
  exact h n (by omega)

theorem cone_derivedConeFiniteProjDim_iff (h : IsCone f N) : DerivedConeFiniteProjDim (der.map f) ↔ ∃ d, ProjectiveDimensionLE₂ N d := by
  obtain ⟨g, δ, hT⟩ := cone_triangle h
  exact (derivedConeFiniteProjDim_iff_orth hT).trans eventually_orthogonal_iff_exists_projectiveDimension_le

theorem derivedConeFiniteProjDim_g_iff (h : S.ShortExact) : DerivedConeFiniteProjDim (der.map S.g) ↔ ∃ d, ProjectiveDimensionLE₂ S.X₁ d :=
  (derivedConeFiniteProjDim_iff_orth' (DerivedCategory.triangleOfSES_distinguished (shortExact_extend h))).trans eventually_orthogonal_iff_exists_projectiveDimension_le

theorem derivedConeFiniteProjDim_shortExact (hS : S.ShortExact) (hT : T.ShortExact) (u : S ⟶ T) :
    (DerivedConeFiniteProjDim (der.map u.τ₂) → DerivedConeFiniteProjDim (der.map u.τ₃) → DerivedConeFiniteProjDim (der.map u.τ₁)) ∧
    (DerivedConeFiniteProjDim (der.map u.τ₁) → DerivedConeFiniteProjDim (der.map u.τ₃) → DerivedConeFiniteProjDim (der.map u.τ₂)) ∧
    (DerivedConeFiniteProjDim (der.map u.τ₁) → DerivedConeFiniteProjDim (der.map u.τ₂) → DerivedConeFiniteProjDim (der.map u.τ₃)) :=
  derivedConeFiniteProjDim_triangle (DerivedCategory.triangleOfSES_distinguished _) (DerivedCategory.triangleOfSES_distinguished _)
    (DerivedCategory.triangleOfSES.map (shortExact_extend hS) (shortExact_extend hT)
      ((ComplexShape.embeddingDownNat.extendFunctor A).mapShortComplex.map u))

theorem extZero_congr (f : K ⟶ L) (_ : QuasiIso f) (n : ℕ) (M : A) : ExtZero K n M ↔ ExtZero L n M :=
  orth_congr (asIso (der.map f)) (Iso.refl _)

lemma extZero_iff_orth (n : ℕ) (M : A) : ExtZero K n M ↔ Orth (der.obj K) (der.obj (sing n M)) := orth_congr (Iso.refl _) (derSing n M).symm

theorem exactAt_of_extZero {n : ℕ} (h : ∀ M, ExtZero K n M) : K.ExactAt n := by
  have z := NatIso.naturality_1 (derHomology n) (toSing K n)
  rw [show (der ⋙ DerivedCategory.homologyFunctor A (-n)).map (toSing K n) = 0 from
    (congrArg _ ((extZero_iff_orth _ _).1 (h _) _)).trans ((DerivedCategory.homologyFunctor A (-n)).map_zero _ _), zero_comp, comp_zero] at z
  exact (exactAt_iff_isZero_homology _ _).2 (IsZero.of_mono_eq_zero (homologyMap (toSing K n) n) z.symm)

section
variable [∀ i, Projective (K.X i)]

lemma orth_iff_homotopy : Orth (der.obj K) (der.obj L) ↔ ∀ φ : K ⟶ L, Nonempty (Homotopy φ 0) := by
  let e := ComplexShape.embeddingDownNat
  let F := e.extendFunctor A ⋙ HomotopyCategory.quotient _ _
  have : CochainComplex.IsKProjective (K.extend e) := CochainComplex.isKProjective_of_projective _ 0
  have h : Orth (der.obj K) (der.obj L) ↔ Subsingleton (F.obj K ⟶ F.obj L) :=
    (orth_congr ((DerivedCategory.quotientCompQhIso A).app _).symm ((DerivedCategory.quotientCompQhIso A).app _).symm).trans <|
      orth_iff.trans (Equiv.ofBijective _ (CochainComplex.IsKProjective.Qh_map_bijective (K.extend e) (F.obj L))).subsingleton_congr.symm
  rw [h, subsingleton_iff_forall_eq (F.map 0), F.map_surjective.forall]
  exact forall_congr' fun φ => ⟨fun h => ⟨Homotopy.ofExtend (e := e) (HomotopyCategory.homotopyOfEq _ _ h)⟩,
    fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ (h.extend e)⟩

theorem extZero_iff (n : ℕ) (M : A) :
    ExtZero K (n + 1) M ↔ ∀ a : K.X (n + 1) ⟶ M, K.d (n + 2) (n + 1) ≫ a = 0 → ∃ b, K.d (n + 1) n ≫ b = a := by
  rw [extZero_iff_orth, orth_iff_homotopy]
  let e := singleObjXSelf (.down ℕ) (n + 1) M
  refine ⟨fun h a ha => ?_, fun h φ => ?_⟩
  · obtain ⟨H⟩ := h (mkHomToSingle a (by rintro _ rfl; exact ha))
    have := H.comm (n + 1) =≫ e.hom
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at this
    exact ⟨H.hom n (n + 1) ≫ e.hom, by simpa [e] using this.symm⟩
  · obtain ⟨b, hb⟩ := h (φ.f _ ≫ e.hom) (by rw [← φ.comm_assoc]; simp [-Hom.comm_assoc])
    refine ⟨fun i j => if h : i = n ∧ n + 1 = j then (K.XIsoOfEq h.1).hom ≫ b ≫ e.inv ≫ (XIsoOfEq _ h.2).hom else 0,
      fun i j h => dif_neg (by rintro ⟨rfl, rfl⟩; exact h rfl), fun i => ?_⟩
    by_cases hi : i = n + 1
    · subst hi
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp [reassoc_of% hb]
    · exact (isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

theorem projectiveDimension_le_of_projective_opcycles {d : ℕ} (h : ∀ n, d < n → K.ExactAt n) (h' : ∀ n, d ≤ n → Projective (K.opcycles n)) : ProjectiveDimensionLE₂ K d := by
  rintro (_ | n) hn M
  · omega
  refine (extZero_iff n M).2 fun a ha => ?_
  obtain ⟨s, hs⟩ := (h' n (by omega)).factors (𝟙 _) (K.pOpcycles n)
  obtain ⟨t, ht⟩ : ∃ t, t ≫ K.d (n + 1) n = 𝟙 _ - K.pOpcycles n ≫ s :=
    ⟨_, ((ShortComplex.mk _ _ (K.d_pOpcycles (n + 1) n)).exact_of_g_is_cokernel (K.opcyclesIsCokernel _ _ (by simp))).liftFromProjective_comp
      (P := K.X n) _ (by simp [hs])⟩
  have z : (𝟙 _ - K.d (n + 1) n ≫ t) ≫ K.d (n + 1) n = 0 := by simp [ht]
  obtain ⟨u, hu⟩ : ∃ u, u ≫ K.d (n + 2) (n + 1) = 𝟙 _ - K.d (n + 1) n ≫ t :=
    ⟨_, ((K.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).1 (h _ hn)).liftFromProjective_comp (P := K.X (n + 1)) _ z⟩
  exact ⟨t ≫ a, Eq.symm (by simpa [ha, sub_eq_zero] using hu.symm =≫ a)⟩

theorem projective_cycles {n : ℕ} (h : ∀ M, ExtZero K (n + 1) M) : Projective (K.cycles (n + 1)) := by
  obtain ⟨b, hb⟩ := (extZero_iff n _).1 (h _) (K.pOpcycles (n + 1)) (by simp)
  obtain ⟨s, hs⟩ := Projective.factors b (K.pOpcycles (n + 1))
  have e : K.d (n + 1) n ≫ s ≫ K.d (n + 1) n = K.d (n + 1) n := by simpa [← hs] using hb =≫ K.fromOpcycles (n + 1) n
  exact Retract.projective ⟨K.iCycles _, K.liftCycles (𝟙 _ - K.d (n + 1) n ≫ s) n (by simp) (by simp [e]),
    by simp [← cancel_mono (K.iCycles _)]⟩
end

lemma extZero_sing {j m n : ℕ} (h : j + m = n) (Z M : A) : ExtZero (sing j Z) n M ↔ Subsingleton (Ext.{1} Z M m) :=
  (orth_congr (derSing j Z) (Iso.refl _)).trans <| (orth_shift (singleShiftIso (-j) (-m) (-n) (by omega) M)).symm.trans <|
    (orth_congr (singleShiftIso (-j) 0 (-j) (by omega) Z) (singleShiftIso m (-m) 0 (by omega) M).symm).trans <|
      orth_iff.trans (Ext.homEquiv (X := Z) (Y := M) (n := m)).subsingleton_congr.symm

variable {b a : ℕ} {Z : A}

lemma Red.extZero_iff (h : Red b a Z K) (m : ℕ) (M : A) : ExtZero K (a + m + 1) M ↔ Subsingleton (Ext.{1} Z M (m + 1)) := by
  induction h with
  | base => exact extZero_sing (by omega) Z M
  | left f hf _ ih => exact (extZero_congr f hf _ _).trans ih
  | right f hf _ ih => exact (extZero_congr f hf _ _).symm.trans ih
  | @step K L N j P e f _ hj hP hN _ ih =>
    have z (n) (hn : j < n) : ExtZero K n M :=
      (extZero_congr e.hom inferInstance _ _).2 <| (extZero_sing (m := n - j) (by omega) P M).2 <|
        HasProjectiveDimensionLT.subsingleton P 1 _ (by omega) M
    obtain ⟨g, δ, hT⟩ := cone_triangle hN
    refine Iff.trans ⟨fun h u => ?_, fun h u => ?_⟩ ih
    · obtain ⟨v, e⟩ := Triangle.yoneda_exact₃ _ hT u (h _)
      obtain rfl := (orth_shift (singleShiftIso 1 (-(a + m + 1 : ℕ)) (-(a + m : ℕ)) (by omega) M)).2 (z _ (by omega)) v
      exact e.trans comp_zero
    · obtain ⟨v, e⟩ := Triangle.yoneda_exact₂ _ hT u (z _ (by omega) _)
      obtain rfl := h v
      exact e.trans comp_zero

lemma Red.projectiveDimension_le_iff_hasProjectiveDimensionLT (h : Red b a Z K) (r : ℕ) : ProjectiveDimensionLE₂ K (a + r) ↔ HasProjectiveDimensionLT Z (r + 1) := by
  refine ⟨fun H => HasProjectiveDimensionLT.mk.{1} fun i hi M e => ?_, fun H n hn M => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact ((h.extZero_iff m M).1 (H _ (by omega) M)).elim _ _
  · obtain ⟨m, rfl⟩ : ∃ m, n = a + m + 1 := ⟨n - a - 1, by omega⟩
    exact (h.extZero_iff m M).2 (HasProjectiveDimensionLT.subsingleton Z (r + 1) _ (by omega) M)

lemma Red.exists_projDimLE_iff_hasProjectiveDimensionLT (h : Red b a Z K) : (∃ d, ProjectiveDimensionLE₂ K d) ↔ ∃ r, HasProjectiveDimensionLT Z (r + 1) :=
  ⟨fun ⟨d, H⟩ => ⟨d, (h.projectiveDimension_le_iff_hasProjectiveDimensionLT d).1 fun n hn => H n (by omega)⟩, fun ⟨r, H⟩ => ⟨_, (h.projectiveDimension_le_iff_hasProjectiveDimensionLT r).2 H⟩⟩

def Perp (c : ℤ) (K : ChainComplex A ℕ) : Prop := ∀ T : DerivedCategory A, T.IsGE c → Orth T (der.obj K)

lemma Perp.mono {c c' : ℤ} (h : Perp c K) (e : c ≤ c') : Perp c' K := fun T _ => h T (DerivedCategory.TStructure.t.isGE_of_ge T c c' e)

lemma perp_congr (f : K ⟶ L) (_ : QuasiIso f) (c : ℤ) : Perp c K ↔ Perp c L :=
  forall₂_congr fun _ _ => orth_congr (Iso.refl _) (asIso (der.map f))

lemma cone_lift (h : IsCone f N) {c : ℤ} (hN : Perp c N) {T : DerivedCategory A} (hT : T.IsGE c) (u : T ⟶ der.obj L) :
    ∃ v, v ≫ der.map f = u := by
  obtain ⟨g, δ, H⟩ := cone_triangle h
  exact (Triangle.coyoneda_exact₂ _ H u (hN T hT _)).imp fun _ e => e.symm

lemma cone_zero (h : IsCone f N) {c : ℤ} (hN : Perp (c - 1) N) {T : DerivedCategory A} (hT : T.IsGE c) (u : T ⟶ der.obj K)
    (hu : u ≫ der.map f = 0) : u = 0 := by
  obtain ⟨g, δ, H⟩ := cone_triangle h
  obtain ⟨v, e⟩ := Triangle.coyoneda_exact₁ _ H (u⟦(1 : ℤ)⟧') <| show u⟦(1 : ℤ)⟧' ≫ (der.map f)⟦(1 : ℤ)⟧' = 0 by
    rw [← Functor.map_comp, hu, Functor.map_zero]
  obtain rfl := hN _ (DerivedCategory.TStructure.t.isGE_shift T c 1 (c - 1) (by omega)) v
  exact (shiftFunctor _ (1 : ℤ)).zero_of_map_zero _ (e.trans zero_comp)

lemma cone_bijective (h : IsCone f N) {c : ℤ} (hN : Perp (c - 1) N) {T : DerivedCategory A} (hT : T.IsGE c) :
    Function.Bijective fun g : T ⟶ der.obj K => g ≫ der.map f :=
  ⟨(injective_iff_map_eq_zero (Preadditive.rightComp T (der.map f))).2 (cone_zero h hN hT), cone_lift h (hN.mono (by omega)) hT⟩

variable [EnoughInjectives A]

lemma perp_sing {r : ℕ} (h : HasInjectiveDimensionLT Z (r + 1)) (j : ℕ) (c : ℤ) (hc : r < c + j) : Perp c (sing j Z) := by
  have inj (Z : A) [Injective Z] (c : ℤ) (hc : 0 < c + j) : Perp c (sing j Z) := fun T _ => by
    obtain ⟨K, _, ⟨e⟩⟩ := T.exists_iso_Q_obj_of_isGE c
    exact (orth_congr e (derSing j Z)).2 fun g => DerivedCategory.to_singleFunctor_obj_eq_zero_of_injective g c (by omega)
  induction r generalizing Z c with
  | zero => have := (injective_iff_hasInjectiveDimensionLT_one (X := Z)).2 h; exact inj Z c hc
  | succ r ih =>
    have hS := shortExact_coker (Injective.ι Z)
    exact fun T hT u => cone_zero (isCone_of_shortExact (hS.map_of_exact (single A (.down ℕ) j)))
      (ih ((hS.hasInjectiveDimensionLT_X₃_iff r (Injective.injective_under Z)).2 h) (c - 1) (by omega)) hT u
      (inj (Injective.under Z) c (by omega) T hT _)

lemma Red.perp (h : Red b a Z K) (hab : b ≤ a) {r : ℕ} (hZ : HasInjectiveDimensionLT Z (r + 1))
    (hP : ∀ P : A, Projective P → HasInjectiveDimensionLT P (r + 1)) (c : ℤ) (hc : r < c + b) : Perp c K := by
  induction h with
  | base => exact perp_sing hZ a c (by omega)
  | left f hf _ ih => exact (perp_congr f hf c).2 ih
  | right f hf _ ih => exact (perp_congr f hf c).1 ih
  | step j P e f hj _ h hN _ ih =>
    intro T hT u
    obtain ⟨v, rfl⟩ := cone_lift hN ih hT u
    rw [(perp_congr e.hom inferInstance c).2 (perp_sing (hP P h) j c (by omega)) T hT v, zero_comp]

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
