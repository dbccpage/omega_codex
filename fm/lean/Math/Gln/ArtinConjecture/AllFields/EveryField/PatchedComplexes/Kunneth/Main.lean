import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteStageDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.ProductLimit
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteExpansion
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)

theorem Oper.HasBd.loc {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S b 𝒵₁ 𝒵₂ len T₁ T₂} {T : Oper (n + n') R X S}
    (h : T.HasBd b 𝒵₁ 𝒵₂ len T₁ T₂) : T.HasBdLoc b 𝒵₁ 𝒵₂ (pure (len, T₁, T₂)) := fun A W W₁ W₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ tw a b _ c d e f F k =>
  ⟨_, h A W W₁ W₂ φ π σ μ π₀ π₁ π₂ tw a b c d e f F k, fun _ => Filter.eventually_pure.2 rfl⟩

namespace Num
omit [IsLocalRing A] [IsNoetherianRing A]
variable {D} {Y Y' Y₁ Y₂ : ArtinAllFields.OperatorCalculus.Cx A} {u : A} {res : Y ⟶ Y'} {op : D.Ops (n + n') S R → (Y ⟶ Y)} {op₁ : D.Ops n S R → (Y₁ ⟶ Y₁)} {op₂ : D.Ops n' S R → (Y₂ ⟶ Y₂)}

theorem IsFaceOf.mono {Bd Bd' : _ → _ → Prop} {e} (h : D.IsFaceOf x u res op op₁ op₂ Bd e) (le : ∀ T t, Bd' T t → Bd T t) : D.IsFaceOf x u res op op₁ op₂ Bd' e :=
  ⟨h.1, h.2, h.3, fun C _ g u T t k => h.4 C g u T t (le T t k)⟩

theorem IsFace.series {b 𝒵₁ 𝒵₂ e} (h : D.IsFace x u b res op op₁ op₂ 𝒵₁ 𝒵₂ e) {T : D.Ops (n + n') S R} {T₁ : ℕ → D.Ops n S R} {T₂ : ℕ → D.Ops n' S R}
    (k : ∀ᶠ i in StageUltrafilter₃, (T i).HasBdLoc b (𝒵₁ i) (𝒵₂ i) (Filter.atTop.map fun len => (len, (T₁ · i), (T₂ · i)))) :
    ∃ len₀, D.IsFaceOf x u res op op₁ op₂ (fun T' t => T' = T ∧ ∃ len ≥ len₀, t = ⟨len, T₁, T₂⟩) e := by
  obtain ⟨s, m, k⟩ := h.loc T _ k
  choose len₀ m using fun i => Filter.mem_atTop_sets.1 (Filter.mem_map.1 (m i))
  exact ⟨len₀, k.mono (by rintro _ _ ⟨e, len, l, rfl⟩; exact ⟨e, .of_forall fun i => m i _ (l i)⟩)⟩
end Num

namespace Kunneth₂
open Limits
variable {Y Y' Z P Q : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {res : ∀ i, Y i ⟶ Y' i}

theorem exists_kernel (su : Function.Surjective x) {ι : ∀ i, Z i ⟶ Y i} (pr : ∀ (i : StageIndex₂) k, Module.Projective (R i.1) ((Y' i).X k))
    (h : ∀ i k, Function.Injective ((ι i).f k).hom ∧ Function.Exact ((ι i).f k).hom ((res i).f k).hom ∧ Function.Surjective ((res i).f k).hom) :
    (∀ k, IsSplitEpi ((pt x res).f k)) ∧ ∃ e : (patchingFunctor x).obj Z ≅ kernel (pt x res), e.hom ≫ kernel.ι _ = pt x ι := by
  have w : pt x ι ≫ pt x res = 0 := by
    rw [← pt_comp]; exact (congrArg _ (by ext i k v; exact (h i k).2.1.apply_apply_eq_zero v)).trans (pt x).map_zero
  have sp (k) : ((ShortComplex.mk _ _ w).map (HomologicalComplex.eval _ _ k)).Splitting := by
    have s (i) := (ModuleCat.shortComplex_shortExact (.mk ((ι i).f k) ((res i).f k) (ModuleCat.hom_ext (h i k).2.1.linearMap_comp_eq_zero))
      (h i k).2.1 (h i k).1 (h i k).2.2).splittingOfProjective
    choose a ha using of_map x (Y := Y) (Y' := Z) (j := k) (k := k) fun i => (s i).r.hom
    choose b hb using of_map x (Y := Y') (Y' := Y) (j := k) (k := k) fun i => (s i).s.hom
    have e : (∀ v, a (((pt x ι).f k).hom v) = v) ∧ (∀ v, ((pt x res).f k).hom (b v) = v) ∧ ∀ v, ((pt x ι).f k).hom (a v) + b (((pt x res).f k).hom v) = v := by
      simp only [(of_surj su).forall, pt_of, ha, hb, ← of_add]
      refine ⟨?_, ?_, ?_⟩ <;> refine fun v => congrArg _ (funext fun i => ?_)
      exacts [congr($((s i).f_r).hom (v i)), congr($((s i).s_g).hom (v i)), congr($((s i).id).hom (v i))]
    exact ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.hom_ext (LinearMap.ext e.1), ModuleCat.hom_ext (LinearMap.ext e.2.1), ModuleCat.hom_ext (LinearMap.ext e.2.2)⟩
  exact ⟨fun k => (sp k).isSplitEpi_g, _, IsLimit.conePointUniqueUpToIso_hom_comp
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => (sp k).shortExact).fIsKernel (limit.isLimit _) .zero⟩

structure IsPerf (u : StageRingProduct R) (P : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) : Prop where
  above : ∃ t : ℤ, ∀ i, ∀ j > t, IsZero ((P i).X j)
  perf : ∀ (A : Type) [CommRing A] (x : StageRingProduct R →+* A), FactorsThroughGerm x → Perf (x u) ((patchingFunctor x).obj P)

theorem IsFin.tensor {u : StageRingProduct R} {t} (aP : ∀ i, Above t (P i)) (aQ : ∀ i, Above t (Q i)) (fP : IsFin u P) (fQ : IsFin u Q) : IsFin u fun i => P i ⊗ Q i := fun J => by
  choose! k φ hφ r hr using fP (J - t)
  choose! l ψ hψ s hs using fQ (J - t)
  exact ⟨k + l, fun i => φ i ⊗ₘ ψ i, (hφ.and hψ).mono fun i h => by rw [pow_add]; exact htpy_scalar h.1 h.2,
    fun n _ => ⟨_, fun i => rank_tensor (aP i) (aQ i) (fun j _ => hr j (by omega) i) fun j _ => hs j (by omega) i⟩⟩

theorem IsFin.exists_test {u : StageRingProduct R} {t} (h : IsFin u Y) (ab : ∀ i, Above t (Y i)) {G} (ad : IsAdic x G) : ∃ V : ∀ i, Set (Σ k, (Y i).X k), (∀ i, (V i).Finite) ∧
    ∀ f g : ∀ i, Y i ⟶ Y i, (∀ᶠ i in StageUltrafilter₃, ∀ v ∈ V i, ((f i).f v.1).hom v.2 = ((g i).f v.1).hom v.2) → ∀ J, pt x (g - f) ∈ low (x u) J := by
  choose! k φ hφ r s y e using h
  obtain ⟨ν, hν⟩ := Pat.StageUltrafilter₃.free
  refine ⟨fun i => .range fun z : Σ (J : Finset.Icc (-ν i : ℤ) (ν i)) (j : Finset.Icc J.1 t), Fin (r J j) => ⟨z.2.1, y z.1 z.2.1 i z.2.2⟩, fun _ => Set.finite_range _,
    fun f g h J => ⟨k J, pt x (φ J) ≫ pt x (g - f), by simp [ho_eq, ← ho_eq.1 (htpy_pt_of_eventually ad.ae (hφ J)), -map_sub], fun j l => ?_⟩⟩
  rw [← pt_comp, ad.map]
  intro n
  filter_upwards [h, hν.eventually_ge_atTop J.natAbs] with i h le v
  obtain k | k := lt_or_ge t j
  · simp [ab i j k v]
  have this (a) : ((f i).f j).hom (y J j i a) = ((g i).f j).hom (y J j i a) := h _ ⟨⟨⟨J, Finset.mem_Icc.2 (by omega)⟩, ⟨j, Finset.mem_Icc.2 ⟨l, k⟩⟩, a⟩, rfl⟩
  simp [e J j l, this]

include l

theorem exists_face {u : StageRingProduct R} (hP : IsPerf u P) (hQ : IsPerf u Q) (pP : ∀ (i : StageIndex₂) k, Module.Projective (R i.1) ((P i).X k))
    (pQ : ∀ (i : StageIndex₂) k, Module.Projective (R i.1) ((Q i).X k)) {d : ℤ} {ε : ∀ i, (P i ⊗ Q i)⟦d⟧ ⟶ Z i} (he : ∀ i, IsHomotopyEquivalence (ε i)) {W} (j : (patchingFunctor x).obj Z ≅ W) :
    ∃ e : ((patchingFunctor x).obj P ⊗ (patchingFunctor x).obj Q)⟦d⟧ ⟶ W, Betti (x u) (CochainComplex.mappingCone e) 0 ∧ (∃ r, Betti (x u) W r) ∧
      ∃ V : ∀ i, Set (Σ k, (P i ⊗ Q i).X k), (∀ i, (V i).Finite) ∧
      ∀ (C : Type) [CommRing C] (g : A →+* C), IsUnit (g (x u)) → ∀ (f : ∀ i, Z i ⟶ Z i) len (U : ℕ → ∀ i, P i ⟶ P i) (T : ℕ → ∀ i, Q i ⟶ Q i),
        (∀ᶠ i in StageUltrafilter₃, ∃ G : P i ⊗ Q i ⟶ P i ⊗ Q i, ArtinAllFields.OperatorCalculus.Htpy (ε i ≫ f i) (G⟦d⟧' ≫ ε i) ∧ ∀ v ∈ V i, ((bi len U T i).f v.1).hom v.2 = (G.f v.1).hom v.2) →
        ∃ (r : ℕ) (c : Fin r → ℕ → StageRingProduct R) (s : Fin r → StageIndex₂ → ℕ),
          (∀ σ, (hoAt g).map (pt x (pk (Q := Q) T σ)) = ∑ k, g (x fun i => c k (σ i) i) • (hoAt g).map (pt x (pk T (s k)))) ∧
          ArtinAllFields.OperatorCalculus.Null g (e ≫ (j.inv ≫ pt x f ≫ j.hom) - (∑ k, pt x (cb len U (c k)) ⊗ₘ pt x (pk T (s k)))⟦d⟧' ≫ e) := by
  obtain ⟨G, ad⟩ := exists_adic l
  obtain ⟨t, aP, aQ⟩ : ∃ t, (∀ i, Above t (P i)) ∧ ∀ i, Above t (Q i) := have ⟨a, h⟩ := hP.above; have ⟨b, k⟩ := hQ.above;
    ⟨max a b, fun i j _ _ => (ModuleCat.subsingleton_of_isZero (h i j (by omega))).elim _ _, fun i j _ _ => (ModuleCat.subsingleton_of_isZero (k i j (by omega))).elim _ _⟩
  have fP := isFin aP pP fun A _ x h => (hP.perf A x h).elim fun _ h => ⟨_, h⟩
  have fQ := isFin aQ pQ fun A _ x h => (hQ.perf A x h).elim fun _ h => ⟨_, h⟩
  obtain ⟨κ, hκ⟩ := exists_kappa P Q l.surj
  have sh (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) : ∃ s : ((patchingFunctor x).obj Y)⟦d⟧ ≅ (patchingFunctor x).obj fun i => (Y i)⟦d⟧,
      ∀ f : ∀ i, Y i ⟶ Y i, (pt x f)⟦d⟧' ≫ s.hom = s.hom ≫ pt x fun i => (f i)⟦d⟧' :=
    ⟨HomologicalComplex.Hom.isoOfComponents (fun _ => .refl _) fun a b _ => ModuleCat.hom_ext (LinearMap.ext <| (of_surj (Y := Y) (j := a + d) l.surj).forall.2 fun v =>
      of_zsmul (Y := Y) (fun i => ((Y i).d (a + d) (b + d)).hom (v i)) d.negOnePow), fun _ => rfl⟩
  obtain ⟨e, he, nat⟩ : ∃ e : ((patchingFunctor x).obj fun i => P i ⊗ Q i)⟦d⟧ ⟶ W, IsIso (ho.map e) ∧ ∀ (f : ∀ i, Z i ⟶ Z i) (b : ∀ i, P i ⊗ Q i ⟶ P i ⊗ Q i),
      (∀ᶠ i in StageUltrafilter₃, ArtinAllFields.OperatorCalculus.Htpy (ε i ≫ f i) ((b i)⟦d⟧' ≫ ε i)) → ho.map (e ≫ j.inv ≫ pt x f ≫ j.hom) = ho.map ((pt x b)⟦d⟧' ≫ e) := by
    obtain ⟨s, hs⟩ := sh fun i => P i ⊗ Q i
    have : IsIso (ho.map (pt x ε)) := (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).2 <|
      (ad.ae.map_isog (u := 1) (f := ε) (.of_forall fun i => by
        obtain ⟨e, k⟩ := he i
        simp only [← k, Isog, Pi.one_apply, one_smul]
        exact ⟨_, ⟨e.homotopyHomInvId⟩, ⟨e.homotopyInvHomId⟩⟩)).isHomotopyEquivalence_of_isog_of_isUnit (by simp)
    refine ⟨s.hom ≫ pt x ε ≫ j.hom, by simp only [Functor.map_comp]; infer_instance, fun f b h => ?_⟩
    have k : ArtinAllFields.OperatorCalculus.Htpy (pt x fun i => ε i ≫ f i) (pt x fun i => (b i)⟦d⟧' ≫ ε i) := ad.ae.map_htpy h
    rw [pt_comp, pt_comp] at k
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hs] using ho_eq.1 ⟨(k.some.compRight j.hom).compLeft s.hom⟩
  obtain ⟨-, _, B⟩ := betti_tensor l.surj ad.ae aP aQ fP fQ
  obtain ⟨V, fin, test⟩ := (fP.tensor aP aQ fQ).exists_test (fun i => (aP i).tensor (aQ i)) ad
  refine ⟨κ⟦d⟧' ≫ e, cone_comp (hκ.cone l.surj ad.ae aP aQ fP fQ) ((HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 he),
    ⟨_, betti_iso (betti_shift B d) (asIso (ho.map e))⟩, V, fin, fun C _ g hu f len U T h => ?_⟩
  obtain ⟨G, h⟩ := Filter.skolem.1 h
  obtain ⟨ρ, B⟩ := hQ.perf A x ad.ae
  obtain ⟨J, z⟩ : ∃ J, ∀ j ≤ J, ρ j = 0 := ρ.support.bddBelow.elim fun J h => ⟨J - 1, fun j _ => Finsupp.notMem_support_iff.1 fun m => by have := h m; omega⟩
  obtain ⟨r, c, s, ex, lo⟩ := expand len U T ad aP aQ fQ B z (hκ.nat l.surj)
  refine ⟨r, c, s, fun σ => ?_, low_null hu fun J => low_congr (low_post (low_shift
    (add_mem (low_pre (test (bi len U T) G (h.mono fun _ => And.right) _) κ) (lo _))) e) ?_⟩
  · have k : (hoAt g).map (pt x (pk (err T c s) σ)) = 0 := low_zero B z (ex σ) (ArtinAllFields.OperatorCalculus.tens g) hu
    have sm {Y : ArtinAllFields.OperatorCalculus.Cx A} (a : A) (f : Y ⟶ Y) : (hoAt g).map (a • f) = g a • (hoAt g).map f :=
      .trans (congrArg ho.map (HomologicalComplex.hom_ext ((ArtinAllFields.OperatorCalculus.tens g).cx.map (a • f)) (g a • (ArtinAllFields.OperatorCalculus.tens g).cx.map f) fun k => (ArtinAllFields.OperatorCalculus.tens g).smul a (f.f k)))
        (ho.map_smul (g a) ((ArtinAllFields.OperatorCalculus.tens g).cx.map f))
    simpa only [pt_pk_err_eq_sub_sum, Functor.map_sub, Functor.map_sum, sm, sub_eq_zero] using k
  · rw [ho.map_sub, Category.assoc, ho.map_comp, nat f G (h.mono fun _ => And.left), map_sub, Preadditive.comp_sub, sub_add_sub_cancel]
    simp only [Functor.map_sub, Functor.map_comp, Preadditive.sub_comp, Category.assoc]

theorem isFaceOf {u : StageRingProduct R} {u'} (eu : x u = u') (hP : IsPerf u P) (hQ : IsPerf u Q) {op : ∀ i : StageIndex₂, Oper (n + n') (R i.1) D.X (D.lev S i.2) → (Y i ⟶ Y i)}
    {op₁ : ∀ i : StageIndex₂, Oper n (R i.1) D.X (D.lev S i.2) → (P i ⟶ P i)} {op₂ : ∀ i : StageIndex₂, Oper n' (R i.1) D.X (D.lev S i.2) → (Q i ⟶ Q i)} 
    {Bd : ∀ i : StageIndex₂, Oper (n + n') (R i.1) D.X (D.lev S i.2) → ℕ → (ℕ → Oper n (R i.1) D.X (D.lev S i.2)) → (ℕ → Oper n' (R i.1) D.X (D.lev S i.2)) → Prop}
    {b} {𝒵₁ 𝒵₂ : D.CentralCharacters R} (h : ∀ i : StageIndex₂, PatchedKunneth.IsStageOf n n' D.X (D.lev S i.2) (res i) (op i) (op₁ i) (op₂ i) (Bd i) (Oper.HasBdLoc b (𝒵₁ i) (𝒵₂ i))) :
    ∃ e, D.IsFace x u' b ((patchingFunctor x).map res) (fun T => (patchingFunctor x).map fun i => op i (T i)) (fun T => (patchingFunctor x).map fun i => op₁ i (T i))
      (fun T => (patchingFunctor x).map fun i => op₂ i (T i)) 𝒵₁ 𝒵₂ e ∧
      D.IsFaceOf x u' ((patchingFunctor x).map res) (fun T => (patchingFunctor x).map fun i => op i (T i)) (fun T => (patchingFunctor x).map fun i => op₁ i (T i))
      (fun T => (patchingFunctor x).map fun i => op₂ i (T i)) (fun T t => ∀ᶠ i in StageUltrafilter₃, Bd i (T i) (t.len i) (t.fst · i) (t.snd · i)) e := by
  subst eu
  choose Z ι ε he ex f hf bd loc using fun i => (h i).face
  obtain ⟨sp, j, hj⟩ := exists_kernel l.surj (fun i k => ((h i).proj k).2.2) ex
  obtain ⟨e, cone, B, V, fin, H⟩ := exists_face l hP hQ (fun i k => ((h i).proj k).1) (fun i k => ((h i).proj k).2.1) he j
  let s (T : D.Ops (n + n') S R) (i : StageIndex₂) : Set (BdVal n n' (R i.1) D.X (D.lev S i.2)) := {t | ∃ G : P i ⊗ Q i ⟶ P i ⊗ Q i,
    ArtinAllFields.OperatorCalculus.Htpy (ε i ≫ f i (T i)) (G⟦(deg D.K * (n * n') : ℤ)⟧' ≫ ε i) ∧
      ∀ v ∈ V i, ((∑ a ∈ Finset.range t.1, op₁ i (t.2.1 a) ⊗ₘ op₂ i (t.2.2 a)).f v.1).hom v.2 = (G.f v.1).hom v.2}
  have mem {T : D.Ops (n + n') S R} {i 𝔉} (k : (T i).HasBdLoc b (𝒵₁ i) (𝒵₂ i) 𝔉) : s T i ∈ 𝔉 := 𝔉.eq_or_neBot.elim (·.le trivial) fun ne =>
    have ⟨G, a, c⟩ := loc i _ 𝔉 ne k
    Filter.mem_of_superset ((fin i).eventually_all.2 fun v _ => c v.1 v.2) fun _ m => ⟨G, a, m⟩
  suffices k : D.IsFaceOf x (x u) ((patchingFunctor x).map res) (fun T => (patchingFunctor x).map fun i => op i (T i)) (fun T => (patchingFunctor x).map fun i => op₁ i (T i))
      (fun T => (patchingFunctor x).map fun i => op₂ i (T i)) (fun T t => ∀ᶠ i in StageUltrafilter₃, t.at_ i ∈ s T i) e by
    refine ⟨e, ⟨k.mono fun T t h => h.mono fun i h => mem h.loc, fun T 𝔉 h => ?_⟩, k.mono fun T t h => h.mono fun i h => ⟨_, bd i _ _ _ _ h, fun _ _ => rfl⟩⟩
    exact ⟨fun i => {t | (T i).HasBdLoc b (𝒵₁ i) (𝒵₂ i) (𝔉 i) → t ∈ s T i}, fun i => Filter.eventually_imp_distrib_left.2 mem,
      k.mono (by rintro _ t ⟨rfl, m⟩; exact h.mp m)⟩
  refine ⟨sp, cone, B, fun C _ g hu T t k => ⟨j.inv ≫ pt x (fun i => f i (T i)) ≫ j.hom, ?_, ?_⟩⟩
  · have : (j.inv ≫ pt x (fun i => f i (T i)) ≫ j.hom) ≫ kernel.ι (pt x res) = kernel.ι (pt x res) ≫ pt x fun i => op i (T i) := by
      simp only [Category.assoc, Iso.inv_comp_eq, hj, reassoc_of% hj, ← pt_comp, hf]
    exact this
  obtain ⟨r, c, s, a, b⟩ := H C g (isUnit_of_mul_isUnit_right hu) (fun i => f i (T i)) t.len (fun a i => op₁ i (t.fst a i)) (fun a i => op₂ i (t.snd a i)) k
  have this (c) : cb t.len (fun a i => op₁ i (t.fst a i)) c = fun i => op₁ i (t.comb c i) := funext fun i =>
    ((map_sum ((h i).lin₁.mk' _) _ _).trans (Finset.sum_congr rfl fun a _ => (h i).lin₁.map_smul (c a i) (t.fst a i))).symm
  simp only [this] at b
  exact ⟨r, c, s, a, b⟩

end ArtinAllFields.EF.Sh.Kunneth₂
