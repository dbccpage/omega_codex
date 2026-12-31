import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.BarComplexPullback
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.BarComplex
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.CartesianArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.PushForward
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BarComplexPushforward
set_option linter.unusedSectionVars false
open FiniteFibreCoverPushForward BarTraceCompatibility BarChainComplex PointwiseBarDifferential BarFibreExactness BarSheafDifferential BarSheafExactness

section fib
variable {Λ : Type} [CommRing Λ]

theorem fib_ex {T T' E₁ E₂ E₃ : Type} (q₁ : E₁ → T') (q₂ : E₂ → T') (q₃ : E₃ → T') (φ : T' → T)
    (F : (E₁ →₀ Λ) →ₗ[Λ] (E₂ →₀ Λ)) (Gm : (E₂ →₀ Λ) →ₗ[Λ] (E₃ →₀ Λ))
    (hG : ∀ t' y, y ∈ Finsupp.supported Λ Λ (q₂ ⁻¹' {t'}) → Gm y ∈ Finsupp.supported Λ Λ (q₃ ⁻¹' {t'}))
    (ex : ∀ t' y, y ∈ Finsupp.supported Λ Λ (q₂ ⁻¹' {t'}) → Gm y = 0 →
      ∃ x ∈ Finsupp.supported Λ Λ (q₁ ⁻¹' {t'}), F x = y)
    (t : T) (y : E₂ →₀ Λ) (hy : y ∈ Finsupp.supported Λ Λ ((φ ∘ q₂) ⁻¹' {t})) (h0 : Gm y = 0) :
    ∃ x ∈ Finsupp.supported Λ Λ ((φ ∘ q₁) ⁻¹' {t}), F x = y := by
  classical
  let I := y.support.image q₂
  let yf : T' → (E₂ →₀ Λ) := fun t' => y.filter fun e => q₂ e = t'
  have hyf : ∀ t', yf t' ∈ Finsupp.supported Λ Λ (q₂ ⁻¹' {t'}) := fun t' => by
    rw [Finsupp.mem_supported]
    intro e he
    have := Finsupp.support_filter (p := fun e => q₂ e = t') (f := y) ▸ he
    exact (Finset.mem_filter.1 this).2
  have hsum : ∑ t' ∈ I, yf t' = y := by
    ext e
    rw [Finsupp.finsetSum_apply]
    by_cases he : e ∈ y.support
    · rw [Finset.sum_eq_single (q₂ e)]
      · simp [yf]
      · intro b _ hb
        simp [yf, Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_image_of_mem q₂ he) h
    · have : y e = 0 := Finsupp.notMem_support_iff.1 he
      rw [this]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [yf, Finsupp.filter_apply, this, ite_self]
  have hz : ∀ t' ∈ I, Gm (yf t') = 0 := by
    intro t' ht'
    have e1 : (Gm y).filter (fun e => q₃ e = t') = Gm (yf t') := by
      rw [← hsum, map_sum]
      have : ∀ b : T', (Gm (yf b)).filter (fun e => q₃ e = t') = if b = t' then Gm (yf t') else 0 := by
        intro b
        have hm := Finsupp.mem_supported _ _ |>.1 (hG b _ (hyf b))
        split_ifs with hb
        · subst hb
          refine Finsupp.filter_eq_self_iff _ _ |>.2 fun e he => ?_
          exact hm (Finsupp.mem_support_iff.2 he)
        · refine (Finsupp.filter_eq_zero_iff _ _).2 ?_
          intro e he
          by_contra hne
          exact hb ((hm (Finsupp.mem_support_iff.2 hne)).symm.trans he)
      have hf : (∑ b ∈ I, Gm (yf b)).filter (fun e => q₃ e = t') =
          ∑ b ∈ I, (Gm (yf b)).filter (fun e => q₃ e = t') :=
        map_sum (Finsupp.filterAddHom (fun e => q₃ e = t')) _ _
      rw [hf, Finset.sum_congr rfl fun b _ => this b, Finset.sum_ite_eq' I t', if_pos ht']
    rw [← e1, h0, Finsupp.filter_zero]
  choose! xf hxf hxe using fun t' (h : t' ∈ I) => ex t' _ (hyf t') (hz t' h)
  refine ⟨∑ t' ∈ I, xf t', Submodule.sum_mem _ fun t' ht' => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht'
    have ht : φ (q₂ e) = t := (Finsupp.mem_supported _ _ |>.1 hy) he
    refine Finsupp.supported_mono ?_ (hxf _ ht')
    intro a ha
    show φ (q₁ a) = t
    have : q₁ a = q₂ e := ha
    rw [this, ht]
  · rw [map_sum, Finset.sum_congr rfl hxe, hsum]

theorem lmapDomain_mem_supported_fibre {T E E' : Type} (q : E → T) (q' : E' → T) (c : E → E') (h : ∀ e, q' (c e) = q e) (t : T) (y : E →₀ Λ)
    (hy : y ∈ Finsupp.supported Λ Λ (q ⁻¹' {t})) :
    Finsupp.lmapDomain Λ Λ c y ∈ Finsupp.supported Λ Λ (q' ⁻¹' {t}) := by
  classical
  rw [Finsupp.mem_supported]
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
  show q' (c a) = t
  rw [h]
  exact (Finsupp.mem_supported _ _ |>.1 hy) ha
end fib

variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']
  {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S} {n : ℕ}

def PushedBarDatum (c : Cov B B' φ π) : BarDat T G D S' where
  u x s := φ (B'.u x s)
  loc s := loc_sheet c s
  inv g x s := congrArg φ (B'.inv g x s)
  cont := B'.cont

abbrev PushedCoverImage (c : Cov B B' φ π) : LocalHomeoOver T := B'.im.push φ (loc_im c)

def eQ (c : Cov B B' φ π) : P Λ ((PushedBarDatum c).bar 0) ⟶ P Λ (PushedCoverImage c) :=
  freeSheafPushforward (q := PushedCoverImage c) (q' := (PushedBarDatum c).bar 0) (cE B') (continuous_barAugmentation B') fun _ => rfl

theorem dk_pushforward_eq (c : Cov B B' φ π) (k : ℕ) : BarPointwiseDifferential Λ (PushedBarDatum c) k = BarPointwiseDifferential Λ B' k := rfl

abbrev barTermProjection (B' : BarDat T' G D S') (k : ℕ) (p : Σ _ : (Fin k → G) × S', D) : T' := B'.u p.2 p.1.2

theorem dk_mem_supported_fibre (t' : T') (k : ℕ) (y : (Σ _ : (Fin (k + 1) → G) × S', D) →₀ Λ)
    (hy : y ∈ Finsupp.supported Λ Λ (barTermProjection B' (k + 1) ⁻¹' {t'})) :
    BarPointwiseDifferential Λ B' k y ∈ Finsupp.supported Λ Λ (barTermProjection B' k ⁻¹' {t'}) := by
  have e : BarPointwiseDifferential Λ B' k y = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.lmapDomain Λ Λ (B'.face k j) y := by
    simp [BarPointwiseDifferential, LinearMap.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_of_tower_mem _ _ (lmapDomain_mem_supported_fibre (barTermProjection B' (k + 1)) (barTermProjection B' k) _ (B'.face_q k j) t' y hy)

variable (hfree : ∀ (g : G) (x : D) (s : S'), g • x = x → g • s = s → g = 1)
  (htr : ∀ x s x' s', B'.u x s = B'.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s')

abbrev El' (c : Cov B B' φ π) : (((PushedBarDatum c).bar 0).E →₀ Λ) →ₗ[Λ] ((PushedCoverImage c).E →₀ Λ) := Finsupp.lmapDomain Λ Λ (cE B')

theorem El'_mem (c : Cov B B' φ π) : El' (Λ := Λ) c ∈ GoodCoefficientMaps Λ ((PushedBarDatum c).bar 0) (PushedCoverImage c) :=
  good_mapDomain (q := PushedCoverImage c) (q' := (PushedBarDatum c).bar 0) (cE B') (continuous_barAugmentation B') fun _ => rfl

theorem eQ_eq (c : Cov B B' φ π) : eQ (Λ := Λ) c = pHom (El' c) (El'_mem c) := rfl

theorem dQ (c : Cov B B' φ π) : (PushedBarDatum c).d Λ 0 ≫ eQ c = 0 := by
  rw [d_eq, eQ_eq]
  exact (pHom_comp (BarComplexDifferential Λ (PushedBarDatum c) 0) (El' c) _ _ fun V f hf => El'_mem c V _ (Dl_mem_GM (PushedBarDatum c) 0 V f hf)).trans
    (pHom_eq_zero (Ek_comp_Dk_eq_zero B') _)

include hfree htr in
theorem exQ (hG : StGermEx Λ) (c : Cov B B' φ π) (t : T) (k : ℕ) :
    ((ShortComplex.mk _ _ (dd (Λ := Λ) (PushedBarDatum c) k)).map (pb Λ (evalPoint t))).Exact := by
  have w : pHom (BarComplexDifferential Λ (PushedBarDatum c) (k + 1)) (Dl_mem_GM (PushedBarDatum c) (k + 1)) ≫ pHom (BarComplexDifferential Λ (PushedBarDatum c) k) (Dl_mem_GM (PushedBarDatum c) k) = 0 := by
    rw [← d_eq, ← d_eq]; exact dd (PushedBarDatum c) k
  have h := hG T ((PushedBarDatum c).bar (k + 2)) ((PushedBarDatum c).bar (k + 1)) ((PushedBarDatum c).bar k) (BarComplexDifferential Λ (PushedBarDatum c) (k + 1)) (BarComplexDifferential Λ (PushedBarDatum c) k)
    (Dl_mem_GM (PushedBarDatum c) (k + 1)) (Dl_mem_GM (PushedBarDatum c) k) w
    (fun t y hy hd => fib_ex (barTermProjection B' (k + 2)) (barTermProjection B' (k + 1)) (barTermProjection B' k) φ (BarPointwiseDifferential Λ B' (k + 1)) (BarPointwiseDifferential Λ B' k)
      (fun t' y hy => dk_mem_supported_fibre t' k y hy) (fun t' y hy hd => exact_succ Λ hfree htr k y hy hd) t y hy hd) t
  exact ex_congr _ (d_eq (PushedBarDatum c) (k + 1)) (d_eq (PushedBarDatum c) k) _ _ h

include htr in
theorem exact_pushedBarComplex_degree_zero (hG : StGermEx Λ) (c : Cov B B' φ π) (t : T) :
    ((ShortComplex.mk _ _ (dQ (Λ := Λ) c)).map (pb Λ (evalPoint t))).Exact ∧ Epi ((pb Λ (evalPoint t)).map (eQ (Λ := Λ) c)) := by
  constructor
  · have w : pHom (BarComplexDifferential Λ (PushedBarDatum c) 0) (Dl_mem_GM (PushedBarDatum c) 0) ≫ pHom (El' c) (El'_mem c) = 0 := by
      rw [← d_eq, ← eQ_eq]; exact dQ c
    have h := hG T ((PushedBarDatum c).bar 1) ((PushedBarDatum c).bar 0) (PushedCoverImage c) (BarComplexDifferential Λ (PushedBarDatum c) 0) (El' c) (Dl_mem_GM (PushedBarDatum c) 0) (El'_mem c) w
      (fun t y hy hd => fib_ex (barTermProjection B' 1) (barTermProjection B' 0) B'.im.q φ (BarPointwiseDifferential Λ B' 0) (El' c)
        (fun t' y hy => lmapDomain_mem_supported_fibre _ _ _ (fun _ => rfl) t' y hy) (fun t' y hy hd => exact_zero Λ htr y hy hd) t y hy hd) t
    exact ex_congr _ (d_eq (PushedBarDatum c) 0) (eQ_eq c) _ _ h
  · have h0 : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → ((PushedCoverImage c).E →₀ Λ)), Good Λ (PushedCoverImage c) f →
        Good Λ (PushedCoverImage c) ((0 : ((PushedCoverImage c).E →₀ Λ) →ₗ[Λ] ((PushedCoverImage c).E →₀ Λ)) ∘ f) := (GoodCoefficientMaps Λ (PushedCoverImage c) (PushedCoverImage c)).zero_mem
    have w : pHom (El' c) (El'_mem c) ≫ pHom (0 : ((PushedCoverImage c).E →₀ Λ) →ₗ[Λ] ((PushedCoverImage c).E →₀ Λ)) h0 = 0 := by
      rw [pHom_zero h0, comp_zero]
    have h := hG T ((PushedBarDatum c).bar 0) (PushedCoverImage c) (PushedCoverImage c) (El' c) 0 (El'_mem c) h0 w
      (fun t y hy hd => fib_ex (barTermProjection B' 0) B'.im.q B'.im.q φ (El' c) 0
        (fun t' y _ => Submodule.zero_mem _) (fun t' y hy _ => exact_aug Λ y hy) t y hy hd) t
    refine h.epi_f ?_
    show (pb Λ (evalPoint t)).map (pHom 0 h0) = 0
    rw [pHom_zero h0, Functor.map_zero]

def PushedBarComplex (hG : StGermEx Λ) (hS : StSum Λ) (c : Cov B B' φ π)
    (hvan : ∀ (s : D → T) (hs : IsLocalHomeomorph s) (m : ℤ), m ≠ n → Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) m)) :
    AcyclicResolutionData Λ T n where
  P k := P Λ ((PushedBarDatum c).bar k)
  d k := (PushedBarDatum c).d Λ k
  A := P Λ (PushedCoverImage c)
  ε := eQ c
  dd := dd (PushedBarDatum c)
  dε := dQ c
  ex0 := exact_pushedBarComplex_degree_zero htr hG c
  ex t k := exQ hfree htr hG c t k
  van k m hm := BarTermCohomology.van_sum (fun i : (Fin k → G) × S' => (PushedBarDatum c).sheet i.2) hS m fun i => hvan _ ((PushedBarDatum c).loc i.2) m hm

end BarComplexPushforward
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
set_option profiler true
set_option profiler.threshold 3000
open UniformisedCohomology UniformisedCohomology.BarComplexPushforward UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility UniformisedCohomology.BarComplexPullback UniformisedCohomology.PullbackOnChains UniformisedCohomology.BarChainComplex UniformisedCohomology.BarSheafExactness

variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']
  {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S} {n : ℕ}
  {o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n}

def pr (π : S' →[G] S) (k : ℕ) (e : Σ _ : (Fin k → G) × S', D) : Σ _ : (Fin k → G) × S, D := ⟨(e.1.1, π e.1.2), e.2⟩

theorem barProjection_continuous (π : S' →[G] S) (k : ℕ) : Continuous (pr (D := D) π k) :=
  continuous_sigma fun i => continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D) (i := (i.1, π i.2))

theorem bar_q_barProjection (c : Cov B B' φ π) (k : ℕ) (x) : (B.bar k).q (pr π k x) = ((PushedBarDatum c).bar k).q x :=
  (c.comm x.2 x.1.2).symm

theorem pr_face_comm (c : Cov B B' φ π) (k : ℕ) (j : Fin (k + 2)) (e : Σ _ : (Fin (k + 1) → G) × S', D) :
    pr π k ((PushedBarDatum c).face k j e) = B.face k j (pr π (k + 1) e) := by
  obtain ⟨⟨g, s⟩, x⟩ := e
  by_cases h : j = 0
  · simp only [BarDat.face, h, dite_true, pr, map_smul]
  · simp only [BarDat.face, h, dite_false, pr]

def pmC (c : Cov B B' φ π) (e : B'.im.E) : B.im.E :=
  ⟨φ e.1, by obtain ⟨t, x, s, rfl⟩ := e; exact ⟨x, π s, (c.comm x s).symm⟩⟩

theorem coverImageMap_continuous (c : Cov B B' φ π) : Continuous (pmC c) :=
  (φ.continuous.comp continuous_subtype_val).subtype_mk _

abbrev fT (c : Cov B B' φ π) (k : ℕ) : P Λ ((PushedBarDatum c).bar k) ⟶ P Λ (B.bar k) :=
  freeSheafPushforward (q := B.bar k) (q' := (PushedBarDatum c).bar k) (pr π k) (barProjection_continuous π k) (bar_q_barProjection c k)

abbrev aT (c : Cov B B' φ π) : P Λ (PushedCoverImage c) ⟶ P Λ B.im :=
  freeSheafPushforward (q := B.im) (q' := PushedCoverImage c) (pmC c) (coverImageMap_continuous c) fun _ => rfl

theorem d_comp_fT (c : Cov B B' φ π) (k : ℕ) : (PushedBarDatum c).d Λ k ≫ fT c k = fT c (k + 1) ≫ B.d Λ k := by
  unfold BarDat.d
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  exact BarPushforwardSquares.push_sq _ _ _ _ _ _ _ _ _ _ _ _ (pr_face_comm c k j)

theorem eQ_comp_aT_eq_fT_comp_augmentation (c : Cov B B' φ π) : eQ c ≫ aT c = fT c 0 ≫ B.ε Λ :=
  BarPushforwardSquares.push_sq _ _ _ _ _ _ _ _ _ _ _ _ fun x => Subtype.ext (c.comm x.2 x.1.2)

variable (hfree : ∀ (g : G) (x : D) (s : S'), g • x = x → g • s = s → g = 1)
  (htr : ∀ x s x' s', B'.u x s = B'.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s')
  (hG : StGermEx Λ) (hS : StSum Λ) (c : Cov B B' φ π)
  (hvan : ∀ (s : D → T) (hs : IsLocalHomeomorph s) (m : ℤ), m ≠ n → Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) m))

def mapToBaseBarComplex (hc : BarCon B o) : (PushedBarComplex hfree htr hG hS c hvan).Map (barAcyclicResolution hc) where
  f k := fT c k
  a := aT c
  wd k := d_comp_fT c k
  wε := eQ_comp_aT_eq_fT_comp_augmentation c

theorem arr_id_of_isLocalHomeomorph (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) :
    arr (Λ := Λ) φ q h (𝟙 _) = iotaArrow φ q h := by
  unfold arr
  rw [CategoryTheory.Functor.map_id]
  exact DerivedArrowOver.comp_id _

def mapOverToCoverBarComplex (hc' : BarCon B' o) : AcyclicResolutionData.MapOver Λ φ (PushedBarComplex hfree htr hG hS c hvan) (barAcyclicResolution hc') where
  f k := iotaArrow φ (B'.bar k) (loc_bar c k)
  a := iotaArrow φ B'.im (loc_im c)
  wd k := by
    have := arr_naturality (B'.d Λ k) (dP c k) (dP_iota c k) (𝟙 _) (𝟙 _) (dP c k) (by simp)
    rw [arr_id_of_isLocalHomeomorph, arr_id_of_isLocalHomeomorph] at this
    exact this
  wε := by
    have := arr_naturality (B'.ε Λ) (eP c) (imagePushForward_iota c) (𝟙 _) (𝟙 _) (eP c) (by simp)
    rw [arr_id_of_isLocalHomeomorph, arr_id_of_isLocalHomeomorph] at this
    exact this

theorem iotaArrow_act_barBasis (ho : ∀ (s : D → T') (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n (zero_add _) = o T' s hs)
    (k : ℕ) (i : (Fin k → G) × S') :
    (iotaArrow φ (B'.bar k) (loc_bar c k)).act (zb (PushedBarDatum c) o k i) n (zero_add _) = zb B' o k i := by
  have e2 := iota_push_act (Λ := Λ) φ (q := B'.bar k) (q' := B'.sheet i.2)
    (fun x : D => (⟨i, x⟩ : Σ _ : (Fin k → G) × S', D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (fun _ => rfl) (loc_bar c k) (loc_sheet c i.2) n
    (o T (φ ∘ (B'.sheet i.2).q) (loc_sheet c i.2))
  refine e2.trans ?_
  exact congrArg (fun z => (pushforwardArrow₂ (q := B'.bar k) (q' := B'.sheet i.2)
    (fun x : D => (⟨i, x⟩ : Σ _ : (Fin k → G) × S', D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (fun _ => rfl)).act z n (zero_add _))
    (ho (fun x => B'.u x i.2) (B'.loc i.2) (loc_sheet c i.2))

theorem traceMap_act_barBasis (k : ℕ) (i : (Fin k → G) × S') :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (fT c k))).act (zb (PushedBarDatum c) o k i) n (zero_add _) = zb B o k (i.1, π i.2) := by
  have e1 := pushforwardArrow_act_comp (Λ := Λ) (q₀ := B.bar k) (q₁ := (PushedBarDatum c).bar k) (q₂ := (PushedBarDatum c).sheet i.2)
    (fun x : D => (⟨i, x⟩ : Σ _ : (Fin k → G) × S', D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (fun _ => rfl) (pr π k) (barProjection_continuous π k) (bar_q_barProjection c k) n
    (o T (fun x => (PushedBarDatum c).u x i.2) ((PushedBarDatum c).loc i.2))
  refine e1.trans ?_
  have hr : (fun x => (PushedBarDatum c).u x i.2) = fun x => B.u x (π i.2) := funext fun x => c.comm x i.2
  exact o_transport (o := o) (B.bar k) hr ((PushedBarDatum c).loc i.2) (B.loc (π i.2))
    (fun x : D => (⟨(i.1, π i.2), x⟩ : Σ _ : (Fin k → G) × S, D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D)) _ (fun _ => rfl)

variable (hI : StIota Λ)

def ιE (k : ℕ) : EtaleHypercohomology (LocalHomeoSheafComplex Λ ((PushedBarDatum c).bar k)) n ≃ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (B'.bar k)) n :=
  LinearEquiv.ofBijective ((iotaArrow φ (B'.bar k) (loc_bar c k)).actLinearMap n n (zero_add _))
    (hI T T' φ (B'.bar k) (loc_bar c k) n n (zero_add _))

def chT (hc : BarCon B o) (hc' : BarCon B' o) (k : ℕ) : (barChains hc').V k →ₗ[Λ] (barChains hc).V k :=
  ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (fT c k))).actLinearMap n n (zero_add _)) ∘ₗ (ιE c hI k).symm.toLinearMap

theorem chainTrace_eq_chainsMap_pushRep (ho : ∀ (s : D → T') (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n (zero_add _) = o T' s hs)
    (hc : BarCon B o) (hc' : BarCon B' o) (k : ℕ) (v : (barChains hc').V k) :
    (barChains hc).ψ k (chT c hI hc hc' k v) =
      (groupHomology.chainsMap (MonoidHom.id G) (pushRep Λ π)).f k ((barChains hc').ψ k v) := by
  refine chainsMap_compat_of_generators (barChains hc') (barChains hc) (pushRep Λ π) (chT c hI hc hc' k) (zb B' o k) (barChains_basis hc' k) (fun i => ?_) v
  have e : (ιE c hI k).symm (zb B' o k i) = zb (PushedBarDatum c) o k i :=
    (LinearEquiv.symm_apply_eq _).2 (iotaArrow_act_barBasis c ho k i).symm
  have e2 : chT c hI hc hc' k (zb B' o k i) = zb B o k (i.1, π i.2) := by
    show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (fT c k))).act ((ιE c hI k).symm (zb B' o k i)) n (zero_add _) = _
    rw [e, traceMap_act_barBasis]
  rw [e2, barChains_basis, groupHomology.chainsMap_f_single]
  erw [pushRep_single]
  rfl

theorem chainTrace_iotaArrow_act (hc : BarCon B o) (hc' : BarCon B' o) (k : ℕ) (x : EtaleHypercohomology (LocalHomeoSheafComplex Λ ((PushedBarDatum c).bar k)) n) :
    chT c hI hc hc' k ((iotaArrow φ (B'.bar k) (loc_bar c k)).act x n (zero_add _)) =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (fT c k))).act x n (zero_add _) := by
  have e : (ιE c hI k).symm ((iotaArrow φ (B'.bar k) (loc_bar c k)).act x n (zero_add _)) = x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (fT c k))).act ((ιE c hI k).symm _) n (zero_add _) = _
  rw [e]

end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CompactSupportPullback
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility
variable {Λ : Type} [CommRing Λ]

theorem u_comp {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z} (h : f ≫ g = fg) :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 h (add_zero 0) = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h

theorem as0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : EtaleCohomologyTheory.D Λ W} {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y}
    {M : EtaleCohomologyTheory.D Λ Z} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁ (add_zero 0)).comp ψ efg 0 h₃ (add_zero 0) =
      α.comp (φ.comp ψ fg 0 h₂ (add_zero 0)) efg 0 h₄ (add_zero 0) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (add_zero 0) (add_zero 0)

theorem z_comp {V' V X : SmallScheme₂} {r : V' ⟶ V} {e : V ⟶ X} {re : V' ⟶ X} (hr : r ≫ e = re) {K' : EtaleCohomologyTheory.D Λ V'}
    {K : EtaleCohomologyTheory.D Λ V} (Z : DerivedArrowOver r 0 K' K) (s : EtaleHypercohomology K 0) :
    Z.comp (s.comp (DerivedArrowOver.u e) e 0 (Category.id_comp _) (add_zero 0)) re 0 hr (add_zero 0) =
      (Z.act s 0 (add_zero 0)).comp (DerivedArrowOver.u re) re 0 (Category.id_comp _) (add_zero 0) := by
  rw [← as0 Z s (DerivedArrowOver.u e) (Category.comp_id r) (Category.id_comp _) hr hr, ← DerivedArrowOver.act_comp_u Z s (add_zero 0),
    as0 _ (DerivedArrowOver.u r) (DerivedArrowOver.u e) (Category.id_comp _) hr hr (Category.id_comp _), u_comp]

theorem key_gen {W' W Y' Y X' X V' V : SmallScheme₂} {ε' : W' ⟶ Y'} {ε : W ⟶ Y} {j' : X' ⟶ Y'} {j : X ⟶ Y}
    [IsOpenImmersion j] {i' : V' ⟶ W'} {i : V ⟶ W} {e' : V' ⟶ X'} {e : V ⟶ X} {c : X' ⟶ X} {cb : Y' ⟶ Y}
    {p : W' ⟶ W} {r : V' ⟶ V} (sq' : IsPullback i' e' ε' j') (w : e ≫ j = i ≫ ε) (sc : IsPullback j' c cb j)
    (hp : p ≫ ε = ε' ≫ cb) (hr1 : r ≫ i = i' ≫ p) (hr2 : r ≫ e = e' ≫ c)
    {J' : EtaleCohomologyTheory.D Λ Y'} {J : EtaleCohomologyTheory.D Λ Y} {M' : EtaleCohomologyTheory.D Λ W'} {M : EtaleCohomologyTheory.D Λ W} {K' : EtaleCohomologyTheory.D Λ V'} {K : EtaleCohomologyTheory.D Λ V}
    (u' : DerivedArrowOver j' 0 (done Λ X') J') (u : DerivedArrowOver j 0 (done Λ X) J) (hu : u.IsExt0)
    (a : DerivedArrowOver cb 0 J' J)
    (ha : u'.comp a (j' ≫ cb) 0 rfl (add_zero 0) = (DerivedArrowOver.u c).comp u (j' ≫ cb) 0 sc.w.symm (add_zero 0))
    (χ' : DerivedArrowOver i' 0 K' M') (hχ' : χ'.IsCartesianOfDegree) (χ : DerivedArrowOver i 0 K M) (s' : EtaleHypercohomology K' 0) (s : EtaleHypercohomology K 0)
    (x' : DerivedArrowOver ε' 0 M' J') (x : DerivedArrowOver ε 0 M J)
    (hx' : χ'.comp x' (i' ≫ ε') 0 rfl (add_zero 0) =
      (s'.comp (DerivedArrowOver.u e') e' 0 (Category.id_comp _) (add_zero 0)).comp u' (i' ≫ ε') 0 sq'.w.symm (add_zero 0))
    (hx : χ.comp x (i ≫ ε) 0 rfl (add_zero 0) =
      (s.comp (DerivedArrowOver.u e) e 0 (Category.id_comp _) (add_zero 0)).comp u (i ≫ ε) 0 w (add_zero 0))
    (g : DerivedArrowOver p 0 M' M) (Z : DerivedArrowOver r 0 K' K)
    (hZ : Z.comp χ (i' ≫ p) 0 hr1 (add_zero 0) = χ'.comp g (i' ≫ p) 0 rfl (add_zero 0))
    (hs : Z.act s 0 (add_zero 0) = s') :
    x'.comp a (ε' ≫ cb) 0 rfl (add_zero 0) = g.comp x (ε' ≫ cb) 0 hp (add_zero 0) := by
  have sq2 : IsPullback i' (e' ≫ c) (ε' ≫ cb) j := (sq'.flip.paste_horiz sc.flip).flip
  have w2 : (e' ≫ c) ≫ j = i' ≫ ε' ≫ cb := sq2.w.symm
  have w3 : e' ≫ j' ≫ cb = i' ≫ ε' ≫ cb := by rw [← Category.assoc, ← sq'.w, Category.assoc]
  have w4 : (i' ≫ p) ≫ ε = i' ≫ ε' ≫ cb := by rw [Category.assoc, hp]
  have w5 : r ≫ i ≫ ε = i' ≫ ε' ≫ cb := by rw [← Category.assoc, hr1, w4]
  refine (hu.bij_c3 sq2 χ' hχ' 0 (s'.comp (DerivedArrowOver.u (e' ≫ c)) (e' ≫ c) 0 (Category.id_comp _) (add_zero 0))
    rfl).unique ?_ ?_
  · refine (as0 χ' x' a rfl rfl (Category.assoc _ _ _) rfl).symm.trans ?_
    rw [hx', as0 _ u' a sq'.w.symm rfl (Category.assoc _ _ _) w3, ha, ← as0 _ (DerivedArrowOver.u c) u rfl sc.w.symm w2 w3,
      as0 s' (DerivedArrowOver.u e') (DerivedArrowOver.u c) (Category.id_comp _) rfl rfl (Category.id_comp _), u_comp]
  · refine (as0 χ' g x rfl hp w4 rfl).symm.trans ?_
    rw [← hZ, as0 Z χ x hr1 rfl w4 w5, hx, ← as0 Z _ u hr2 w w2 w5, z_comp, hs]

section gen
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']
  {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S}

theorem filter_transfer_fibre (c : Cov B B' φ π) (t' : T') (e' : B'.im.E) (he : e'.1 = t') (e : B.im.E) (he2 : e.1 = φ t')
    [DecidablePred fun z : B'.im.E => B'.im.q z = t'] :
    (imageTransfer (Λ := Λ) c e).filter (fun z => B'.im.q z = t') = Finsupp.single e' 1 := by
  obtain ⟨x, s', hxs⟩ : ∃ x s, B'.u x s = e'.1 := e'.2
  have hs : e = mkM B x (π s') := Subtype.ext (by rw [imagePoint_val, he2, ← c.comm, hxs, he])
  have e1 : ∀ I : Finset S', (∑ a ∈ I, Finsupp.single (mkM B' x a) (1 : Λ)).filter (fun z => B'.im.q z = t') =
      ∑ a ∈ I, (Finsupp.single (mkM B' x a) (1 : Λ)).filter (fun z => B'.im.q z = t') :=
    fun I => map_sum (Finsupp.filterAddHom (fun z => B'.im.q z = t')) _ I
  rw [hs, imageTransfer_eq, e1, Finset.sum_eq_single s']
  · rw [Finsupp.filter_single_of_pos]
    · congr 1
      exact Subtype.ext hxs
    · exact hxs.trans he
  · intro a ha hne
    rw [Finsupp.filter_single_of_neg]
    intro hq
    have hq' : B'.u x a = t' := hq
    have ha' : π a = π s' := (c.fin _).mem_toFinset.1 ha
    obtain ⟨g, hg1, hg2⟩ := c.fib' x a x s' (hq'.trans (he.symm.trans hxs.symm))
    have h1 : g = 1 := c.fre g x (π s') hg1 (by rw [← ha', ← map_smul, hg2, ha'])
    exact hne (by rw [← hg2, h1, one_smul])
  · intro hn
    exact absurd ((c.fin _).mem_toFinset.2 rfl) hn

theorem tp_over_eq {W : (SpecContinuousFunctions T').Etale} {V : (SpecContinuousFunctions T).Etale} (b : W.left ⟶ V.left)
    (hb : b ≫ eh V = eh W ≫ spc φ) (w : CPt W) : (CPt.over φ b hb w).tp = φ w.tp :=
  evalPoint_inj (((CPt.over φ b hb w).complexPoint_comp_eq_evalPoint).symm.trans (show (w.1 ≫ b) ≫ eh V = _ by
    rw [Category.assoc, hb, ← Category.assoc, w.complexPoint_comp_eq_evalPoint, evc_comp_spc]))

theorem sec_one (c : Cov B B' φ π) (V' : (SpecContinuousFunctions T').Etale) (V : (SpecContinuousFunctions T).Etale) (bb : V' ⟶ (bcE (spc φ)).obj V)
    (f : goodSub Λ B.im V) (f' : goodSub Λ B'.im V')
    (hf : ∀ v, ∃ e : B.im.E, e.1 = v.tp ∧ f.1 v = Finsupp.single e 1)
    (hf' : ∀ v, ∃ e : B'.im.E, e.1 = v.tp ∧ f'.1 v = Finsupp.single e 1) :
    (P Λ B'.im).obj.map bb.op ((trM c ≫ iota φ B'.im (loc_im c)).hom.app (op V) f) = f' := by
  classical
  apply Subtype.ext
  funext w
  obtain ⟨e', he', h'⟩ := hf' w
  obtain ⟨e, he, h⟩ := hf (CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w (CPt.map bb w))
  rw [tp_over_eq, CPt.basePoint_map] at he
  have key := filter_transfer_fibre (Λ := Λ) c (CPt.map bb w).tp e' (by rw [he', CPt.basePoint_map]) e (by rw [he, CPt.basePoint_map])
  refine Eq.trans ?_ (key.trans h'.symm)
  have e2 : Finsupp.linearCombination Λ (imageTransfer (Λ := Λ) c)
      (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w (CPt.map bb w))) = imageTransfer c e := by
    rw [h, Finsupp.linearCombination_single, one_smul]
  rw [← e2]
  rfl

theorem z_act (c : Cov B B' φ π) (V' : (SpecContinuousFunctions T').Etale) (V : (SpecContinuousFunctions T).Etale) (r : V'.left ⟶ V.left)
    (hr : r ≫ eh V = eh V' ≫ spc φ) (f : goodSub Λ B.im V) (f' : goodSub Λ B'.im V')
    (hf : ∀ v, ∃ e : B.im.E, e.1 = v.tp ∧ f.1 v = Finsupp.single e 1)
    (hf' : ∀ v, ∃ e : B'.im.E, e.1 = v.tp ∧ f'.1 v = Finsupp.single e 1) :
    ∃ Z : DerivedArrowOver r 0 ((derivedEtalePullback Λ (eh V')).obj (LocalHomeoSheafComplex Λ B'.im)) ((derivedEtalePullback Λ (eh V)).obj (LocalHomeoSheafComplex Λ B.im)),
      Z.comp (DerivedArrowOver.cartesianArrow (eh V) _) (eh V' ≫ spc φ) 0 hr (add_zero 0) =
        (DerivedArrowOver.cartesianArrow (eh V') _).comp (arr φ B'.im (loc_im c) (trM c)) (eh V' ≫ spc φ) 0 rfl (add_zero 0) ∧
      Z.act ((etSec (P Λ B.im) V).symm f) 0 (add_zero 0) = (etSec (P Λ B'.im) V').symm f' := by
  obtain ⟨Z, hZ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh V) (LocalHomeoSheafComplex Λ B.im)).bij r (eh V' ≫ spc φ) hr 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow (eh V') _).comp (arr φ B'.im (loc_im c) (trM c)) (eh V' ≫ spc φ) 0 rfl (add_zero 0))
  refine ⟨Z, hZ, (LinearEquiv.eq_symm_apply _).2 ?_⟩
  have hZ' := hZ.trans (congrArg (fun z => (DerivedArrowOver.cartesianArrow (eh V') _).comp z (eh V' ≫ spc φ) 0 rfl (add_zero 0))
    (arr_eq_ofSh φ B'.im (loc_im c) (trM c)))
  refine (etSec_arrow _ V' V r hr Z hZ' _).trans ?_
  have e1 : etSec (P Λ B.im) V ((etSec (P Λ B.im) V).symm f) = f := (etSec (P Λ B.im) V).apply_symm_apply f
  rw [Equiv.apply_symm_apply, e1]
  exact sec_one c V' V _ f f' hf hf'
end gen
end CompactSupportPullback
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CompactSupportPullback
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility UniformisedCohomology.BarComplexPullback UniformisedCohomology.PullbackOnChains UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}

theorem cohomologyDegreeCast_act {X Y : SmallScheme₂} {f : X ⟶ Y} {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y} (v : DerivedArrowOver f 0 K L) {a b : ℤ} (e : a = b)
    (y : EtaleHypercohomology L a) : cohomologyDegreeCast K e (v.act y a (zero_add _)) = v.act (cohomologyDegreeCast L e y) b (zero_add _) := by
  subst e; rfl

theorem act_sq {X Y X' Y' : SmallScheme₂} {f : X ⟶ X'} {g : X' ⟶ Y} {f' : X ⟶ Y'} {g' : Y' ⟶ Y} {fg : X ⟶ Y}
    {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ X'} {L' : EtaleCohomologyTheory.D Λ Y'} {N : EtaleCohomologyTheory.D Λ Y} (a : DerivedArrowOver f 0 K L) (b : DerivedArrowOver g 0 L N)
    (a' : DerivedArrowOver f' 0 K L') (b' : DerivedArrowOver g' 0 L' N) (w : f ≫ g = fg) (w' : f' ≫ g' = fg)
    (e : a.comp b fg 0 w (add_zero 0) = a'.comp b' fg 0 w' (add_zero 0)) (j : ℤ) (z : EtaleHypercohomology N j) :
    a.act (b.act z j (zero_add _)) j (zero_add _) = a'.act (b'.act z j (zero_add _)) j (zero_add _) :=
  (DerivedArrowOver.act_act a b z w (zero_add _) (zero_add _) (zero_add 0)).trans
    ((congrArg (fun u => u.act z j (zero_add _)) e).trans
      (DerivedArrowOver.act_act a' b' z w' (zero_add _) (zero_add _) (zero_add 0)).symm)

variable (h : Hy Λ G D n) {U' U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (A' : CompactAnalyticModel U') {φ : C(A'.T, A.T)}
  (g : AcyclicResolutionData.MapOver Λ φ (hd h A) (hd h A')) (ρ : Rep.ofMulAction Λ G U.S ⟶ Rep.ofMulAction Λ G U'.S)

def chF (k : ℕ) : (cx h A).V k →ₗ[Λ] (cx h A').V k := (g.f k).actLinearMap n n (zero_add _)

theorem degreeZeroMap_mk (w : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((hd h A).P 0)) n) :
    Q0 h A (Submodule.Quotient.mk w) = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A).ε)).act w n := rfl

variable (hF : ∀ k w, (cx h A').ψ k (chF h A A' g k w) =
  (groupHomology.chainsMap (MonoidHom.id G) ρ).f k ((cx h A).ψ k w))
include hF

theorem step0 (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) n) :
    I0 h A' ((Q0 h A').symm (g.a.act c n (zero_add _))) =
      groupHomology.map (MonoidHom.id G) ρ 0 (I0 h A ((Q0 h A).symm c)) := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ ((Q0 h A).symm c)
  have hc : c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A).ε)).act w n := by
    rw [← degreeZeroMap_mk, hw, LinearEquiv.apply_symm_apply]
  have h2 : g.a.act c n (zero_add _) = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A').ε)).act ((g.f 0).act w n) n := by
    rw [hc]
    exact (act_sq _ _ _ _ _ _ g.wε n w).symm
  have h3 : (Q0 h A').symm (g.a.act c n (zero_add _)) = Submodule.Quotient.mk (chF h A A' g 0 w) :=
    (LinearEquiv.symm_apply_eq _).2 h2
  rw [h3, ← hw]
  exact InhomogeneousChainModel.Cx.cokerEquivHomologyZero_naturality (cx h A) (cx h A') ρ (chF h A A' g) hF w

theorem step1 (k : ℕ) (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) (n - (k + 1))) :
    I1 h A' k (augmentedComparisonMap h A'.T (hB A') (hd h A') k (g.a.act c _ (zero_add _))) =
      groupHomology.map (MonoidHom.id G) ρ (k + 1) (I1 h A k (augmentedComparisonMap h A.T (hB A) (hd h A) k c)) := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (augmentedComparisonMap h A.T (hB A) (hd h A) k c)
  obtain ⟨hx', e⟩ := (h.hHA n).2.2.choose_spec.2 A.T A'.T (hB A) (hB A') φ (hd h A) (hd h A') g k c x hx.symm
  have e' : augmentedComparisonMap h A'.T (hB A') (hd h A') k (g.a.act c _ (zero_add _)) = Submodule.Quotient.mk ⟨_, hx'⟩ := e
  rw [e', ← hx]
  exact InhomogeneousChainModel.Cx.hIso_nat (cx h A) (cx h A') ρ (chF h A A' g) hF k x hx'

omit hF in
theorem fin_step {f : U'.Xb ⟶ U.Xb} (a : DerivedArrowOver f 0 U'.J U.J) {φ : C((an h U').T, (an h U).T)}
    (g : AcyclicResolutionData.MapOver Λ φ (hd h (an h U)) (hd h (an h U')))
    (hF : ∀ k w, (cx h (an h U')).ψ k (chF h (an h U) (an h U') g k w) =
      (groupHomology.chainsMap (MonoidHom.id G) ρ).f k ((cx h (an h U)).ψ k w))
    (hE : ∀ (j : ℤ) (z : EtaleHypercohomology U.J j), E1 h (an h U') j (a.act z j (zero_add _)) =
      g.a.act (E1 h (an h U) j z) j (zero_add _)) (k : ℕ) (y : EtaleHypercohomology U.J (n - k)) :
    θ h U' k (a.act y (n - k)) = groupHomology.map (MonoidHom.id G) ρ k (θ h U k y) := by
  cases k with
  | zero =>
    have h1 : ∀ (U : UniformisationData₃ Λ G D) z, θ h U 0 z =
        I0 h (an h U) ((Q0 h (an h U)).symm (E1 h (an h U) n (cohomologyDegreeCast U.J (by simp) z))) := fun _ _ => rfl
    rw [h1, h1, cohomologyDegreeCast_act, hE]
    exact step0 h (an h U) (an h U') g ρ hF _
  | succ k =>
    have h1 : ∀ (U : UniformisationData₃ Λ G D) z, θ h U (k + 1) z = I1 h (an h U) k (augmentedComparisonMap h (an h U).T (hB (an h U)) (hd h (an h U)) k
        (E1 h (an h U) _ (cohomologyDegreeCast U.J (by push_cast; ring) z))) := fun _ _ => rfl
    rw [h1, h1, cohomologyDegreeCast_act, hE]
    exact step1 h (an h U) (an h U') g ρ hF k _
end CompactSupportPullback
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CompactSupportPullback
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility UniformisedCohomology.BarComplexPullback UniformisedCohomology.PullbackOnChains UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) (A : CompactAnalyticModel U) (A' : CompactAnalyticModel U') (φ : C(A'.T, A.T))

theorem cov (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb) : Cov (B h A) (B h A') φ m.π where
  comm x s := by
    refine A.an.inj _ _ ?_
    have e1 := evalPoint_uniformisation_comp h.hH A' x s
    have e2 := evalPoint_uniformisation_comp h.hH A x (m.π s)
    have e3 : (U'.u x s).1 ≫ m.c = (U.u x (m.π s)).1 := congrArg Subtype.val (m.hu x s)
    show evalPoint (φ (uT h.hH A' x s)) ≫ A.ε = evalPoint (uT h.hH A x (m.π s)) ≫ A.ε
    rw [← evc_comp_spc, Category.assoc, hφ, ← Category.assoc, e1, e2, ← e3, Category.assoc, Category.assoc, m.sq.w]
  fin := m.finiteFibres₂
  fre := U.un.fre
  fib := bar_fib h.hH h.hP h.hO A
  fib' := bar_fib h.hH h.hP h.hO A'

theorem ex_r (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb) : ∃ r : pullback A'.ε U'.j ⟶ pullback A.ε U.j,
    r ≫ preimageOpenImmersion A = preimageOpenImmersion A' ≫ spc φ ∧ r ≫ eV A = eV A' ≫ m.c :=
  ⟨pullback.lift (preimageOpenImmersion A' ≫ spc φ) (eV A' ≫ m.c) (by
    rw [Category.assoc, hφ, ← Category.assoc, (sq A').w, Category.assoc, m.sq.w, Category.assoc]),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem key (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb) (c : Cov (B h A) (B h A') φ m.π) (a : DerivedArrowOver m.cb 0 U'.J U.J)
    (ha : m.IsPull a) :
    (ext h.hH h.hP h.hO A').comp a (A'.ε ≫ m.cb) 0 rfl (add_zero 0) =
      (arr φ (B h A').im (loc_im c) (trM c)).comp (ext h.hH h.hP h.hO A) (A'.ε ≫ m.cb) 0 hφ (add_zero 0) := by
  obtain ⟨r, hr1, hr2⟩ := ex_r m A A' φ hφ
  obtain ⟨Z, hZ, hs⟩ := z_act (Λ := Λ) c (PreimageEtaleScheme A') (PreimageEtaleScheme A) r hr1 ⟨one h.hH h.hP h.hO A, good_one h.hH h.hP h.hO A⟩
    ⟨one h.hH h.hP h.hO A', good_one h.hH h.hP h.hO A'⟩ (fun v => ⟨_, rfl, rfl⟩) (fun v => ⟨_, rfl, rfl⟩)
  exact key_gen (sq A') (sq A).w.symm m.sq hφ hr1 hr2 U'.e U.e U.he a ha (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A') _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A) _) (cls h.hH h.hP h.hO A') (cls h.hH h.hP h.hO A) _ _ (ext_spec h.hH h.hP h.hO A')
    (ext_spec h.hH h.hP h.hO A) _ Z hZ hs

def gM (c : Cov (B h A) (B h A') φ m.π) : AcyclicResolutionData.MapOver Λ φ (hd h A) (hd h A') :=
  barMapOver c (bar_con h A) (bar_con h A')

theorem gM_E1 (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb) (c : Cov (B h A) (B h A') φ m.π) (a : DerivedArrowOver m.cb 0 U'.J U.J)
    (ha : m.IsPull a) (j : ℤ) (z : EtaleHypercohomology U.J j) :
    E1 h A' j (a.act z j (zero_add _)) = (gM h m A A' φ c).a.act (E1 h A j z) j (zero_add _) :=
  act_sq _ _ _ _ _ _ (key h m A A' φ hφ c a ha) j z

theorem chainMap_eq_chainsMap_pullRep (c : Cov (B h A) (B h A') φ m.π) (k : ℕ) (w : (cx h A).V k) :
    (cx h A').ψ k (chF h A A' (gM h m A A' φ c) k w) =
      (groupHomology.chainsMap (MonoidHom.id G) (pullRep Λ m.π m.finiteFibres₂)).f k ((cx h A).ψ k w) :=
  chain (h.ho.2.2.2 A.T A'.T φ) c (bar_con h A) (bar_con h A') k w

theorem stHcPull {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
    (h : UniformisedCohomology.BarChainComplex.Hy Λ G D n) : UniformisedCohomology.StHcPull h := by
  intro U' U m a ha k y
  obtain ⟨φ, hφ⟩ : ∃ φ : C((an h U').T, (an h U).T), spc φ ≫ (an h U).ε = (an h U').ε ≫ m.cb :=
    h.hFun (an h U).T (an h U').T U.Xb U.f (an h U).ε ((an h U').ε ≫ m.cb) (an h U).an
      (by rw [Category.assoc, m.ov]; exact (an h U').an.ovr)
  have c := cov h m (an h U) (an h U') φ hφ
  exact fin_step h _ a (gM h m _ _ φ c) (chainMap_eq_chainsMap_pullRep h m _ _ φ c) (gM_E1 h m _ _ φ hφ c a ha) k y
end CompactSupportPullback
end UniformisedCompactification
end
end
