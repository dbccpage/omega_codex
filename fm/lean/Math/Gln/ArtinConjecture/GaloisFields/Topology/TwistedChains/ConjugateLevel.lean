import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.Covering
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Topology.RightTranslation.LabelledIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedCoverSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinGalois.TwistedCoverLabelling ArtinSoluble ArtinGaloisProofs.LabelTranslationSplit

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

section grp
variable {G : Type} [Group G]
theorem g1 (b x y : G) : b * x * b⁻¹ * (b * y * b⁻¹) = b * (x * y) * b⁻¹ := by group
theorem g2 (b x : G) : (b * x * b⁻¹)⁻¹ = b * x⁻¹ * b⁻¹ := by group
theorem g3 (a b x : G) : b * (a⁻¹ * x * a) * b⁻¹ = (a * b⁻¹)⁻¹ * x * (a * b⁻¹) := by group
theorem g4 (b u : G) : b * (b⁻¹ * u * b) * b⁻¹ = u := by group
theorem g5 (b u : G) : b⁻¹ * (b * u * b⁻¹) * b = u := by group
theorem g6 (x a v b : G) : x * a * v * b⁻¹ = x * (a * b⁻¹) * (b * v * b⁻¹) := by group
end grp

def cU (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : Subgroup (FiniteAdelicGeneralLinear₂ K N) := X.U.comap (MulAut.conj b).toMonoidHom

theorem mem_conjugateLevel_iff (X : Setup K N) (b u : FiniteAdelicGeneralLinear₂ K N) : u ∈ cU X b ↔ b * u * b⁻¹ ∈ X.U := by
  unfold cU
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

theorem conj_level_eq_preimage (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) :
    (cU X b : Set (FiniteAdelicGeneralLinear₂ K N)) = (fun u => b * u * b⁻¹) ⁻¹' (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) := by
  ext u
  rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_conjugateLevel_iff]

theorem conj_level_eq_image (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) :
    (cU X b : Set (FiniteAdelicGeneralLinear₂ K N)) = (fun u => b⁻¹ * u * b) '' (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) := by
  ext u
  rw [SetLike.mem_coe, mem_conjugateLevel_iff, Set.mem_image]
  constructor
  · intro h
    exact ⟨b * u * b⁻¹, h, g5 b u⟩
  · rintro ⟨x, hx, rfl⟩
    rw [g4]
    exact hx

theorem isOpen_conjugateLevel₂ (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : IsOpen (cU X b : Set (FiniteAdelicGeneralLinear₂ K N)) := by
  rw [conj_level_eq_preimage]
  exact X.opn.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem isCompact_conj_level (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : IsCompact (cU X b : Set (FiniteAdelicGeneralLinear₂ K N)) := by
  rw [conj_level_eq_image]
  exact X.cptU.image ((continuous_const.mul continuous_id).mul continuous_const)

theorem eq_one_of_finOrder_conj_level (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N),
    a⁻¹ * iK K N g * a ∈ cU X b → IsOfFinOrder g → g = 1 := by
  intro g a h hg
  rw [mem_conjugateLevel_iff, g3] at h
  exact X.neat g (a * b⁻¹) h hg

def cX (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : Setup K N :=
  { X with U := cU X b, opn := isOpen_conjugateLevel₂ X b, cptU := isCompact_conj_level X b, neat := eq_one_of_finOrder_conj_level X b }

theorem mem_lev_cX_iff_conj_mem (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) : ∀ u, u ∈ (lev (cX X b) X).U ↔ b⁻¹ * u * b ∈ (cX X b).U := by
  intro u
  show u ∈ X.U ↔ b⁻¹ * u * b ∈ cU X b
  rw [mem_conjugateLevel_iff, g4]

theorem standard_conjugateSetup (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N)
    (hT : ∀ u ∈ X.U, ∀ w : RamanujanSelberg.Pl K, cpt w (b⁻¹ * u * b) ∈ RamanujanSelberg.KO w N) : (cX X b).Std := by
  intro u hu w
  have hu' : b * u * b⁻¹ ∈ X.U := (mem_conjugateLevel_iff X b u).1 hu
  have h := hT (b * u * b⁻¹) hu' w
  rwa [g5] at h

section tr
variable {X Y : Setup K N} {b : FiniteAdelicGeneralLinear₂ K N}

def PulledBackSimplex (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (σ : Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) :
    Fin (Fintype.card X.ι) → X.Z := fun i => zT X Y b (σ i)

def chT (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ) :
    (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ :=
  ch.mapDomain (PulledBackSimplex X Y b)

theorem tag_T (σ : Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) :
    X.tag (PulledBackSimplex X Y b σ) = qT X (lev X Y) b ((lev X Y).tag σ) := by
  unfold Setup.tag
  rw [dif_pos (card_pos X), dif_pos (card_pos (lev X Y))]
  rfl

variable (hb : ∀ u, u ∈ (lev X Y).U ↔ b⁻¹ * u * b ∈ X.U)
include hb

theorem G_inj : Function.Injective (PulledBackSimplex X Y b) := fun σ σ' h => funext fun i => by
  have h1 : zT X Y b (σ i) = zT X Y b (σ' i) := congrFun h i
  rw [← zS_zT_cancel hb (σ i), ← zS_zT_cancel hb (σ' i), h1]

theorem support_pulledBackChain (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ) :
    (chT X Y b ch).support = ch.support.image (PulledBackSimplex X Y b) :=
  Finsupp.mapDomain_support_of_injective (G_inj hb) ch

theorem pulledBackChain_apply (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ)
    (σ : Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) : chT X Y b ch (PulledBackSimplex X Y b σ) = ch σ :=
  Finsupp.mapDomain_apply_of_injective (G_inj hb) ch σ

theorem transportedChain_pulledBackChain (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ) : chS X Y b (chT X Y b ch) = ch := by
  unfold chS chT
  rw [← Finsupp.mapDomain_comp]
  have e : (TransportedSimplex X Y b ∘ PulledBackSimplex X Y b) = id := funext fun σ => funext fun i => zS_zT_cancel hb (σ i)
  rw [e, Finsupp.mapDomain_id]

theorem isFundamentalDomain_preimage_translate {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) : (lev X Y).IsStrictFundamentalDomain (zT X Y b ⁻¹' D) := by
  refine ⟨hD.1.preimage (eS hb).symm.measurable, fun z hz => hD.2.1 (zT X Y b z) hz, fun z hz => ?_⟩
  have e : ∀ g : GL (Fin N) K, (((lev X Y).act g z.1, iK K N g • z.2) ∈ zT X Y b ⁻¹' D ↔
      (X.act g (zT X Y b z).1, iK K N g • (zT X Y b z).2) ∈ D) := by
    intro g
    show zT X Y b ((lev X Y).vertexAction₂ g z) ∈ D ↔ _
    rw [zT_vact_comm hb]
    rfl
  exact (existsUnique_congr e).2 (hD.2.2 (zT X Y b z) hz)

theorem integ_T {A : Type} [AddCommGroup A] (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ)
    (L : (lev X Y).Z → GL (Fin N) K) (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A)
    (hd : ∀ t a, ∀ u ∈ X.U, d t (a * u) = d t a) :
    ArtinSoluble.L.Op.integ (labelSimplexChain X (fun z => L (translatedVertex X Y b z)) (chT X Y b ch)) d =
      ArtinSoluble.L.Op.integ (labelSimplexChain (lev X Y) L ch) (fun t a => d t (a * b)) := by
  have h := integ_S hb (chT X Y b ch) (fun z => L (translatedVertex X Y b z)) d hd
  simp only [zS_zT_cancel hb, transportedChain_pulledBackChain hb] at h
  exact h.symm

variable (hX : X.Std)
include hX

theorem fund_T (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ)
    (hf : IsFundT (lev X Y) b o c ch) : X.IsFund o c (chT X Y b ch) := by
  refine ⟨fun σ' hσ' => ?_, fun e f hfi hB => ?_, fun D hD f hfc hfi hfs => ?_⟩
  · rw [support_pulledBackChain hb] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ'
    obtain ⟨h1, h2⟩ := hf.1 σ hσ
    refine ⟨fun i => h1 i, fun i j => ?_⟩
    show qT X (lev X Y) b (σ i).2 = qT X (lev X Y) b (σ j).2
    rw [h2 i j]
  · rw [support_pulledBackChain hb, Finset.sum_image fun σ _ σ' _ h => G_inj hb h]
    simp only [pulledBackChain_apply hb]
    refine hf.2.1 e (fun t => f fun a => zT X Y b (t a)) (fun g t => ?_) (fun t ht => hB _ ?_)
    · show f (fun a => zT X Y b ((lev X Y).vertexAction₂ g (t a))) = f fun a => zT X Y b (t a)
      simp only [zT_vact_comm hb]
      exact hfi g _
    · obtain ⟨a, ha, v, hv0, hvl, hvc⟩ := ht
      refine ⟨a * b, fun z hz => ?_, v, hv0, hvl, fun y hy => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        show qT X (lev X Y) b (t i).2 = _
        rw [ha (t i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)), quotientTranslate_mk hb]
      · have hy' : y ∈ convexHull ℝ (((Finset.univ.image t).image Prod.fst : Finset (lev X Y).H) :
            Set (lev X Y).H) := by
          rw [Finset.image_image] at hy ⊢
          exact hy
        have e2 : ((y, QuotientGroup.mk (a * b)) : X.Z) = zT X Y b (y, QuotientGroup.mk a) := by
          show _ = (y, qT X (lev X Y) b (QuotientGroup.mk a))
          rw [quotientTranslate_mk hb]
        rw [e2, scaleFreeLength_zT hb hX]
        exact hvc y hy'
  · have hS := hf.2.2 (zT X Y b ⁻¹' D) (isFundamentalDomain_preimage_translate hb hD) (fun z => f (zT X Y b z))
      (fun a => hfc (qT X (lev X Y) b a))
      (fun g z => by
        show f (zT X Y b ((lev X Y).vertexAction₂ g z)) = f (zT X Y b z)
        rw [zT_vact_comm hb]
        exact hfi g _)
      (fun z hz => hfs (zT X Y b z) (by
        obtain ⟨v, hv0, hvl, hvn⟩ := hz
        exact ⟨v, hv0, (inLattice_out_quotientTranslate_iff hb hX z.2 v).2 hvl, by rw [scaleFreeLength_zT hb hX]; exact hvn⟩))
    have eR : translatedVertex X Y b ⁻¹' twistedSlab (lev X Y) b (zT X Y b ⁻¹' D) = X.slab D := by
      ext z
      show (zT X Y b (translatedVertex X Y b z) ∈ D ∧ 1 ≤ X.detProduct₂ z.1 * Setup.adet ((qS X (lev X Y) b z.2).out * b) ∧
        X.detProduct₂ z.1 * Setup.adet ((qS X (lev X Y) b z.2).out * b) ≤ Real.exp 1) ↔
        (z ∈ D ∧ 1 ≤ X.detProduct₂ z.1 * Setup.adet z.2.out ∧ X.detProduct₂ z.1 * Setup.adet z.2.out ≤ Real.exp 1)
      rw [adet_out_qS_mul hb hX, zT_zS_cancel hb]
    have eI : (∫ z in X.slab D, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ) =
        ∫ z in twistedSlab (lev X Y) b (zT X Y b ⁻¹' D), f (zT X Y b z) * ((lev X Y).detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))
          ∂(lev X Y).μ := by
      rw [← int_S hb (twistedSlab (lev X Y) b (zT X Y b ⁻¹' D))
        (fun z => f (zT X Y b z) * ((lev X Y).detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))), eR]
      congr 1
      funext z
      show f z * _ = f (zT X Y b (translatedVertex X Y b z)) * _
      rw [zT_zS_cancel hb]
      rfl
    rw [eI, ← hS, support_pulledBackChain hb, Finset.sum_image fun σ _ σ' _ h => G_inj hb h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pulledBackChain_apply hb, tag_T, adet_out_qT hb hX]
    rfl

theorem pkg_T (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (ch : (Fin (Fintype.card (lev X Y).ι) → (lev X Y).Z) →₀ ℤ) (L : (lev X Y).Z → GL (Fin N) K)
    (hP : IsTwistedLabelledChain (lev X Y) b o c ch L) : Pkg X o c (chT X Y b ch) (fun z => L (translatedVertex X Y b z)) := by
  obtain ⟨hc0, hc1, hf, hsm, hL⟩ := hP
  refine ⟨hc0, hc1, fund_T hb hX o c ch hf, fun σ' hσ' => ?_, fun g z hz => ?_, fun z hz => ?_⟩
  · rw [support_pulledBackChain hb] at hσ'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ'
    intro i j v
    show X.scaleFreeLength (zT X Y b (σ i)) v ≤ 2 * X.scaleFreeLength (zT X Y b (σ j)) v
    rw [scaleFreeLength_zT hb hX, scaleFreeLength_zT hb hX]
    exact hsm σ hσ i j v
  · show L (translatedVertex X Y b (X.vertexAction₂ g z)) = g * L (translatedVertex X Y b z)
    rw [zS_vact_comm hb]
    exact hL.1 g _ hz
  · obtain ⟨h1, h2, h3⟩ := hL.2 (translatedVertex X Y b z) hz
    refine ⟨h1, (inLattice_out_inverseTranslate_iff hb hX z _).1 h2, fun v hv0 hv => ?_⟩
    rw [← twistedNormalizedLength_zS hb hX, ← twistedNormalizedLength_zS hb hX]
    exact h3 v hv0 ((inLattice_out_inverseTranslate_iff hb hX z v).2 hv)

end tr

theorem indepT_of (hI : ArtinGalois.OneLevelIndependence.Indep) : IndepT := by
  intro K _ _ N X o b c c' ch ch' L L' hX hT hP hP' A _ d hcob hsp hinv
  have hb := mem_lev_cX_iff_conj_mem X b
  have hX' := standard_conjugateSetup X b hT
  have e1 := pkg_T (X := cX X b) (Y := X) hb hX' o c ch L hP
  have e2 := pkg_T (X := cX X b) (Y := X) hb hX' o c' ch' L' hP'
  have hcob' : ArtinSoluble.Z.K.cob (fun t a => d t (a * b⁻¹)) = 0 := by
    funext s a
    rw [cob_apply s (fun t a => d t (a * b⁻¹)) a, ← cob_apply s d (a * b⁻¹), hcob]
    rfl
  have hsp' : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → (fun t a => d t (a * b⁻¹)) t = 0 := by
    intro t ht
    funext a
    show d t (a * b⁻¹) = 0
    rw [hsp t ht]
    rfl
  have hinv' : ∀ γ t a, ∀ v ∈ (cX X b).U,
      (fun t a => d t (a * b⁻¹)) (t.map (γ * ·)) (iK K N γ * a * v) = (fun t a => d t (a * b⁻¹)) t a := by
    intro γ t a v hv
    have hv' : b * v * b⁻¹ ∈ X.U := (mem_conjugateLevel_iff X b v).1 hv
    show d _ (iK K N γ * a * v * b⁻¹) = d t (a * b⁻¹)
    rw [g6]
    exact hinv γ t (a * b⁻¹) _ hv'
  have hd1 : ∀ t a, ∀ u ∈ (cX X b).U, (fun t a => d t (a * b⁻¹)) t (a * u) = (fun t a => d t (a * b⁻¹)) t a := by
    intro t a u hu
    have := hinv' 1 t a u hu
    simpa using this
  have hm := hI K N (cX X b) o c c' _ _ _ _ hX' e1 e2 A _ hcob' hsp' hinv'
  rw [integ_T hb ch' L' _ hd1, integ_T hb ch L _ hd1] at hm
  have ed : (fun t a => (fun t a => d t (a * b⁻¹)) t (a * b)) = d := by
    funext t a
    show d t (a * b * b⁻¹) = d t a
    rw [mul_inv_cancel_right]
  rw [ed] at hm
  exact hm

theorem fundExT_of (hSF : ArtinGalois.FundamentalChainRealization.SmallFund) (hLE : ArtinGalois.FundamentalChainRealization.ShortestVectorLabellingExists) : FundExT := by
  intro K _ _ N X o b hX hT
  have hb := mem_lev_cX_iff_conj_mem X b
  have hX' := standard_conjugateSetup X b hT
  obtain ⟨c₀, hc₀, hf⟩ := hSF K N (cX X b) o hX'
  obtain ⟨L, hL⟩ := hLE K N (cX X b) hX'
  have hN : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 X.pos
    positivity
  refine ⟨min c₀ (1 / (2 * (N : ℝ))), lt_min hc₀ hN, fun c hc hcm => ?_⟩
  obtain ⟨ch, hch, hsm⟩ := hf c hc (lt_of_lt_of_le hcm (min_le_left _ _))
  exact ⟨_, _, pkg_S hb hX' o c ch L ⟨hc, lt_of_lt_of_le hcm (min_le_right _ _), hch, hsm, hL⟩⟩

end ArtinGaloisProofs.TwistedCoverSplit
