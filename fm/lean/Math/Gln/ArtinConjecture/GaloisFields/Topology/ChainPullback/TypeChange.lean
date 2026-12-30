import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.ComplexConjugation
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4phi
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X Y : Setup K N)

theorem vol_cube {Φ : Finset (K →+* ℂ)} :
    volume (Set.Icc (0 : Φ → Fin N → Fin N → ℝ) 1) = 1 := by
  simp [← Set.pi_univ_Icc, volume_pi_pi, Real.volume_Icc]

theorem phi_vol : MeasurePreserving (phi X Y) volume volume := by
  refine ⟨(phi_cont X Y).measurable, ?_⟩
  have hp : Measure.map (phi X Y) (volume : Measure X.H) =
      Measure.map (phi X Y).toContinuousLinearEquiv (volume : Measure X.H) := rfl
  haveI : (Measure.map (phi X Y) (volume : Measure X.H)).IsAddHaarMeasure := by
    rw [hp]; infer_instance
  have h1 : Measure.map (phi X Y) (volume : Measure X.H) (Set.Icc 0 1) = 1 := by
    rw [Measure.map_apply (phi_cont X Y).measurable measurableSet_Icc]
    have e : (phi X Y) ⁻¹' (Set.Icc 0 1 : Set Y.H) = Set.Icc (0 : X.H) 1 := by
      ext x
      constructor
      · intro h
        have k := fun p : X.Φ × Fin N × Fin N =>
          And.intro (h.1 (ec Y.typ p).1 (ec Y.typ p).2.1 (ec Y.typ p).2.2)
            (h.2 (ec Y.typ p).1 (ec Y.typ p).2.1 (ec Y.typ p).2.2)
        simp only [phi, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.eta,
          conjIndex_conjIndex Y.typ X.typ, Pi.zero_apply, Pi.one_apply] at k
        exact ⟨fun s a b => (k (s, a, b)).1, fun s a b => (k (s, a, b)).2⟩
      · intro h
        exact ⟨fun s a b => h.1 (ec X.typ (s, a, b)).1 (ec X.typ (s, a, b)).2.1 (ec X.typ (s, a, b)).2.2,
          fun s a b => h.2 (ec X.typ (s, a, b)).1 (ec X.typ (s, a, b)).2.1 (ec X.typ (s, a, b)).2.2⟩
    rw [e, vol_cube]
  let K₀ : TopologicalSpace.PositiveCompacts Y.H :=
    { carrier := Set.Icc 0 1
      isCompact' := isCompact_Icc
      interior_nonempty' := by
        refine ⟨fun _ _ _ => 1 / 2, mem_interior.2 ⟨Set.univ.pi fun _ => Set.univ.pi fun _ =>
          Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1, ?_, ?_, ?_⟩⟩
        · exact fun x hx => ⟨fun s a b => (hx s trivial a trivial b trivial).1.le,
            fun s a b => (hx s trivial a trivial b trivial).2.le⟩
        · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ =>
            isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
        · intro s _ a _ b _; norm_num }
  rw [Measure.addHaarMeasure_unique (Measure.map (phi X Y) volume) K₀,
    Measure.addHaarMeasure_unique (volume : Measure Y.H) K₀]
  show Measure.map (phi X Y) volume (Set.Icc 0 1) • _ = volume (Set.Icc (0 : Y.H) 1) • _
  rw [h1, vol_cube]

section level
variable (hU : X.U = Y.U)

theorem measurePreserving_qu_count : MeasurePreserving (cosetTransportOfEq X Y hU) (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) Measure.count := by
  refine ⟨Measurable.of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun b => ?_
  have e : cosetTransportOfEq X Y hU ⁻¹' {b} = {cosetTransportOfEq Y X hU.symm b} := by
    ext a
    exact ⟨fun h => by rw [Set.mem_singleton_iff] at *; rw [← Set.mem_singleton_iff.1 h, qu_symm_qu],
      fun h => by rw [Set.mem_singleton_iff.1 h]; exact qu_symm_qu Y X hU.symm b⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), e, Measure.count_singleton, Measure.count_singleton]

theorem measurePreserving_wz : MeasurePreserving (wz X Y hU) X.μ Y.μ := (phi_vol X Y).prod (measurePreserving_qu_count X Y hU)

def vertexMeasurableEquiv : X.Z ≃ᵐ Y.Z where
  toFun := wz X Y hU
  invFun := wz Y X hU.symm
  left_inv := wz_symm_wz X Y hU
  right_inv := wz_symm_wz Y X hU.symm
  measurable_toFun := (measurePreserving_wz X Y hU).measurable
  measurable_invFun := (measurePreserving_wz Y X hU.symm).measurable

theorem small_comp_wz {d : ℕ} (σ : Fin d → X.Z) (h : ArtinGalois.SmallTriangulationOrientation.Small X σ) :
    ArtinGalois.SmallTriangulationOrientation.Small Y fun i => wz X Y hU (σ i) := fun i j v => by
  simp only [scaleFreeLength_wz]; exact h i j v

theorem labelling_comp_wz (L : X.Z → GL (Fin N) K) (h : IsLabelling₂ X L) : IsLabelling₂ Y (L ∘ wz Y X hU.symm) := by
  refine ⟨fun g z hz => ?_, fun z hz => ?_⟩
  · show L _ = g * L _
    rw [wz_vact_comm]; exact h.1 g _ ((phi_cone Y X z.1).2 hz)
  · obtain ⟨h0, h1, h2⟩ := h.2 (wz Y X hU.symm z) ((phi_cone Y X z.1).2 hz)
    have ho : (wz Y X hU.symm z).2.out = z.2.out := out_qu_eq Y X hU.symm z.2
    rw [ho] at h1 h2
    exact ⟨h0, h1, fun v hv hl => by
      have := h2 v hv hl
      rwa [scaleFreeLength_wz, scaleFreeLength_wz] at this⟩

theorem tag_comp_wz {d : ℕ} (σ : Fin d → X.Z) : Y.tag (fun i => wz X Y hU (σ i)) = cosetTransportOfEq X Y hU (X.tag σ) := by
  unfold Setup.tag
  split <;> rfl

theorem preimage_openSimplexCone_comp_wz {d : ℕ} (σ : Fin d → X.Z) :
    phi X Y ⁻¹' Y.openSimplexCone (fun i => wz X Y hU (σ i)) = X.openSimplexCone σ := by
  ext y
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ht, (phi X Y).injective ?_⟩
    simpa [wz] using e
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [wz]⟩

theorem orient_comp_wz_eq_sign_mul {d d' : ℕ} (hd : d' = d) (o : Fin d ≃ X.ι) (o' : Fin d' ≃ Y.ι) (σ : Fin d → X.Z) :
    Y.orient o' (fun i => wz X Y hU (σ (Fin.cast hd i))) =
      (sgn X.typ Y.typ o o' : ℤ) * X.orient o σ := by
  subst hd
  let π : Equiv.Perm (Fin d') := o'.trans ((ecE X.typ Y.typ).trans o.symm)
  have es : sgn X.typ Y.typ o o' = Equiv.Perm.sign π := by
    unfold sgn; congr 1
  let M : Matrix (Fin d') (Fin d') ℝ := Matrix.of fun i j => (σ j).1 (o i).1 (o i).2.1 (o i).2.2
  have eM : (Matrix.of fun i j : Fin d' =>
      (wz X Y hU (σ (Fin.cast rfl j))).1 (o' i).1 (o' i).2.1 (o' i).2.2) = M.submatrix π id := by
    ext i j
    simp [M, π, wz, phi, ecE]
  unfold Setup.orient
  rw [eM, Matrix.det_permute, es]
  show _ = _ * ((SignType.sign M.det : SignType) : ℤ)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;>
    simp [Left.sign_neg]

def Cyc (c : ℝ) {d : ℕ} (ch : (Fin d → X.Z) →₀ ℤ) : Prop :=
  ∀ (e : d = d - 1 + 1) (f : (Fin (d - 1) → X.Z) → ℤ),
    (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (d - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0

def tT {d d' : ℕ} (hd : d' = d) (σ : Fin d → X.Z) : Fin d' → Y.Z := fun i => wz X Y hU (σ (Fin.cast hd i))

theorem tT_inj {d d' : ℕ} (hd : d' = d) : Function.Injective (tT X Y hU hd) := fun σ τ h => by
  subst hd
  funext i
  have := congrArg (wz Y X hU.symm) (congrFun h i)
  simpa [tT, wz_symm_wz] using this

def tC {d d' : ℕ} (hd : d' = d) (ε : ℤˣ) (ch : (Fin d → X.Z) →₀ ℤ) : (Fin d' → Y.Z) →₀ ℤ :=
  (ε : ℤ) • Finsupp.mapDomain (tT X Y hU hd) ch

theorem support_tC_eq_image {d d' : ℕ} (hd : d' = d) (ε : ℤˣ) (ch : (Fin d → X.Z) →₀ ℤ) :
    (tC X Y hU hd ε ch).support = ch.support.image (tT X Y hU hd) := by
  rw [tC, Finsupp.support_smul_eq ε.ne_zero, Finsupp.mapDomain_support_of_injective (tT_inj X Y hU hd)]

theorem sum_support_typeChangeChain {d d' : ℕ} (hd : d' = d) (ε : ℤˣ) (ch : (Fin d → X.Z) →₀ ℤ) {A : Type} [AddCommMonoid A]
    (F : (Fin d' → Y.Z) → ℤ → A) :
    ∑ σ ∈ (tC X Y hU hd ε ch).support, F σ (tC X Y hU hd ε ch σ) =
      ∑ σ ∈ ch.support, F (tT X Y hU hd σ) ((ε : ℤ) * ch σ) := by
  rw [support_tC_eq_image, Finset.sum_image (fun a _ b _ h => tT_inj X Y hU hd h)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [tC, Finsupp.smul_apply, Finsupp.mapDomain_apply_of_injective (tT_inj X Y hU hd), smul_eq_mul]

theorem cyc {d d' : ℕ} (hd : d' = d) (ε : ℤˣ) {c : ℝ} {ch : (Fin d → X.Z) →₀ ℤ} (h : Cyc X c ch) :
    Cyc Y c (tC X Y hU hd ε ch) := by
  subst hd
  intro e f hf hb
  have key := h e (fun t => f fun a => wz X Y hU (t a))
    (fun g t => by simp only [wz_vact_comm]; exact hf g _)
    (fun t ht => hb _ (by
      have := bdc_image_wz X Y hU c _ ht
      rwa [Finset.image_image] at this))
  rw [sum_support_typeChangeChain X Y hU rfl ε ch
    (fun σ n => n * ∑ k : Fin (d' - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)))]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  exact key

theorem cont_pull {f : Y.Z → ℂ} (hf : ∀ a, ContinuousOn (fun y => f (y, a)) Y.cone) (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun y => f (wz X Y hU (y, a))) X.cone :=
  (hf (cosetTransportOfEq X Y hU a)).comp (phi_cont X Y).continuousOn fun _ hy => phi_cone' X Y hy

set_option maxHeartbeats 800000 in
theorem isFund_typeChangeChain (o : Fin (Fintype.card X.ι) ≃ X.ι) (o' : Fin (Fintype.card Y.ι) ≃ Y.ι)
    (hd : Fintype.card Y.ι = Fintype.card X.ι) {c : ℝ} {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ}
    (h : X.IsFund o c ch) : Y.IsFund o' c (tC X Y hU hd (sgn X.typ Y.typ o o') ch) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, cyc X Y hU hd _ h2, ?_⟩
  · intro σ hσ
    rw [support_tC_eq_image] at hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    exact ⟨fun i => phi_cone' X Y ((h1 τ hτ).1 _), fun i j => congrArg (cosetTransportOfEq X Y hU) ((h1 τ hτ).2 _ _)⟩
  · intro D hD f hf hinv hs
    have hD' : X.IsStrictFundamentalDomain (wz X Y hU ⁻¹' D) := by
      refine ⟨(measurePreserving_wz X Y hU).measurable hD.1, fun z hz => (phi_cone X Y z.1).1 (hD.2.1 _ hz), fun z hz => ?_⟩
      obtain ⟨g, hg, hu⟩ := hD.2.2 (wz X Y hU z) (phi_cone' X Y hz)
      refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
      · show wz X Y hU (X.vertexAction₂ g z) ∈ D
        rw [wz_vact_comm]; exact hg
      · have h' : wz X Y hU (X.vertexAction₂ g' z) ∈ D := hg'
        rw [wz_vact_comm] at h'; exact h'
    have key := h3 _ hD' (fun z => f (wz X Y hU z)) (cont_pull X Y hU hf)
      (fun g z => by rw [wz_vact_comm, hinv]) (fun z hz => hs _ ((short_wz_iff X Y hU c z).2 hz))
    have eR : (∫ z in X.slab (wz X Y hU ⁻¹' D), f (wz X Y hU z) * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ) =
        ∫ z in Y.slab D, f z * (Y.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂Y.μ := by
      rw [← (measurePreserving_wz X Y hU).setIntegral_preimage_emb (vertexMeasurableEquiv X Y hU).measurableEmbedding]
      have e : wz X Y hU ⁻¹' Y.slab D = X.slab (wz X Y hU ⁻¹' D) := by
        ext z; simp [Setup.slab, m_wz_eq]; tauto
      rw [e]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [wz, detProduct_phi_eq]
    rw [eR] at key
    rw [← key, sum_support_typeChangeChain X Y hU hd _ ch (fun σ n => ((n * Y.orient o' σ : ℤ) : ℂ) *
      ∫ y in Y.openSimplexCone σ ∩ {y | 1 ≤ Y.detProduct₂ y * Setup.adet (Y.tag σ).out ∧
        Y.detProduct₂ y * Setup.adet (Y.tag σ).out ≤ Real.exp 1}, f (y, Y.tag σ) * (Y.detProduct₂ y : ℂ) ^ (-(N : ℂ)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have ho : Y.orient o' (tT X Y hU hd σ) = (sgn X.typ Y.typ o o' : ℤ) * X.orient o σ :=
      orient_comp_wz_eq_sign_mul X Y hU hd o o' σ
    congr 1
    · rw [ho, mul_mul_mul_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    · have ht : Y.tag (tT X Y hU hd σ) = cosetTransportOfEq X Y hU (X.tag σ) := by
        rw [← tag_comp_wz]; unfold Setup.tag tT; simp only [hd]; split <;> simp [Fin.cast]
      have hl : phi X Y ⁻¹' Y.openSimplexCone (tT X Y hU hd σ) = X.openSimplexCone σ := by
        rw [← preimage_openSimplexCone_comp_wz X Y hU σ]
        congr 1
        ext y
        unfold Setup.openSimplexCone tT
        constructor
        · rintro ⟨t, ht, e⟩
          refine ⟨fun i => t (Fin.cast hd.symm i), fun i => ht _, e.trans ?_⟩
          exact Fintype.sum_equiv (finCongr hd) _ _ fun i => by simp
        · rintro ⟨t, ht, e⟩
          refine ⟨fun i => t (Fin.cast hd i), fun i => ht _, e.trans ?_⟩
          exact (Fintype.sum_equiv (finCongr hd) _ _ fun i => by simp).symm
      rw [ht, out_qu_eq, ← (phi_vol X Y).setIntegral_preimage_emb
        (phi X Y).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding, Set.preimage_inter, hl]
      simp only [Set.preimage_setOf_eq, detProduct_phi_eq]
      rfl

theorem labelSimplexChain_tC_eq_smul {d d' : ℕ} (hd : d' = d) (ε : ℤˣ) (ch : (Fin d → X.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K) :
    labelSimplexChain Y (L ∘ wz Y X hU.symm) (tC X Y hU hd ε ch) = (ε : ℤ) • labelSimplexChain X L ch := by
  subst hd
  unfold labelSimplexChain Finsupp.sum
  rw [sum_support_typeChangeChain X Y hU rfl ε ch
    (fun σ n => Finsupp.single (List.ofFn fun i => (L ∘ wz Y X hU.symm) (σ i), (Y.tag σ).out) n),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul]
  congr 2
  · simp [tT, wz_symm_wz]
  · show (Y.tag fun i => wz X Y hU (σ (Fin.cast rfl i))).out = _
    rw [show (fun i => wz X Y hU (σ (Fin.cast rfl i))) = fun i => wz X Y hU (σ i) from rfl, tag_comp_wz, out_qu_eq]

end level

theorem sgn_congr {Φ Φ' Ψ Ψ' : Finset (K →+* ℂ)} (a : Φ' = Φ) (b : Ψ' = Ψ) (h : IsCMType₃ Φ) (h' : IsCMType₃ Φ')
    (k : IsCMType₃ Ψ) (k' : IsCMType₃ Ψ')
    (o : Fin (Fintype.card (Φ × Fin N × Fin N)) ≃ Φ × Fin N × Fin N)
    (o' : Fin (Fintype.card (Φ' × Fin N × Fin N)) ≃ Φ' × Fin N × Fin N)
    (p : Fin (Fintype.card (Ψ × Fin N × Fin N)) ≃ Ψ × Fin N × Fin N)
    (p' : Fin (Fintype.card (Ψ' × Fin N × Fin N)) ≃ Ψ' × Fin N × Fin N)
    (ho : HEq o' o) (hp : HEq p' p) : sgn h' k' o' p' = sgn h k o p := by
  subst a b
  rw [eq_of_heq ho, eq_of_heq hp]

end ArtinGaloisProofs.z4phi

theorem ArtinGalois.FundamentalChainRealization.phiSwap_holds : ArtinGalois.FundamentalChainRealization.PhiSwap := by
  unfold ArtinGalois.FundamentalChainRealization.PhiSwap
  intro K _ _ N X₁ X₂ o₁ o₂
  refine ⟨ArtinGaloisProofs.z4phi.sgn X₁.typ X₂.typ o₁ o₂, fun Y₁ Y₂ p₁ p₂ a ha b hb hU _ c ch L h => ?_⟩
  obtain ⟨hc, hc', hf, hsm, hl⟩ := h
  have hd : Fintype.card Y₂.ι = Fintype.card Y₁.ι := Fintype.card_congr (ArtinGaloisProofs.z4phi.ecE Y₁.typ Y₂.typ)
  have es : ArtinGaloisProofs.z4phi.sgn Y₁.typ Y₂.typ p₁ p₂ = ArtinGaloisProofs.z4phi.sgn X₁.typ X₂.typ o₁ o₂ :=
    ArtinGaloisProofs.z4phi.sgn_congr a b X₁.typ Y₁.typ X₂.typ Y₂.typ o₁ p₁ o₂ p₂ ha hb
  refine ⟨c, ArtinGaloisProofs.z4phi.tC Y₁ Y₂ hU hd (ArtinGaloisProofs.z4phi.sgn Y₁.typ Y₂.typ p₁ p₂) ch,
    L ∘ ArtinGaloisProofs.z4phi.wz Y₂ Y₁ hU.symm, ⟨hc, hc', ArtinGaloisProofs.z4phi.isFund_typeChangeChain Y₁ Y₂ hU p₁ p₂ hd hf, ?_,
    ArtinGaloisProofs.z4phi.labelling_comp_wz Y₁ Y₂ hU L hl⟩, ?_⟩
  · intro σ hσ
    rw [ArtinGaloisProofs.z4phi.support_tC_eq_image] at hσ
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hσ
    exact ArtinGaloisProofs.z4phi.small_comp_wz Y₁ Y₂ hU _ fun i j v => hsm τ hτ _ _ v
  · rw [ArtinGaloisProofs.z4phi.labelSimplexChain_tC_eq_smul, es]
