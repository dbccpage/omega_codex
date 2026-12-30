import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.GaloisAction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.Stabilizer
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ConstantImageZero
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Step

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem coveredByStabiliserCosets_of_proper (hA : BoA) (hB : BoB) (hC : BoC) (hD : BoD) (hE : BoE) (hF : BoF) (hG : BoG)
    (hNo : JacobianGaloisConjunction) (hFx : JacobianGaloisAuxiliaryC) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hK : ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) {l : ℕ} [Fact l.Prime]
    {ζ : ℕ → Ω} {n : Type} [Fintype n] {ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T} {Ψ : Matrix n n ℤ_[l]}
    (hl : l ≠ p) (hZt : ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ) (hTl : ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ) {r : ℕ} {E : Fin r → IntermediateField k Ω}
    {z : Fin r → T.M} (hGc : ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z) :
    ∀ x : T.M, Lc k T x ≠ Set.univ → IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) (Lc k T x) := by
  obtain ⟨hNa, hNb, hNc, -, -, hNf⟩ := hNo
  suffices H : ∀ c : Cardinal, ∀ x : T.M, PointTranscendenceDegree k T x = c → Lc k T x ≠ Set.univ →
      IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) (Lc k T x) from fun x => H _ x rfl
  intro c
  refine WellFoundedLT.induction (motive := fun c : Cardinal => ∀ x : T.M, PointTranscendenceDegree k T x = c →
    Lc k T x ≠ Set.univ → IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) (Lc k T x)) c ?_
  intro c IH x hdx hx
  have hRt : ∀ y, y ∈ ι₀.range ↔ ∃ j : ℕ, l ^ j • y = 0 := hTl.2.1
  obtain ⟨F₁, hF₁le, hF₁fg, hF₁⟩ := hNf p K k Ω hp hU h T hT x
  obtain ⟨f, hf⟩ : ∃ f : (Ω ≃ₐ[K] Ω) → (ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T), ∀ σ y, f σ y = act T σ y :=
    ⟨fun σ => GaloisActionHom hA hT σ, fun _ _ => rfl⟩
  have hW'σ : ∀ σ, Fix F₁ σ → ∀ y, act T σ y ∈ Lc k T x ↔ y ∈ Lc k T x := by
    intro σ hσ y
    constructor
    · intro hy
      have := hF₁ σ⁻¹ (fix_inv_of_fix hσ) _ hy
      rwa [galois_act_inv_act₂ hA hT] at this
    · exact hF₁ σ hσ y
  obtain ⟨S, hSdef⟩ : ∃ S : AddSubgroup (ZarhinThetaJacobians.ThetaQuotientGroup T),
      S = PadicSections.G.TranslationStabiliser.stabiliserAddSubgroup (Lc k T x) ⊓ ι₀.range := ⟨_, rfl⟩
  have hmemS : ∀ y, y ∈ S ↔ y ∈ Sbw (Lc k T x) ∧ y ∈ ι₀.range := by
    intro y; rw [hSdef, AddSubgroup.mem_inf]; rfl
  have hSR : S ≤ ι₀.range := fun y hy => ((hmemS y).1 hy).2
  have hRf : ∀ σ, ∀ y ∈ ι₀.range, f σ y ∈ ι₀.range := by
    intro σ y hy
    obtain ⟨j, hj⟩ := (hRt y).1 hy
    exact (hRt _).2 ⟨j, by rw [← map_nsmul, hj, map_zero]⟩
  have hSf : ∀ σ, Fix F₁ σ → ∀ y ∈ S, f σ y ∈ S := by
    intro σ hσ y hy
    rw [hmemS] at hy ⊢
    refine ⟨fun w => ?_, hRf σ y hy.2⟩
    have key : ∀ w', act T σ w' + act T σ y ∈ Lc k T x ↔ act T σ w' ∈ Lc k T x := by
      intro w'
      rw [← galois_act_add hA hT, hW'σ σ hσ, hW'σ σ hσ]
      exact hy.1 w'
    have := key (act T σ⁻¹ w)
    rw [galois_act_act_inv hA hT] at this
    rw [hf]
    exact this
  obtain ⟨F2s, hF2s⟩ := hD l (ZarhinThetaJacobians.ThetaQuotientGroup T) n ι₀ hTl.1 S 2
  obtain ⟨F₂, hF₂fg, hF₂⟩ := hE p K k Ω h T hT F2s
  have hSstab : ∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → ∀ y ∈ S, act T σ y ∈ S := by
    intro σ hσ y hy
    rw [← hf]
    exact hSf σ hσ y hy
  obtain ⟨t₀, ht₀⟩ := hFx p K k Ω hp hU h T hT hK l ζ n ι₀ Ψ hl hZt hTl r E z hGc F₁ hF₁le hF₁fg S hSR
    hSstab F₂ hF₂fg
  obtain ⟨F1s, hF1s⟩ := hD l (ZarhinThetaJacobians.ThetaQuotientGroup T) n ι₀ hTl.1 S 1
  have hsplit : ∀ y ∈ Lc k T x, y ∈ ι₀.range → (∃ y₀ ∈ t₀, y - y₀ ∈ S) ∨
      ∃ q ∈ F1s, q ∈ ι₀.range ∧ q ∉ S ∧ y + q ∈ Lc k T x := by
    intro y hy hyR
    by_cases hfix : ∀ σ : Ω ≃ₐ[K] Ω, Fix (F₁ ⊔ F₂) σ → act T σ y - y ∈ S
    · exact Or.inl (ht₀ y hyR hfix)
    · push Not at hfix
      obtain ⟨σ, hσ, hσy⟩ := hfix
      have hσ1 : Fix F₁ σ := fun a ha => hσ a (le_sup_left (a := F₁) (b := F₂) ha)
      have hσ2 : Fix F₂ σ := fun a ha => hσ a (le_sup_right (a := F₁) (b := F₂) ha)
      have hl2 : ∀ y' ∈ ι₀.range, l ^ 2 • y' ∈ S → f σ y' - y' ∈ S := by
        intro y' hy' h2
        obtain ⟨q', hq', hyq⟩ := hF2s y' hy' h2
        have e1 : f σ q' = q' := by rw [hf]; exact hF₂ σ hσ2 q' hq'
        have e2 : f σ y' - y' = f σ (y' - q') - (y' - q') := by rw [map_sub, e1]; abel
        rw [e2]
        exact S.sub_mem (hSf σ hσ1 _ hyq) hyq
      obtain ⟨m, hm1, hm2⟩ := hF (ZarhinThetaJacobians.ThetaQuotientGroup T) l (Fact.out) ι₀.range S hSR (fun y hy => (hRt y).1 hy)
        (f σ) (hRf σ) (hSf σ hσ1) hl2 y hyR (by rw [hf]; exact hσy)
      have hit : ∀ j : ℕ, ((f σ)^[j]) y ∈ Lc k T x := by
        intro j
        induction j with
        | zero => simpa using hy
        | succ j ih =>
          rw [Function.iterate_succ_apply', hf]
          exact (hW'σ σ hσ1 _).2 ih
      have hitR : ∀ j : ℕ, ((f σ)^[j]) y ∈ ι₀.range := by
        intro j
        induction j with
        | zero => simpa using hyR
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact hRf σ _ ih
      have hdR : ((f σ)^[m]) y - y ∈ ι₀.range := ι₀.range.sub_mem (hitR m) hyR
      obtain ⟨q, hq, hdq⟩ := hF1s _ hdR (by rw [pow_one]; exact hm1)
      have hqR : q ∈ ι₀.range := by
        have e : q = (((f σ)^[m]) y - y) - ((((f σ)^[m]) y - y) - q) := by abel
        rw [e]
        exact ι₀.range.sub_mem hdR (hSR hdq)
      have hqS : q ∉ S := by
        intro hq'
        apply hm2
        have e : ((f σ)^[m]) y - y = ((((f σ)^[m]) y - y) - q) + q := by abel
        rw [e]
        exact S.add_mem hdq hq'
      refine Or.inr ⟨q, hq, hqR, hqS, ?_⟩
      have hsb : -((((f σ)^[m]) y - y) - q) ∈ Sbw (Lc k T x) := ((hmemS _).1 (S.neg_mem hdq)).1
      have e3 : y + q = ((f σ)^[m]) y + -((((f σ)^[m]) y - y) - q) := by abel
      rw [e3, hsb (((f σ)^[m]) y)]
      exact hit m
  have hVq : ∀ q ∈ F1s, q ∈ ι₀.range → q ∉ S →
      IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) (Lc k T x ∩ {y | y + q ∈ Lc k T x}) := by
    intro q _ hqR hqS
    obtain ⟨Q, hQ⟩ : ∃ Q, ZarhinThetaJacobians.cl T Q = q := ⟨Quotient.out q, Quotient.out_eq q⟩
    rw [← hQ] at hqR hqS ⊢
    obtain ⟨j, hj⟩ := (hRt _).1 hqR
    have hQΛ : (l ^ j) • Q ∈ T.Λ := by
      have e : ZarhinThetaJacobians.cl T ((l ^ j) • Q) = 0 := by
        rw [← hj]
        exact QuotientAddGroup.mk_nsmul _ _ _
      exact (QuotientAddGroup.eq_zero_iff _).1 e
    have hpl : ¬ p ∣ l ^ j := by
      intro hd
      have h1 := Nat.Prime.dvd_of_dvd_pow hp hd
      rcases (Nat.dvd_prime (Fact.out : l.Prime)).1 h1 with h2 | h2
      · exact hp.one_lt.ne' h2
      · exact hl h2.symm
    have hfl := hC p K k Ω hp hU h T hT (l ^ j) hpl Q hQΛ
    have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (PadicSections.G.Products₂.c0 p K k Ω hp hU).1
    have hred : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ZarhinThetaJacobians.cl T (T.red s Q) = ZarhinThetaJacobians.cl T Q :=
      fun s hs => PadicSections.G.ReductionFixedConstant.red_fix hT hCl Q hfl s hs
    have hcls : ∀ a b : T.M, ZarhinThetaJacobians.cl T (a - b) = ZarhinThetaJacobians.cl T a - ZarhinThetaJacobians.cl T b :=
      fun a b => QuotientAddGroup.mk_sub _ _ _
    have hLc : Lc k T (x - Q) = {y | y + ZarhinThetaJacobians.cl T Q ∈ Lc k T x} := by
      ext y
      simp only [Lc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s, hs, ?_⟩
        rw [map_sub, hcls, hred s hs, sub_add_cancel]
      · rintro ⟨s, hs, he⟩
        refine ⟨s, hs, ?_⟩
        rw [map_sub, hcls, hred s hs, ← he, add_sub_cancel_right]
    have hZc : IsZeroSetOfSections k T (Lc k T x ∩ {y | y + ZarhinThetaJacobians.cl T Q ∈ Lc k T x}) := by
      rw [← hLc]
      exact hG K k Ω T _ _ (hNb p K k Ω hp hU h T hT x) (hNb p K k Ω hp hU h T hT (x - Q))
    have hne : Lc k T x ∩ {y | y + ZarhinThetaJacobians.cl T Q ∈ Lc k T x} ≠ Lc k T x := by
      intro heq
      apply hqS
      refine (hmemS _).2 ⟨?_, hqR⟩
      have hfwd : ∀ w ∈ Lc k T x, w + ZarhinThetaJacobians.cl T Q ∈ Lc k T x := by
        intro w hw
        rw [← heq] at hw
        exact hw.2
      intro w
      constructor
      · intro hw
        have hit : ∀ i : ℕ, w + (i + 1) • ZarhinThetaJacobians.cl T Q ∈ Lc k T x := by
          intro i
          induction i with
          | zero => simpa using hw
          | succ i ih =>
            have := hfwd _ ih
            rwa [add_assoc, ← succ_nsmul] at this
        have hpos : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
        have := hit (l ^ j - 1)
        rwa [Nat.sub_add_cancel hpos, hj, add_zero] at this
      · intro hw
        exact hfwd w hw
    obtain ⟨tq, htq⟩ := hNa p K k Ω hp hU h T hT _ hZc
    rw [htq]
    apply isCoveredByStabiliserCosets_biUnion
    intro x' hx'
    have hsub : Lc k T x' ⊆ Lc k T x ∩ {y | y + ZarhinThetaJacobians.cl T Q ∈ Lc k T x} := by
      rw [htq]
      exact Finset.subset_set_biUnion_of_mem (f := fun x => Lc k T x) hx'
    have hin : ZarhinThetaJacobians.cl T x' ∈ Lc k T x := (hsub (hB p K k Ω hp hU h T hT x')).1
    obtain ⟨hsub2, hor⟩ := hNc p K k Ω hp hU h T hT x x' hin
    have hlt : PointTranscendenceDegree k T x' < PointTranscendenceDegree k T x := by
      rcases hor with heq | hlt
      · exfalso
        apply hne
        apply Set.Subset.antisymm Set.inter_subset_left
        intro w hw
        rw [← heq] at hw
        exact hsub hw
      · exact hlt
    have hne' : Lc k T x' ≠ Set.univ := by
      intro hu
      apply hx
      rw [Set.eq_univ_iff_forall]
      intro y
      exact hsub2 (by rw [hu]; exact Set.mem_univ y)
    exact IH _ (hdx ▸ hlt) x' rfl hne'
  have hcov1 : IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) {y | ∃ y₀ ∈ t₀, y - y₀ ∈ S} := by
    refine ⟨t₀.image (fun y₀ => (y₀, x)), ?_, ?_⟩
    · intro a ha
      obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 ha
      exact hx
    · rintro y ⟨y₀, hy₀, hyS⟩ -
      exact ⟨(y₀, x), Finset.mem_image_of_mem _ hy₀, ((hmemS _).1 hyS).1⟩
  have hcov2 : IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T))
      (⋃ q ∈ F1s.filter (fun q => q ∈ ι₀.range ∧ q ∉ S), Lc k T x ∩ {y | y + q ∈ Lc k T x}) := by
    apply isCoveredByStabiliserCosets_biUnion
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := Finset.mem_filter.1 hq
    exact hVq q hq1 hq2 hq3
  refine isCoveredByStabiliserCosets_mono ?_ (isCoveredByStabiliserCosets_union hcov1 hcov2)
  intro y hy hyR
  rcases hsplit y hy hyR with h1 | ⟨q, hq, hqR, hqS, hq'⟩
  · exact Or.inl h1
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hq, hqR, hqS⟩, ⟨hy, hq'⟩⟩)

end Step

theorem torsionCosetCoverProperty_of_parts (hA : BoA) (hB : BoB) (hC : BoC) (hD : BoD) (hE : BoE) (hF : BoF) (hG : BoG)
    (hNo : JacobianGaloisConjunction) (hFx : JacobianGaloisAuxiliaryC) : TorsionCosetCoverProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l _ ζ n _ ι₀ Ψ hl hZt hTl r E z hGc W hW hWne
  obtain ⟨t, ht⟩ := hNo.1 p K k Ω hp hU h T hT W hW
  have hcov : IsCoveredByStabiliserCosets k T (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) W := by
    rw [ht]
    apply isCoveredByStabiliserCosets_biUnion
    intro x hx
    apply coveredByStabiliserCosets_of_proper hA hB hC hD hE hF hG hNo hFx hp hU hT hK hl hZt hTl hGc x
    intro hu
    apply hWne
    rw [Set.eq_univ_iff_forall]
    intro y
    rw [ht]
    exact Set.mem_iUnion₂.2 ⟨x, hx, by rw [hu]; exact Set.mem_univ y⟩
  obtain ⟨m, tt, xx, h1, h2⟩ := isCoveredByStabiliserCosets_fin hcov
  exact ⟨m, tt, xx, h1, fun y hy => h2 y hy.1 hy.2⟩

end PadicSections.G.Mv
