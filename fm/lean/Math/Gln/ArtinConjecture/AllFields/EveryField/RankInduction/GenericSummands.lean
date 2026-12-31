import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SummandSmooth.Locus
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusHalf.TangentExtension
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.FrameScaling
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.Lift
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {k b c : ℕ} {𝔠 : Cond D.K}

theorem IsBase.eventually_smoothAt_summand₂ {𝔶 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (C : Cut n) : ∀ᶠ S in far A, ∀ (𝔠 : Cond D.K) 𝔭, 𝔠.At 𝔶 → 𝔠.tie = ∅ →
    C.edge ∈ 𝔠.zero → Nice (𝔠.all O n S) 𝔭 𝔶 → SmoothAt (C.constituentSubMap O _) ((𝔠.shift C.c).all O C.k S) (𝔠.all O n S) 𝔭 := ArtinAllFieldsProofs.DualNumberSmoothLocus.eventually_smoothAt_summand h C
theorem IsBase.summand_locus {𝔶 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (l : c + k ≤ n) : ∀ᶠ S in far A, ∀ 𝔠 : Cond D.K, 𝔠.At 𝔶 → 𝔠.tie = ∅ →
    (∀ j < n, j ∈ ends c k → j ∈ 𝔠.zero) → RankInduction₂.summand (𝔠.locus 𝔶 S) c k = (𝔠.shift c).locus (RankInduction₂.summand 𝔶 c k) S := ArtinAllFieldsProofs.DualNumberSmoothLocus.summand_locus h l

namespace Chain
variable (𝔜 : Chain O A) (a : ℕ)
theorem edgeDivisor_summands (C : Cut n) (h : b + 2 * D.b ≤ C.k) : ∀ᶠ S in far A,
    let z := (edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S
    z.comap (C.constituentSubMap O _) = (blk D b).locus (𝔜.pt (a + C.c) C.k) S ∧ z.comap (C.other O _) = Cond.locus {} (𝔜.pt (a + C.c') C.k') S := by
  have l : C.c + C.k ≤ n := by have := C.sum; unfold Cut.c; cases C.first <;> simp <;> omega
  have l' : C.c' + C.k' ≤ n := by have := C.sum; unfold Cut.c'; cases C.first <;> simp <;> omega
  have hN : D.N = 2 * D.b + 1 := rfl
  filter_upwards [(𝔜.base a n).eventually_isUnobstructed, (𝔜.base a n).summand_locus l, (𝔜.base a n).summand_locus l',
    (𝔜.akin a n C.c C.k l).locus_eq ((𝔜.base a n).summand l) (𝔜.base (a + C.c) C.k),
    (𝔜.akin a n C.c' C.k' l').locus_eq ((𝔜.base a n).summand l') (𝔜.base (a + C.c') C.k')] with S U s₁ s₂ e₁ e₂
  intro z
  have hst : (edgeDivisor D (C.c + b) C.edge).Std n (C.c + b) := ⟨fun _ _ _ => rfl, fun v hv => absurd hv (Set.notMem_empty v)⟩
  have hAt := U.at_of_std hst
  refine ⟨?_, ?_⟩
  · have := s₁ _ hAt rfl fun j hj m => by
      obtain ⟨k₁, k₂, first, sum⟩ := C
      cases first <;> simp [ends, Cut.c, Cut.edge, edgeDivisor] at m ⊢ <;> omega
    refine this.trans (Eq.trans ?_ (e₁ _ b ⟨fun _ _ _ => rfl, fun v hv => absurd hv (Set.notMem_empty v)⟩))
    refine ArtinAllFieldsProofs.DualNumberChain.locus_congr S _ (fun v i hi => ?_) (fun j hj => ?_) rfl rfl Iff.rfl
    · simp only [Cond.shift, edgeDivisor, RankInduction₂.blk]
      split_ifs <;> first | rfl | (congr 1; push_cast; ring) | (exfalso; simp_all <;> omega)
    · obtain ⟨k₁, k₂, first, sum⟩ := C
      cases first <;> simp [Cond.shift, edgeDivisor, RankInduction₂.blk, Cut.c, Cut.edge] at hj ⊢ <;> omega
  · have hw : (uS O D.K n).w ∈ z := (U.nice hAt).ge (Ideal.mem_sup_right Cond.Eqn.w.mem)
    have : z.comap (C.other O _) = RankInduction₂.summand z C.c' C.k' := by
      ext r
      rw [Ideal.mem_comap, Ideal.mem_comap]
      exact ⟨fun m => by simpa using sub_mem m (Ideal.mem_of_dvd _ (C.other_sub r) hw),
        fun m => by simpa using add_mem m (Ideal.mem_of_dvd _ (C.other_sub r) hw)⟩
    rw [this]
    have := s₂ _ hAt rfl fun j hj m => by
      obtain ⟨k₁, k₂, first, sum⟩ := C
      cases first <;> simp [ends, Cut.c', Cut.edge, edgeDivisor] at m ⊢ <;> omega
    refine this.trans (Eq.trans ?_ (e₂ {} (C.k' + 1) ⟨fun v i hi => ?_, fun v hv => absurd hv (Set.notMem_empty v)⟩))
    · refine ArtinAllFieldsProofs.DualNumberChain.locus_congr S _ (fun v i hi => ?_) (fun j hj => ?_) rfl rfl Iff.rfl
      · obtain ⟨k₁, k₂, first, sum⟩ := C
        simp only [Cond.shift, edgeDivisor, RankInduction₂.blk]
        have hN : D.N = 2 * D.b + 1 := rfl
        cases first <;> simp [Cut.c, Cut.c'] at hi h ⊢ <;>
          exact if_neg fun m => by have := m.2; (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)
      · obtain ⟨k₁, k₂, first, sum⟩ := C
        cases first <;> simp [Cond.shift, edgeDivisor, Cut.c', Cut.edge] at hj ⊢ <;> omega
    · exact (if_neg fun m => by omega).symm
theorem tied_summands (h : b + 2 * D.b ≤ k) : ∀ᶠ S in far A, ∀ c ∈ [0, k + 1],
    summand ((tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S) c k = (blk D b).locus (𝔜.pt (a + c) k) S := by
  have key (s : Bool) : ∀ᶠ S in far A, summand ((tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S) (ArtinAllFieldsProofs.DualNumberChain.st k s) k =
      (blk D b).locus (𝔜.pt (a + ArtinAllFieldsProofs.DualNumberChain.st k s) k) S := by
    have l := ArtinAllFieldsProofs.DualNumberChain.st_le (k := k) s
    filter_upwards [(𝔜.base a (k + k + 1)).eventually_isUnobstructed, ((𝔜.base a (k + k + 1)).summand l).eventually_isUnobstructed,
      (𝔜.base a (k + k + 1)).link (Cut.half k s) ∅, 𝔜.edgeDivisor_summands a (Cut.half k s) h,
      (𝔜.akin a (k + k + 1) (ArtinAllFieldsProofs.DualNumberChain.st k s) k l).locus_eq ((𝔜.base a (k + k + 1)).summand l)
        (𝔜.base (a + ArtinAllFieldsProofs.DualNumberChain.st k s) k)] with S U U₁ L dv e
    have e' := e (blk D b) b ⟨fun _ _ _ => rfl, fun v hv => absurd hv (Set.notMem_empty v)⟩
    have hl : ArtinAllFieldsProofs.DualNumberChain.Linked O k s S (𝔜.pt a (k + k + 1)) := fun 𝔭 q l₀ l₁ d₁ h₁ d₂ h₂ => by
      obtain ⟨u, hu, d, hd, -, -, -, -, hr, -⟩ := L 𝔭 q l₀ l₁ d₁ h₁ d₂ h₂
      exact ⟨u, hu, d, hd, hr⟩
    have ht : (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S =
        (ArtinAllFieldsProofs.DualNumberChain.tc s D k b).locus (𝔜.pt a (k + k + 1)) S := by
      cases s
      · have t := (tied_eq (O := O) (𝔶 := 𝔜.pt a (k + k + 1)) (S := S) (b := b) (j := k) ⟨k, by omega⟩ (by omega)).2
        rw [show (k + k + 1) / 2 = k by omega] at t
        exact t.symm
      · exact congrArg (fun x => (tied₀ D x k).locus _ S) (zero_add b).symm
    rw [ht, ← e']
    refine ArtinAllFieldsProofs.DualNumberChain.half_locus s U U₁ hl h (e'.trans_le (dv.1.ge.trans (Ideal.comap_mono ?_)))
    refine ArtinAllFieldsProofs.DualNumberChain.locus_le U (U.at_of_std (b := ArtinAllFieldsProofs.DualNumberChain.st k s + b)
        ⟨fun _ _ _ => rfl, fun v hv => absurd hv (Set.notMem_empty v)⟩)
      (U.at_of_std (ArtinAllFieldsProofs.DualNumberChain.std s h)) (Ideal.span_mono fun r m => ?_)
    cases m with
    | w => exact .w
    | tri v g i k h => exact .tri v g i k h
    | chr v g i => exact .chr v g i
    | tors v g j h => exact .tors v g j h
    | wt v g i h a b => exact .wt v g i h a b
    | zero j h => exact .zero j (by cases s <;> simpa [edgeDivisor, tied₀, Cut.edge] using h)
    | cut v g i k h => exact .cut v g i k h
    | half v g i k a b => exact absurd a (Set.notMem_empty v)
    | tie v g i k a => exact absurd a (Set.notMem_empty v)
    | modp a b c => exact absurd b id
  filter_upwards [key true, key false] with S h₁ h₂ c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  exacts [h₁, h₂]
end Chain

theorem IsBase.tied_move {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (y : IsBase A 𝔶) (h : b + 2 * D.b ≤ k) (X : Finset D.K.Prime) :
    ∀ᶠ S in far A, ∀ z, z = (tied₀ D b k).locus 𝔶 S →
    ∀ d₁ ∈ Tan ((mkₐ O z).comp (subMap O _ _ 0 k)) (RankInduction₂.summand z 0 k), (∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d₁ (((uS O _ k).c v g).y i l) = 0) →
    ∃ u ≠ 0, ∃ d ∈ Tan (mkₐ O z) z, ∃ ψ ∈ S.homs (_ ⧸ z), (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (subMap O _ _ 0 k r) = u * d₁ r) ∧
      (uS O D.K k).map (d ∘ subMap O _ _ (k + 1) k) = ((uS O D.K k).map (mkₐ O z ∘ subMap O _ _ (k + 1) k)).tw ψ := by
  filter_upwards [y.eventually_isUnobstructed, y.link (Cut.half k true) X] with S U hLk
  intro z hz d₁ hd₁ hv
  subst hz
  have hat : (tied₀ D b k).At 𝔶 := U.at_of_std (ArtinAllFieldsProofs.TiedLocalLift.std_tied₀ h)
  have N := U.nice hat
  haveI := N.prime
  have hall : (tied₀ D b k).all O (k + k + 1) S ≤ ((tied₀ D b k).locus 𝔶 S) := N.ge
  have hw : (uS O D.K (k + k + 1)).w ∈ ((tied₀ D b k).locus 𝔶 S) :=
    hall (Submodule.mem_sup_right (Ideal.subset_span Cond.Eqn.w))
  have ht : ∀ j : Fin (k + k + 1), j.1 = k → (uS O D.K (k + k + 1)).t j ∈ ((tied₀ D b k).locus 𝔶 S) := fun j hj =>
    hall (Submodule.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j hj)))
  have htI : ∀ Z : Set ℕ, (∀ j : Fin (k + k + 1), j.1 ∈ Z → j.1 = k) → tIdeal O D (k + k + 1) Z ≤ ((tied₀ D b k).locus 𝔶 S) := fun Z hZ =>
    Ideal.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact ht j (hZ j hj))
  have hsols : sols O (k + k + 1) S ≤ ((tied₀ D b k).locus 𝔶 S) := le_sup_left.trans hall
  have hsol1 : sols O k S ≤ RankInduction₂.summand ((tied₀ D b k).locus 𝔶 S) 0 k :=
    (sols_le_summand (by omega)).trans (Ideal.comap_mono (sup_le hsols (htI _ fun j hj => by
      rcases hj with hj | hj <;> omega)))
  have hsol2 : sols O k S ≤ RankInduction₂.summand ((tied₀ D b k).locus 𝔶 S) (k + 1) k :=
    (sols_le_summand (by omega)).trans (Ideal.comap_mono (sup_le hsols (htI _ fun j hj => by
      rcases hj with hj | hj <;> omega)))
  obtain ⟨u₁, hu₁, L, hL, hL1, hL2⟩ := ArtinAllFieldsProofs.TiedLocalLift.local_lift U h hd₁ hv
  have hLo : ∀ r, L ((Cut.half k true).other O D.K r) = L (subMap O D.K (k + k + 1) (k + 1) k r) :=
    ArtinAllFieldsProofs.TiedLocalLift.tan_other (Cut.half k true) hL hw
  let d₁' : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S) :=
    mkₐ O ((tied₀ D b k).locus 𝔶 S) u₁ • d₁ - L.comp (subMap O D.K (k + k + 1) 0 k).toLinearMap
  have e₁ : ∀ r, d₁' r = mkₐ O ((tied₀ D b k).locus 𝔶 S) u₁ * d₁ r - L (subMap O D.K (k + k + 1) 0 k r) := fun r => rfl
  let d₂' : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S) := -(L.comp ((Cut.half k true).other O D.K).toLinearMap)
  have e₂ : ∀ r, d₂' r = -L ((Cut.half k true).other O D.K r) := fun r => rfl
  have hd₁' : d₁' ∈ Tan ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp ((Cut.half k true).constituentSubMap O _)) (sols O (Cut.half k true).k S ∪ Set.range (toLoc O D.K (Cut.half k true).k)) := by
    refine ⟨fun a c => ?_, ?_⟩
    · change d₁' (a * c) = mkₐ O ((tied₀ D b k).locus 𝔶 S) (subMap O D.K (k + k + 1) 0 k a) * d₁' c +
        mkₐ O ((tied₀ D b k).locus 𝔶 S) (subMap O D.K (k + k + 1) 0 k c) * d₁' a
      rw [e₁, e₁, e₁, hd₁.1, map_mul, hL.1]
      simp only [AlgHom.comp_apply]
      ring
    · rintro a (ha | ⟨a, rfl⟩)
      · rw [e₁, hd₁.2 a (hsol1 ha), hL.2 _ (hsol1 ha), mul_zero, sub_zero]
      · rw [e₁, hL1, sub_self]
  have hd₂' : d₂' ∈ Tan ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp ((Cut.half k true).other O _)) (sols O (Cut.half k true).k' S ∪ Set.range (toLoc O D.K (Cut.half k true).k')) := by
    refine ⟨fun a c => ?_, ?_⟩
    · change d₂' (a * c) = mkₐ O ((tied₀ D b k).locus 𝔶 S) ((Cut.half k true).other O D.K a) * d₂' c + mkₐ O ((tied₀ D b k).locus 𝔶 S) ((Cut.half k true).other O D.K c) * d₂' a
      rw [e₂, e₂, e₂, map_mul, hL.1]
      ring
    · rintro a (ha | ⟨a, rfl⟩)
      · rw [e₂, hLo, hL.2 _ (hsol2 ha), neg_zero]
      · rw [e₂, hLo, hL2, neg_zero]
  obtain ⟨u₂, hu₂, dL, hdL, ψ, hψ, s, hX, h1, h2⟩ := hLk ((tied₀ D b k).locus 𝔶 S) N.prime
    (sup_le hsols (htI _ fun j hj => hj)) N.le d₁' hd₁' d₂' hd₂'
  have hdLz : dL ∈ Tan (mkₐ O ((tied₀ D b k).locus 𝔶 S)) ((tied₀ D b k).locus 𝔶 S) := ArtinAllFieldsProofs.TiedLocalLift.tan_locus U hat (ArtinAllFieldsProofs.TiedLocalLift.tan_all hall hdL)
  let d₀ : 𝒰 O D.K (k + k + 1) →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ ((tied₀ D b k).locus 𝔶 S) := dL + mkₐ O ((tied₀ D b k).locus 𝔶 S) u₂ • L
  have e₀ : ∀ r, d₀ r = dL r + mkₐ O ((tied₀ D b k).locus 𝔶 S) u₂ * L r := fun r => rfl
  have hd₀ : d₀ ∈ Tan (mkₐ O ((tied₀ D b k).locus 𝔶 S)) ((tied₀ D b k).locus 𝔶 S) := Submodule.add_mem _ hdLz (Submodule.smul_mem _ _ hL)
  have hfirst : ∀ r, d₀ (subMap O _ _ 0 k r) = mkₐ O ((tied₀ D b k).locus 𝔶 S) (u₂ * u₁) * d₁ r := by
    intro r
    have := h1 r
    rw [e₁] at this
    rw [e₀, map_mul]
    erw [this]
    ring
  have hP : (uS O D.K k).map ((mkₐ O ((tied₀ D b k).locus 𝔶 S)).comp ((Cut.half k true).other O _)) =
      (uS O D.K k).map (mkₐ O ((tied₀ D b k).locus 𝔶 S) ∘ subMap O _ _ (k + 1) k) :=
    congrArg (fun f => (uS O D.K k).map f) (funext fun r => ArtinAllFieldsProofs.TiedLocalLift.mk_other (Cut.half k true) hw r)
  have hsec : (uS O D.K k).map (d₀ ∘ subMap O _ _ (k + 1) k) =
      (uS O D.K k).map (fun r => dL ((Cut.half k true).other O _ r) - mkₐ O ((tied₀ D b k).locus 𝔶 S) u₂ * d₂' r) :=
    congrArg (fun f => (uS O D.K k).map f) (funext fun r => by
      have e3 : d₀ ((Cut.half k true).other O D.K r) = d₀ (subMap O D.K (k + k + 1) (k + 1) k r) :=
        ArtinAllFieldsProofs.TiedLocalLift.tan_other (Cut.half k true) hd₀ hw r
      simp only [Function.comp_apply]
      rw [← e3, e₀, e₂, hLo]
      ring)
  rw [h2, hP] at hsec
  obtain ⟨d, hd, hd1, hd2⟩ := ArtinAllFieldsProofs.TiedLocalLift.frame_fix U h hd₀ hsec
  refine ⟨mkₐ O ((tied₀ D b k).locus 𝔶 S) (u₂ * u₁), ?_, d, hd, ψ, hψ, hX, fun r => by rw [hd1, hfirst], hd2⟩
  rw [mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact N.prime.mul_notMem (fun hh => hu₂ (N.le hh)) hu₁
end ArtinAllFields.EF.RankInduction₂
