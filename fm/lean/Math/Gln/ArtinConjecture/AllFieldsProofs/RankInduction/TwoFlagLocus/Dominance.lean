import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.DominanceHypotheses
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.D
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

section Gen
variable {R R' : Type} [CommRing R] [CommRing R']

theorem sat_self {𝔭 : Ideal R} (h : 𝔭.IsPrime) : sat 𝔭 𝔭 = 𝔭 :=
  le_antisymm (sat_le h le_rfl le_rfl) (le_sat_self h)

theorem sat_le_self_of_ne_top {I 𝔭 : Ideal R} (h𝔭 : 𝔭.IsPrime) (h : sat I 𝔭 ≠ ⊤) : sat I 𝔭 ≤ 𝔭 := by
  by_cases hI : I ≤ 𝔭
  · exact sat_le h𝔭 hI le_rfl
  · exfalso
    apply h
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hI
    rw [Ideal.eq_top_iff_one, mem_sat_iff h𝔭]
    exact ⟨x, hx', by simpa using hx⟩

theorem eq_sat_of_mem_minimalPrimes {𝔠 P 𝔮 : Ideal R} (hP : P ∈ 𝔠.minimalPrimes) (h : RegAt 𝔠 𝔮) (l : P ≤ 𝔮) :
    P = sat 𝔠 𝔮 := by
  obtain ⟨⟨hPp, hcP⟩, hmin⟩ := hP
  obtain ⟨h𝔮, -⟩ := id h
  have hs : sat 𝔠 𝔮 ≤ P := sat_le hPp hcP l
  exact le_antisymm (hmin ⟨h.isPrime_sat, le_sat_self h𝔮⟩ hs) hs

variable {F : Type} [FunLike F R R'] [RingHomClass F R R']

theorem sat_comap_of_bijective (f : F) (hf : Function.Bijective f) {I 𝔭 : Ideal R'} (h𝔭 : 𝔭.IsPrime) :
    sat (I.comap f) (𝔭.comap f) = (sat I 𝔭).comap f := by
  ext x
  rw [Ideal.mem_comap, mem_sat_iff (Ideal.comap_isPrime f 𝔭), mem_sat_iff h𝔭]
  constructor
  · rintro ⟨u, hu, hux⟩
    exact ⟨f u, hu, by simpa [Ideal.mem_comap] using hux⟩
  · rintro ⟨u, hu, hux⟩
    obtain ⟨v, rfl⟩ := hf.2 u
    exact ⟨v, hu, by simpa [Ideal.mem_comap] using hux⟩

theorem comap_sup_of_bijective (f : F) (hf : Function.Bijective f) (A B : Ideal R') :
    (A ⊔ B).comap f = A.comap f ⊔ B.comap f := by
  refine le_antisymm (fun x hx => ?_) (sup_le (Ideal.comap_mono le_sup_left) (Ideal.comap_mono le_sup_right))
  rw [Ideal.mem_comap, Submodule.mem_sup] at hx
  obtain ⟨a, ha, c, hc, e⟩ := hx
  obtain ⟨a₀, rfl⟩ := hf.2 a
  obtain ⟨c₀, rfl⟩ := hf.2 c
  rw [← map_add] at e
  rw [← hf.1 e]
  exact Ideal.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hc)

theorem map_mem_minimalPrimes (f : F) (hf : Function.Bijective f) {𝔠 : Ideal R'} {P : Ideal R}
    (hP : P ∈ (𝔠.comap f).minimalPrimes) : P.map f ∈ 𝔠.minimalPrimes := by
  obtain ⟨⟨hPp, hcP⟩, hmin⟩ := hP
  have hcm : ∀ J : Ideal R, (J.map f).comap f = J := fun J => Ideal.comap_map_of_bijective f hf
  have hPm : (P.map f).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (RingEquiv.ofBijective f hf) (I := P)
    exact this
  refine ⟨⟨hPm, ?_⟩, fun q ⟨hq, hcq⟩ hqP => ?_⟩
  · rw [← Ideal.map_comap_of_surjective f hf.2 𝔠]
    exact Ideal.map_mono hcP
  · have h1 : q.comap f ≤ P := by rw [← hcm P]; exact Ideal.comap_mono hqP
    exact Ideal.map_le_iff_le_comap.2 (hmin ⟨Ideal.comap_isPrime f q, Ideal.comap_mono hcq⟩ h1)

end Gen

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

theorem restriction_comp_solutionInclusion : (restrW O k).comp (solutionInclusion (D := D) O k) = AlgHom.id O (𝒰 O D.K (k + k + 1)) := by
  apply Ser.hom_ext
  intro s
  simp only [AlgHom.comp_apply, AlgHom.id_apply, solutionInclusion, restrW]
  have hm : ∀ i : WCo D k, (Sum.elim (Ser.X O) fun _ => 0 : WCo D k → 𝒰 O D.K (k + k + 1)) i ∈ maximalIdeal _ := by
    rintro (t | t)
    · exact Ser.X_mem _
    · exact zero_mem _
  rw [Ser.ev_X (fun _ => Ser.X_mem _) s]
  exact Ser.ev_X hm (.inl s)

theorem comap_centre (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev) (b₀ : ℕ) :
    (centre O k 𝔶 S b₀).comap (solutionInclusion O k) = (tied D b₀).locus 𝔶 S := by
  ext x
  rw [Ideal.mem_comap, centre, Ideal.mem_comap,
    show restrW O k (solutionInclusion O k x) = x from AlgHom.congr_fun (restriction_comp_solutionInclusion O D k) x]

theorem comap_sat_le_tied {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} {b₀ : ℕ}
    (hT : ((tied D b₀).locus 𝔶 S).IsPrime) {I : Ideal (Ser O (WCo D k))}
    (hP : ((sat I (centre O k 𝔶 S b₀)).comap (solutionInclusion O k)).IsPrime) :
    (sat I (centre O k 𝔶 S b₀)).comap (solutionInclusion O k) ≤ (tied D b₀).locus 𝔶 S := by
  have hc : (centre O k 𝔶 S b₀).IsPrime := Ideal.comap_isPrime _ _
  have hle : sat I (centre O k 𝔶 S b₀) ≤ centre O k 𝔶 S b₀ :=
    sat_le_self_of_ne_top hc fun h => hP.ne_top (by rw [h, Ideal.comap_top])
  exact (Ideal.comap_mono hle).trans (comap_centre O D k 𝔶 S b₀).le

theorem split_std (b₀ : ℕ) : (split D b₀ k).Std (k + k + 1) b₀ :=
  ⟨fun _ _ _ => rfl, fun v hv => by simp [split, RankInduction₂.blk] at hv⟩

theorem tied_std {b₀ : ℕ} (h : b₀ + 2 * D.b ≤ k ∨ k < b₀) : (tied D b₀).Std (k + k + 1) b₀ := by
  refine ⟨fun _ _ _ => rfl, fun v hv => ⟨hv, ⟨k, by ring⟩, fun m => m, ?_⟩⟩
  have hn : (k + k + 1) / 2 = k := by omega
  rw [hn]; exact h

theorem split_ideal_le {R : Type} [CommRing R] [Algebra O R] (b₀ : ℕ) (P : Loc D.K (k + k + 1) R) :
    (split D b₀ k).ideal O P ≤ (tied D b₀).ideal O P := by
  refine Ideal.span_mono fun r (hr : Cond.Eqn O _ P r) => ?_
  show Cond.Eqn O _ P r
  cases hr with
  | w => exact .w
  | tri v g i l a => exact .tri v g i l a
  | chr v g i => exact .chr v g i
  | tors v g j a => exact .tors v g j a
  | wt v g i h a c => exact .wt v g i h a c
  | zero j a => exact .zero j a
  | cut v g i l a =>
    obtain ⟨j, ⟨hv, hj⟩, e⟩ := a
    refine .half v g i l hv ⟨j, ?_, e⟩
    show j = (k + k + 1) / 2
    omega
  | half v g i l a _ => simp [split, RankInduction₂.blk] at a
  | tie v g i l a => simp [split, RankInduction₂.blk] at a
  | modp a m _ => exact m.elim

theorem split_diag_ideal_le {R : Type} [CommRing R] [Algebra O R] (b₀ : ℕ) (P : Loc D.K (k + k + 1) R) :
    (split D b₀ k).diag.ideal O P ≤ (tied D b₀).diag.ideal O P := by
  refine Ideal.span_mono fun r (hr : Cond.Eqn O _ P r) => ?_
  show Cond.Eqn O _ P r
  cases hr with
  | w => exact .w
  | tri v g i l a => exact .tri v g i l a
  | chr v g i => exact .chr v g i
  | tors v g j a => exact .tors v g j a
  | wt v g i h a c => exact .wt v g i h a c
  | zero j a => exact .zero j a
  | cut v g i l a => exact .cut v g i l a
  | half v g i l a _ => simp [Cond.diag, split, RankInduction₂.blk] at a
  | tie v g i l a => simp [Cond.diag, split, RankInduction₂.blk] at a
  | modp a m _ => exact m.elim

theorem wDomSplit_holds (hM : WDomMinHead O D k) : WDomSplitHead O D k := by
  intro 𝔶 S U b hb
  have key : ∀ b₀ : ℕ, (b₀ = b ∨ b₀ = k + 1 + b) →
      (sat (wAll O k S b₀ ⊔ Ideal.span {βW O k}) (centre O k 𝔶 S b₀)).comap (solutionInclusion O k) ≤ (split D b₀ k).locus 𝔶 S := by
    intro b₀ hb₀
    have hm := (hM 𝔶 S U b hb).1 b₀ hb₀
    have htA : (tied D b₀).At 𝔶 := U.at_of_std (tied_std D k (by omega))
    have hsA : (split D b₀ k).At 𝔶 := U.at_of_std (split_std D k b₀)
    have Nd := U.nice_diag htA
    have hT := (U.nice htA).prime
    have Ns : Nice ((split D b₀ k).all O (k + k + 1) S) (sat ((tied D b₀).diag.all O (k + k + 1) S) 𝔶) 𝔶 :=
      { Nd with ge := (sup_le_sup_left (split_ideal_le O D k b₀ _) _).trans Nd.ge }
    have hP𝔡 := (comap_sat_le_tied O D k hT hm.1.1).trans (sat_le Nd.prime Nd.ge le_rfl)
    rw [eq_sat_of_mem_minimalPrimes hm (U.regAt_all hsA Ns) hP𝔡]
    refine (U.sat_eq hsA ⟨Nd.prime, ?_, Nd.le, Nd.avoids⟩).le
    exact (U.locus_le_diag hsA).trans (sat_mono (sup_le_sup_left (split_diag_ideal_le O D k b₀ _) _) le_rfl)
  exact ⟨key b (.inl rfl), key (k + 1 + b) (.inr rfl)⟩

theorem wDomFlag_holds (hM : WDomMinHead O D k)
    (hRF : ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k → ∀ e : ℕ,
      RegAt ((blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e)) ((tied D b).locus 𝔶 S))
    (hCT : ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k → ∀ e : ℕ,
      ((tied D b).locus 𝔶 S).comap (turn O D _ e) = (tied D b).locus 𝔶 S)
    (hTB : ∀ e : ℕ, Function.Bijective (turn O D (k + k + 1) e)) : WDomFlagHead O D k := by
  intro 𝔶 S U b hb e
  obtain ⟨h1, h2⟩ := (hM 𝔶 S U b hb).2 e
  have hn : (k + k + 1) / 2 = k := by omega
  have htA : (tied D b).At 𝔶 := U.at_of_std (tied_std D k (.inl hb))
  have hT := (U.nice htA).prime
  have hTe : (tied D (k + 1 + b)).locus 𝔶 S = (tied D b).locus 𝔶 S := by
    have := (tied_eq (O := O) (S := S) (𝔶 := 𝔶) (b := b) (j := 0) (⟨k, by ring⟩ : Odd (k + k + 1)) (by omega)).1
    rwa [hn] at this
  have R := hRF 𝔶 S U b hb e
  refine ⟨?_, ?_⟩
  · show _ ≤ sat ((blk D b).locus 𝔶 S ⊔ ((blk D ((k + k + 1) / 2 + 1 + b)).locus 𝔶 S).map (turn O D _ e)) _
    rw [hn]
    exact (eq_sat_of_mem_minimalPrimes h1 R (comap_sat_le_tied O D k hT h1.1.1)).le
  · set ψ := turn O D (k + k + 1) e
    set P := (sat (wAll O k S (k + 1 + b) ⊔ Ideal.span {aE O k (-1) e}) (centre O k 𝔶 S (k + 1 + b))).comap (solutionInclusion O k)
    have hPT : P ≤ (tied D b).locus 𝔶 S := by
      have := comap_sat_le_tied O D k (b₀ := k + 1 + b) (hTe ▸ hT) h2.1.1
      rwa [hTe] at this
    have hc : ((blk D b).locus 𝔶 S).comap ψ ⊔ (blk D (k + 1 + b)).locus 𝔶 S =
        ((blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map ψ).comap ψ := by
      rw [comap_sup_of_bijective ψ (hTB e), Ideal.comap_map_of_bijective ψ (hTB e)]
    rw [hc] at h2 ⊢
    have hQ := map_mem_minimalPrimes ψ (hTB e) h2
    have hQT : P.map ψ ≤ (tied D b).locus 𝔶 S := Ideal.map_le_iff_le_comap.2 (by rw [hCT 𝔶 S U b hb e]; exact hPT)
    have hQ' := eq_sat_of_mem_minimalPrimes hQ R hQT
    rw [← hCT 𝔶 S U b hb e, sat_comap_of_bijective ψ (hTB e) hT, ← hQ']
    exact Ideal.le_comap_map

theorem domMin_of_smooth {I c : Ideal (Ser O (WCo D k))} {𝔠 : Ideal (𝒰 O D.K (k + k + 1))}
    (h : DomSmooth O D k I c 𝔠) : DomMin O D k I c 𝔠 := by
  have hP := h.prime
  have e := h.comap_sat
  rw [sat_self hP] at e
  refine ⟨⟨Ideal.comap_isPrime _ _, h.le⟩, fun q ⟨hq, hcq⟩ hqP => ?_⟩
  rw [e]
  exact sat_le hq hcq hqP

theorem wDomMin_of_smooth (h : WDomSmoothHead O D k) : WDomMinHead O D k := fun 𝔶 S U b hb =>
  ⟨fun b₀ h₀ => domMin_of_smooth O D k ((h 𝔶 S U b hb).1 b₀ h₀),
    fun e => ⟨domMin_of_smooth O D k ((h 𝔶 S U b hb).2 e).1, domMin_of_smooth O D k ((h 𝔶 S U b hb).2 e).2⟩⟩

end ArtinAllFieldsProofs.TwoFlagLocus.D
