import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ExchangeRegularity.Local
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalTurnCompatibility
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
open ArtinAllFieldsProofs.ExchangeFrameAlgebra

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ}

theorem map_sat_le' {R R' F : Type} [CommRing R] [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] (φ : F) {I 𝔭 : Ideal R}
    {𝔮 : Ideal R'} (hφ : ∀ u, φ u ∈ 𝔮 → u ∈ 𝔭) : (sat I 𝔭).map φ ≤ sat (I.map φ) 𝔮 := by
  rw [Ideal.map_le_iff_le_comap, sat, Ideal.span_le]
  rintro r ⟨u, hu, hr⟩
  exact Ideal.subset_span ⟨φ u, fun h => hu (hφ u h), by rw [← map_mul]; exact Ideal.mem_map_of_mem φ hr⟩

theorem std_blk {n : ℕ} (b : ℕ) : (RankInduction₂.blk D b).Std n b := ⟨fun _ _ _ => rfl, fun _ hv => absurd hv (Set.notMem_empty _)⟩
theorem std_tied (h : b + 2 * D.b ≤ k) : (tied D b).Std (k + k + 1) b :=
  ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by ring⟩, id, Or.inl (by omega)⟩⟩
theorem std_tied' : (tied D (k + 1 + b)).Std (k + k + 1) (k + 1 + b) :=
  ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by ring⟩, id, Or.inr (by omega)⟩⟩

theorem blk_ideal_le_tied {n : ℕ} {R : Type} [CommRing R] [Algebra O R] (b : ℕ) (P : Loc D.K n R) :
    (RankInduction₂.blk D b).ideal O P ≤ (tied D b).ideal O P := by
  apply Ideal.span_mono
  intro r hr
  cases hr with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h hw hI => exact .wt v g i h hw hI
  | zero j hj => exact .zero j hj
  | cut v g i k h => exact .cut v g i k h
  | half v g i k hv _ => exact absurd hv (Set.notMem_empty _)
  | tie v g i k hv => exact absurd hv (Set.notMem_empty _)
  | modp a h hu => exact .modp a h hu

theorem xCond_blk (h : b + 2 * D.b ≤ k) : xCond (RankInduction₂.blk D b) 0 k (DistinguishedWildPrimes D) = RankInduction₂.blk D (k + 1 + b) := by
  have hN : D.N = 2 * D.b + 1 := rfl
  have hw : ∀ v i, (if v ∈ DistinguishedWildPrimes D then (RankInduction₂.blk D b).wt v (exchangeIntervals 0 k i) else (RankInduction₂.blk D b).wt v i) = (RankInduction₂.blk D (k + 1 + b)).wt v i := by
    intro v i
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · simp only [hv, if_true, RankInduction₂.blk, true_and, exchangeIntervals, zero_le, zero_add, hN]
      split_ifs <;> first | rfl | omega | (congr 1; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)
    · simp [hv, RankInduction₂.blk]
  show Cond.mk _ _ _ _ _ = Cond.mk _ _ _ _ _
  congr 1
  funext v i
  exact hw v i

theorem regAt_twoFlags_of {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) (e : ℕ)
    (hs : (sols O (k + k + 1) S).comap (turn O D _ e) = sols O _ S)
    (ht : ((tied D b).locus 𝔶 S).comap (turn O D _ e) = (tied D b).locus 𝔶 S)
    (HX : SmoothXHead (O := O) (F := D.K) (n := k + k + 1)) :
    RegAt ((RankInduction₂.blk D b).locus 𝔶 S ⊔ ((RankInduction₂.blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e)) ((tied D b).locus 𝔶 S) := by
  set 𝔭 := (tied D b).locus 𝔶 S with h𝔭
  set ζ : O := (p : O) ^ (e + 1) with hζ
  set T := localExchangeSubstitution O (k + k + 1) 0 k (DistinguishedWildPrimes D) ζ with hT
  set tL := toLoc O D.K (k + k + 1)
  set tn := turn O D (k + k + 1) e
  have hTc : tL.comp T = tn.comp tL := toLoc_comp_localExchange e
  have hk : (k + k + 1) / 2 = k := by omega
  have odd : Odd (k + k + 1) := ⟨k, by ring⟩
  have At := U.at_of_std (std_tied h)
  have Nt := U.nice At
  have hq : 𝔭.IsPrime := Nt.prime
  have le1 : (RankInduction₂.blk D b).locus 𝔶 S ≤ 𝔭 :=
    locus_mono (blk_ideal_le_tied b _) le_rfl U U (std_blk b).valid At
  have le2 : (RankInduction₂.blk D (k + 1 + b)).locus 𝔶 S ≤ 𝔭 := by
    have := (tied_eq (𝔶 := 𝔶) (S := S) (b := b) (j := 0) odd (by omega)).1
    rw [hk] at this
    rw [h𝔭, ← this]
    exact locus_mono (blk_ideal_le_tied _ _) le_rfl U U (std_blk _).valid (U.at_of_std std_tied')
  have sat1 := U.sat_eq (U.at_of_std (std_blk (n := k + k + 1) b)) ⟨hq, le1, Nt.le, Nt.avoids⟩
  have sat2 := U.sat_eq (U.at_of_std (std_blk (n := k + k + 1) (k + 1 + b))) ⟨hq, le2, Nt.le, Nt.avoids⟩
  set c1 := (RankInduction₂.blk D b).ideal O (uL O D.K (k + k + 1))
  set c2 := (xCond (RankInduction₂.blk D b) 0 k (DistinguishedWildPrimes D)).loc O (k + k + 1) with hc2
  have mm {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] [Algebra O R₁] [Algebra O R₂] [Algebra O R₃]
      (f : R₁ →ₐ[O] R₂) (g : R₂ →ₐ[O] R₃) (I : Ideal R₁) : (I.map f).map g = I.map (g.comp f) := by
    rw [← Ideal.map_coe f, ← Ideal.map_coe g, ← Ideal.map_coe (g.comp f), Ideal.map_map]; rfl
  have e1 : c1.map tL = (RankInduction₂.blk D b).ideal O (uS O D.K _).toLoc := FlaggedLoci.map_ideal
  have e2 : (c2.map T).map tL = ((locs O D.K _).map tL ⊔ (RankInduction₂.blk D (k + 1 + b)).ideal O (uS O D.K _).toLoc).map tn := by
    rw [mm, hTc, ← mm, hc2, xCond_blk h, Cond.loc, Ideal.map_sup, FlaggedLoci.map_ideal]
  have turnsols : (sols O _ S).map tn ≤ sols O _ S := Ideal.map_le_iff_le_comap.2 hs.ge
  have locsols : (locs O D.K _).map tL ≤ sols O _ S := Ideal.map_le_iff_le_comap.2 localIdeal_le_comap_solutionIdeal
  set I := (RankInduction₂.blk D b).locus 𝔶 S ⊔ ((RankInduction₂.blk D (k + 1 + b)).locus 𝔶 S).map tn
  set K := sols O _ S ⊔ (c1 ⊔ c2.map T).map tL
  have all1 : (RankInduction₂.blk D b).all O _ S ≤ (RankInduction₂.blk D b).locus 𝔶 S := (le_sat hq).trans sat1.le
  have all2 : (RankInduction₂.blk D (k + 1 + b)).all O _ S ≤ (RankInduction₂.blk D (k + 1 + b)).locus 𝔶 S := (le_sat hq).trans sat2.le
  have Ip : I ≤ 𝔭 := sup_le le1 (Ideal.map_le_iff_le_comap.2 (by rw [ht]; exact le2))
  have KI : K ≤ I := by
    refine sup_le ((le_sup_left.trans all1).trans le_sup_left) ?_
    rw [Ideal.map_sup]
    refine sup_le ?_ ?_
    · rw [e1]; exact (le_sup_right.trans all1).trans le_sup_left
    · rw [e2]
      exact (Ideal.map_mono ((sup_le_sup_right locsols _).trans all2)).trans le_sup_right
  have IK : I ≤ sat K 𝔭 := by
    refine sup_le ?_ ?_
    · rw [← sat1]
      refine sat_mono (sup_le le_sup_left ?_) le_rfl
      rw [← e1]; exact (Ideal.map_mono le_sup_left).trans le_sup_right
    · rw [← sat2]
      refine (map_sat_le' tn fun u hu => by rw [← ht]; exact hu).trans (sat_mono ?_ le_rfl)
      rw [Cond.all, Ideal.map_sup]
      refine sup_le (turnsols.trans le_sup_left) ?_
      refine (Ideal.map_mono (le_sup_right (a := (locs O D.K _).map tL))).trans ?_
      rw [← e2]; exact (Ideal.map_mono le_sup_right).trans le_sup_right
  have hc' : c1 ⊔ c2.map T ≤ 𝔭.comap tL := Ideal.map_le_iff_le_comap.1 ((le_sup_right.trans KI).trans Ip)
  have S2 := (U.smooth.mono hq ((le_sup_left : sols O _ S ≤ (tied D b).all O _ S).trans Nt.ge) Nt.le).sup hc'
  have hx : twoFlagLocalIdeal O (k + k + 1) (RankInduction₂.blk D b) 0 k (DistinguishedWildPrimes D) ζ = locs O D.K _ ⊔ (c1 ⊔ c2.map T) := by
    rw [twoFlagLocalIdeal, Cond.loc, sup_assoc]
  have hloc : twoFlagLocalIdeal O (k + k + 1) (RankInduction₂.blk D b) 0 k (DistinguishedWildPrimes D) ζ ≤ 𝔭.comap tL := by
    rw [hx]; exact sup_le (localIdeal_le_comap_solutionIdeal.trans (Ideal.comap_mono ((le_sup_left : sols O _ S ≤ (tied D b).all O _ S).trans Nt.ge))) hc'
  have hunit : xUnit O (k + k + 1) 0 k ζ ∉ 𝔭.comap tL := by
    rw [Ideal.mem_comap, xUnit, map_mul, map_prod]
    refine fun m => (hq.mem_or_mem m).elim (fun m => ?_) (fun m => ?_)
    · rw [AlgHom.commutes, hζ, map_pow, map_natCast] at m
      exact absurd ((U.p_mem At).1 (hq.mem_of_pow_mem _ m)) id
    · obtain ⟨j, -, m⟩ := (hq.prod_mem_iff).1 m
      rw [FlaggedLoci.toLoc_t] at m
      exact absurd ((U.t_mem At j).1 m) (Set.notMem_empty _)
  have HX' := HX (RankInduction₂.blk D b) (std_blk b).valid D.f1 0 k (by omega) (DistinguishedWildPrimes D) (fun _ _ => Set.notMem_empty _)
    (fun _ _ _ hj => absurd hj (Set.notMem_empty _)) ζ (𝔭.comap tL) (hq.comap _) hloc (FlaggedLoci.avoids_comap.2 Nt.avoids) hunit
  rw [hx] at HX'
  have S3 := S2.comp HX'
  rw [Algebra.comp_ofId] at S3
  exact (S3.regAt FlaggedLoci.reg_coef).congr (KI.trans (le_sat hq)) IK

end ArtinAllFieldsProofs.LocalTurnCompatibility
