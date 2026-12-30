import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalRibbon.BlockMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonLocalGluing
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev}
  {a b m : ℕ} {𝔜 : Chain O A} {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)}

theorem isPrime_ordinaryBlockIdeal : (ordinaryBlockComponent O D).IsPrime := (uniserial_ordinaryBlockComponent (O := O) (D := D)).prime

theorem data_w : data O D.K n (uT O D.K n).w = (uS O D.K n).w := by
  have := congrArg (fun P : Dat D.K n (𝒰 O D.K n) => P.w) (map_data (O := O) (F := D.K) (n := n))
  simpa [Sol.dat] using this

structure Facts (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) (V : ℕ → Ideal (𝔹 O D)) (m a n b : ℕ)
    (S : D.K.Lev) : Prop where
  U : IsUnobstructed₃ (𝔜.pt a n) S
  prime : ((RankInduction₂.blk D b).locus (𝔜.pt a n) S).IsPrime
  comap : ((RankInduction₂.blk D b).locus (𝔜.pt a n) S).comap (blockMap O D n b) = ordinaryBlockComponent O D
  rat : ∀ v g, IsRat ((RankInduction₂.blk D b).locus (𝔜.pt a n) S) (ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g)

theorem facts (H : LadderSegmentFamilies 𝔜 I) (hV : IsLocal V (ordinaryBlockComponent O D)) (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
    (hs : IsSeg D a n b) : ∀ᶠ S in high A, Facts 𝔜 I V m a n b S := by
  filter_upwards [H.family hs, hm hs, high_le ((𝔜.base a n).eventually_isUnobstructed)] with S hF hI hU
  have hA := hU.at_of_std (std_blk n b)
  refine ⟨hU, (hU.nice hA).prime, comap_blockMap_locus_eq_ordinary hU hs.le (std_blk n b) (by simp [RankInduction₂.blk]) (fun v => rfl), fun v g => ?_⟩
  have g' := hV.ribbon hU hs.le
  rw [← data_w] at g'
  have hr : data O D.K n ((uT O D.K n).f S v g) ∈ (RankInduction₂.blk D b).locus (𝔜.pt a n) S := by
    have h0 := data_f (O := O) (S := S) hs.le v g
    have h1 : blockMap O D n b ((uB O D).f v g) ∈ (RankInduction₂.blk D b).locus (𝔜.pt a n) S := blockMap_f_mem hU hs.le v g
    have h2 : blockTriangularIdeal O D n b S ≤ (RankInduction₂.blk D b).locus (𝔜.pt a n) S := (blockTriangularIdeal_le_all (RankInduction₂.blk D b)).trans (hU.nice hA).ge
    have := Ideal.add_mem _ (h2 h0) h1
    simpa using this
  exact IsRibbon.isRat_err (f := (data O D.K n).toRingHom) hF.toIsRibbon g' rfl hI hr

section
variable {v : DistinguishedWildPrimes D} {g : Gal.Dec v.1.1} {x y x' y' : 𝔹 O D}

theorem Facts.sub_mem (F : Facts 𝔜 I V m a n b S)
    (h : ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g (blockMap O D n b x) (blockMap O D n b y))
    (h' : ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g (blockMap O D n b x') (blockMap O D n b y')) : x * y' - x' * y ∈ ordinaryBlockComponent O D :=
  rep_sub_mem (f := (blockMap O D n b).toRingHom) F.prime (F.rat v g) F.comap h h'

theorem Facts.of_sub_mem (F : Facts 𝔜 I V m a n b S)
    (h' : ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g (blockMap O D n b x') (blockMap O D n b y')) (hy' : y' ∉ ordinaryBlockComponent O D)
    (e : x * y' - x' * y ∈ ordinaryBlockComponent O D) : ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g (blockMap O D n b x) (blockMap O D n b y) :=
  rep_of_sub_mem (f := (blockMap O D n b).toRingHom) F.prime (F.rat v g) F.comap h' hy' e
end

def Vert (A : D.Cls) (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) (V : ℕ → Ideal (𝔹 O D)) (m : ℕ) : Prop := Always A fun a n b S => ∀ Y, Y = (RankInduction₂.blk D b).locus (𝔜.pt a n) S →
    ∀ d ∈ Tan (mkₐ O Y) Y, (∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d (((uS O _ _).c v g).y i l) = 0) →
    ∀ v g α β, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g α β → mkₐ O Y β * d α = mkₐ O Y α * d β

section
variable (H : LadderSegmentFamilies 𝔜 I) (hV : IsLocal V (ordinaryBlockComponent O D)) (m0 : 0 < m)
  (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) (hvert : Vert A 𝔜 I V m)
include H hV m0 hm hvert

theorem leg_exists (hs : IsSeg D a (2 * D.b) 0) : ∀ᶠ S in high A, Facts 𝔜 I V m a (2 * D.b) 0 S ∧
    ∀ v g, ∃ x, ∃ y ∉ ordinaryBlockComponent O D, ErrorRationalFunction (I a (2 * D.b) 0 S) V (𝔜.pt a (2 * D.b)) 0 S m v g
      (blockMap O D (2 * D.b) 0 x) (blockMap O D (2 * D.b) 0 y) := by
  filter_upwards [facts H hV hm hs, hvert hs] with S F hv
  refine ⟨F, fun v g => ?_⟩
  obtain ⟨α₀, β₀, hβ₀, h₀⟩ := isRat_exists (F.rat v g)
  obtain ⟨r', s', hs', e⟩ := F.U.exists_of_vertical rfl hβ₀ (fun d hd hvd => hv _ rfl d hd hvd v g α₀ β₀ h₀)
  exact ⟨r', s', hs', isRat_of F.prime (F.rat v g) h₀ hβ₀ e⟩

variable {α β : ∀ v : DistinguishedWildPrimes D, Gal.Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
include hβ

theorem swap_step (hs : IsSeg D a (2 * D.b) 0)
    (ih : ∀ᶠ S in high A, ∀ v g, ErrorRationalFunction (I a (2 * D.b) 0 S) V (𝔜.pt a (2 * D.b)) 0 S m v g
      (blockMap O D (2 * D.b) 0 (α v g)) (blockMap O D (2 * D.b) 0 (β v g))) :
    ∀ᶠ S in high A, ∀ v g, ErrorRationalFunction (I (a + (2 * D.b + 1)) (2 * D.b) 0 S) V (𝔜.pt (a + (2 * D.b + 1)) (2 * D.b)) 0 S m v g
      (blockMap O D (2 * D.b) 0 (α v g)) (blockMap O D (2 * D.b) 0 (β v g)) := by
  have hs' : IsSeg D (a + (2 * D.b + 1)) (2 * D.b) 0 :=
    ⟨Nat.dvd_add hs.start dvd_rfl, hs.len, hs.block, hs.le⟩
  filter_upwards [ih, leg_exists H hV m0 hm hvert hs', H.swap_err hV m0 hm hs,
    high_le ((𝔜.base a (2 * D.b + 2 * D.b + 1)).eventually_isUnobstructed)] with S h1 hF hsw U2
  obtain ⟨F', reps'⟩ := hF
  intro v g
  obtain ⟨x', y', hy', hxy'⟩ := reps' v g
  have e := hsw v g _ _ _ _ (h1 v g) hxy'
  have s0 : ∀ z, subMap O D.K (2 * D.b + 2 * D.b + 1) 0 (2 * D.b) (blockMap O D (2 * D.b) 0 z) =
      blockMap O D (2 * D.b + 2 * D.b + 1) 0 z := fun z => subMap_blockMap (by omega) (by omega) z
  have s1 : ∀ z, subMap O D.K (2 * D.b + 2 * D.b + 1) (2 * D.b + 1) (2 * D.b) (blockMap O D (2 * D.b) 0 z) =
      blockMap O D (2 * D.b + 2 * D.b + 1) (2 * D.b + 1) z := fun z => subMap_blockMap (by omega) (by omega) z
  rw [s0, s0, s1, s1] at e
  have t1 := blockMap_sub_mem_tied_locus (b := 0) U2 (by omega) (y' : 𝔹 O D)
  have t2 := blockMap_sub_mem_tied_locus (b := 0) U2 (by omega) (x' : 𝔹 O D)
  have key : blockMap O D (2 * D.b + 2 * D.b + 1) 0 (α v g * y' - x' * β v g) ∈
      (tied₀ D 0 (2 * D.b)).locus (𝔜.pt a (2 * D.b + 2 * D.b + 1)) S := by
    have eq : blockMap O D (2 * D.b + 2 * D.b + 1) 0 (α v g * y' - x' * β v g) =
        (blockMap O D _ 0 (α v g) * blockMap O D _ (2 * D.b + 1) y' - blockMap O D _ (2 * D.b + 1) x' * blockMap O D _ 0 (β v g))
        + blockMap O D _ 0 (α v g) * (blockMap O D _ 0 y' - blockMap O D _ (2 * D.b + 1 + 0) y')
        - (blockMap O D _ 0 x' - blockMap O D _ (2 * D.b + 1 + 0) x') * blockMap O D _ 0 (β v g) := by
      simp only [map_sub, map_mul, add_zero]; ring
    rw [eq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ e (Ideal.mul_mem_left _ _ t1)) (Ideal.mul_mem_right _ _ t2)
  have hc := comap_blockMap_locus_eq_ordinary (O := O) U2 (by omega) (std_tied₀ (D := D) (b := 0) (k := 2 * D.b) (by omega))
    (by simp [tied₀, RankInduction₂.blk]) (fun v => rfl)
  rw [← Ideal.mem_comap, hc] at key
  exact F'.of_sub_mem hxy' hy' key

theorem glue_step (C : Cut n) (h : IsSeg D a n (C.c + b)) (h' : IsSeg D (a + C.c) C.k b)
    (ih : ∀ᶠ S in high A, ∀ v g, ErrorRationalFunction (I (a + C.c) C.k b S) V (𝔜.pt (a + C.c) C.k) b S m v g
      (blockMap O D C.k b (α v g)) (blockMap O D C.k b (β v g))) :
    ∀ᶠ S in high A, ∀ v g, ErrorRationalFunction (I a n (C.c + b) S) V (𝔜.pt a n) (C.c + b) S m v g
      (blockMap O D n (C.c + b) (α v g)) (blockMap O D n (C.c + b) (β v g)) := by
  have hsum := C.sum
  have hck : C.c + C.k ≤ n := by
    cases hf : C.first <;> simp [Cut.c, hf] <;> omega
  have hedge : C.edge < n := by
    cases hf : C.first <;> simp [Cut.edge, hf] <;> omega
  filter_upwards [ih, H.glue_err hV m0 hm C h h', facts H hV hm h, hvert h] with S h1 hg F hv
  intro v g
  obtain ⟨α₁, β₁, hβ₁, hE, hrel⟩ := hg v g
  have r1 := hrel _ _ (h1 v g)
  simp only [Cut.constituentSubMap, subMap_blockMap hck h'.le] at r1
  have U := F.U
  have hA : (RankInduction₂.blk D (C.c + b)).At (𝔜.pt a n) := U.at_of_std (std_blk n (C.c + b))
  have hAZ : (edgeDivisor D (C.c + b) C.edge).At (𝔜.pt a n) := U.at_of_std (std_edgeDivisor n (C.c + b) C.edge)
  have NZ := U.nice hAZ
  haveI hZp : ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S).IsPrime := NZ.prime
  haveI hYp : ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S).IsPrime := F.prime
  have hYZ : ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) ≤ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) := locus_mono (ideal_blk_le_edgeDivisor _ _) le_rfl U U (std_blk n (C.c + b)).valid hAZ
  have NY : Nice ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) (𝔜.pt a n) := ⟨hZp, hYZ, NZ.le, NZ.avoids⟩
  have NZZ : Nice ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) (𝔜.pt a n) := ⟨hZp, le_rfl, NZ.le, NZ.avoids⟩
  obtain ⟨u, hu, d, hd, hdt, hdy⟩ := U.exists_derivation_fixing_entries hA NY (j := ⟨C.edge, hedge⟩) (by simp [RankInduction₂.blk])
  haveI : IsCNL (𝒰 O D.K n ⧸ ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S)) := U.isCompleteNoetherianLocal_locus hA
  set t := (uS O D.K n).t ⟨C.edge, hedge⟩ with htdef
  have ht : t ∈ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) := (U.t_mem hAZ _).2 (by simp [edgeDivisor])
  have htY : t ∉ ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) := fun m => by
    have := (U.t_mem hA _).1 m
    simp [RankInduction₂.blk] at this
  have hsat : ∀ z ∈ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S), ∃ s ∉ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S), ∃ r, s * z - t * r ∈ ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) := by
    intro z hz
    rw [← U.sat_eq hAZ NZZ, mem_sat hZp] at hz
    obtain ⟨s, hs, hsz⟩ := hz
    have l1 : Cond.all O n (edgeDivisor D (C.c + b) C.edge) S ≤ ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) ⊔ Ideal.span {t} := by
      have hall : Cond.all O n (RankInduction₂.blk D (C.c + b)) S ≤ ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) := (U.nice hA).ge
      refine sup_le ((le_sup_left.trans hall).trans le_sup_left) ?_
      exact (ideal_edgeDivisor_le _ hedge).trans (sup_le_sup_right (le_sup_right.trans hall) _)
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 (l1 hsz)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    refine ⟨s, hs, r, ?_⟩
    have : s * z - t * r = y := by rw [← hyw]; ring
    rw [this]; exact hy
  have hpZ : (p : 𝒰 O D.K n) ∉ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) := fun m => by
    have := (U.p_mem hAZ).1 m
    simp [edgeDivisor, RankInduction₂.blk] at this
  have hn : ∀ e : ℕ, ((e + 1 : ℕ) : 𝒰 O D.K n) ∉ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) := natCast_succ_notMem_prime (O := O) hpZ
  have hkill : ∀ z, d (blockMap O D n (C.c + b) z) = 0 :=
    deriv_blockMap U h.le hd (fun v _ g i l => hdy v g i l)
  have hvt := hv _ rfl d hd (fun v _ g i l => hdy v g i l) v g α₁ β₁ hE
  have hW : blockMap O D n (C.c + b) (β v g) ∉ ((edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S) := by
    have hc := comap_blockMap_locus_eq_ordinary (O := O) U h.le (std_edgeDivisor n (C.c + b) C.edge) (by simp [edgeDivisor, RankInduction₂.blk]) (fun v => rfl)
    intro m
    rw [← Ideal.mem_comap, hc] at m
    exact hβ v g m
  set W := blockMap O D n (C.c + b) (β v g)
  set X := blockMap O D n (C.c + b) (α v g)
  have hlb : ∀ x y, d (x * y) = Ideal.Quotient.mk ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) x * d y + Ideal.Quotient.mk ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) y * d x := fun x y => by
    simpa [Ideal.Quotient.mkₐ_eq_mk] using hd.1 x y
  have hW0 : d W = 0 := hkill _
  have hX0 : d X = 0 := hkill _
  have hP : α₁ * W - X * β₁ ∈ ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) := by
    refine mem_of_deriv hYZ ht htY hsat hn d.toAddMonoidHom hlb hd.2 ?_ hu r1
      (fun m => (hZp.mem_or_mem m).elim hβ₁ hW) ?_
    · simpa [Ideal.Quotient.mkₐ_eq_mk] using hdt
    · simp only [LinearMap.toAddMonoidHom_coe, map_sub, hlb, hW0, hX0, mul_zero, zero_add, add_zero, map_mul]
      simp only [Ideal.Quotient.mkₐ_eq_mk] at hvt
      linear_combination (Ideal.Quotient.mk ((RankInduction₂.blk D (C.c + b)).locus (𝔜.pt a n) S) W) ^ 2 * hvt
  exact isRat_of F.prime (F.rat v g) hE (fun m => hβ₁ (hYZ m)) (by
    have : α₁ * W - β₁ * X = α₁ * W - X * β₁ := by ring
    rw [this]; exact hP)
end

theorem exists_local (H : LadderSegmentFamilies 𝔜 I) (hV : IsLocal V (ordinaryBlockComponent O D)) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) (hvert : Vert A 𝔜 I V m) :
    ∃ α β : ∀ v : DistinguishedWildPrimes D, Gal.Dec v.1.1 → 𝔹 O D, (∀ v g, β v g ∉ ordinaryBlockComponent O D) ∧ Always A fun a n b S =>
      ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g (blockMap O D n b (α v g)) (blockMap O D n b (β v g)) := by
  classical
  have hs0 : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩
  have E0 := ((leg_exists H hV m0 hm hvert hs0).and (H.level_err hV m0 hm hs0)).and (H.rel₁_le (m + 1) hs0)
  have E1 : ∀ᶠ S in high A, (Facts 𝔜 I V m 0 (2 * D.b) 0 S ∧ ∀ v g, ∃ x, ∃ y ∉ ordinaryBlockComponent O D,
      ErrorRationalFunction (I 0 (2 * D.b) 0 S) V (𝔜.pt 0 (2 * D.b)) 0 S m v g (blockMap O D (2 * D.b) 0 x) (blockMap O D (2 * D.b) 0 y)) ∧
      ∀ᶠ T in high A, ∀ v g α β, ErrorRationalFunction (I 0 (2 * D.b) 0 T) V (𝔜.pt 0 (2 * D.b)) 0 T m v g α β →
        ErrorRationalFunction (I 0 (2 * D.b) 0 S) V (𝔜.pt 0 (2 * D.b)) 0 S m v g α β := by
    filter_upwards [E0] with S hS
    exact ⟨hS.1.1, hS.1.2 hS.2⟩
  obtain ⟨S₀, ⟨F₀, reps₀⟩, L₀⟩ := E1.exists
  choose α β hβ hαβ using reps₀
  refine ⟨α, β, hβ, ?_⟩
  have base : ∀ᶠ S in high A, ∀ v g, ErrorRationalFunction (I 0 (2 * D.b) 0 S) V (𝔜.pt 0 (2 * D.b)) 0 S m v g
      (blockMap O D (2 * D.b) 0 (α v g)) (blockMap O D (2 * D.b) 0 (β v g)) := by
    filter_upwards [E1] with S hS
    obtain ⟨⟨F, -⟩, L⟩ := hS
    obtain ⟨T, ⟨⟨-, repsT⟩, -⟩, hT1, hT2⟩ := (E1.and (L.and L₀)).exists
    intro v g
    obtain ⟨x, y, hy, hxy⟩ := repsT v g
    have e1 := F₀.sub_mem (hαβ v g) (hT2 v g _ _ hxy)
    exact F.of_sub_mem (hT1 v g _ _ hxy) hy e1
  have legs : ∀ j : ℕ, ∀ᶠ S in high A, ∀ v g, ErrorRationalFunction (I (j * (2 * D.b + 1)) (2 * D.b) 0 S) V (𝔜.pt (j * (2 * D.b + 1)) (2 * D.b)) 0 S m v g
      (blockMap O D (2 * D.b) 0 (α v g)) (blockMap O D (2 * D.b) 0 (β v g)) := by
    intro j
    induction j with
    | zero => simpa only [zero_mul] using base
    | succ j ih =>
      rw [add_one_mul]
      exact swap_step H hV m0 hm hvert hβ ⟨dvd_mul_left _ _, dvd_rfl, dvd_zero _, by omega⟩ ih
  intro a n b hs
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases hn : n = 2 * D.b
    · subst hn
      have hb : b = 0 := by have := hs.le; omega
      subst hb
      obtain ⟨j, rfl⟩ := hs.start
      have := legs j
      rwa [Nat.mul_comm j] at this
    obtain ⟨q, hq⟩ := hs.len
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq
      · simp at hq; omega
      · omega
    have hn2 : (2 * D.b + 1) * 2 ≤ n + 1 := hq ▸ Nat.mul_le_mul_left _ hq2
    by_cases hlast : b + 2 * D.b + (2 * D.b + 1) ≤ n
    · let C : Cut n := ⟨n - (2 * D.b + 1), 2 * D.b, true, by omega⟩
      have hc : C.c = 0 := rfl
      have h1 : IsSeg D a n (C.c + b) := by rw [hc, zero_add]; exact hs
      have h2 : IsSeg D (a + C.c) C.k b := by
        refine ⟨by rw [hc, add_zero]; exact hs.start, ?_, hs.block, by show b + 2 * D.b ≤ n - (2 * D.b + 1); omega⟩
        show 2 * D.b + 1 ∣ n - (2 * D.b + 1) + 1
        have : n - (2 * D.b + 1) + 1 = (n + 1) - (2 * D.b + 1) := by omega
        rw [this]; exact Nat.dvd_sub ⟨q, hq⟩ dvd_rfl
      have IH := ih C.k (by show n - (2 * D.b + 1) < n; omega) h2
      have := glue_step H hV m0 hm hvert hβ C h1 h2 IH
      rwa [hc, zero_add] at this
    · have hbN : 2 * D.b + 1 ≤ b := by
        have hb0 : 0 < b := by have := hs.le; omega
        exact Nat.le_of_dvd hb0 hs.block
      let C : Cut n := ⟨n - (2 * D.b + 1), 2 * D.b, false, by omega⟩
      have hc : C.c = 2 * D.b + 1 := rfl
      have hcb : C.c + (b - (2 * D.b + 1)) = b := by rw [hc]; omega
      have h1 : IsSeg D a n (C.c + (b - (2 * D.b + 1))) := by rw [hcb]; exact hs
      have h2 : IsSeg D (a + C.c) C.k (b - (2 * D.b + 1)) := by
        refine ⟨by rw [hc]; exact Nat.dvd_add hs.start dvd_rfl, ?_, Nat.dvd_sub hs.block dvd_rfl,
          by show b - (2 * D.b + 1) + 2 * D.b ≤ n - (2 * D.b + 1); have := hs.le; omega⟩
        show 2 * D.b + 1 ∣ n - (2 * D.b + 1) + 1
        have : n - (2 * D.b + 1) + 1 = (n + 1) - (2 * D.b + 1) := by omega
        rw [this]; exact Nat.dvd_sub ⟨q, hq⟩ dvd_rfl
      have IH := ih C.k (by show n - (2 * D.b + 1) < n; omega) h2
      have := glue_step H hV m0 hm hvert hβ C h1 h2 IH
      rwa [hcb] at this

end ArtinAllFieldsProofs.RibbonLocalGluing
