import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalCondition
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalisedFiltration.NormalField
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalisedFiltration.RegularParameters
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalisedFiltration.ConstantRibbon
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalisedFiltration.Induction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.ErrorVanishing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.BlockFunctions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.Regularity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.GaugedNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {a b m : ℕ} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)}

def Gauge (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) (V : ℕ → Ideal (𝔹 O D)) : Prop :=
  ∀ (m : ℕ) (v : DistinguishedWildPrimes D) i k, Out (up v.1.1) i k → (uB O D).c v (γ v) i k ∈ V m

theorem step_gauge (H : LadderSegmentFamilies 𝔜 I) (r : Reached 𝔜 I 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) (hV : IsLocal V 𝔩) (hg : Gauge γ V) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) :
    ∃ V', IsLocal V' 𝔩 ∧ Gauge γ V' ∧ (∀ k ≤ m, V' k = V k) ∧ Always A fun a n b S => Into (I a n b S) V' (𝔜.pt a n) b S (m + 1) := by
  classical
  have U : Uniserial 𝔩 := r.toUniserial
  have hV0 : IsLocal V (ordinaryBlockComponent O D) := ⟨hV.toIsRibbon, hV.ge, hV.flatAt.mono U.ge⟩
  obtain ⟨α, β, hβ, hE⟩ := H.exists_local hV0 m0 hm
  have hblk : blks O D ≤ ordinaryBlockComponent O D := hV.one ▸ hV.ge 1
  have hbmax : blks O D ≤ maximalIdeal (𝔹 O D) := hblk.trans (U.ge.trans (le_maximalIdeal U.prime.ne_top))
  obtain ⟨a₀, ha₀, hout⟩ := r.out
  have reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩 :=
    ArtinAllFieldsProofs.RibbonErrorCalculus.defAt_of_flat H U hV hm hβ hE ha₀ hout
  obtain ⟨ν, c, hc, h0, hg0, hν⟩ := exists_field_gauge H U hV m0 hm hβ hE reg γ hγ
  have hgB : ∀ (v : DistinguishedWildPrimes D) i k, Out (up v.1.1) i k → (uB O D).c v (γ v) i k ∈ ordinaryBlockComponent O D := fun v i k ho => by
    rw [← hV.one]; exact hg 1 v i k ho
  have hG : ∀ k, gaugeIdeal O γ ≤ V k := fun k => sup_le (hV.ge k) (Ideal.span_le.2 (by
    rintro _ ⟨v, i, k', ho, rfl⟩
    exact hg k v i k' ho))
  have hK : gaugeIdeal O γ ≤ (LinearMap.ker ν).map (ordinaryBlockComponent O D).subtype := by
    refine sup_le (fun y hy => Submodule.mem_map.2 ⟨⟨y, hblk hy⟩, LinearMap.mem_ker.2 (h0 _ (Or.inl hy)), rfl⟩) (Ideal.span_le.2 ?_)
    rintro _ ⟨v, i, k, ho, rfl⟩
    exact Submodule.mem_map.2 ⟨⟨_, hgB v i k ho⟩, LinearMap.mem_ker.2 (hg0 _ v i k ho rfl), rfl⟩
  have h0' : ∀ x : ordinaryBlockComponent O D, x.1 ∈ gaugeIdeal O γ ∨ x.1 = (uB O D).w → ν x = 0 := by
    rintro x (hx | hx)
    · obtain ⟨y, hy, e⟩ := Submodule.mem_map.1 (hK hx)
      have : y = x := Subtype.ext e
      exact this ▸ LinearMap.mem_ker.1 hy
    · exact h0 x (Or.inr hx)
  obtain ⟨hJ, -⟩ := U.regAt
  obtain ⟨hJ', -⟩ := regAt_gauge U γ hγ
  obtain ⟨V', hR, hF, hl, hk, hErr⟩ := IsRibbon.adjust hJ hJ' hV.toIsRibbon hV.flatAt hG m0 ν h0' hc
  have hV' : IsLocal V' 𝔩 := ⟨hR, fun k => le_sup_left.trans (hl k), hF⟩
  refine ⟨V', hV', fun k v i k' ho => hl k (Ideal.mem_sup_right (Ideal.subset_span ⟨v, i, k', ho, rfl⟩)), hk, ?_⟩
  intro a n b hs
  filter_upwards [H.into_succ hV' m0 hs, hm hs, hE hs, (𝔜.base a n).eventually_isUnobstructed.filter_mono high_le] with S h1 h2 h3 hU
  have eG : galois V' (𝔜.pt a n) b S m = galois V (𝔜.pt a n) b S m := by simp only [galois, hk m le_rfl]
  have h2' : Into (I a n b S) V' (𝔜.pt a n) b S m := by unfold Into; rw [eG]; exact h2
  refine h1 h2' fun v g => ?_
  have hle : b + 2 * D.b ≤ n := hs.le
  have hG := hV.ribbon hU hle
  have hG' := hV'.ribbon hU hle
  have hstd : (blk D b).Std n b := ⟨fun _ _ _ => rfl, fun v hv => by simp [RankInduction₂.blk] at hv⟩
  have hcomap := hU.comap_blockMap hle hstd (by simp [RankInduction₂.blk]) (fun v _ j hj => by simp [RankInduction₂.blk] at hj)
  have hw : data O D.K n (uT O D.K n).w = (uS O D.K n).w := by
    have := congrArg (fun P : Dat D.K n (𝒰 O D.K n) => P.w) (map_data (p := p) (O := O) (F := D.K) (n := n)); simpa [Sol.dat] using this
  have hφw : blockMap O D n b (uB O D).w = (uS O _ n).w := by
    have := congrArg (fun P : Blk D (𝒰 O D.K n) => P.w) (map_blockMap (p := p) (O := O) (D := D) (n := n) hle); simpa [Loc.block] using this
  have hnot : ∀ x, x ∉ ordinaryBlockComponent O D → blockMap O D n b x ∉ (blk D b).locus (𝔜.pt a n) S := fun x hx h =>
    hx (by rw [← hcomap]; exact h)
  have hin : ∀ x, x ∈ ordinaryBlockComponent O D → blockMap O D n b x ∈ (blk D b).locus (𝔜.pt a n) S := fun x hx => by
    rw [← hcomap] at hx; exact hx
  have hbt : ∀ (W : ℕ → Ideal (𝔹 O D)) k, blockTriangularIdeal O D n b S ⊔ (W k).map (blockMap O D n b) ≤ galois W (𝔜.pt a n) b S k :=
    fun W k => le_sat hG.prime
  have hfB : (uB O D).f v g ∈ ordinaryBlockComponent O D := ArtinAllFieldsProofs.RibbonErrorCalculus.blockFunction_mem_ordinary_of_le_maximalIdeal hbmax v g
  obtain ⟨u', hu', s', hus⟩ := hV.flat (m + 1) _ (hV.one ▸ hfB)
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (ν ⟨_, hfB⟩)
  have hz' := hErr ⟨_, hfB⟩ a' ha'.symm u' s' hus
  have hY := hν v g ⟨_, hfB⟩ rfl a' ha'.symm
  simp only [Jet, id] at hz'
  refine ArtinAllFieldsProofs.RibbonErrorCalculus.err_eq_zero (data O _ n) hG hG' eG.symm m0 hw
    (x := blockMap O D n b ((uB O D).f v g)) (z := blockMap O D n b s') (u' := blockMap O D n b u')
    (c := blockMap O D n b c) (a := blockMap O D n b a')
    ((hbt V _) (Ideal.mem_sup_left (data_f hle v g))) ((hbt V' _) (Ideal.mem_sup_left (data_f hle v g))) ?_ ?_ ?_ ?_ (h3 v g)
  · have := Ideal.mem_map_of_mem (blockMap O D n b) hus
    rw [map_sub, map_mul, map_mul, hφw] at this
    exact (hbt V _) (Ideal.mem_sup_right this)
  · have := Ideal.mem_map_of_mem (blockMap O D n b) hz'
    simp only [map_sub, map_mul, map_pow, hφw] at this
    exact (hbt V' _) (Ideal.mem_sup_right this)
  · have := hin _ hY
    simpa only [map_add, map_mul] using this
  · intro h
    rcases hG.prime.mem_or_mem h with h | h
    · rcases hG.prime.mem_or_mem h with h | h
      · exact hnot c (fun h' => hc (U.ge h')) h
      · exact hnot _ (hβ v g) h
    · exact hnot u' hu' h

theorem ladder_gauge (H : LadderSegmentFamilies 𝔜 I) (r : Reached 𝔜 I 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ V, IsLocal V 𝔩 ∧ Gauge γ V ∧ Always A fun a n b S => ∀ m, Into (I a n b S) V (𝔜.pt a n) b S m := by
  have U : Uniserial 𝔩 := r.toUniserial
  obtain ⟨V, hV, hJ, hI⟩ := exists_ladder_le H (Ideal.span (gaugeSet O γ))
    (by
      obtain ⟨V, hV, h⟩ := exists_isLocal_gauge U γ hγ
      exact ⟨V, hV, fun k => le_sup_right.trans (h k)⟩)
    (fun V m hV hJ m0 hm => by
      obtain ⟨V', h1, h2, h3, h4⟩ :=
        step_gauge H r γ hγ hV (fun k v i k' ho => hJ k (Ideal.subset_span ⟨v, i, k', ho, rfl⟩)) m0 hm
      refine ⟨V', h1, fun k => Ideal.span_le.2 ?_, h3, h4⟩
      rintro _ ⟨v, i, k', ho, rfl⟩
      exact h2 k v i k' ho)
  exact ⟨V, hV, fun k v i k' ho => hJ k (Ideal.subset_span ⟨v, i, k', ho, rfl⟩), hI⟩

end ArtinAllFieldsProofs.GaugedNormalField
